"""Cold-build the local import DAG with at most two direct Lean processes."""
from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
import json
import os
from pathlib import Path
import subprocess
import time
import tomllib

from common import LEAN_VERSION, MATHLIB_REVISION, build_context, sha256, verify_sources, write_json

ROOT = Path(__file__).resolve().parents[1]


def flatten_options(options: dict, prefix: str = "") -> dict:
    result = {}
    for key, value in options.items():
        if isinstance(value, dict): result.update(flatten_options(value, prefix + key + "."))
        else: result[prefix + key] = value
    return result


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lake", default="lake")
    parser.add_argument("--skip-cache", action="store_true")
    parser.add_argument("--dry-run", action="store_true")
    parser.add_argument("--resume", action="store_true")
    parser.add_argument("--jobs", type=int, choices=(1, 2), default=1)
    args = parser.parse_args()
    manifest_path = ROOT / "assembly-manifest.json"
    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    verify_sources(ROOT, manifest)
    entries = {e["module"]: e for e in manifest["modules"]}
    order = manifest["topological_order"]
    dependencies = {m: set(entries[m]["imports"]) & entries.keys() for m in order}
    position = {m: i for i, m in enumerate(order)}
    if any(position[d] >= position[m] for m in order for d in dependencies[m]):
        raise RuntimeError("Assembly order is not a dependency DAG")
    configuration = tomllib.loads((ROOT / "lakefile.toml").read_text(encoding="utf-8"))

    def options_for(module: str) -> list[str]:
        for library in configuration["lean_lib"]:
            patterns = library.get("globs", []) + library.get("roots", [library["name"]])
            if any(module == p or (p.endswith(".+") and module.startswith(p[:-1])) for p in patterns):
                return [f"-D{k}={str(v).lower() if isinstance(v, bool) else v}" for k, v in sorted(flatten_options(library.get("leanOptions", {})).items())]
        raise RuntimeError(f"Unregistered module: {module}")

    def output_for(module: str) -> Path:
        return ROOT.joinpath(".lake/build/lib/lean", *module.split(".")).with_suffix(".olean")

    def command_for(module: str) -> list[str]:
        output = output_for(module).relative_to(ROOT)
        return [args.lake, "env", "lean", "-j1", *options_for(module), "-o", output.as_posix(), "-i", output.with_suffix(".ilean").as_posix(), entries[module]["path"]]

    module_commands = {m: command_for(m) for m in order}
    context = build_context(ROOT, manifest, module_commands)
    setup = [("toolchain", [args.lake, "env", "lean", "--version"])]
    mathlib_imports = sorted(m for m in manifest["external_imports"] if m == "Mathlib" or m.startswith("Mathlib."))
    if not args.skip_cache:
        setup += [(f"cache-{i//70+1}", [args.lake, "exe", "cache", "get", *mathlib_imports[i:i+70]]) for i in range(0, len(mathlib_imports), 70)]
    if args.dry_run:
        print(json.dumps({"mode": "dry-run", "local_module_count": len(order), "parallelism": args.jobs, "lean_threads_per_job": 1, "proof_context_fingerprint": context["fingerprint"], "execution": "dependency-ready batches, max_workers <= 2; no external-module build command", "build_started": False, "commands": setup + list(module_commands.items())}, ensure_ascii=False, indent=2))
        return

    logs = ROOT / "audit/build-logs"
    logs.mkdir(parents=True, exist_ok=True)
    report_path = ROOT / "audit/build-report.json"
    previous = json.loads(report_path.read_text(encoding="utf-8")) if args.resume and report_path.is_file() else {}
    if args.resume and previous.get("proof_context_fingerprint") != context["fingerprint"]:
        raise RuntimeError("Refusing resume: complete proof-context fingerprint differs or is missing. Start a fresh source build without --resume.")
    old_success = {r["label"]: r for r in previous.get("results", []) if r.get("exit_code") == 0}
    results: list[dict] = []
    completed: set[str] = set()
    for module in order:
        old = old_success.get(module)
        if old is None or old.get("source_sha256") != entries[module]["sha256"] or not dependencies[module] <= completed:
            continue
        artifacts = old.get("artifacts", {})
        if not artifacts or not all((ROOT / p).is_file() and sha256(ROOT / p) == h for p, h in artifacts.items()):
            continue
        old_log = ROOT / old["log"]
        if not old_log.is_file() or sha256(old_log) != old["log_sha256"]: continue
        completed.add(module)
        results.append(old)
    resumed_count = len(completed)
    driver_hash = sha256(Path(__file__))
    environment = os.environ.copy()
    environment["LEAN_NUM_THREADS"] = "1"

    def save_report(done: bool = False) -> None:
        # Only the main thread writes this manifest.
        write_json(report_path, {"completed": done, "parallelism": args.jobs, "lean_threads_per_job": 1, "execution": "dependency-ready batches; direct Lean; external cache only", "local_module_count": len(order), "successful_local_modules": len(completed), "resumed_verified_local_modules": resumed_count, "development_oleans_copied": False, "proof_context_fingerprint": context["fingerprint"], "proof_context": context, "build_driver_sha256": driver_hash, "assembly_manifest_sha256": sha256(manifest_path), "results": results})

    def run(label: str, command: list[str], attempt: int = 1) -> dict:
        # Worker writes only its uniquely named log and compiled module.
        # It never writes a manifest or schedules another task.
        index = position[label] + 1 if label in entries else 0
        log = logs / f"{index:04d}-{label.replace('.', '_')}-attempt{attempt}.log"
        if label in entries: output_for(label).parent.mkdir(parents=True, exist_ok=True)
        started = time.time()
        with log.open("w", encoding="utf-8") as stream:
            process = subprocess.run(command, cwd=ROOT, env=environment, stdout=stream, stderr=subprocess.STDOUT, text=True, encoding="utf-8", errors="replace")
        text = log.read_text(encoding="utf-8")
        if label in entries and process.returncode == 0 and not output_for(label).is_file():
            raise RuntimeError(f"Lean exited successfully without the required base olean: {label}")
        record = {"label": label, "command": command, "attempt": attempt, "exit_code": process.returncode, "elapsed_seconds": time.time()-started, "log": log.relative_to(ROOT).as_posix(), "log_sha256": sha256(log), "transient_olean_read_failure": process.returncode != 0 and "failed to read file" in text and ".olean" in text}
        if label in entries:
            output = output_for(label)
            candidates = [output, output.with_suffix(".ilean"), Path(str(output)+".private"), Path(str(output)+".server"), output.with_suffix(".ir")]
            record["source_sha256"] = entries[label]["sha256"]
            record["artifacts"] = {p.relative_to(ROOT).as_posix(): sha256(p) for p in candidates if p.is_file()} if process.returncode == 0 else {}
            record["olean_sha256"] = sha256(output) if process.returncode == 0 and output.is_file() else None
        return record

    save_report()
    for label, command in setup:
        print(label, flush=True)
        record = run(label, command)
        results.append(record)
        save_report()
        if record["exit_code"]: raise RuntimeError(f"Setup failed: {record['log']}")
        if label == "toolchain" and f"version {LEAN_VERSION}" not in (ROOT / record["log"]).read_text(encoding="utf-8"):
            raise RuntimeError("Wrong Lean version")
    revision = subprocess.check_output(["git", "-C", str(ROOT / ".lake/packages/mathlib"), "rev-parse", "HEAD"], text=True).strip()
    if revision != MATHLIB_REVISION: raise RuntimeError("Wrong Mathlib checkout")
    print(f"Verified checkpoints: {resumed_count}; remaining local sources: {len(order)-len(completed)}; max jobs: {args.jobs}", flush=True)
    with ThreadPoolExecutor(max_workers=args.jobs) as executor:
        while len(completed) < len(order):
            verify_sources(ROOT, manifest)
            if build_context(ROOT, manifest, module_commands)["fingerprint"] != context["fingerprint"]:
                raise RuntimeError("Complete proof context changed during the source build")
            ready = [m for m in order if m not in completed and dependencies[m] <= completed]
            if not ready: raise RuntimeError("No ready module remains; inconsistent DAG")
            batch = ready[:args.jobs]
            for module in batch: print(f"[{len(completed)}/{len(order)}] start {module}", flush=True)
            future_map = {executor.submit(run, m, module_commands[m]): m for m in batch}
            failures = []
            for future in as_completed(future_map):
                record = future.result()
                results.append(record)
                if record["exit_code"] == 0:
                    completed.add(record["label"])
                    print(f"[{len(completed)}/{len(order)}] passed {record['label']}", flush=True)
                else: failures.append(record)
                save_report()
            # Every other job has exited before a transient read is retried.
            for failure in failures:
                if not failure["transient_olean_read_failure"]:
                    raise RuntimeError(f"Source build failed: {failure['log']}")
                print(f"retry once after batch exit: {failure['label']}", flush=True)
                retry = run(failure["label"], module_commands[failure["label"]], attempt=2)
                retry["retry_reason"] = "transient olean read failure; all other jobs exited first"
                results.append(retry)
                if retry["exit_code"] == 0: completed.add(retry["label"])
                save_report()
                if retry["exit_code"]: raise RuntimeError(f"Source retry failed: {retry['log']}")
    verify_sources(ROOT, manifest)
    if build_context(ROOT, manifest, module_commands)["fingerprint"] != context["fingerprint"]:
        raise RuntimeError("Complete proof context changed")
    save_report(done=True)
    print(f"Complete verified source build: {len(order)} modules, {resumed_count} reused verified checkpoints. Run python scripts/audit.py next.")


if __name__ == "__main__": main()
