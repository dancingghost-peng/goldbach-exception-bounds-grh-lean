"""Enumerate public theorems with Lean reflection; audit axioms AND explicit premise lists."""
from __future__ import annotations

import argparse
import json
import re
import subprocess
import tomllib
from pathlib import Path

from common import ALLOWED_AXIOMS, build_context, own_module, sha256, verify_sources, write_json

ROOT = Path(__file__).resolve().parents[1]


def make_runner(root: Path, modules: list[str], imports: list[str], output: Path, target: Path, *, reviewed: bool = False) -> None:
    template = (ROOT / "scripts/reflect_audit.lean.in").read_text(encoding="utf-8")
    template = template.replace("@@MODULE_NAMES@@", "#[" + ", ".join("`" + name for name in modules) + "]")
    template = template.replace("@@OUTPUT_PATH@@", json.dumps(output.as_posix(), ensure_ascii=False))
    target.parent.mkdir(parents=True, exist_ok=True)
    approved = (ROOT / "scripts/reviewed-entrypoints.lean.in").read_text(encoding="utf-8") if reviewed else ""
    target.write_text("\n".join("import " + name for name in imports) + "\nimport Lean\n\n" + template + "\n" + approved, encoding="utf-8")


def validate_build(root: Path, manifest: dict) -> dict:
    """Bind this audit to a complete matching source build, never stale oleans."""
    report_path = root / "audit/build-report.json"
    if not report_path.is_file(): raise RuntimeError("A completed source build is required before the release audit")
    report = json.loads(report_path.read_text(encoding="utf-8"))
    modules = {e["module"]: e for e in manifest["modules"]}
    if len(modules) != len(manifest["modules"]): raise RuntimeError("Duplicate source module in manifest")
    if any(entry["own"] != own_module(module) for module, entry in modules.items()):
        raise RuntimeError("Unexpected vendor/owned source classification")
    if set(manifest["own_modules"]) != {m for m in modules if own_module(m)}:
        raise RuntimeError("Reflection discovery set differs from the owned source closure")
    for entry in manifest["metadata"]:
        if sha256(root / entry["path"]) != entry["sha256"]:
            raise RuntimeError(f"Provenance metadata changed: {entry['path']}")
    if sha256(root / "upstream/lakefile.toml") != manifest["upstream_lakefile_sha256"]:
        raise RuntimeError("Preserved upstream configuration changed")
    if report.get("completed") is not True or report.get("successful_local_modules") != len(modules):
        raise RuntimeError("Source build is incomplete; refusing a release declaration audit")
    if report.get("local_module_count") != len(modules): raise RuntimeError("Build/module count mismatch")
    context = report.get("proof_context", {})
    commands = context.get("module_commands", {})
    if set(commands) != set(modules): raise RuntimeError("Build command/source closure mismatch")
    current = build_context(root, manifest, commands)
    if current != context or current["fingerprint"] != report.get("proof_context_fingerprint"):
        raise RuntimeError("Complete source/configuration/command fingerprint changed since build")
    if report.get("assembly_manifest_sha256") != sha256(root / "assembly-manifest.json"):
        raise RuntimeError("Assembly metadata changed since the completed build")
    driver_hash = report.get("build_driver_sha256", "")
    driver = root / "scripts/build.py"
    if sha256(driver) != driver_hash:
        driver = root / "audit/build-drivers" / (driver_hash + ".py")
    if not driver.is_file() or sha256(driver) != driver_hash:
        raise RuntimeError("The exact build driver is missing or altered")

    def flatten(options: dict, prefix: str = "") -> dict:
        result = {}
        for key, value in options.items():
            if isinstance(value, dict): result.update(flatten(value, prefix + key + "."))
            else: result[prefix + key] = value
        return result

    configuration = tomllib.loads((root / "lakefile.toml").read_text(encoding="utf-8"))
    successful = {}
    for record in report.get("results", []):
        if record.get("label") in modules and record.get("exit_code") == 0:
            successful[record["label"]] = record
    if set(successful) != set(modules): raise RuntimeError("Missing successful source-build records")
    for module, entry in modules.items():
        record, command = successful[module], commands[module]
        opts = None
        for library in configuration["lean_lib"]:
            patterns = library.get("globs", []) + library.get("roots", [library["name"]])
            if any(module == p or (p.endswith(".+") and module.startswith(p[:-1])) for p in patterns):
                opts = [f"-D{k}={str(v).lower() if isinstance(v, bool) else v}" for k, v in sorted(flatten(library.get("leanOptions", {})).items())]
                break
        if opts is None: raise RuntimeError(f"Unregistered source: {module}")
        output = Path(".lake/build/lib/lean").joinpath(*module.split(".")).with_suffix(".olean")
        expected_tail = ["env", "lean", "-j1", *opts, "-o", output.as_posix(), "-i", output.with_suffix(".ilean").as_posix(), entry["path"]]
        if command[1:] != expected_tail or record.get("command") != command:
            raise RuntimeError(f"Recorded command does not compile the registered source/options: {module}")
        if record.get("source_sha256") != entry["sha256"]: raise RuntimeError(f"Build source SHA mismatch: {module}")
        candidates = [output, output.with_suffix(".ilean"), Path(str(output)+".private"), Path(str(output)+".server"), output.with_suffix(".ir")]
        artifacts = record.get("artifacts", {})
        existing = {p.as_posix() for p in candidates if (root / p).is_file()}
        if output.as_posix() not in artifacts or set(artifacts) != existing:
            raise RuntimeError(f"Missing base olean or incomplete artifact inventory: {module}")
        if any(sha256(root / path) != digest for path, digest in artifacts.items()):
            raise RuntimeError(f"Compiled artifact changed: {module}")
        if record.get("olean_sha256") != artifacts[output.as_posix()]:
            raise RuntimeError(f"Base olean hash mismatch: {module}")
        log_path = root / record["log"]
        log_path.resolve().relative_to((root / "audit").resolve())
        if not log_path.is_file() or sha256(log_path) != record.get("log_sha256"):
            raise RuntimeError(f"Build log changed: {module}")
        if re.search(r"\b(?:error(?:\([^)]*\))?:|sorryAx)|declaration uses 'sorry'", log_path.read_text(encoding="utf-8")):
            raise RuntimeError(f"Build log contains an error or proof placeholder: {module}")
    return {"report_sha256": sha256(report_path), "proof_context_fingerprint": current["fingerprint"],
            "successful_local_modules": len(successful), "build_driver_sha256": driver_hash}


def validate_dependencies(root: Path) -> list[dict]:
    lock = json.loads((root / "lake-manifest.json").read_text(encoding="utf-8-sig"))
    records = []
    for package in lock["packages"]:
        if package["type"] != "git": raise RuntimeError("Unreviewed dependency type")
        directory = root / lock["packagesDir"] / package["name"]
        revision = subprocess.check_output(["git", "-C", str(directory), "rev-parse", "HEAD"], text=True).strip()
        if revision != package["rev"]: raise RuntimeError(f"Dependency revision differs: {package['name']}")
        status = subprocess.check_output(["git", "-C", str(directory), "status", "--porcelain", "--untracked-files=no"], text=True)
        if status.strip(): raise RuntimeError(f"Tracked dependency changes: {package['name']}")
        records.append({"name": package["name"], "revision": revision, "tracked_checkout_clean": True})
    return records


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lake", default="lake")
    parser.add_argument("--dry-run", action="store_true")
    parser.add_argument("--smoke-source", type=Path, help="single-module reflection smoke check in an existing build; not a release audit")
    args = parser.parse_args()
    if args.smoke_source:
        directory = ROOT / "audit/smoke"
        output, runner = directory / "reflection.json", directory / "Reflection.lean"
        make_runner(ROOT, ["GoldbachAudit.CertificateA"], ["GoldbachAudit.CertificateA"], output, runner)
        command = [args.lake, "env", "lean", str(runner)]
        if args.dry_run:
            print(json.dumps({"mode": "smoke dry-run", "command": command, "cwd": str(args.smoke_source), "release_audit_passed": False}, indent=2))
            return
        with (directory / "reflection.log").open("w", encoding="utf-8") as log:
            result = subprocess.run(command, cwd=args.smoke_source, stdout=log, stderr=subprocess.STDOUT, text=True, encoding="utf-8", errors="replace")
        if result.returncode: raise RuntimeError(f"Reflection smoke check failed; see {directory / 'reflection.log'}")
        data = json.loads(output.read_text(encoding="utf-8"))
        if not data["declarations"]: raise RuntimeError("Reflection smoke check returned no theorems")
        print(f"Reflection smoke check: {len(data['declarations'])} CertificateA public theorems; release audit not run.")
        return
    manifest_path = ROOT / "assembly-manifest.json"
    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    verify_sources(ROOT, manifest)
    output, runner = ROOT / "audit/declarations.raw.json", ROOT / "audit/GeneratedAudit.lean"
    command = [args.lake, "env", "lean", "-j1", str(runner)]
    if args.dry_run:
        print(json.dumps({"mode": "dry-run", "own_modules": len(manifest["own_modules"]), "discovery": "Lean environment, not namespace text parsing", "command": command, "axiom_allowlist": sorted(ALLOWED_AXIOMS), "explicit_premise_policy": "scripts/audit-policy.json", "full_type_ascriptions": "scripts/reviewed-entrypoints.lean.in", "requires_completed_matching_build": True, "release_audit_passed": False}, ensure_ascii=False, indent=2))
        return
    build = validate_build(ROOT, manifest)
    dependencies = validate_dependencies(ROOT)
    frozen_paths = [manifest_path, ROOT / "audit/build-report.json", ROOT / "scripts/common.py",
                    ROOT / "scripts/audit.py", ROOT / "scripts/reflect_audit.lean.in",
                    ROOT / "scripts/reviewed-entrypoints.lean.in", ROOT / "scripts/audit-policy.json"]
    frozen = {p.relative_to(ROOT).as_posix(): sha256(p) for p in frozen_paths}
    make_runner(ROOT, manifest["own_modules"], ["PaperA", "GoldbachAudit"], output, runner, reviewed=True)
    log_path = ROOT / "audit/declarations.log"
    with log_path.open("w", encoding="utf-8") as log:
        result = subprocess.run(command, cwd=ROOT, stdout=log, stderr=subprocess.STDOUT, text=True, encoding="utf-8", errors="replace")
    if result.returncode: raise RuntimeError(f"Lean declaration audit failed; inspect {log_path}")
    log = log_path.read_text(encoding="utf-8")
    if re.search(r"\b(?:warning|error)(?:\([^)]*\))?:|sorryAx", log): raise RuntimeError("Audit log contains a warning, error or sorryAx")
    data = json.loads(output.read_text(encoding="utf-8"))
    entries = {entry["module"]: entry for entry in manifest["modules"]}
    records = data["declarations"]
    by_name = {}
    for record in records:
        extras = set(record["axioms"]) - ALLOWED_AXIOMS
        if extras: raise RuntimeError(f"Nonstandard axioms in {record['name']}: {sorted(extras)}")
        source = entries[record["module"]]
        record["source_path"] = source["path"]
        record["source_sha256"] = source["sha256"]
        record["explicit_proposition_binders"] = [b for b in record["type"]["binders"] if b["is_proposition"]]
        by_name[record["name"]] = record
    policy_path = ROOT / "scripts/audit-policy.json"
    policy = json.loads(policy_path.read_text(encoding="utf-8"))
    approved_text = (ROOT / "scripts/reviewed-entrypoints.lean.in").read_text(encoding="utf-8")
    approved_names = re.findall(r"#check\s*\(@([A-Za-z_][\w'.]*)\s*:", approved_text)
    if set(approved_names) != set(policy["entrypoints"]) or len(approved_names) != len(set(approved_names)):
        raise RuntimeError("Manual full-type ascriptions and premise policy must cover exactly the same entry points")
    for name, expectation in policy["entrypoints"].items():
        if name not in by_name: raise RuntimeError(f"Missing audited final entry point: {name}")
        actual = [binder["name"] for binder in by_name[name]["explicit_proposition_binders"]]
        if actual != expectation["proposition_binders"]:
            raise RuntimeError(f"Explicit premises changed for {name}: {actual}; expected {expectation['proposition_binders']}")
        for binder_name, constant in expectation.get("required_binder_constants", {}).items():
            binder = next((b for b in by_name[name]["type"]["binders"] if b["name"] == binder_name), None)
            if binder is None or constant not in binder["type_constants"]:
                raise RuntimeError(f"Expected hypothesis constant {constant} is missing from {name}.{binder_name}")
        by_name[name]["premise_review_note"] = expectation["note"]
        by_name[name]["manually_reviewed_complete_type_ascription_passed"] = True
    verify_sources(ROOT, manifest)
    if validate_build(ROOT, manifest) != build: raise RuntimeError("Source build changed during audit")
    if validate_dependencies(ROOT) != dependencies: raise RuntimeError("Dependencies changed during audit")
    if any(sha256(ROOT / p) != h for p, h in frozen.items()): raise RuntimeError("Audit inputs changed during audit")
    write_json(ROOT / "audit/declarations.json", {"completed": True, "release_audit_passed": True,
        "discovery": data["discovery"], "theorem_count": len(records), "all_public_theorems_in_owned_modules": True,
        "axiom_allowlist": sorted(ALLOWED_AXIOMS), "reviewed_complete_entrypoint_types": len(approved_names),
        "completed_source_build": build, "locked_dependencies": dependencies, "frozen_audit_inputs": frozen,
        "explicit_premise_policy_sha256": sha256(policy_path), "audit_driver_sha256": sha256(ROOT / "scripts/audit.py"),
        "reflection_template_sha256": sha256(ROOT / "scripts/reflect_audit.lean.in"),
        "reviewed_entrypoint_types_sha256": sha256(ROOT / "scripts/reviewed-entrypoints.lean.in"),
        "assembly_manifest_sha256": sha256(manifest_path), "audit_command": command,
        "generated_runner_sha256": sha256(runner), "raw_reflection_sha256": sha256(output),
        "log_sha256": sha256(log_path), "declarations": records})
    summary = "# Declaration audit\n\n" + f"Audited {len(records)} public theorems, discovered from Lean's environment.\n\n"
    summary += "This audit requires the complete matching source build and checks every recorded compiled artifact. Kernel axioms and explicit hypotheses were checked separately. Eleven manually reviewed complete type ascriptions were checked by Lean; these are not generated from the audited declarations. Mathematical assumptions remain explicit.\n\n"
    for name, expectation in policy["entrypoints"].items():
        record = by_name[name]
        summary += f"## `{name}`\n\n{expectation['note']}\n\n```lean\n{record['type']['pretty_type']}\n```\n\n"
    (ROOT / "audit/ENTRYPOINTS.md").write_text(summary, encoding="utf-8")
    print(f"Audit complete: {len(records)} public theorems; standard axioms only; {len(approved_names)} reviewed complete final types; matching completed source build.")


if __name__ == "__main__": main()
