"""Assemble an import-closed, source-only Paper A staging tree; dry-run by default."""
from __future__ import annotations

import argparse
import json
import re
import shutil
from pathlib import Path

from common import MATHLIB_REVISION, imports_from_source, module_path, own_module, sha256, write_json

STAGE = Path(__file__).resolve().parents[1]


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, required=True)
    parser.add_argument("--root", action="append", dest="roots", required=True)
    parser.add_argument("--destination", type=Path, default=STAGE)
    parser.add_argument("--write", action="store_true", help="copy the planned source snapshot")
    parser.add_argument("--report", type=Path, help="optional JSON plan report")
    args = parser.parse_args()
    source, destination = args.source.resolve(), args.destination.resolve()
    if source == destination or source in destination.parents or destination in source.parents:
        raise RuntimeError("Source and destination must be separate trees")
    external_roots = {"Init", "Lean", "Std", "Mathlib", "Batteries", "Qq", "Aesop", "Plausible", "ProofWidgets", "ImportGraph", "LeanSearchClient"}
    visited: dict[str, dict] = {}
    visiting: set[str] = set()
    order: list[str] = []
    external: set[str] = set()

    def visit(module: str) -> None:
        if module in visited: return
        if module in visiting: raise RuntimeError(f"Import cycle at {module}")
        path = module_path(source, module)
        if not path.is_file():
            if module.split(".")[0] not in external_roots:
                raise RuntimeError(f"Missing local source or unrecognized external import: {module}")
            external.add(module)
            return
        relative = path.relative_to(source)
        if any(part.lower() in {".lake", "cache", "checker", "checkers", ".git"} for part in relative.parts):
            raise RuntimeError(f"Excluded source in proof closure: {relative}")
        visiting.add(module)
        imports = imports_from_source(path.read_text(encoding="utf-8-sig"))
        for imported in imports: visit(imported)
        visiting.remove(module)
        visited[module] = {"module": module, "path": relative.as_posix(), "sha256": sha256(path), "imports": imports, "own": own_module(module), "generated": False}
        order.append(module)

    for root in args.roots: visit(root)
    if not all(root in visited for root in args.roots):
        raise RuntimeError("Every root must be a local source module")
    lock_path = source / "lake-manifest.json"
    lock = json.loads(lock_path.read_text(encoding="utf-8-sig"))
    mathlib = next(p for p in lock["packages"] if p["name"] == "mathlib")
    if mathlib["rev"] != MATHLIB_REVISION: raise RuntimeError("Unexpected Mathlib revision")
    paper_modules = sorted(m for m in visited if own_module(m) and not m.startswith("GoldbachAudit."))
    goldbach_modules = sorted(m for m in visited if m.startswith("GoldbachAudit."))
    metadata = ["LICENSE", "NOTICE", "THIRD_PARTY.md", "PrimeNumberTheoremAnd/LICENSE", "PrimeNumberTheoremAnd/UPSTREAM.md"]
    if any(m.startswith("SchoenfeldRH.Converse") for m in visited): metadata.append("SchoenfeldRH/Converse/LICENSE")
    for relative in metadata:
        if not (source / relative).is_file(): raise RuntimeError(f"Missing provenance file {relative}")
    summary = {"mode": "write" if args.write else "dry-run", "source": str(source), "destination": str(destination), "roots": args.roots, "local_module_count": len(visited), "own_module_count": sum(e["own"] for e in visited.values()), "vendor_module_count": sum(not e["own"] for e in visited.values()), "external_import_count": len(external), "mathlib_revision": MATHLIB_REVISION, "build_started": False, "source_modules": [visited[m] for m in order], "external_imports": sorted(external), "provenance_files": metadata}
    if args.report: write_json(args.report, summary)
    print(json.dumps({k: v for k, v in summary.items() if k not in {"source_modules", "external_imports"}}, ensure_ascii=False, indent=2))
    if not args.write: return
    destination.mkdir(parents=True, exist_ok=True)
    # Only known source and metadata paths are copied; no directory recursion,
    # .lake caches, binaries, checkers or old public verification package.
    for entry in visited.values():
        target = destination / entry["path"]
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(source / entry["path"], target)
    for relative in metadata:
        target = destination / relative
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(source / relative, target)
    for name in ("lean-toolchain", "lake-manifest.json"):
        shutil.copy2(source / name, destination / name)
    (destination / "upstream").mkdir(exist_ok=True)
    shutil.copy2(source / "lakefile.toml", destination / "upstream/lakefile.toml")
    shutil.copy2(source / "README.md", destination / "upstream/README.md")
    lakefile = (source / "lakefile.toml").read_text(encoding="utf-8-sig")
    lakefile, count = re.subn(r'^defaultTargets\s*=.*$', 'defaultTargets = ["PaperA"]', lakefile, count=1, flags=re.M)
    if count != 1: raise RuntimeError("Could not set the default PaperA library target")
    generated = {"PaperA": "\n".join(f"import {m}" for m in args.roots) + "\n", "GoldbachAudit": "\n".join(f"import {m}" for m in goldbach_modules) + "\n"}
    for module, body in generated.items():
        if module in visited: raise RuntimeError(f"Generated aggregate conflicts with source: {module}")
        target = module_path(destination, module)
        target.write_text(body, encoding="utf-8")
        visited[module] = {"module": module, "path": target.relative_to(destination).as_posix(), "sha256": sha256(target), "imports": imports_from_source(body), "own": True, "generated": True}
        order.append(module)
    paper_roots = sorted(set(["PaperA"] + paper_modules))
    goldbach_roots = sorted(set(["GoldbachAudit"] + goldbach_modules))
    lakefile += "\n\n# Paper A source closure, assembled without changing upstream sources.\n"
    for lib, roots in (("GoldbachAudit", goldbach_roots), ("PaperA", paper_roots)):
        lakefile += f'\n[[lean_lib]]\nname = "{lib}"\nroots = {json.dumps(roots)}\nglobs = {json.dumps(roots)}\nleanOptions = {{ autoImplicit = false }}\n'
    (destination / "lakefile.toml").write_text(lakefile, encoding="utf-8")
    manifest = {"format": 1, "status": "source snapshot assembled; live build status is recorded separately in audit/build-report.json", "source_repository": str(source), "roots": args.roots, "modules": [visited[m] for m in order], "topological_order": order, "own_modules": sorted(m for m, e in visited.items() if e["own"]), "external_imports": sorted(external), "mathlib_revision": MATHLIB_REVISION, "lake_manifest_sha256": sha256(destination / "lake-manifest.json"), "lakefile_sha256": sha256(destination / "lakefile.toml"), "upstream_lakefile_sha256": sha256(source / "lakefile.toml"), "metadata": [{"path": p, "sha256": sha256(destination / p)} for p in metadata], "build_started_at_assembly": False, "published": False}
    write_json(destination / "assembly-manifest.json", manifest)


if __name__ == "__main__": main()
