"""Small standard-library utilities shared by the source assembly and audit tools."""
from __future__ import annotations

import hashlib
import json
import re
import sys
from pathlib import Path

if hasattr(sys.stdout, "reconfigure"):
    sys.stdout.reconfigure(encoding="utf-8")
    sys.stderr.reconfigure(encoding="utf-8")

LEAN_VERSION = "4.35.0"
MATHLIB_REVISION = "56a005855ea17e0b0958f73ec801ae140b0a1679"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
MODULE_RE = re.compile(r"[A-Za-z_][A-Za-z_0-9']*(?:\.[A-Za-z_][A-Za-z_0-9']*)*\Z")


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def write_json(path: Path, value: object) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")


def lean_code_only(source: str) -> str:
    """Blank nested comments and quoted strings, preserving lines and positions.

    Used only to parse import headers and reject proof placeholders. Declaration
    discovery and theorem types are obtained from Lean's environment, not here.
    """
    out = list(source)
    i, depth, quoted = 0, 0, False
    while i < len(source):
        if depth:
            if source.startswith("/-", i):
                out[i:i+2] = "  "; depth += 1; i += 2
            elif source.startswith("-/", i):
                out[i:i+2] = "  "; depth -= 1; i += 2
            else:
                if source[i] not in "\r\n": out[i] = " "
                i += 1
        elif quoted:
            if source[i] == "\\":
                out[i] = " "; i += 1
                if i < len(source):
                    if source[i] not in "\r\n": out[i] = " "
                    i += 1
            elif source[i] == '"':
                out[i] = " "; quoted = False; i += 1
            else:
                if source[i] not in "\r\n": out[i] = " "
                i += 1
        elif source.startswith("/-", i):
            out[i:i+2] = "  "; depth = 1; i += 2
        elif source.startswith("--", i):
            end = source.find("\n", i)
            if end < 0: end = len(source)
            for j in range(i, end):
                if source[j] != "\r": out[j] = " "
            i = end
        elif source[i] == '"':
            out[i] = " "; quoted = True; i += 1
        else:
            i += 1
    if depth or quoted:
        raise ValueError("Unclosed Lean block comment or string")
    return "".join(out)


def imports_from_source(source: str) -> list[str]:
    code = lean_code_only(source)
    modules: list[str] = []
    # Repository imports are ordinary single-line header commands, including
    # Lean 4.35's public/meta import modifiers. Reject unfamiliar syntax rather
    # than silently omitting an edge.
    for match in re.finditer(r"(?m)^\s*(?:(?:public|meta)\s+)*import\s+([^\r\n]+)", code):
        for module in match.group(1).split():
            if not MODULE_RE.fullmatch(module):
                raise ValueError(f"Unsupported import syntax: {module!r}")
            modules.append(module)
    return list(dict.fromkeys(modules))


def own_module(module: str) -> bool:
    # The closure contains a standalone DirichletCompletedAudit foundation as
    # well as the PaperA* and GoldbachAudit modules. Only the documented upstream
    # prefixes are vendors; namespace or filename prefixes do not omit a proof.
    return not (module == "SchoenfeldRH" or module.startswith("SchoenfeldRH.") or
                module == "PrimeNumberTheoremAnd" or module.startswith("PrimeNumberTheoremAnd."))


def module_path(root: Path, module: str) -> Path:
    if not MODULE_RE.fullmatch(module):
        raise ValueError(f"Invalid module name: {module!r}")
    result = root.joinpath(*module.split(".")).with_suffix(".lean")
    result.resolve().relative_to(root.resolve())
    return result


def verify_sources(root: Path, manifest: dict) -> None:
    for entry in manifest["modules"]:
        path = root / entry["path"]
        if not path.is_file() or sha256(path) != entry["sha256"]:
            raise RuntimeError(f"Source differs from assembly manifest: {entry['path']}")
        if entry["own"]:
            code = lean_code_only(path.read_text(encoding="utf-8-sig"))
            if re.search(r"\b(?:sorry|admit|sorryAx|axiom)\b", code):
                raise RuntimeError(f"Proof placeholder or new axiom in {entry['path']}")
    lock = json.loads((root / "lake-manifest.json").read_text(encoding="utf-8-sig"))
    mathlib = [p for p in lock["packages"] if p["name"] == "mathlib"]
    if len(mathlib) != 1 or mathlib[0]["rev"] != MATHLIB_REVISION:
        raise RuntimeError("Mathlib revision differs from the pinned release")
    if sha256(root / "lake-manifest.json") != manifest["lake_manifest_sha256"]:
        raise RuntimeError("Dependency lockfile changed")
    if sha256(root / "lakefile.toml") != manifest["lakefile_sha256"]:
        raise RuntimeError("Library configuration changed")
    if (root / "lean-toolchain").read_text(encoding="utf-8-sig").strip() != f"leanprover/lean4:v{LEAN_VERSION}":
        raise RuntimeError("Lean toolchain differs from the pinned release")


def build_context(root: Path, manifest: dict, module_commands: dict[str, list[str]]) -> dict:
    """Fingerprint the complete proof context, not just a declaration's source."""
    payload = {
        "format": 1,
        "sources": [{"module": e["module"], "path": e["path"], "sha256": sha256(root / e["path"])}
                    for e in sorted(manifest["modules"], key=lambda e: e["module"])],
        "lakefile_sha256": sha256(root / "lakefile.toml"),
        "lake_manifest_sha256": sha256(root / "lake-manifest.json"),
        "lean_toolchain_sha256": sha256(root / "lean-toolchain"),
        "lean_version": LEAN_VERSION,
        "mathlib_revision": MATHLIB_REVISION,
        "module_commands": {m: module_commands[m] for m in sorted(module_commands)},
    }
    fingerprint = hashlib.sha256(json.dumps(payload, sort_keys=True, ensure_ascii=False,
                                             separators=(",", ":")).encode("utf-8")).hexdigest()
    return {**payload, "fingerprint": fingerprint}
