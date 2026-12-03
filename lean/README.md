# Paper A: local Lean verification package

This local delivery contains the import-closed Lean sources for Paper A. It has not been published or uploaded. The original Lean 4.24 public package is not copied into this tree.

The proof uses Lean **4.35.0** and Mathlib commit **56a005855ea17e0b0958f73ec801ae140b0a1679**. The lockfile is preserved, and the scripts do not run `lake update`. Existing upstream library configurations are retained; the added `PaperA` library is the default target.

The source closure supports `PaperA`. Unrelated upstream targets such as `Harness` are not packaged as complete projects.

## Mathematical scope

The dyadic exception theorem retains **GRH** as a mathematical hypothesis. The constructed `circleMethod_proved` supplies the actual analytic bounds, rather than accepting them as new premises. The cumulative and overlap results additionally retain `FiniteGoldbachVerification (4 * 10^18)` as an explicit premise representing the cited published computation. This package does not rerun that computation and does not prove GRH.

The endpoint floor evaluations concern the numerical upper-bound expression; they do not assert that the actual number of exceptions equals that upper bound. The 91 arc-width candidates are an exact rational comparison of specified rounded budgets. The analytic theorem fixes width 100.

Intermediate lemmas can be conditional. A list containing only the three standard kernel axioms does not remove explicit theorem arguments. The audit therefore exports complete theorem types and every binder and checks selected final premise lists separately.

## Status

All **225 local modules** have been independently rebuilt from source with the pinned toolchain, at most two concurrent jobs and one Lean thread per job. The run reused no development-project compiled proofs and no prior verified checkpoints. Its source, configuration, dependency lock, command, and compiled-artifact hashes are recorded in `audit/build-report.json`, whose `completed` flag is true.

The formal declaration audit is a separate step. Its authoritative result is `audit/declarations.json`: the declaration audit passes only when both `completed` and `release_audit_passed` are true. That audit requires a completed build with matching context and every current compiled artifact, including private proof files, and checks 11 manually reviewed complete final theorem types. The exact driver used for this reconstruction is preserved by SHA in `audit/build-drivers/`; two subsequent fail-closed improvements to the reusable driver do not change any mathematical source, configuration, or recorded compiled artifact.

## Assemble a source snapshot

Python 3.11 or newer is required. From this directory:

```text
python scripts/assemble.py --source /path/to/isolated/project --root PaperAFinal
```

This is a dry run. Add `--write` to copy the exact local import closure and dependency lock. Only sources and provenance files are copied; build caches and external checker binaries are excluded. Assembly does not publish, upload, or edit the paper.

## Rebuild and audit

Install the pinned Lean toolchain with elan and ensure `lake`, Git, and Python are available. Then run:

```text
python scripts/build.py --jobs 2 --dry-run
python scripts/build.py --jobs 2
python scripts/audit.py --dry-run
python scripts/audit.py
```

The build script fetches the pinned Mathlib caches and runs Lean directly on dependency-ready local modules. `--jobs 2` permits at most two jobs, each with one Lean thread; `--jobs 1` is available for lower memory use. A batch finishes before the next batch starts. Only the main thread writes the report. A transient compiled-file read failure is retried once after every other job has exited, without downloading caches again.

It applies each module's registered library options and does not schedule an external Mathlib rebuild. `--skip-cache` uses dependencies already installed locally. `--resume` requires the complete source, library configuration, lockfile, toolchain, and command fingerprint to match; it then checks source hashes and every recorded compiled artifact, including private proof files. `--lake /path/to/lake` selects a particular Lake executable. `lake build` also targets the registered `PaperA` library, but can schedule more work concurrently. The delivery reconstruction records `parallelism: 2` in its build report; its completion flag remains the authoritative status.

Before inspecting declarations, the audit requires a completed matching source build and validates the full proof-context fingerprint, source and log hashes, and every existing compiled artifact (`.olean`, private/server proof files, `.ilean`, and `.ir`). It also checks that all locked external dependency revisions and tracked source files match the lock.

It discovers public theorem declarations from Lean's environment using their defining modules, rather than parsing namespace text. For every declaration it runs `#check` and `#print axioms`, exports complete types and every binder, and rejects axioms outside `propext`, `Classical.choice`, `Quot.sound`. Separately, 11 final entry points must match the manually reviewed complete types in `scripts/reviewed-entrypoints.lean.in`; this checks all parameters, hypotheses, numeric constants, and conclusions. Output is written to `audit/declarations.json`, `audit/declarations.log`, and `audit/ENTRYPOINTS.md`.

## Provenance

`LICENSE`, `NOTICE`, `THIRD_PARTY.md`, and `upstream/README.md` preserve the reused project's attribution. `PrimeNumberTheoremAnd/UPSTREAM.md` and its license identify the vendored sources and commit; only modules in the actual proof closure are copied. A relevant `SchoenfeldRH/Converse/LICENSE` is included if that branch occurs in the closure. `upstream/lakefile.toml` preserves the original configuration. The Paper A additions are separately identified by `own: true` in `assembly-manifest.json`; source assembly does not choose a new publication license or make a priority claim.
