# NEDENEDEN v0.3.2 — Fail-Closed Formal Verification Assurance Toolkit

[![License: Apache-2.0](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)
[![Zenodo v2.3 DOI](https://img.shields.io/badge/Zenodo_v2.3-10.5281%2Fzenodo.25714964-0A66C2.svg)](https://doi.org/10.5281/zenodo.25714964)
[![Lean 4.36.0](https://img.shields.io/badge/Lean-v4.36.0-green.svg)](https://tevfik.org.tr)

**NEDENEDEN** is a zero-dependency Python 3.11+ assurance suite designed to detect specification gaming, vacuous hypotheses, and natural-language-to-formal semantic drift (cf. Bastounis, Circelli, & Hansen, `arXiv:2610.08144`) in AI-assisted Lean 4 formalization across **any standard Lean 4 repository** (`lean-toolchain` + `lakefile.toml` or `lakefile.lean`):

1. **Hypothesis Non-Vacuity & Soundness Tokens (`nonvacuity.py`):** Scans both `theorem` and `lemma` declarations for impossible `Nat` sums (`n + 1 = 0`, `n.succ = 0`), dot-notation and typeclass primality conflicts (`p.Prime ∧ p < 2`, `[Fact p.Prime]`, `¬ Nat.Prime 2`), empty `Fin 0` binders, self-subtraction (`n - n > 0`), multi-variable `Nat` offsets (`a + b + 1 <= a`), multiplicative scaling (`2 * n + 1 <= n`), Bellman-Ford linear order cycles, antisymmetry conflicts, and source-level `sorry`/`native_decide`/custom `axiom` hazards. Does not count `by omega` as a constructive witness; supports `--strict-witnesses`.
2. **Semantic Departure Registry (`departures.py` + `departures.schema.json`):** Scans both claim YAML registries and raw `.lean` files unconditionally for unguarded variable-modulus `orderOf (... : ZMod m)` total-function hazards and reports unguarded truncated `Nat` subtraction/division warnings.
3. **Deterministic Manifest & Semantic Negative-Ledger Lock (`metrics_lock.py`):** Enforces SHA-256 bindings when a lock manifest is present, verifies standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`), and checks semantic claim-ID, theorem-target, and statement disjointness against archived falsifications (`NOT_APPLICABLE` in generic repos without a lock manifest).
4. **Anti-Drift Documentation Gate (`doc_measure.py`):** Blocks undated stale snapshot numbers while preserving dated historical citations; never returns `PASS` on zero scanned files (`NOT_APPLICABLE`).
5. **Structured NL-vs-Formal Semantic Scope Audit (`semantic_scope.py`):** Flags Lean-backed claims that assert graph or spectral properties (`graf`, `cayley`, `ramanujan`, `eigenvalue`) when the referenced Lean module defines no formal graph/matrix objects (`SimpleGraph`, `Matrix`). Free-text disclaimers do not silence this gate; clearing a reduced-arithmetic claim requires structured YAML metadata (`kapsam_siniri` / `formal_scope`) paired with an existing Lean declaration.
6. **Portable Universal-vs-Finite Classifier (`th_classifier.py`):** Detects finite-domain quantifiers and outer-binder closed-arithmetic wrappers masquerading as unbounded universal theorems.
7. **Fail-Closed Bubblewrap Sandbox Execution (`sandbox_runner.py`):** Enforces `archive_execution = NEVER`, rejects `--inadvisably-no-sandbox`, binds full Linux runtime paths with `--unshare-net`, and returns `BLOCKED` (exit `1`) when `bwrap` is unavailable.

All JSON receipts conform to **`RFC8785-CONSTRAINED-NO-FLOAT`** (no IEEE-754 floats; safe integers and canonical strings only). Package metadata ships `CITATION.cff 1.2.0` and `CodeMeta 2.0`.

## Reference Archive (`Zenodo v2.3` · Published `2026-12-28`)
- **Latest Release DOI:** [`10.5281/zenodo.25714964`](https://doi.org/10.5281/zenodo.25714964) (`Lean v4.36.0 / Mathlib v4.36.0`, `40` Lean modules, `308` theorems, `453` top-level declarations, `196` positive claims = `190` Lean theorems [`142` universal `74.74%` + `48` finite/concrete `25.26%`] + `6` computational suites [`3,770` pytest assertions], `30` negative-ledger records, `0 sorry`, `0 native_decide`; ships RO-Crate 1.1, CodeMeta 3.0, CITATION.cff 1.2.0, REUSE 3.3)
- **Concept DOI (All Versions):** [`10.5281/zenodo.24605456`](https://doi.org/10.5281/zenodo.24605456)
- **Prior Frozen Baseline (`Zenodo v2.2`, `2026-12-12`, `Lean v4.29.0`):** [`10.5281/zenodo.25095465`](https://doi.org/10.5281/zenodo.25095465)
- **Companion Preprints (`v1.1`, `2026-12-30`):** Paper P3 v1.1 ([`10.5281/zenodo.25795660`](https://doi.org/10.5281/zenodo.25795660)) · Paper P6 v1.1 ([`10.5281/zenodo.25795666`](https://doi.org/10.5281/zenodo.25795666))
- **Public Verification Portal:** [https://tevfik.org.tr](https://tevfik.org.tr)

## Quick Start

```bash
python3 -m pip install -e ".[dev]"
pytest -q
python3 -m nedeneden_v0_3_0.cli check-nonvacuity --project-root /path/to/any-lean4-repo --json
python3 -m nedeneden_v0_3_0.cli check-departures --project-root /path/to/any-lean4-repo --json
python3 -m nedeneden_v0_3_0.cli semantic-scope --project-root /path/to/any-lean4-repo --json
python3 -m nedeneden_v0_3_0.cli th-classify --project-root /path/to/any-lean4-repo --json
python3 -m nedeneden_v0_3_0.cli sandbox-preflight --project-root /path/to/any-lean4-repo --json
python3 -m nedeneden_v0_3_0.cli sandbox-exec --project-root /path/to/any-lean4-repo --json -- /usr/bin/true
python3 -m nedeneden_v0_3_0.cli audit-all --project-root /path/to/any-lean4-repo --json
```

## License
Apache License, Version 2.0 ([LICENSE](LICENSE)). Author: Omer Tevfik Cetintas (ORCID `0009-0003-2977-6048`, `contact@tevfik.org.tr`).
