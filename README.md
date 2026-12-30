# NEDENEDEN v0.3.1 — Fail-Closed Formal Verification Assurance Toolkit

[![License: Apache-2.0](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)
[![Zenodo v2.3 DOI](https://img.shields.io/badge/Zenodo_v2.3-10.5281%2Fzenodo.25714964-0A66C2.svg)](https://doi.org/10.5281/zenodo.25714964)
[![Lean 4.36.0](https://img.shields.io/badge/Lean-v4.36.0-green.svg)](https://tevfik.org.tr)

**NEDENEDEN** is a zero-dependency Python 3.11+ assurance suite designed to detect specification gaming, vacuous hypotheses, and semantic drift in AI-assisted Lean 4 formalization across **any standard Lean 4 repository** (`lean-toolchain` + `lakefile.toml` or `lakefile.lean`):

1. **Hypothesis Non-Vacuity & Soundness Tokens (`nonvacuity.py`):** Parses top-level Lean 4 binders and implication telescopes, detects impossible `Nat` sums (`n + 1 = 0`), irreflexive self-comparisons (`n < n`, `n ≠ n`), translation contradictions (`x + 1 ≤ x`), impossible prime bounds (`Nat.Prime 1`, `Nat.Prime p ∧ p < 2`), multi-variable linear order cycles via Bellman-Ford, antisymmetry conflicts (`a ≤ b ∧ b ≤ a ∧ a ≠ b`), and source-level `sorry`/`native_decide`/custom `axiom` hazards. *(Limitation: syntactic/linear static filtering does not replace a kernel-checked existential witness theorem for arbitrary higher-order predicates.)*
2. **Semantic Departure Registry (`departures.py` + `departures.schema.json`):** Validates structured natural-language <-> formal-statement side-condition disclosures (`arXiv:2610.08144`), including total-function hazards such as `orderOf` on non-units in `ZMod m`.
3. **Deterministic Manifest & Negative-Ledger Lock (`metrics_lock.py`):** Enforces SHA-256 bindings when a lock manifest is present, verifies zero `sorry` / zero `native_decide` / standard axioms only (`propext`, `Classical.choice`, `Quot.sound`), and checks `I_negatif = 0` append-only falsification integrity (returns `NOT_APPLICABLE` in generic Lean 4 repos without a lock manifest).
4. **Anti-Drift Documentation Gate (`doc_measure.py`):** Blocks undated stale snapshot numbers in external prose while preserving dated historical citations.
5. **Fail-Closed Bubblewrap Sandbox Execution (`sandbox_runner.py`):** Enforces `archive_execution = NEVER`, rejects sandbox-bypass flags (`--inadvisably-no-sandbox`), binds full Linux runtime paths (`/usr`, `/bin`, `/lib`, `/lib64`, `/sbin`, `/etc/alternatives`, `/etc/ld.so.cache`, `/proc`, `/dev`, `/tmp`) with `--unshare-net`, executes live commands (`sandbox-exec`) and a real `/usr/bin/true` preflight probe, and honestly returns `BLOCKED` (exit `1`) when `bwrap` is unavailable rather than coercing missing capability into `PASS`.
6. **NL-vs-Formal Semantic Scope Audit (`semantic_scope.py`):** Standalone review subcommand (`semantic-scope`) flagging Lean-backed claims that assert graph/spectral properties (`graf`, `cayley`, `ramanujan`, `eigenvalue`, etc.) when the referenced Lean file defines no corresponding formal objects (`SimpleGraph`, `Matrix`, etc.) and the claim omits an explicit scope boundary (`graf yorumu`, `aritmetik eşitsizliği`, etc.).

All JSON receipts conform to **`RFC8785-CONSTRAINED-NO-FLOAT`** (no IEEE-754 floats; safe integers and canonical strings only).

## Reference Archive (`Zenodo v2.3` · Published `2026-12-28`)
- **Latest Release DOI:** [`10.5281/zenodo.25714964`](https://doi.org/10.5281/zenodo.25714964) (`Lean v4.36.0 / Mathlib v4.36.0`, `40` Lean modules, `308` theorems, `453` top-level declarations, `196 [K]` = `190 [A]` [`142 [T]` `74.74%` universal + `48 [H]` `25.26%` concrete] + `6 [B]` [`3,770` pytest assertions], `30 [N]` negative-ledger records, `0 sorry`, `0 native_decide`)
- **Concept DOI (All Versions):** [`10.5281/zenodo.24605456`](https://doi.org/10.5281/zenodo.24605456)
- **Prior Frozen Baseline (`Zenodo v2.2`, `2026-12-12`, `Lean v4.29.0`):** [`10.5281/zenodo.25095465`](https://doi.org/10.5281/zenodo.25095465)
- **Companion Papers:** Paper P3 ([`10.5281/zenodo.24698061`](https://doi.org/10.5281/zenodo.24698061)) · Paper P6 ([`10.5281/zenodo.24727007`](https://doi.org/10.5281/zenodo.24727007))
- **Public Verification Portal:** [https://tevfik.org.tr](https://tevfik.org.tr)

## Quick Start

```bash
python3 -m pip install -e ".[dev]"
pytest -q
python3 -m nedeneden_v0_3_0.cli check-nonvacuity --project-root /path/to/any-lean4-repo --json
python3 -m nedeneden_v0_3_0.cli sandbox-preflight --project-root /path/to/any-lean4-repo --json
python3 -m nedeneden_v0_3_0.cli sandbox-exec --project-root /path/to/any-lean4-repo --json -- /usr/bin/true
python3 -m nedeneden_v0_3_0.cli semantic-scope --project-root /path/to/any-lean4-repo --json
python3 -m nedeneden_v0_3_0.cli audit-all --project-root /path/to/any-lean4-repo --json
```

## License
Apache License, Version 2.0 ([LICENSE](LICENSE)). Author: Omer Tevfik Cetintas (ORCID `0009-0003-2977-6048`, `contact@tevfik.org.tr`).
