# NEDENEDEN v0.3.0 — Fail-Closed Formal Verification Assurance Toolkit

[![License: Apache-2.0](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)
[![Zenodo v2.3 DOI](https://img.shields.io/badge/Zenodo_v2.3-10.5281%2Fzenodo.25714964-0A66C2.svg)](https://doi.org/10.5281/zenodo.25714964)
[![Lean 4.36.0](https://img.shields.io/badge/Lean-v4.36.0-green.svg)](https://tevfik.org.tr)

**NEDENEDEN** is a zero-dependency Python 3.11+ assurance suite designed to close semantic and governance gaps around AI-assisted Lean 4 formalization:

1. **Hypothesis Non-Vacuity (`nonvacuity.py`):** Detects vacuous or contradictory hypotheses in Lean 4 signatures and measures concrete witness coverage across modules.
2. **Semantic Departure Registry (`departures.py` + `departures.schema.json`):** Validates structured natural-language <-> formal-statement side-condition disclosures (`arXiv:2610.08144`), including total-function hazards such as `orderOf` on non-units in `ZMod m`.
3. **Deterministic Manifest & Negative-Ledger Lock (`metrics_lock.py`):** Enforces SHA-256 bindings on compiler reports and claim tables, verifies zero `sorry` / zero `native_decide` / standard axioms only (`propext`, `Classical.choice`, `Quot.sound`), and checks `I_negatif = 0` append-only falsification integrity.
4. **Anti-Drift Documentation Gate (`doc_measure.py`):** Blocks undated stale snapshot numbers in external prose while preserving dated historical citations.
5. **Fail-Closed Sandbox Preflight (`sandbox_runner.py`):** Enforces `archive_execution = NEVER`, rejects sandbox-bypass flags (`--inadvisably-no-sandbox`), constructs offline Linux `bwrap --unshare-net` execution plans, and reports honest `BLOCKED` status when `bwrap` is unavailable rather than faking `PASS`.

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
python3 -m nedeneden_v0_3_0.cli sandbox-preflight --kulliyat-root . --json
python3 -m nedeneden_v0_3_0.cli audit-all --kulliyat-root /path/to/lean-repo --json
```

## License
Apache License, Version 2.0 ([LICENSE](LICENSE)). Author: Omer Tevfik Cetintas (ORCID `0009-0003-2977-6048`, `contact@tevfik.org.tr`).
