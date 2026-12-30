"""NEDENEDEN v0.3.2 — Fail-Closed Formal Verification Assurance Toolkit (Track A2).

Strictly read-only against upstream Lean 4 repositories (`kulliyat` or any generic Lean 4 repo). Enforces:
  1. Hypothesis non-vacuity, lemma+theorem scanning, and witness coverage (`nonvacuity.py`).
  2. Natural-language <-> formal-statement departure registry & `orderOf`/total-function hazard auditing
     (`departures.py`; see arXiv:2610.08144 on natural-language-to-formal specification gaps).
  3. Live `METRICS_LOCK` SHA-256 & semantic negative-ledger invariance (`metrics_lock.py`).
  4. Undated stale metric blocking across external texts (`doc_measure.py`).
  5. Archive-execution quarantine (`archive_execution = NEVER`) & bubblewrap sandbox preflight (`sandbox_runner.py`).
  6. Structured NL-vs-formal-object semantic-scope auditing (`semantic_scope.py`).
  7. Portable strict `[T]/[H]` infinite-universal vs. finite/wrapper classification (`th_classifier.py`).
"""

from __future__ import annotations

from typing import Any

__version__ = "0.3.2"


def assert_no_floats(value: Any, path: str = "$") -> None:
    """Fail closed if any IEEE-754 float appears in an RFC8785-CONSTRAINED-NO-FLOAT payload."""
    if isinstance(value, float):
        raise TypeError(f"ZERO_FLOAT_VIOLATION at {path}: {value!r}")
    if isinstance(value, dict):
        for key, item in value.items():
            assert_no_floats(item, f"{path}.{key}")
    elif isinstance(value, list):
        for idx, item in enumerate(value):
            assert_no_floats(item, f"{path}[{idx}]")
