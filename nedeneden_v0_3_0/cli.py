#!/usr/bin/env python3
"""NEDENEDEN v0.3.0 unified CLI emitting RFC8785-CONSTRAINED-NO-FLOAT GATE_RECEIPT JSON."""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path
from typing import Any

PACKAGE_PARENT = Path(__file__).resolve().parents[1]
if str(PACKAGE_PARENT) not in sys.path:
    sys.path.insert(0, str(PACKAGE_PARENT))

from nedeneden_v0_3_0 import __version__, assert_no_floats
from nedeneden_v0_3_0.departures import audit_total_function_hazards, load_departures_file
from nedeneden_v0_3_0.doc_measure import audit_documents, default_kulliyat_external_docs
from nedeneden_v0_3_0.metrics_lock import verify_metrics_lock
from nedeneden_v0_3_0.nonvacuity import audit_nonvacuity
from nedeneden_v0_3_0.sandbox_runner import sandbox_preflight

if hasattr(sys.stdout, "reconfigure"):
    sys.stdout.reconfigure(encoding="utf-8", errors="replace")

DEFAULT_KULLIYAT_ROOT = Path(".")


def run_audit_all(
    kulliyat_root: Path = DEFAULT_KULLIYAT_ROOT,
    *,
    departures_path: Path | None = None,
    metrics_lock_path: Path | None = None,
) -> dict[str, Any]:
    """Run all five NEDENEDEN v0.3.0 read-only gates and emit a zero-float GATE_RECEIPT."""
    root = Path(kulliyat_root)
    nonvac = audit_nonvacuity(root)
    dep_data = load_departures_file(departures_path) if departures_path is not None else None
    dep = audit_total_function_hazards(root, departures_data=dep_data)
    mlock = verify_metrics_lock(root, metrics_lock_path=metrics_lock_path)
    docm = audit_documents(default_kulliyat_external_docs(root))
    sbx = sandbox_preflight(root)

    statuses = [nonvac["status"], dep["status"], mlock["status"], docm["status"], sbx["status"]]
    overall = "PASS" if all(s == "PASS" for s in statuses) else "FAIL"

    receipt: dict[str, Any] = {
        "schema": "nedeneden.audit_all_receipt.v0_3_0",
        "version": __version__,
        "gate_id": "NEDENEDEN_V0_3_0_CLEANROOM_AUDIT",
        "status": overall,
        "spec_owner": "nedeneden-v0.3.0-spec",
        "proposer": "kulliyat-upstream-snapshot",
        "verifier": "nedeneden-v0.3.0-readonly-cli",
        "domain": "D1_OMARWA_TEVFIK_III_SCIENCE",
        "serialization_profile": "RFC8785-CONSTRAINED-NO-FLOAT",
        "floats_detected": 0,
        "can_mutate_canon": False,
        "l3_human_approved": False,
        "kulliyat_root": str(root),
        "gates": {
            "nonvacuity": nonvac,
            "departures": dep,
            "metrics_lock": mlock,
            "doc_measure": docm,
            "sandbox_preflight": sbx,
        },
        "limitations": [
            "Read-only clean-room audit against upstream kulliyat; zero files modified in kulliyat.",
            f"Sandbox bwrap plan status on this host: {sbx['bwrap_plan_status']} ({sbx['bwrap_plan_reason']}).",
        ],
    }
    assert_no_floats(receipt)
    return receipt


def _build_parser() -> argparse.ArgumentParser:
    ap = argparse.ArgumentParser(description="NEDENEDEN v0.3.0 fail-closed verification CLI.")
    sub = ap.add_subparsers(dest="cmd", required=True)

    for name in ("check-nonvacuity", "check-departures", "check-metrics-lock", "doc-measure", "sandbox-preflight", "audit-all"):
        sp = sub.add_parser(name)
        sp.add_argument("--kulliyat-root", type=Path, default=DEFAULT_KULLIYAT_ROOT)
        sp.add_argument("--json", action="store_true")
        if name in ("check-departures", "audit-all"):
            sp.add_argument("--departures", type=Path, default=None)
        if name in ("check-metrics-lock", "audit-all"):
            sp.add_argument("--metrics-lock", type=Path, default=None)
    return ap


def main(argv: list[str] | None = None) -> int:
    args = _build_parser().parse_args(argv)
    if args.cmd == "check-nonvacuity":
        res = audit_nonvacuity(args.kulliyat_root)
    elif args.cmd == "check-departures":
        dep_data = load_departures_file(args.departures) if args.departures else None
        res = audit_total_function_hazards(args.kulliyat_root, departures_data=dep_data)
    elif args.cmd == "check-metrics-lock":
        res = verify_metrics_lock(args.kulliyat_root, metrics_lock_path=args.metrics_lock)
    elif args.cmd == "doc-measure":
        res = audit_documents(default_kulliyat_external_docs(args.kulliyat_root))
    elif args.cmd == "sandbox-preflight":
        res = sandbox_preflight(args.kulliyat_root)
    else:
        res = run_audit_all(
            args.kulliyat_root,
            departures_path=args.departures,
            metrics_lock_path=args.metrics_lock,
        )
    assert_no_floats(res)
    print(json.dumps(res, indent=2, ensure_ascii=False))
    return 0 if res["status"] == "PASS" else 2


if __name__ == "__main__":
    raise SystemExit(main())
