"""NEDENEDEN v0.3.2 unified CLI emitting RFC8785-CONSTRAINED-NO-FLOAT GATE_RECEIPT JSON."""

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
from nedeneden_v0_3_0.sandbox_runner import execute_in_sandbox, sandbox_preflight
from nedeneden_v0_3_0.semantic_scope import audit_semantic_scope
from nedeneden_v0_3_0.th_classifier import audit_th_classification

if hasattr(sys.stdout, "reconfigure"):
    sys.stdout.reconfigure(encoding="utf-8", errors="replace")

DEFAULT_KULLIYAT_ROOT = Path(".")


def _compose_gate_status(statuses: list[str]) -> str:
    """Fail-closed gate-algebra meet operator: FAIL > BLOCKED > PENDING > (all NA -> BLOCKED) > PASS."""
    if any(s == "FAIL" for s in statuses):
        return "FAIL"
    if any(s == "BLOCKED" for s in statuses):
        return "BLOCKED"
    if any(s == "PENDING" for s in statuses):
        return "PENDING"
    if not statuses or all(s == "NOT_APPLICABLE" for s in statuses):
        return "BLOCKED"
    return "PASS"


def _exit_code_for_status(status: str) -> int:
    if status in {"PASS", "NOT_APPLICABLE"}:
        return 0
    if status in {"BLOCKED", "PENDING"}:
        return 1
    return 2


def run_audit_all(
    kulliyat_root: Path = DEFAULT_KULLIYAT_ROOT,
    *,
    departures_path: Path | None = None,
    departures_data: dict[str, Any] | None = None,
    metrics_lock_path: Path | None = None,
    require_metrics_lock: bool = False,
    execute_sandbox_probe: bool = True,
    strict_witnesses: bool = False,
) -> dict[str, Any]:
    """Run all seven NEDENEDEN v0.3.2 read-only gates and emit a fail-closed zero-float GATE_RECEIPT."""
    root = Path(kulliyat_root)
    nonvac = audit_nonvacuity(root, strict_witnesses=strict_witnesses)
    dep_data = departures_data if departures_data is not None else (
        load_departures_file(departures_path) if departures_path is not None else None
    )
    dep = audit_total_function_hazards(root, departures_data=dep_data)
    mlock = verify_metrics_lock(
        root,
        metrics_lock_path=metrics_lock_path,
        allow_missing=(not require_metrics_lock and metrics_lock_path is None),
    )
    docs = default_kulliyat_external_docs(root)
    docm = audit_documents(docs)
    sem_scope = audit_semantic_scope(root)
    th_cls = audit_th_classification(root)
    sbx = sandbox_preflight(root, execute_probe=execute_sandbox_probe)

    statuses = [
        nonvac["status"],
        dep["status"],
        mlock["status"],
        docm["status"],
        sem_scope["status"],
        th_cls["status"],
        sbx["status"],
    ]
    overall = _compose_gate_status(statuses)

    limitations: list[str] = [
        "Read-only clean-room audit; zero files modified in target Lean 4 repository.",
        (
            "Non-vacuity analysis is a static binder/difference-bound filter; arbitrary higher-order "
            "semantic vacuity still requires a kernel-checked existential witness theorem in Lean."
        ),
        f"Sandbox preflight status on this host: {sbx['status']} ({sbx['probe_reason']}).",
    ]

    receipt: dict[str, Any] = {
        "schema": "nedeneden.audit_all_receipt.v0_3_2",
        "version": __version__,
        "gate_id": "NEDENEDEN_V0_3_2_CLEANROOM_AUDIT",
        "status": overall,
        "spec_owner": "nedeneden-v0.3.2-spec",
        "proposer": "upstream-lean4-snapshot",
        "verifier": "nedeneden-v0.3.2-readonly-cli",
        "domain": "D1_OMARWA_TEVFIK_III_SCIENCE",
        "serialization_profile": "RFC8785-CONSTRAINED-NO-FLOAT",
        "floats_detected": 0,
        "can_mutate_canon": False,
        "l3_human_approved": False,
        "project_root": str(root),
        "kulliyat_root": str(root),
        "gates": {
            "nonvacuity": nonvac,
            "departures": dep,
            "metrics_lock": mlock,
            "doc_measure": docm,
            "semantic_scope": sem_scope,
            "th_classification": th_cls,
            "sandbox_preflight": sbx,
        },
        "limitations": limitations,
    }
    assert_no_floats(receipt)
    return receipt


def _build_parser() -> argparse.ArgumentParser:
    ap = argparse.ArgumentParser(description="NEDENEDEN v0.3.2 fail-closed Lean 4 assurance CLI.")
    sub = ap.add_subparsers(dest="cmd", required=True)

    for name in (
        "check-nonvacuity",
        "check-departures",
        "check-metrics-lock",
        "doc-measure",
        "sandbox-preflight",
        "semantic-scope",
        "th-classify",
        "audit-all",
    ):
        sp = sub.add_parser(name)
        sp.add_argument(
            "--project-root",
            "--kulliyat-root",
            dest="project_root",
            type=Path,
            default=DEFAULT_KULLIYAT_ROOT,
        )
        sp.add_argument("--json", action="store_true")
        if name in ("check-departures", "audit-all"):
            sp.add_argument("--departures", type=Path, default=None)
        if name in ("check-metrics-lock", "audit-all"):
            sp.add_argument("--metrics-lock", type=Path, default=None)
        if name in ("check-nonvacuity", "audit-all"):
            sp.add_argument("--strict-witnesses", action="store_true")
        if name == "audit-all":
            sp.add_argument("--require-metrics-lock", action="store_true")

    se = sub.add_parser("sandbox-exec", help="Execute a command inside the offline bubblewrap sandbox.")
    se.add_argument(
        "--project-root",
        "--kulliyat-root",
        dest="project_root",
        type=Path,
        default=DEFAULT_KULLIYAT_ROOT,
    )
    se.add_argument("--timeout", type=int, default=30)
    se.add_argument("--json", action="store_true")
    se.add_argument("inner_cmd", nargs=argparse.REMAINDER)
    return ap


def main(argv: list[str] | None = None) -> int:
    args = _build_parser().parse_args(argv)
    if args.cmd == "check-nonvacuity":
        res = audit_nonvacuity(args.project_root, strict_witnesses=bool(args.strict_witnesses))
    elif args.cmd == "check-departures":
        dep_data = load_departures_file(args.departures) if args.departures else None
        res = audit_total_function_hazards(args.project_root, departures_data=dep_data)
    elif args.cmd == "check-metrics-lock":
        res = verify_metrics_lock(args.project_root, metrics_lock_path=args.metrics_lock)
    elif args.cmd == "doc-measure":
        res = audit_documents(default_kulliyat_external_docs(args.project_root))
    elif args.cmd == "sandbox-preflight":
        res = sandbox_preflight(args.project_root)
    elif args.cmd == "semantic-scope":
        res = audit_semantic_scope(args.project_root)
    elif args.cmd == "th-classify":
        res = audit_th_classification(args.project_root)
    elif args.cmd == "sandbox-exec":
        cmd = list(args.inner_cmd or [])
        if cmd and cmd[0] == "--":
            cmd = cmd[1:]
        res = execute_in_sandbox(args.project_root, cmd, timeout_sec=args.timeout)
    else:
        res = run_audit_all(
            args.project_root,
            departures_path=args.departures,
            metrics_lock_path=args.metrics_lock,
            require_metrics_lock=bool(args.require_metrics_lock),
            strict_witnesses=bool(args.strict_witnesses),
        )

    assert_no_floats(res)
    if args.json:
        print(json.dumps(res, indent=2, ensure_ascii=False))
    else:
        print(f"[NEDENEDEN v{__version__}] cmd={args.cmd} status={res['status']}")
    return _exit_code_for_status(str(res["status"]))


if __name__ == "__main__":
    raise SystemExit(main())
