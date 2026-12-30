"""Fail-closed sandbox runner, generic Lean 4 workspace discovery, & archive quarantine."""

from __future__ import annotations

import os
import re
import shutil
import subprocess
import sys
from pathlib import Path
from typing import Any

FORBIDDEN_ARCHIVE_MARKERS: tuple[str, ...] = (
    "canli_arsiv",
    "arsiv_karantina",
    "03_canon",
    "tevfik-iii",
    "tevfik-ecosystem",
    "omurga",
    "omarwaone",
    "mizan",
    "downloads",
    "onarano-capsule",
    "kisisel_arsiv_muhurlu",
)
FORBIDDEN_CLI_FLAGS: frozenset[str] = frozenset({"--inadvisably-no-sandbox", "--no-sandbox", "--unsafe-disable-sandbox"})
SKIP_DISCOVERY_DIRS: frozenset[str] = frozenset({".git", ".lake", "build", "__pycache__", ".venv", "node_modules"})

AUTO_IMPLICIT_FALSE_RE = re.compile(
    r"(?:autoImplicit\s*(?::=|=)\s*false|`autoImplicit\s*,\s*false|set_option\s+autoImplicit\s+false)",
    re.IGNORECASE,
)


def assert_not_archive_path(target_path: Path | str) -> Path:
    """Fail closed if target path points inside any read-only archive or quarantined root."""
    resolved = Path(target_path).resolve()
    parts_low = [seg.lower() for seg in resolved.parts]
    joined = "/".join(parts_low)
    for marker in FORBIDDEN_ARCHIVE_MARKERS:
        if any(marker == seg or marker in seg for seg in parts_low) or marker in joined:
            raise PermissionError(f"ARCHIVE_EXECUTION_FORBIDDEN: {resolved} matched quarantine marker {marker!r}")
    return resolved


def discover_lean_workspace(project_root: Path) -> dict[str, Any]:
    """Locate `lean-toolchain` and `lakefile.{toml,lean}` in any Lean 4 project layout."""
    safe_root = assert_not_archive_path(project_root)
    candidates: list[Path] = [safe_root, safe_root / "ispat"]
    if safe_root.is_dir():
        for child in sorted(safe_root.iterdir()):
            if child.is_dir() and child.name not in SKIP_DISCOVERY_DIRS and child not in candidates:
                candidates.append(child)

    lean_dir = safe_root
    toolchain_p: Path | None = None
    for cand in candidates:
        tc = cand / "lean-toolchain"
        if tc.is_file():
            lean_dir = cand
            toolchain_p = tc
            break

    toolchain = toolchain_p.read_text(encoding="utf-8", errors="replace").strip() if toolchain_p else ""

    lakefile_p: Path | None = None
    for lf_name in ("lakefile.toml", "lakefile.lean"):
        p = lean_dir / lf_name
        if p.is_file():
            lakefile_p = p
            break

    auto_implicit_locked = False
    if lakefile_p is not None:
        lf_txt = lakefile_p.read_text(encoding="utf-8", errors="replace")
        auto_implicit_locked = bool(AUTO_IMPLICIT_FALSE_RE.search(lf_txt))

    return {
        "project_root": safe_root,
        "lean_dir": lean_dir,
        "toolchain_path": toolchain_p,
        "lakefile_path": lakefile_p,
        "lean_toolchain": toolchain,
        "auto_implicit_false_locked": auto_implicit_locked,
    }


def build_sandbox_command(
    project_root: Path,
    inner_cmd: list[str],
    *,
    platform_name: str | None = None,
    bwrap_path: str | None = None,
) -> dict[str, Any]:
    """Construct a fail-closed offline Linux bubblewrap command with full runtime mounts."""
    safe_root = assert_not_archive_path(project_root)
    if not inner_cmd:
        raise ValueError("INNER_COMMAND_EMPTY")
    for token in inner_cmd:
        if token.strip().lower() in FORBIDDEN_CLI_FLAGS:
            raise PermissionError(f"SANDBOX_BYPASS_FLAG_FORBIDDEN: {token}")

    plat = platform_name or sys.platform
    resolved_bwrap = bwrap_path if bwrap_path is not None else (shutil.which("bwrap") or "")

    if plat.startswith("linux"):
        if not resolved_bwrap:
            return {
                "schema": "nedeneden.sandbox_plan.v0_3_1",
                "canonicalization": "RFC8785-CONSTRAINED-NO-FLOAT",
                "status": "BLOCKED",
                "reason": "BLOCKED_MISSING_BWRAP_BINARY",
                "archive_execution": "NEVER",
                "network_isolated": True,
                "project_root": str(safe_root),
                "command": [],
            }
        wrapped = [
            resolved_bwrap,
            "--unshare-net",
            "--die-with-parent",
            "--ro-bind",
            "/usr",
            "/usr",
            "--ro-bind-try",
            "/bin",
            "/bin",
            "--ro-bind-try",
            "/lib",
            "/lib",
            "--ro-bind-try",
            "/lib64",
            "/lib64",
            "--ro-bind-try",
            "/sbin",
            "/sbin",
            "--ro-bind-try",
            "/etc/alternatives",
            "/etc/alternatives",
            "--ro-bind-try",
            "/etc/ld.so.cache",
            "/etc/ld.so.cache",
            "--proc",
            "/proc",
            "--dev",
            "/dev",
            "--tmpfs",
            "/tmp",
            "--ro-bind",
            str(safe_root),
            str(safe_root),
            "--chdir",
            str(safe_root),
            "--",
            *inner_cmd,
        ]
        return {
            "schema": "nedeneden.sandbox_plan.v0_3_1",
            "canonicalization": "RFC8785-CONSTRAINED-NO-FLOAT",
            "status": "READY",
            "reason": "LINUX_BWRAP_OFFLINE_ISOLATED",
            "archive_execution": "NEVER",
            "network_isolated": True,
            "project_root": str(safe_root),
            "command": wrapped,
        }

    return {
        "schema": "nedeneden.sandbox_plan.v0_3_1",
        "canonicalization": "RFC8785-CONSTRAINED-NO-FLOAT",
        "status": "BLOCKED",
        "reason": "BLOCKED_NO_LINUX_BWRAP_ON_WIN32" if plat == "win32" else f"BLOCKED_UNSUPPORTED_PLATFORM:{plat}",
        "archive_execution": "NEVER",
        "network_isolated": True,
        "project_root": str(safe_root),
        "command": [],
        "host_os": os.name,
    }


def execute_in_sandbox(
    project_root: Path,
    inner_cmd: list[str],
    *,
    timeout_sec: int = 30,
    platform_name: str | None = None,
    bwrap_path: str | None = None,
) -> dict[str, Any]:
    """Execute a command inside the offline bubblewrap sandbox (fail-closed if unavailable)."""
    plan = build_sandbox_command(
        project_root,
        inner_cmd,
        platform_name=platform_name,
        bwrap_path=bwrap_path,
    )
    if plan["status"] != "READY":
        return {
            "schema": "nedeneden.sandbox_exec.v0_3_1",
            "canonicalization": "RFC8785-CONSTRAINED-NO-FLOAT",
            "status": "BLOCKED",
            "reason": str(plan["reason"]),
            "archive_execution": "NEVER",
            "network_isolated": True,
            "returncode": -1,
            "stdout": "",
            "stderr": "",
            "command": [],
        }

    bwrap_bin = plan["command"][0]
    if not Path(bwrap_bin).is_file():
        return {
            "schema": "nedeneden.sandbox_exec.v0_3_1",
            "canonicalization": "RFC8785-CONSTRAINED-NO-FLOAT",
            "status": "BLOCKED",
            "reason": f"BLOCKED_BWRAP_BINARY_NOT_FOUND:{bwrap_bin}",
            "archive_execution": "NEVER",
            "network_isolated": True,
            "returncode": -1,
            "stdout": "",
            "stderr": "",
            "command": plan["command"],
        }

    try:
        proc = subprocess.run(
            plan["command"],
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            timeout=timeout_sec,
            check=False,
        )
    except (OSError, subprocess.TimeoutExpired) as exc:
        return {
            "schema": "nedeneden.sandbox_exec.v0_3_1",
            "canonicalization": "RFC8785-CONSTRAINED-NO-FLOAT",
            "status": "FAIL",
            "reason": f"BWRAP_EXECUTION_ERROR:{exc}",
            "archive_execution": "NEVER",
            "network_isolated": True,
            "returncode": -1,
            "stdout": "",
            "stderr": str(exc),
            "command": plan["command"],
        }

    ok = proc.returncode == 0
    return {
        "schema": "nedeneden.sandbox_exec.v0_3_1",
        "canonicalization": "RFC8785-CONSTRAINED-NO-FLOAT",
        "status": "PASS" if ok else "FAIL",
        "reason": "BWRAP_EXEC_OK" if ok else f"BWRAP_EXEC_NONZERO_RC_{proc.returncode}",
        "archive_execution": "NEVER",
        "network_isolated": True,
        "returncode": int(proc.returncode),
        "stdout": proc.stdout,
        "stderr": proc.stderr,
        "command": plan["command"],
    }


def sandbox_preflight(
    kulliyat_root: Path,
    *,
    platform_name: str | None = None,
    bwrap_path: str | None = None,
    execute_probe: bool = True,
) -> dict[str, Any]:
    """Fail-closed preflight verifying non-archive target, Lean 4 config, and live bwrap execution.

    Never coerces a missing bubblewrap runtime into PASS: returns BLOCKED when bwrap is absent
    or unprobed, FAIL on invalid Lean config or failed sandbox probe, and PASS only after a
    real `/usr/bin/true` probe exits 0 inside the isolated namespace.
    """
    ws = discover_lean_workspace(kulliyat_root)
    safe_root = ws["project_root"]
    lean_dir = ws["lean_dir"]
    toolchain = str(ws["lean_toolchain"])
    auto_implicit_locked = bool(ws["auto_implicit_false_locked"])
    config_ok = toolchain.startswith("leanprover/lean4:v4.") and auto_implicit_locked

    plan = build_sandbox_command(
        lean_dir,
        ["lake", "build"],
        platform_name=platform_name,
        bwrap_path=bwrap_path,
    )

    probe_executed = False
    probe_returncode = -1
    probe_reason = str(plan["reason"])

    if not config_ok:
        status = "FAIL"
        probe_reason = "LEAN_TOOLCHAIN_OR_AUTOIMPLICIT_INVALID"
    elif plan["status"] != "READY":
        status = "BLOCKED"
    elif not execute_probe:
        status = "BLOCKED"
        probe_reason = "BLOCKED_PROBE_NOT_EXECUTED"
    else:
        probe = execute_in_sandbox(
            lean_dir,
            ["/usr/bin/true"],
            timeout_sec=10,
            platform_name=platform_name,
            bwrap_path=bwrap_path,
        )
        probe_returncode = int(probe["returncode"])
        probe_reason = str(probe["reason"])
        if probe["status"] == "PASS":
            status = "PASS"
            probe_executed = True
        elif probe["status"] == "BLOCKED":
            status = "BLOCKED"
            probe_executed = False
        else:
            status = "FAIL"
            probe_executed = True

    return {
        "schema": "nedeneden.sandbox_preflight.v0_3_1",
        "canonicalization": "RFC8785-CONSTRAINED-NO-FLOAT",
        "status": status,
        "archive_execution": "NEVER",
        "project_root": str(safe_root),
        "lean_workspace_dir": str(lean_dir),
        "lean_toolchain": toolchain,
        "lakefile_detected": ws["lakefile_path"].name if ws["lakefile_path"] else "",
        "auto_implicit_false_locked": auto_implicit_locked,
        "config_valid": config_ok,
        "bwrap_plan_status": plan["status"],
        "bwrap_plan_reason": str(plan["reason"]),
        "probe_executed": probe_executed,
        "probe_returncode": probe_returncode,
        "probe_reason": probe_reason,
    }
