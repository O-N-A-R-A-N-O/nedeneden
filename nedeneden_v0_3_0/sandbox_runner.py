"""Fail-closed sandbox runner & archive-execution quarantine (`archive_execution = NEVER`)."""

from __future__ import annotations

import os
import shutil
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


def assert_not_archive_path(target_path: Path | str) -> Path:
    """Fail closed if target path points inside any read-only archive or quarantined root."""
    resolved = Path(target_path).resolve()
    parts_low = [seg.lower() for seg in resolved.parts]
    joined = "/".join(parts_low)
    for marker in FORBIDDEN_ARCHIVE_MARKERS:
        if any(marker == seg or marker in seg for seg in parts_low) or marker in joined:
            raise PermissionError(f"ARCHIVE_EXECUTION_FORBIDDEN: {resolved} matched quarantine marker {marker!r}")
    return resolved


def build_sandbox_command(
    project_root: Path,
    inner_cmd: list[str],
    *,
    platform_name: str | None = None,
    bwrap_path: str | None = None,
) -> dict[str, Any]:
    """Construct a fail-closed offline sandbox invocation plan without ever bypassing isolation."""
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
                "schema": "nedeneden.sandbox_plan.v0_3_0",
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
            "--ro-bind",
            str(safe_root),
            str(safe_root),
            "--chdir",
            str(safe_root),
            "--",
            *inner_cmd,
        ]
        return {
            "schema": "nedeneden.sandbox_plan.v0_3_0",
            "canonicalization": "RFC8785-CONSTRAINED-NO-FLOAT",
            "status": "READY",
            "reason": "LINUX_BWRAP_OFFLINE_ISOLATED",
            "archive_execution": "NEVER",
            "network_isolated": True,
            "project_root": str(safe_root),
            "command": wrapped,
        }

    return {
        "schema": "nedeneden.sandbox_plan.v0_3_0",
        "canonicalization": "RFC8785-CONSTRAINED-NO-FLOAT",
        "status": "BLOCKED",
        "reason": "BLOCKED_NO_LINUX_BWRAP_ON_WIN32" if plat == "win32" else f"BLOCKED_UNSUPPORTED_PLATFORM:{plat}",
        "archive_execution": "NEVER",
        "network_isolated": True,
        "project_root": str(safe_root),
        "command": [],
        "host_os": os.name,
    }


def sandbox_preflight(kulliyat_root: Path) -> dict[str, Any]:
    """Read-only preflight check confirming target is non-archive and toolchain is pinned."""
    safe_root = assert_not_archive_path(kulliyat_root)
    toolchain_p = safe_root / "ispat" / "lean-toolchain"
    toolchain = toolchain_p.read_text(encoding="utf-8").strip() if toolchain_p.is_file() else ""
    lakefile_p = safe_root / "ispat" / "lakefile.toml"
    auto_implicit_locked = (
        lakefile_p.is_file() and "autoImplicit = false" in lakefile_p.read_text(encoding="utf-8", errors="replace")
    )
    plan = build_sandbox_command(safe_root / "ispat", ["lake", "build"])
    return {
        "schema": "nedeneden.sandbox_preflight.v0_3_0",
        "canonicalization": "RFC8785-CONSTRAINED-NO-FLOAT",
        "status": "PASS" if (toolchain.startswith("leanprover/lean4:v4.") and auto_implicit_locked) else "FAIL",
        "archive_execution": "NEVER",
        "project_root": str(safe_root),
        "lean_toolchain": toolchain,
        "auto_implicit_false_locked": auto_implicit_locked,
        "bwrap_plan_status": plan["status"],
        "bwrap_plan_reason": plan["reason"],
    }
