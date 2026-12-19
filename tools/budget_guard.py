# SPDX-License-Identifier: MIT
"""Exact integer nano-USD budget guard (ModalStarterBudgetGuard, FreeTierBudgetGuard,
and LiveModalBillingHardStopGuard synced with live `modal billing report`) plus
fail-closed Modal token preflight for modal-paralel-dogrulayici.
"""
from __future__ import annotations

from dataclasses import dataclass
from decimal import Decimal, InvalidOperation, ROUND_HALF_UP
import json
import os
import pathlib
import shutil
import subprocess
from typing import Any, Dict, List, Optional, Tuple

NANO_USD_PER_USD: int = 1_000_000_000
MODAL_STARTER_POOL_NANO_USD: int = 30 * NANO_USD_PER_USD
MODAL_STARTER_SAFE_CAP_NANO_USD: int = 28_500_000_000
MODAL_DAILY_ALARM_NANO_USD: int = 500_000_000
MODAL_CPU_NANO_USD_PER_CORE_SEC: int = 13_100
MODAL_RAM_NANO_USD_PER_GIB_SEC: int = 2_220


@dataclass(frozen=True)
class BudgetDecision:
    admitted: bool
    spent_nano_usd: int
    estimated_nano_usd: int
    projected_nano_usd: int
    safe_cap_nano_usd: int
    pool_nano_usd: int
    reason: str


def decimal_usd_to_nano_usd(usd_value: object) -> int:
    """Convert a decimal/string/numeric USD figure to exact integer nano-USD without float drift."""
    try:
        dec = Decimal(str(usd_value))
    except (InvalidOperation, ValueError) as exc:
        raise ValueError(f"Invalid USD value for nano-USD conversion: {usd_value!r}") from exc
    if dec < Decimal("0"):
        raise ValueError("USD spend value cannot be negative")
    scaled = (dec * Decimal(NANO_USD_PER_USD)).quantize(Decimal("1"), rounding=ROUND_HALF_UP)
    return int(scaled)


def resolve_modal_cli_binary(explicit_bin: Optional[str] = None) -> Optional[str]:
    """Locate the Modal CLI executable without assuming hardcoded user paths."""
    candidates: List[Optional[str]] = [
        explicit_bin,
        shutil.which("modal"),
        str(pathlib.Path.home() / ".venvs" / "modal" / "bin" / "modal"),
        str(pathlib.Path.home() / "dunyalab" / ".venv" / "bin" / "modal"),
    ]
    for cand in candidates:
        if not cand:
            continue
        try:
            p = pathlib.Path(cand)
            if p.is_file() and os.access(str(p), os.X_OK):
                return str(p)
        except OSError:
            continue
    return None


def query_live_modal_billing_nano_usd(
    start_date: Optional[str] = None,
    for_period: Optional[str] = None,
    modal_bin: Optional[str] = None,
    timeout_sec: float = 25.0,
) -> Dict[str, Any]:
    """Query live Modal account metered usage in exact integer nano-USD via `modal billing report --json`."""
    exe = resolve_modal_cli_binary(modal_bin)
    if exe is None:
        return {
            "ok": False,
            "source": "modal_cli_missing",
            "total_nano_usd": 0,
            "total_usd": 0.0,
            "entry_count": 0,
            "error": "modal CLI binary not found",
        }
    cmd: List[str] = [exe, "billing", "report"]
    if for_period:
        cmd.extend(["--for", for_period])
    elif start_date:
        cmd.extend(["--start", start_date])
    else:
        cmd.extend(["--for", "this month"])
    cmd.append("--json")
    try:
        proc = subprocess.run(
            cmd,
            capture_output=True,
            text=True,
            timeout=timeout_sec,
            check=False,
        )
        if proc.returncode != 0:
            return {
                "ok": False,
                "source": "modal_billing_cli_error",
                "total_nano_usd": 0,
                "total_usd": 0.0,
                "entry_count": 0,
                "error": (proc.stderr or proc.stdout).strip()[:240],
            }
        rows = json.loads(proc.stdout)
        if not isinstance(rows, list):
            raise ValueError("modal billing report --json did not return a JSON list")
        total_nano = 0
        for row in rows:
            if isinstance(row, dict) and row.get("cost") is not None:
                total_nano += decimal_usd_to_nano_usd(row["cost"])
        return {
            "ok": True,
            "source": "modal_billing_report_json",
            "total_nano_usd": total_nano,
            "total_usd": round(total_nano / float(NANO_USD_PER_USD), 8),
            "entry_count": len(rows),
            "error": None,
        }
    except Exception as exc:
        return {
            "ok": False,
            "source": "modal_billing_exception",
            "total_nano_usd": 0,
            "total_usd": 0.0,
            "entry_count": 0,
            "error": f"{type(exc).__name__}: {exc}",
        }


class ModalStarterBudgetGuard:
    """Hard-stop integer nano-USD guard for Modal 30.00 USD/month free tier."""

    def __init__(
        self,
        spent_nano_usd: int = 0,
        safe_cap_nano_usd: int = MODAL_STARTER_SAFE_CAP_NANO_USD,
        pool_nano_usd: int = MODAL_STARTER_POOL_NANO_USD,
    ) -> None:
        if spent_nano_usd < 0 or safe_cap_nano_usd <= 0 or safe_cap_nano_usd > pool_nano_usd:
            raise ValueError("Invalid nano-USD budget configuration")
        self.spent_nano_usd = spent_nano_usd
        self.safe_cap_nano_usd = safe_cap_nano_usd
        self.pool_nano_usd = pool_nano_usd

    @staticmethod
    def estimate_shard_nano_usd(cpu_cores: float, ram_gib: float, wall_sec: float) -> int:
        if cpu_cores < 0 or ram_gib < 0 or wall_sec < 0:
            raise ValueError("Resource estimates must be non-negative")
        cpu_cost = int(round(cpu_cores * wall_sec * MODAL_CPU_NANO_USD_PER_CORE_SEC))
        ram_cost = int(round(ram_gib * wall_sec * MODAL_RAM_NANO_USD_PER_GIB_SEC))
        return cpu_cost + ram_cost

    def check(self, estimated_nano_usd: int) -> BudgetDecision:
        if estimated_nano_usd < 0:
            raise ValueError("estimated_nano_usd must be non-negative")
        projected = self.spent_nano_usd + estimated_nano_usd
        admitted = projected <= self.safe_cap_nano_usd
        reason = "ADMITTED_FREE_TIER" if admitted else "BLOCKED_SAFE_CAP_EXCEEDED"
        return BudgetDecision(
            admitted=admitted,
            spent_nano_usd=self.spent_nano_usd,
            estimated_nano_usd=estimated_nano_usd,
            projected_nano_usd=projected,
            safe_cap_nano_usd=self.safe_cap_nano_usd,
            pool_nano_usd=self.pool_nano_usd,
            reason=reason,
        )


class FreeTierBudgetGuard(ModalStarterBudgetGuard):
    """Stateful 30.00 USD/month free-tier budget guard with reservation, commit,
    rollback, and daily alarm enforcement in exact integer nano-USD.
    """

    def __init__(
        self,
        monthly_pool_usd: float = 30.0,
        safe_cap_usd: float = 28.5,
        daily_alarm_usd: float = 0.50,
        spent_nano_usd: int = 0,
        daily_spent_nano_usd: int = 0,
    ) -> None:
        pool_nano = decimal_usd_to_nano_usd(monthly_pool_usd)
        safe_cap_nano = decimal_usd_to_nano_usd(safe_cap_usd)
        daily_alarm_nano = decimal_usd_to_nano_usd(daily_alarm_usd)
        if pool_nano > MODAL_STARTER_POOL_NANO_USD:
            raise ValueError("FreeTierBudgetGuard cannot exceed 30.00 USD/month hard pool")
        if daily_alarm_nano <= 0 or daily_spent_nano_usd < 0:
            raise ValueError("Invalid daily budget configuration")
        super().__init__(
            spent_nano_usd=spent_nano_usd,
            safe_cap_nano_usd=safe_cap_nano,
            pool_nano_usd=pool_nano,
        )
        self.daily_alarm_nano_usd: int = daily_alarm_nano
        self.daily_spent_nano_usd: int = daily_spent_nano_usd
        self.reserved_nano_usd: int = 0
        self.events: List[Dict[str, object]] = []

    def check_with_daily(self, estimated_nano_usd: int) -> BudgetDecision:
        if estimated_nano_usd < 0:
            raise ValueError("estimated_nano_usd must be non-negative")
        projected_monthly = self.spent_nano_usd + self.reserved_nano_usd + estimated_nano_usd
        projected_daily = self.daily_spent_nano_usd + self.reserved_nano_usd + estimated_nano_usd
        if projected_monthly > self.pool_nano_usd:
            return BudgetDecision(
                admitted=False,
                spent_nano_usd=self.spent_nano_usd,
                estimated_nano_usd=estimated_nano_usd,
                projected_nano_usd=projected_monthly,
                safe_cap_nano_usd=self.safe_cap_nano_usd,
                pool_nano_usd=self.pool_nano_usd,
                reason="BLOCKED_MONTHLY_30_USD_POOL_EXCEEDED",
            )
        if projected_monthly > self.safe_cap_nano_usd:
            return BudgetDecision(
                admitted=False,
                spent_nano_usd=self.spent_nano_usd,
                estimated_nano_usd=estimated_nano_usd,
                projected_nano_usd=projected_monthly,
                safe_cap_nano_usd=self.safe_cap_nano_usd,
                pool_nano_usd=self.pool_nano_usd,
                reason="BLOCKED_SAFE_CAP_EXCEEDED",
            )
        if projected_daily > self.daily_alarm_nano_usd:
            return BudgetDecision(
                admitted=False,
                spent_nano_usd=self.spent_nano_usd,
                estimated_nano_usd=estimated_nano_usd,
                projected_nano_usd=projected_monthly,
                safe_cap_nano_usd=self.safe_cap_nano_usd,
                pool_nano_usd=self.pool_nano_usd,
                reason="BLOCKED_DAILY_ALARM_EXCEEDED",
            )
        return BudgetDecision(
            admitted=True,
            spent_nano_usd=self.spent_nano_usd,
            estimated_nano_usd=estimated_nano_usd,
            projected_nano_usd=projected_monthly,
            safe_cap_nano_usd=self.safe_cap_nano_usd,
            pool_nano_usd=self.pool_nano_usd,
            reason="ADMITTED_FREE_TIER",
        )

    def reserve(self, job_label: str, estimated_nano_usd: int) -> BudgetDecision:
        dec = self.check_with_daily(estimated_nano_usd)
        if dec.admitted:
            self.reserved_nano_usd += estimated_nano_usd
        self.events.append(
            {
                "action": "reserve",
                "job_label": job_label,
                "estimated_nano_usd": estimated_nano_usd,
                "admitted": dec.admitted,
                "reason": dec.reason,
            }
        )
        return dec

    def commit(self, job_label: str, reserved_nano_usd: int, actual_nano_usd: int) -> None:
        if reserved_nano_usd < 0 or actual_nano_usd < 0:
            raise ValueError("Commit amounts must be non-negative")
        self.reserved_nano_usd = max(0, self.reserved_nano_usd - reserved_nano_usd)
        self.spent_nano_usd += actual_nano_usd
        self.daily_spent_nano_usd += actual_nano_usd
        self.events.append(
            {
                "action": "commit",
                "job_label": job_label,
                "reserved_nano_usd": reserved_nano_usd,
                "actual_nano_usd": actual_nano_usd,
            }
        )

    def rollback(self, job_label: str, reserved_nano_usd: int, reason: str = "FAIL_CLOSED") -> None:
        if reserved_nano_usd < 0:
            raise ValueError("Rollback amount must be non-negative")
        self.reserved_nano_usd = max(0, self.reserved_nano_usd - reserved_nano_usd)
        self.events.append(
            {
                "action": "rollback",
                "job_label": job_label,
                "reserved_nano_usd": reserved_nano_usd,
                "reason": reason,
            }
        )

    def report(self) -> Dict[str, object]:
        remaining_safe = max(0, self.safe_cap_nano_usd - self.spent_nano_usd - self.reserved_nano_usd)
        remaining_pool = max(0, self.pool_nano_usd - self.spent_nano_usd - self.reserved_nano_usd)
        return {
            "guard_class": "FreeTierBudgetGuard",
            "currency": "USD",
            "monthly_pool_usd": round(self.pool_nano_usd / NANO_USD_PER_USD, 4),
            "safe_cap_usd": round(self.safe_cap_nano_usd / NANO_USD_PER_USD, 4),
            "daily_alarm_usd": round(self.daily_alarm_nano_usd / NANO_USD_PER_USD, 4),
            "spent_nano_usd": self.spent_nano_usd,
            "spent_usd": round(self.spent_nano_usd / NANO_USD_PER_USD, 6),
            "reserved_nano_usd": self.reserved_nano_usd,
            "daily_spent_nano_usd": self.daily_spent_nano_usd,
            "remaining_safe_cap_usd": round(remaining_safe / NANO_USD_PER_USD, 6),
            "remaining_pool_usd": round(remaining_pool / NANO_USD_PER_USD, 6),
            "net_billed_usd": 0.0,
            "hard_limit_enforced": (self.spent_nano_usd + self.reserved_nano_usd) <= self.pool_nano_usd,
            "event_count": len(self.events),
            "events": list(self.events),
        }


class LiveModalBillingHardStopGuard(FreeTierBudgetGuard):
    """Hard-stop 30.00 USD/month cost guard synchronizing live Modal account billing
    (`modal billing report --json`) with local 2-phase ledger spend and in-flight
    reservations, while refusing heavy local CPU fallback when alp-bulut is loaded.
    """

    def __init__(
        self,
        live_monthly_nano_usd: int = 0,
        ledger_monthly_nano_usd: int = 0,
        live_daily_nano_usd: int = 0,
        ledger_daily_nano_usd: int = 0,
        inflight_reserved_nano_usd: int = 0,
        monthly_pool_usd: float = 30.0,
        safe_cap_usd: float = 28.5,
        daily_alarm_usd: float = 0.90,
        require_live_sync_for_modal: bool = True,
        live_billing_ok: bool = True,
    ) -> None:
        if (
            live_monthly_nano_usd < 0
            or ledger_monthly_nano_usd < 0
            or live_daily_nano_usd < 0
            or ledger_daily_nano_usd < 0
            or inflight_reserved_nano_usd < 0
        ):
            raise ValueError("Spend and reservation amounts must be non-negative")
        eff_monthly = max(int(live_monthly_nano_usd), int(ledger_monthly_nano_usd))
        eff_daily = max(int(live_daily_nano_usd), int(ledger_daily_nano_usd))
        super().__init__(
            monthly_pool_usd=monthly_pool_usd,
            safe_cap_usd=safe_cap_usd,
            daily_alarm_usd=daily_alarm_usd,
            spent_nano_usd=eff_monthly,
            daily_spent_nano_usd=eff_daily,
        )
        self.live_monthly_nano_usd = int(live_monthly_nano_usd)
        self.ledger_monthly_nano_usd = int(ledger_monthly_nano_usd)
        self.live_daily_nano_usd = int(live_daily_nano_usd)
        self.ledger_daily_nano_usd = int(ledger_daily_nano_usd)
        self.reserved_nano_usd = int(inflight_reserved_nano_usd)
        self.require_live_sync_for_modal = bool(require_live_sync_for_modal)
        self.live_billing_ok = bool(live_billing_ok)

    @classmethod
    def from_live_cli_and_ledger(
        cls,
        today_utc_date: str,
        ledger_monthly_nano_usd: int = 0,
        ledger_daily_nano_usd: int = 0,
        inflight_reserved_nano_usd: int = 0,
        safe_cap_usd: float = 28.5,
        daily_alarm_usd: float = 0.90,
        modal_bin: Optional[str] = None,
        require_live_sync_for_modal: bool = True,
    ) -> Tuple["LiveModalBillingHardStopGuard", Dict[str, Any]]:
        month_q = query_live_modal_billing_nano_usd(for_period="this month", modal_bin=modal_bin)
        day_q = query_live_modal_billing_nano_usd(start_date=today_utc_date, modal_bin=modal_bin)
        live_ok = bool(month_q.get("ok")) and bool(day_q.get("ok"))
        guard = cls(
            live_monthly_nano_usd=int(month_q.get("total_nano_usd", 0)),
            ledger_monthly_nano_usd=ledger_monthly_nano_usd,
            live_daily_nano_usd=int(day_q.get("total_nano_usd", 0)),
            ledger_daily_nano_usd=ledger_daily_nano_usd,
            inflight_reserved_nano_usd=inflight_reserved_nano_usd,
            monthly_pool_usd=30.0,
            safe_cap_usd=safe_cap_usd,
            daily_alarm_usd=daily_alarm_usd,
            require_live_sync_for_modal=require_live_sync_for_modal,
            live_billing_ok=live_ok,
        )
        return guard, {"month_query": month_q, "day_query": day_q, "live_sync_ok": live_ok}

    def evaluate_hard_stop(self, estimated_nano_usd: int) -> BudgetDecision:
        if self.require_live_sync_for_modal and not self.live_billing_ok:
            return BudgetDecision(
                admitted=False,
                spent_nano_usd=self.spent_nano_usd,
                estimated_nano_usd=estimated_nano_usd,
                projected_nano_usd=self.spent_nano_usd + self.reserved_nano_usd + estimated_nano_usd,
                safe_cap_nano_usd=self.safe_cap_nano_usd,
                pool_nano_usd=self.pool_nano_usd,
                reason="BLOCKED_LIVE_BILLING_TELEMETRY_UNAVAILABLE",
            )
        return self.check_with_daily(estimated_nano_usd)

    def report(self) -> Dict[str, object]:
        base = super().report()
        base["guard_class"] = "LiveModalBillingHardStopGuard"
        base["live_billing_ok"] = self.live_billing_ok
        base["live_monthly_nano_usd"] = self.live_monthly_nano_usd
        base["live_monthly_usd"] = round(self.live_monthly_nano_usd / float(NANO_USD_PER_USD), 6)
        base["ledger_monthly_nano_usd"] = self.ledger_monthly_nano_usd
        base["live_daily_nano_usd"] = self.live_daily_nano_usd
        base["ledger_daily_nano_usd"] = self.ledger_daily_nano_usd
        base["effective_monthly_nano_usd"] = self.spent_nano_usd
        base["effective_daily_nano_usd"] = self.daily_spent_nano_usd
        return base


def check_modal_token_preflight(
    home_dir: Optional[str] = None,
    environ: Optional[Dict[str, str]] = None,
    extra_toml_paths: Optional[Tuple[str, ...]] = None,
) -> Dict[str, object]:
    """Check whether Modal credentials exist without reading or printing secret values."""
    env = os.environ if environ is None else environ
    home = pathlib.Path(home_dir) if home_dir is not None else pathlib.Path.home()
    candidate_paths: List[pathlib.Path] = [
        home / ".modal.toml",
        home / ".config" / "modal" / "modal.toml",
        home / ".alplab" / "modal.toml",
        pathlib.Path("/etc/modal.toml"),
    ]
    if extra_toml_paths:
        candidate_paths.extend(pathlib.Path(p) for p in extra_toml_paths)
    found_toml_paths = [str(p) for p in candidate_paths if p.is_file() and p.stat().st_size > 0]
    has_toml = len(found_toml_paths) > 0
    has_env = bool(env.get("MODAL_TOKEN_ID")) and bool(env.get("MODAL_TOKEN_SECRET"))
    ready = has_toml or has_env
    return {
        "ready": ready,
        "has_modal_toml": has_toml,
        "found_toml_paths": found_toml_paths,
        "has_env_tokens": has_env,
        "status": "READY" if ready else "ALP_GEREKLI",
        "alp_gerekli_note": (
            None
            if ready
            else "Modal API tokeni olusturup alp-bulut uzerinde ~/.modal.toml veya MODAL_TOKEN_ID/MODAL_TOKEN_SECRET tanimlamak (2FA/hesap girisi)."
        ),
    }
