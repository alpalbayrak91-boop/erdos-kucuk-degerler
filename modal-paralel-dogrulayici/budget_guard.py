# SPDX-License-Identifier: MIT
"""Exact integer nano-USD budget guard (FreeTierBudgetGuard & ModalStarterBudgetGuard)
and fail-closed Modal token preflight for modal-paralel-dogrulayici v2.
"""
from __future__ import annotations

import os
import pathlib
from dataclasses import asdict, dataclass
from typing import Dict, List, Optional, Tuple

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
        pool_nano = int(round(monthly_pool_usd * NANO_USD_PER_USD))
        safe_cap_nano = int(round(safe_cap_usd * NANO_USD_PER_USD))
        daily_alarm_nano = int(round(daily_alarm_usd * NANO_USD_PER_USD))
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
