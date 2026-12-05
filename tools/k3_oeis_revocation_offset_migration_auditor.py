"""Fail-closed PG17 OEIS fake-Carbon revocation & offset migration auditor.

Mirrors formal/Konu3OeisRevocationAndOffsetMigrationSoundness.lean 1-to-1:
- Revokes fake Carbon referee rows (model='bilinmiyor', non-Claude model,
  empty reason, COI=1 self-referee, or same-account dual-family).
- Deterministically transitions IKILI_ONAYLI -> NEON_ONAY when a valid Neon
  referee exists and clears carbon_hakem_id.
- Normalizes db_ofset to the offset declared in tanim.
- Generates parameterized dry-run PG17 SQL migration statements.
- Provides an independent pure-Python O(k) Mostar-Braess verifier for n=3..8.
"""
from __future__ import annotations

from dataclasses import dataclass
import re
from typing import Dict, List, Optional, Tuple


TRUE_CLAUDE_TOKENS = ("claude", "opus", "sonnet", "haiku")
INVALID_MODEL_TOKENS = ("", "bilinmiyor", "unknown", "none", "null")


@dataclass(frozen=True)
class RefereeRecord:
    hakem_id: int
    hakem_ailesi: str  # 'carbon' or 'neon'
    account_id: str
    model_adi: str
    gerekce: str
    karar: str


@dataclass(frozen=True)
class CandidateRecord:
    aday_id: str
    producer_account: str
    durum: str  # 'BEKLIYOR' | 'NEON_ONAY' | 'CARBON_ONAY' | 'IKILI_ONAYLI'
    db_ofset: int
    tanim: str
    carbon_ref: Optional[RefereeRecord]
    neon_ref: Optional[RefereeRecord]


@dataclass(frozen=True)
class MigrationResult:
    aday_id: str
    old_durum: str
    new_durum: str
    old_ofset: int
    new_ofset: int
    revoked_hakem_ids: Tuple[int, ...]
    kept_carbon_hakem_id: Optional[int]
    kept_neon_hakem_id: Optional[int]
    violations: Tuple[str, ...]
    changed: bool


def parse_tanim_offset(tanim: str) -> Optional[int]:
    """Extract explicit OEIS offset from tanim if declared."""
    m = re.search(r"\boffset\s*[=:]?\s*(\d+)", tanim, flags=re.IGNORECASE)
    if m:
        return int(m.group(1))
    m = re.search(r"\bofset\s*[=:]?\s*(\d+)", tanim, flags=re.IGNORECASE)
    if m:
        return int(m.group(1))
    m = re.search(r"\bn\s*=\s*(\d+)\s*\.\.\s*\d+", tanim, flags=re.IGNORECASE)
    if m:
        return int(m.group(1))
    return None


def is_model_known(model_adi: str) -> bool:
    return model_adi.strip().lower() not in INVALID_MODEL_TOKENS


def is_true_claude_model(model_adi: str) -> bool:
    low = model_adi.strip().lower()
    if not is_model_known(low):
        return False
    if "gemini" in low or "gpt" in low or "codex" in low:
        return False
    return any(tok in low for tok in TRUE_CLAUDE_TOKENS)


def valid_carbon_ref(producer_account: str, ref: RefereeRecord) -> Tuple[bool, List[str]]:
    errs: List[str] = []
    if ref.hakem_ailesi.strip().lower() != "carbon":
        errs.append("CARBON_WRONG_FAMILY")
    if ref.karar.strip().upper() != "ONAY":
        errs.append("CARBON_NOT_APPROVED")
    if not is_model_known(ref.model_adi):
        errs.append("CARBON_UNKNOWN_MODEL")
    elif not is_true_claude_model(ref.model_adi):
        errs.append("CARBON_NOT_TRUE_CLAUDE")
    if not ref.gerekce.strip():
        errs.append("CARBON_EMPTY_REASON")
    if ref.account_id.strip().lower() == producer_account.strip().lower():
        errs.append("CARBON_COI1_SELF_REFEREE")
    return (len(errs) == 0, errs)


def valid_neon_ref(producer_account: str, ref: RefereeRecord) -> Tuple[bool, List[str]]:
    errs: List[str] = []
    if ref.hakem_ailesi.strip().lower() != "neon":
        errs.append("NEON_WRONG_FAMILY")
    if ref.karar.strip().upper() != "ONAY":
        errs.append("NEON_NOT_APPROVED")
    if not is_model_known(ref.model_adi):
        errs.append("NEON_UNKNOWN_MODEL")
    if not ref.gerekce.strip():
        errs.append("NEON_EMPTY_REASON")
    if ref.account_id.strip().lower() == producer_account.strip().lower():
        errs.append("NEON_COI1_SELF_REFEREE")
    return (len(errs) == 0, errs)


def revoke_and_migrate(cand: CandidateRecord) -> MigrationResult:
    """Deterministic state-machine migration matching Lean 4 revokeAndMigrate."""
    violations: List[str] = []
    revoked: List[int] = []

    kept_c: Optional[RefereeRecord] = None
    if cand.carbon_ref is not None:
        ok_c, errs_c = valid_carbon_ref(cand.producer_account, cand.carbon_ref)
        if ok_c:
            kept_c = cand.carbon_ref
        else:
            violations.extend(errs_c)
            revoked.append(cand.carbon_ref.hakem_id)

    kept_n: Optional[RefereeRecord] = None
    if cand.neon_ref is not None:
        ok_n, errs_n = valid_neon_ref(cand.producer_account, cand.neon_ref)
        if ok_n:
            kept_n = cand.neon_ref
        else:
            violations.extend(errs_n)
            revoked.append(cand.neon_ref.hakem_id)

    if kept_c is not None and kept_n is not None:
        if kept_c.account_id.strip().lower() == kept_n.account_id.strip().lower():
            violations.append("SAME_ACCOUNT_DUAL_FAMILY")
            revoked.append(kept_c.hakem_id)
            kept_c = None

    if kept_c is not None and kept_n is not None:
        new_durum = "IKILI_ONAYLI"
    elif kept_n is not None:
        new_durum = "NEON_ONAY"
    elif kept_c is not None:
        new_durum = "CARBON_ONAY"
    else:
        new_durum = "BEKLIYOR"

    parsed_off = parse_tanim_offset(cand.tanim)
    new_ofset = parsed_off if parsed_off is not None else cand.db_ofset
    if new_ofset != cand.db_ofset:
        violations.append(f"OFFSET_MISMATCH:{cand.db_ofset}->{new_ofset}")

    changed = (
        new_durum != cand.durum
        or new_ofset != cand.db_ofset
        or len(revoked) > 0
    )
    return MigrationResult(
        aday_id=cand.aday_id,
        old_durum=cand.durum,
        new_durum=new_durum,
        old_ofset=cand.db_ofset,
        new_ofset=new_ofset,
        revoked_hakem_ids=tuple(revoked),
        kept_carbon_hakem_id=kept_c.hakem_id if kept_c else None,
        kept_neon_hakem_id=kept_n.hakem_id if kept_n else None,
        violations=tuple(violations),
        changed=changed,
    )


def build_dry_run_sql_plan(results: List[MigrationResult]) -> List[Tuple[str, Tuple[object, ...]]]:
    """Return parameterized SQL statements (dry-run only; never executes directly)."""
    stmts: List[Tuple[str, Tuple[object, ...]]] = []
    for r in results:
        if not r.changed:
            continue
        for hid in r.revoked_hakem_ids:
            stmts.append(
                (
                    "UPDATE public.alplab_oeis_hakem_kayitlari "
                    "SET karar = 'IPTAL_SAHTE_CARBON' WHERE hakem_id = %s;",
                    (hid,),
                )
            )
        stmts.append(
            (
                "UPDATE public.alplab_oeis_adaylari "
                "SET durum = %s, ofset = %s, carbon_hakem_id = %s, neon_hakem_id = %s, "
                "updated_at = NOW() WHERE aday_id = %s;",
                (
                    r.new_durum,
                    r.new_ofset,
                    r.kept_carbon_hakem_id,
                    r.kept_neon_hakem_id,
                    r.aday_id,
                ),
            )
        )
    return stmts


# Clean-room pure-Python O(k) Mostar-Braess verifier for small n (n=3..8)
def _rooted_tree_key(u: int, par: int, adj: List[List[int]]) -> Tuple[object, ...]:
    children = sorted(_rooted_tree_key(v, u, adj) for v in adj[u] if v != par)
    return tuple(children)


def _is_canonical_free_tree(n: int, par: List[int]) -> Tuple[bool, List[List[int]]]:
    adj: List[List[int]] = [[] for _ in range(n)]
    deg = [0] * n
    for i in range(1, n):
        p = par[i]
        adj[i].append(p)
        adj[p].append(i)
        deg[i] += 1
        deg[p] += 1
    rem = n
    q = [i for i in range(n) if deg[i] <= 1]
    head = 0
    while rem > 2:
        cnt = len(q) - head
        rem -= cnt
        for _ in range(cnt):
            u = q[head]
            head += 1
            for v in adj[u]:
                deg[v] -= 1
                if deg[v] == 1:
                    q.append(v)
    centers = q[head:]
    if len(centers) == 1:
        return (centers[0] == 0, adj)
    c1, c2 = centers[0], centers[1]
    if 0 not in (c1, c2):
        return (False, adj)
    other = c2 if c1 == 0 else c1
    return (_rooted_tree_key(0, other, adj) >= _rooted_tree_key(other, 0, adj), adj)


def compute_mostar_braess_python(n: int) -> Dict[str, int]:
    """Independent pure-Python O(k) census of MB_C, MB_T, MB_Immune, MS_Div for order n."""
    levels = [i - 1 for i in range(n + 1)]
    trees = 0
    mb_c = 0
    mb_t = 0
    ms_div = 0
    while True:
        last = [0] * (n + 1)
        par = [-1] * n
        for i in range(2, n + 1):
            par[i - 1] = last[levels[i] - 1]
            last[levels[i]] = i - 1
        ok, _ = _is_canonical_free_tree(n, par)
        if ok:
            trees += 1
            depth = [0] * n
            for i in range(1, n):
                depth[i] = depth[par[i]] + 1
            sub = [1] * n
            for i in range(n - 1, 0, -1):
                sub[par[i]] += sub[i]
            has_mb = False
            for u in range(n):
                for v in range(u + 1, n):
                    if par[v] == u or par[u] == v:
                        continue
                    pu: List[int] = []
                    pv: List[int] = []
                    a, b = u, v
                    while depth[a] > depth[b]:
                        pu.append(a)
                        a = par[a]
                    while depth[b] > depth[a]:
                        pv.append(b)
                        b = par[b]
                    while a != b:
                        pu.append(a)
                        a = par[a]
                        pv.append(b)
                        b = par[b]
                    k = len(pu) + 1 + len(pv)
                    w = [0] * k
                    old_mo = 0
                    old_sz = 0
                    if pu:
                        w[0] = sub[pu[0]]
                        for i in range(1, len(pu)):
                            w[i] = sub[pu[i]] - sub[pu[i - 1]]
                        for node in pu:
                            s = sub[node]
                            t = n - s
                            old_mo += abs(s - t)
                            old_sz += s * t
                    w[len(pu)] = n - (sub[pu[-1]] if pu else 0) - (sub[pv[-1]] if pv else 0)
                    if pv:
                        for i in range(len(pv) - 1, 0, -1):
                            w[len(pu) + (len(pv) - i)] = sub[pv[i]] - sub[pv[i - 1]]
                        w[k - 1] = sub[pv[0]]
                        for node in pv:
                            s = sub[node]
                            t = n - s
                            old_mo += abs(s - t)
                            old_sz += s * t
                    pref = [0] * (2 * k + 1)
                    for i in range(2 * k):
                        pref[i + 1] = pref[i] + w[i % k]
                    new_mo = 0
                    new_sz = 0
                    r = k // 2
                    if k % 2 == 0:
                        for i in range(k):
                            s1 = pref[i + 1 + k] - pref[i + 1 + k - r]
                            s2 = n - s1
                            new_mo += abs(s1 - s2)
                            new_sz += s1 * s2
                    else:
                        for i in range(k):
                            s1 = pref[i + 1 + k] - pref[i + 1 + k - r]
                            s2 = pref[i + 1 + r] - pref[i + 1]
                            new_mo += abs(s1 - s2)
                            new_sz += s1 * s2
                    if new_mo > old_mo:
                        mb_c += 1
                        has_mb = True
                        if new_sz < old_sz:
                            ms_div += 1
            if has_mb:
                mb_t += 1
        p = n
        while p > 1 and levels[p] <= 1:
            p -= 1
        if p <= 1:
            break
        q = p - 1
        while levels[q] != levels[p] - 1:
            q -= 1
        diff = p - q
        for i in range(p, n + 1):
            levels[i] = levels[i - diff]
    return {
        "n": n,
        "trees": trees,
        "MB_C": mb_c,
        "MB_T": mb_t,
        "MB_Immune": trees - mb_t,
        "MS_Div": ms_div,
    }
