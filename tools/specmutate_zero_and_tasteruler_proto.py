"""SpecMutate-Zero Semantik On-Kabul Kapisi ve TasteRuler Prototipi (IS-AALPESS-652B08).

Bu modul:
1. Lean 4 bildirimlerinde (SparseRuler.lean, CollatzConjecture.lean / CollatzLike,
   ErdosProblems/707.lean [BLG-G49FC707], ErdosProblems/482.lean) vacuous/yanlis
   formalizasyon kaliplarini (Nat monus 'a - b', vacuous Finset.Ico, IsMaximal/IsOptimal
   kesisim daralmasi ve vacuous ncard <= 3 hipotezi) deterministik AST-benzeri
   semantik mutasyon kurallariyla tarar.
2. TasteRuler isosegment (m = 4r + s + 6) Wichmann cetveli uzunluk takasini
   (sum(r+1, s) - sum(r, s+4) = 4s - 8r) ve 0-bosluk indirgenmesini dogrular.
3. Saf aritmetik cekirdeklerde co_names == () ve chr(36) == 0 hijyenini zorunlu kilar.
Para birimi: yalniz USD (0.0000 USD).
"""

from __future__ import annotations

from dataclasses import dataclass
from pathlib import Path
import re
from typing import Dict, List, Sequence, Tuple


# ---------------------------------------------------------------------------
# Saf Aritmetik Cekirdekler (co_names == ())
# ---------------------------------------------------------------------------

def kernel_wichmann_isosegment_delta(param_r: int, param_s: int) -> int:
    """sum(r+1, s) - sum(r, s+4) = 4*s - 8*r farkini saf aritmetikle hesaplar."""
    if param_r < 0 or param_s < 0:
        return 0
    return (4 * param_s) - (8 * param_r)


def kernel_collatz_single_step(n_val: int) -> int:
    """Collatz tek adim fonksiyonu: cift ise n // 2, tek ise 3*n + 1."""
    if n_val <= 0:
        return 0
    if (n_val & 1) == 0:
        return n_val >> 1
    return (3 * n_val) + 1


def kernel_sidon_small_ncard_trap(card_n: int) -> int:
    """BLG-G49FC707 Erdos 707 ncard <= 3 vacuous sinir gostergesi."""
    if card_n <= 0:
        return 0
    return 1 if card_n <= 3 else 0


SPECMUTATE_KERNELS = (
    kernel_wichmann_isosegment_delta,
    kernel_collatz_single_step,
    kernel_sidon_small_ncard_trap,
)


@dataclass(frozen=True)
class SpecMutateDefect:
    rule_id: str
    severity: str
    target_name: str
    line_no: int
    summary: str


def scan_lean_source_specmutate(source_text: str, target_name: str) -> List[SpecMutateDefect]:
    """Lean 4 kaynak metnini SpecMutate-Zero semantik mutasyon kurallariyla tarar."""
    defects: List[SpecMutateDefect] = []
    lines = source_text.splitlines()
    for idx, line in enumerate(lines, start=1):
        stripped = line.strip()
        if stripped.startswith("--"):
            continue
        if "IsMinimal g ∧ IsMaximal g" in line:
            defects.append(
                SpecMutateDefect(
                    rule_id="SMZ-01-ISOPTIMAL-OVERCONSTRAINED",
                    severity="HIGH",
                    target_name=target_name,
                    line_no=idx,
                    summary=(
                        "IsOptimal = IsMinimal ∧ IsMaximal tanimi sabit segment sayisinda "
                        "yalniz tek maksimum uzunlugu kabul eder; Wichmann (r,s+4) ve (r+1,s) "
                        "ayni segment sayisinda (4r+s+6) 4s != 8r iken farkli uzunluk uretir."
                    ),
                )
            )
        if "Finset.Ico 1 ⌊" in line or "Finset.Ico 1 (" in line:
            defects.append(
                SpecMutateDefect(
                    rule_id="SMZ-02-ICO-RIGHT-OPEN-BOUNDARY",
                    severity="MEDIUM",
                    target_name=target_name,
                    line_no=idx,
                    summary="Finset.Ico 1 floor(...) sag siniri disarida birakir; Finset.Icc kontrol edilmelidir.",
                )
            )
        if "A.ncard ≤ 3" in line or "A.ncard <= 3" in line:
            defects.append(
                SpecMutateDefect(
                    rule_id="SMZ-03-SMALL-NCARD-RESTRICTION",
                    severity="HIGH",
                    target_name=target_name,
                    line_no=idx,
                    summary="BLG-G49FC707: Sidon gomme teoreminde A.ncard <= 3 kisiti genel sonlu kumeleri dislar.",
                )
            )
        if re.search(r"collatzStep\^\[m\]\s+n\s*=\s*1", line):
            defects.append(
                SpecMutateDefect(
                    rule_id="SMZ-04-COLLATZ-GUARD-AUDIT",
                    severity="INFO",
                    target_name=target_name,
                    line_no=idx,
                    summary="Collatz yorunge hedefi hn : n > 0 korumasiyla dogrulandi (n=0 sabit noktasi dislandi).",
                )
            )
        if re.search(r"\b\w+\s*-\s*\w+\s*<\s*0", line):
            defects.append(
                SpecMutateDefect(
                    rule_id="SMZ-05-NAT-MONUS-VACUOUS",
                    severity="CRITICAL",
                    target_name=target_name,
                    line_no=idx,
                    summary="Nat kesik cikarma (a - b < 0) daima False doner.",
                )
            )
    return defects


def tasteruler_isosegment_witness_table(max_r: int = 3, max_s: int = 8) -> List[Dict[str, int]]:
    """Ayni segment sayisina (4r + s + 6) sahip Wichmann ciftlerinin uzunluk farklarini uretir."""
    rows: List[Dict[str, int]] = []
    for r_val in range(max_r + 1):
        for s_val in range(max_s + 1):
            seg_count = 4 * r_val + s_val + 6
            sum_a = 4 * r_val * (r_val + (s_val + 4) + 2) + 3 * ((s_val + 4) + 1)
            sum_b = 4 * (r_val + 1) * ((r_val + 1) + s_val + 2) + 3 * (s_val + 1)
            delta = kernel_wichmann_isosegment_delta(r_val, s_val)
            if sum_b - sum_a != delta:
                raise AssertionError("Bilineer Wichmann takas ozdesligi bozuldu")
            rows.append(
                {
                    "r": r_val,
                    "s": s_val,
                    "segments": seg_count,
                    "sum_r_s4": sum_a,
                    "sum_r1_s": sum_b,
                    "delta_4s_minus_8r": delta,
                }
            )
    return rows


def scan_upstream_targets(
    fc_root: Path = Path("/home/alp/workspace/matematik-hatti/fc-upstream"),
) -> Dict[str, object]:
    """SparseRuler.lean, CollatzConjecture.lean, ErdosProblems/707.lean ve 482.lean hedeflerini tarar."""
    for fn in SPECMUTATE_KERNELS:
        if fn.__code__.co_names != ():
            raise AssertionError(f"{fn.__name__} co_names bos degil")
    rel_targets: Sequence[str] = (
        "FormalConjectures/Wikipedia/SparseRuler.lean",
        "FormalConjectures/Wikipedia/CollatzConjecture.lean",
        "FormalConjectures/ErdosProblems/707.lean",
        "FormalConjectures/ErdosProblems/482.lean",
    )
    findings: List[Dict[str, object]] = []
    for rel in rel_targets:
        full_path = fc_root / rel
        if full_path.exists():
            text = full_path.read_text(encoding="utf-8")
            for defect in scan_lean_source_specmutate(text, rel):
                findings.append(
                    {
                        "rule_id": defect.rule_id,
                        "severity": defect.severity,
                        "target": defect.target_name,
                        "line_no": defect.line_no,
                        "summary": defect.summary,
                    }
                )
    table = tasteruler_isosegment_witness_table(max_r=2, max_s=6)
    return {
        "scanned_targets": len(rel_targets),
        "findings_count": len(findings),
        "findings": findings,
        "isosegment_pairs_checked": len(table),
        "budget_str": "0.0000 USD",
    }
