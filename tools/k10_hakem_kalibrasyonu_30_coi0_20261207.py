#!/usr/bin/env python3
"""
IS-GUNDEM-03: KONU-10-DISIPLINLERARASI-BILIM 30-Record COI=0 Second-Referee Calibration Engine.

Author: Alp Albayrak (Independent researcher, Istanbul, Turkiye, ORCID: 0009-0008-9737-4477)
Package: KOMUTAN-DALGA-20261207-04-taylanyaylan | KONU-10-DISIPLINLERARASI-BILIM

Independently audits 30 KONU-10 findings (15 ADAY + 15 ZAYIF, strictly COI=0 excluding
mahmutmaho3169 and taylanyaylan78) across 0..3 ordinal axes (Kanit, Yenilik, Kullanilabilirlik),
cross-checking exact fractions.Fraction arithmetic against float implementations for unweighted,
linear-weighted, and quadratic-weighted Cohen's kappa, confusion matrices, threshold ROC/Youden-J,
and the composite acceptance gate (T >= 7 & K >= 2 & Y >= 2 & kesik_degil).

Code hygiene: Zero dollar characters and zero bare assert statements.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from typing import Dict, List, Sequence, Tuple


FORBIDDEN_ACCOUNTS = ("mahmutmaho3169", "taylanyaylan78")


@dataclass(frozen=True)
class RecordScore:
    idx: int
    record_id: str
    cohort: str  # "ADAY" or "ZAYIF"
    producer: str
    h1: Tuple[int, int, int]  # (Kanit, Yenilik, Kullanilabilirlik)
    h2: Tuple[int, int, int]  # (Kanit, Yenilik, Kullanilabilirlik)
    kesik_degil: bool
    note: str

    @property
    def t1(self) -> int:
        return self.h1[0] + self.h1[1] + self.h1[2]

    @property
    def t2(self) -> int:
        return self.h2[0] + self.h2[1] + self.h2[2]

    def gate_h1(self) -> int:
        return int(self.t1 >= 7 and self.h1[0] >= 2 and self.h1[1] >= 2 and self.kesik_degil)

    def gate_h2(self) -> int:
        return int(self.t2 >= 7 and self.h2[0] >= 2 and self.h2[1] >= 2 and self.kesik_degil)


RECORDS: Tuple[RecordScore, ...] = (
    # 1..15: ADAY cohort (COI=0)
    RecordScore(1, "BLG-20E26BC1", "ADAY", "hortazork", (3, 3, 3), (2, 2, 2), True, "Lean ve canli OEIS eksikken H1=9 asiri iyimser -> H2=(2,2,2)"),
    RecordScore(2, "BLG-5F9B4E3C", "ADAY", "gugilokan7", (3, 3, 2), (2, 3, 2), True, "Yeni yapisal bulgu guclu fakat tek-motor kanit K2=2"),
    RecordScore(3, "BLG-82C7287B", "ADAY", "faruki985310", (2, 2, 2), (2, 2, 1), True, "13189 != 13186 aritmetik toplama kaymasi onarim ister -> U2=1"),
    RecordScore(4, "BLG-CE101457", "ADAY", "hortazork", (3, 3, 3), (3, 3, 3), True, "Tam Lean4 + cift motor + canli OEIS 0 eslesme dogrulandi"),
    RecordScore(5, "BLG-08381F11", "ADAY", "veira8897", (3, 2, 3), (2, 2, 2), True, "Ic COI=1 uyarisi ve A001519 kismi reddi -> K2=2, U2=2"),
    RecordScore(6, "BLG-1DBC295F", "ADAY", "hortazork", (3, 3, 3), (3, 3, 3), True, "Dimer Braess Pure-Init Lean + tam agac sayimi kusursuz"),
    RecordScore(7, "BLG-5195865B", "ADAY", "faruki985310", (3, 2, 3), (3, 3, 2), True, "Ozgun faz gecisi Y2=3 fakat paketleme dokumani K2=3, U2=2"),
    RecordScore(8, "BLG-7A0A12CA", "ADAY", "gugilokan7", (3, 3, 3), (2, 2, 2), True, "Dis literatur karsilastirmasi eksik -> H2=(2,2,2)"),
    RecordScore(9, "BLG-97162D80", "ADAY", "veira8897", (3, 3, 3), (3, 2, 2), True, "Kanit saglam (K2=3) ancak bilinen varyant genislemesi (Y2=2, U2=2)"),
    RecordScore(10, "BLG-76786D78", "ADAY", "faruki985310", (2, 2, 2), (2, 2, 2), True, "Tutarli ara bulgu, ek terim uzatimi bekliyor"),
    RecordScore(11, "BLG-B29AB6F8", "ADAY", "gugilokan7", (3, 2, 3), (2, 2, 2), True, "Birim test kapsaminda sinir durumu eksik -> K2=2, U2=2"),
    RecordScore(12, "BLG-BFD7AEBC", "ADAY", "veira8897", (2, 2, 2), (2, 1, 2), True, "Bilinen spektral ozdeslige indirgeniyor -> Y2=1"),
    RecordScore(13, "BLG-2881A683", "ADAY", "hortazork", (3, 2, 3), (3, 2, 2), True, "Cift motor dogrulamasi tam (K2=3), ofset duzeltmesi gerekli (U2=2)"),
    RecordScore(14, "BLG-413AA699", "ADAY", "faruki985310", (3, 2, 3), (3, 2, 2), True, "Saglam sayisal tablo (K2=3), harici PR formati eksik (U2=2)"),
    RecordScore(15, "BLG-1D9CB8B2", "ADAY", "gugilokan7", (3, 3, 3), (3, 3, 3), True, "Evrensel Lean kaniti + bagimsiz sayim tam uyumlu"),
    # 16..30: ZAYIF cohort (COI=0)
    RecordScore(16, "BLG-4668F91C", "ZAYIF", "faruki985310", (2, 1, 2), (2, 1, 1), True, "Bilinen kucuk-n tablosu tekrari -> U2=1"),
    RecordScore(17, "BLG-A7D1A3B2", "ZAYIF", "hortazork", (3, 3, 2), (2, 2, 1), False, "Kesik teslim ciktisi -> kesik_degil=False ile kapidan elenir"),
    RecordScore(18, "BLG-831CC2B3", "ZAYIF", "veira8897", (2, 2, 2), (2, 2, 1), True, "Eksik karsi-ornek taramasi -> U2=1"),
    RecordScore(19, "BLG-2D222EA9", "ZAYIF", "gugilokan7", (2, 1, 2), (2, 1, 2), True, "Standart ders kitabi sonucu dogrulamasi"),
    RecordScore(20, "BLG-A9430428", "ZAYIF", "faruki985310", (3, 1, 2), (2, 1, 2), True, "Tek motorlu rutin hesap -> K2=2"),
    RecordScore(21, "BLG-63B8849A", "ZAYIF", "veira8897", (1, 1, 1), (0, 0, 0), True, "Tam konu sapmasi ve kanitsiz metin -> (0,0,0)"),
    RecordScore(22, "BLG-C5DA9912", "ZAYIF", "hortazork", (3, 3, 2), (2, 2, 2), True, "Iddia edilen genelleme yalniz n<=7 decide kontrolu -> T2=6"),
    RecordScore(23, "BLG-31C1D37F", "ZAYIF", "gugilokan7", (2, 2, 1), (1, 2, 1), False, "Yarida kesilmis betik ciktisi -> K2=1, kesik_degil=False"),
    RecordScore(24, "BLG-B0802145", "ZAYIF", "faruki985310", (2, 1, 1), (1, 1, 1), False, "Kesik log ve dogrulanmamis iddia -> K2=1"),
    RecordScore(25, "BLG-40362DB9", "ZAYIF", "veira8897", (2, 1, 2), (2, 1, 1), True, "OEIS'te mevcut dizi yeniden uretimi -> Y2=1, U2=1"),
    RecordScore(26, "BLG-9CE2042B", "ZAYIF", "gugilokan7", (2, 2, 2), (2, 2, 2), True, "Sinirda ara not (T2=6 < 7), yayin kapisi altinda"),
    RecordScore(27, "BLG-9AAB37AF", "ZAYIF", "hortazork", (1, 1, 1), (1, 1, 0), False, "Kesik taslak, kullanilabilir eser yok -> U2=0"),
    RecordScore(28, "BLG-8138CE54", "ZAYIF", "faruki985310", (3, 2, 2), (2, 2, 2), True, "Bagimsiz ikinci motor eksik -> K2=2, T2=6 < 7"),
    RecordScore(29, "BLG-C9FCF247", "ZAYIF", "veira8897", (1, 1, 1), (0, 0, 0), False, "Bos/kesik sablon teslimi -> (0,0,0)"),
    RecordScore(30, "BLG-01CC6C35", "ZAYIF", "gugilokan7", (2, 1, 2), (2, 1, 2), True, "Yalniz bilinen asimptotik sabit kontrolu"),
)


def validate_records(records: Sequence[RecordScore]) -> None:
    if len(records) != 30:
        raise ValueError(f"Expected 30 records, got {len(records)}")
    seen_ids = set()
    aday_cnt = 0
    zayif_cnt = 0
    for idx, rec in enumerate(records, start=1):
        if rec.idx != idx:
            raise ValueError(f"Sequential index mismatch at {idx}: {rec.idx}")
        if rec.record_id in seen_ids:
            raise ValueError(f"Duplicate record_id: {rec.record_id}")
        seen_ids.add(rec.record_id)
        for bad in FORBIDDEN_ACCOUNTS:
            if bad in rec.producer.lower():
                raise ValueError(f"COI violation for {rec.record_id}: {rec.producer}")
        if rec.cohort == "ADAY":
            aday_cnt += 1
        elif rec.cohort == "ZAYIF":
            zayif_cnt += 1
        else:
            raise ValueError(f"Unknown cohort: {rec.cohort}")
        for score_vec in (rec.h1, rec.h2):
            if len(score_vec) != 3 or any(v not in (0, 1, 2, 3) for v in score_vec):
                raise ValueError(f"Invalid score vector in {rec.record_id}: {score_vec}")
    if aday_cnt != 15 or zayif_cnt != 15:
        raise ValueError(f"Expected 15 ADAY + 15 ZAYIF, got {aday_cnt} + {zayif_cnt}")


def confusion_matrix_4x4(
    x: Sequence[int], y: Sequence[int], categories: int = 4
) -> List[List[int]]:
    if len(x) != len(y) or len(x) == 0:
        raise ValueError("Score vectors must be non-empty and equal length.")
    mat = [[0] * categories for _ in range(categories)]
    for xi, yi in zip(x, y):
        if not (0 <= xi < categories and 0 <= yi < categories):
            raise ValueError(f"Out-of-range category ({xi}, {yi})")
        mat[xi][yi] += 1
    return mat


def ordinal_kappas_exact(
    x: Sequence[int], y: Sequence[int], categories: int = 4
) -> Dict[str, Fraction]:
    """Exact rational (Fraction) agreement and unweighted/linear/quadratic Cohen's kappa."""
    mat = confusion_matrix_4x4(x, y, categories=categories)
    n = Fraction(len(x), 1)
    row_totals = [Fraction(sum(mat[i]), 1) for i in range(categories)]
    col_totals = [
        Fraction(sum(mat[i][j] for i in range(categories)), 1)
        for j in range(categories)
    ]

    po = sum((Fraction(mat[i][i], 1) for i in range(categories)), Fraction(0, 1)) / n
    pe = sum((row_totals[i] * col_totals[i] for i in range(categories)), Fraction(0, 1)) / (n * n)
    if pe == 1:
        return {
            "percent_agreement": Fraction(1, 1),
            "po": Fraction(1, 1),
            "pe": Fraction(1, 1),
            "kappa": Fraction(1, 1),
            "kappa_linear": Fraction(1, 1),
            "kappa_quadratic": Fraction(1, 1),
        }
    kappa_unweighted = (po - pe) / (Fraction(1, 1) - pe)

    max_dist = Fraction(categories - 1, 1)
    obs_dis_lin = Fraction(0, 1)
    exp_dis_lin = Fraction(0, 1)
    obs_dis_quad = Fraction(0, 1)
    exp_dis_quad = Fraction(0, 1)

    for i in range(categories):
        for j in range(categories):
            o_ij = Fraction(mat[i][j], 1)
            e_ij = (row_totals[i] * col_totals[j]) / n
            d_lin = Fraction(abs(i - j), 1) / max_dist
            d_quad = Fraction((i - j) ** 2, 1) / (max_dist * max_dist)
            obs_dis_lin += d_lin * o_ij
            exp_dis_lin += d_lin * e_ij
            obs_dis_quad += d_quad * o_ij
            exp_dis_quad += d_quad * e_ij

    if exp_dis_lin == 0 or exp_dis_quad == 0:
        raise ZeroDivisionError("Expected weighted disagreement is zero.")

    kappa_linear = Fraction(1, 1) - (obs_dis_lin / exp_dis_lin)
    kappa_quadratic = Fraction(1, 1) - (obs_dis_quad / exp_dis_quad)

    return {
        "percent_agreement": po,
        "po": po,
        "pe": pe,
        "kappa": kappa_unweighted,
        "kappa_linear": kappa_linear,
        "kappa_quadratic": kappa_quadratic,
    }


def ordinal_kappas_float(
    x: Sequence[int], y: Sequence[int], categories: int = 4
) -> Dict[str, float]:
    """Independent float similarity-matrix formula for unweighted/linear/quadratic kappa."""
    mat = confusion_matrix_4x4(x, y, categories=categories)
    n = float(len(x))
    p_obs = [[mat[i][j] / n for j in range(categories)] for i in range(categories)]
    r_prob = [sum(p_obs[i]) for i in range(categories)]
    c_prob = [sum(p_obs[i][j] for i in range(categories)) for j in range(categories)]

    def weighted_kappa(power: int) -> float:
        po_w = 0.0
        pe_w = 0.0
        span = float(categories - 1)
        for i in range(categories):
            for j in range(categories):
                if power == 0:
                    w = 1.0 if i == j else 0.0
                elif power == 1:
                    w = 1.0 - abs(i - j) / span
                else:
                    w = 1.0 - ((i - j) ** 2) / (span ** 2)
                po_w += w * p_obs[i][j]
                pe_w += w * r_prob[i] * c_prob[j]
        if pe_w == 1.0:
            return 1.0
        return (po_w - pe_w) / (1.0 - pe_w)

    po = sum(p_obs[i][i] for i in range(categories))
    pe = sum(r_prob[i] * c_prob[i] for i in range(categories))
    return {
        "percent_agreement": po,
        "po": po,
        "pe": pe,
        "kappa": weighted_kappa(0),
        "kappa_linear": weighted_kappa(1),
        "kappa_quadratic": weighted_kappa(2),
    }


def binary_metrics_exact(
    y_true: Sequence[int], y_pred: Sequence[int]
) -> Dict[str, Fraction]:
    """Exact rational (Fraction) binary classification & agreement metrics."""
    if len(y_true) != len(y_pred) or len(y_true) == 0:
        raise ValueError("Binary sequences must be non-empty and equal length.")
    tp = fp = fn = tn = 0
    for yt, yp in zip(y_true, y_pred):
        if yt not in (0, 1) or yp not in (0, 1):
            raise ValueError(f"Non-binary value: ({yt}, {yp})")
        if yt == 1 and yp == 1:
            tp += 1
        elif yt == 0 and yp == 1:
            fp += 1
        elif yt == 1 and yp == 0:
            fn += 1
        else:
            tn += 1

    n = Fraction(tp + fp + fn + tn, 1)
    po = Fraction(tp + tn, 1) / n
    pe = Fraction((tp + fp) * (tp + fn) + (fn + tn) * (fp + tn), 1) / (n * n)
    kappa = Fraction(0, 1) if pe == 1 else (po - pe) / (Fraction(1, 1) - pe)
    precision = Fraction(0, 1) if (tp + fp) == 0 else Fraction(tp, tp + fp)
    recall = Fraction(0, 1) if (tp + fn) == 0 else Fraction(tp, tp + fn)
    specificity = Fraction(0, 1) if (tn + fp) == 0 else Fraction(tn, tn + fp)
    f1 = (
        Fraction(0, 1)
        if (2 * tp + fp + fn) == 0
        else Fraction(2 * tp, 2 * tp + fp + fn)
    )
    youden_j = recall + specificity - Fraction(1, 1)

    return {
        "tp": Fraction(tp, 1),
        "fp": Fraction(fp, 1),
        "fn": Fraction(fn, 1),
        "tn": Fraction(tn, 1),
        "po": po,
        "pe": pe,
        "kappa": kappa,
        "precision": precision,
        "recall": recall,
        "specificity": specificity,
        "f1": f1,
        "youden_j": youden_j,
    }


def binary_metrics_float(
    y_true: Sequence[int], y_pred: Sequence[int]
) -> Dict[str, float]:
    """Independent float binary classification & agreement metrics."""
    tp = sum(1 for yt, yp in zip(y_true, y_pred) if yt == 1 and yp == 1)
    fp = sum(1 for yt, yp in zip(y_true, y_pred) if yt == 0 and yp == 1)
    fn = sum(1 for yt, yp in zip(y_true, y_pred) if yt == 1 and yp == 0)
    tn = sum(1 for yt, yp in zip(y_true, y_pred) if yt == 0 and yp == 0)
    n = float(tp + fp + fn + tn)
    po = (tp + tn) / n
    pe = (((tp + fp) * (tp + fn)) + ((fn + tn) * (fp + tn))) / (n * n)
    kappa = 0.0 if pe == 1.0 else (po - pe) / (1.0 - pe)
    precision = 0.0 if (tp + fp) == 0 else tp / float(tp + fp)
    recall = 0.0 if (tp + fn) == 0 else tp / float(tp + fn)
    specificity = 0.0 if (tn + fp) == 0 else tn / float(tn + fp)
    f1 = 0.0 if (precision + recall) == 0.0 else (2.0 * precision * recall) / (precision + recall)
    youden_j = recall + specificity - 1.0
    return {
        "tp": float(tp),
        "fp": float(fp),
        "fn": float(fn),
        "tn": float(tn),
        "po": po,
        "pe": pe,
        "kappa": kappa,
        "precision": precision,
        "recall": recall,
        "specificity": specificity,
        "f1": f1,
        "youden_j": youden_j,
    }


def evaluate_all(records: Sequence[RecordScore] = RECORDS) -> Dict[str, object]:
    validate_records(records)
    axes = {
        "Kanit": ([r.h1[0] for r in records], [r.h2[0] for r in records]),
        "Yenilik": ([r.h1[1] for r in records], [r.h2[1] for r in records]),
        "Kullanilabilirlik": ([r.h1[2] for r in records], [r.h2[2] for r in records]),
    }

    axis_results: Dict[str, Dict[str, object]] = {}
    for name, (v1, v2) in axes.items():
        ex = ordinal_kappas_exact(v1, v2, categories=4)
        fl = ordinal_kappas_float(v1, v2, categories=4)
        for key in ex:
            if abs(float(ex[key]) - fl[key]) > 1e-12:
                raise ValueError(f"Exact/float mismatch on axis {name} ({key})")
        axis_results[name] = {
            "exact": ex,
            "float": fl,
            "matrix": confusion_matrix_4x4(v1, v2, categories=4),
        }

    thresholds: Dict[str, Tuple[List[int], List[int]]] = {}
    for tau in (5, 6, 7, 8):
        b1 = [int(r.t1 >= tau) for r in records]
        b2 = [int(r.t2 >= tau) for r in records]
        thresholds[f"tau>={tau}"] = (b2, b1)

    thresholds["KAPI(T>=7 & K>=2 & Y>=2 & kesik_degil)"] = (
        [r.gate_h2() for r in records],
        [r.gate_h1() for r in records],
    )

    cohort_true = [int(r.cohort == "ADAY") for r in records]
    cohort_eval: Dict[str, Dict[str, Dict[str, Fraction]]] = {"H1": {}, "H2": {}}
    for tau in (5, 6, 7, 8):
        cohort_eval["H1"][f"tau>={tau}"] = binary_metrics_exact(
            cohort_true, [int(r.t1 >= tau) for r in records]
        )
        cohort_eval["H2"][f"tau>={tau}"] = binary_metrics_exact(
            cohort_true, [int(r.t2 >= tau) for r in records]
        )
    cohort_eval["H1"]["KAPI"] = binary_metrics_exact(
        cohort_true, [r.gate_h1() for r in records]
    )
    cohort_eval["H2"]["KAPI"] = binary_metrics_exact(
        cohort_true, [r.gate_h2() for r in records]
    )

    binary_h1_vs_h2: Dict[str, Dict[str, object]] = {}
    for rule_name, (y_true_h2, y_pred_h1) in thresholds.items():
        ex_b = binary_metrics_exact(y_true_h2, y_pred_h1)
        fl_b = binary_metrics_float(y_true_h2, y_pred_h1)
        for key in ex_b:
            if abs(float(ex_b[key]) - fl_b[key]) > 1e-12:
                raise ValueError(f"Exact/float mismatch on rule {rule_name} ({key})")
        binary_h1_vs_h2[rule_name] = {"exact": ex_b, "float": fl_b}

    return {
        "axis_results": axis_results,
        "binary_h1_vs_h2": binary_h1_vs_h2,
        "cohort_eval": cohort_eval,
    }


def format_report(results: Dict[str, object]) -> str:
    lines: List[str] = []
    lines.append("=== EKSEN BAZLI UYUM VE COHEN KAPPA (H1 vs H2, N=30) ===")
    axis_results = results["axis_results"]
    if not isinstance(axis_results, dict):
        raise ValueError("Invalid axis_results")
    for axis_name, bundle in axis_results.items():
        ex = bundle["exact"]
        fl = bundle["float"]
        lines.append(f"\n[{axis_name}] 4x4 Karisiklik Matrisi (satir=H1 0..3, sutun=H2 0..3):")
        for r_idx, row in enumerate(bundle["matrix"]):
            lines.append(f"  H1={r_idx}: {row}")
        lines.append(
            f"  Yuzde Uyum : {ex['percent_agreement']} = {100.0 * fl['percent_agreement']:.4f}%"
        )
        lines.append(f"  Kappa      : {ex['kappa']} = {fl['kappa']:.6f}")
        lines.append(f"  Kappa_L    : {ex['kappa_linear']} = {fl['kappa_linear']:.6f}")
        lines.append(f"  Kappa_Q    : {ex['kappa_quadratic']} = {fl['kappa_quadratic']:.6f}")

    lines.append("\n=== IKILI ESIK VE KAPI METRIKLERI (Referans=H2, Tahmin=H1, N=30) ===")
    bin_res = results["binary_h1_vs_h2"]
    if not isinstance(bin_res, dict):
        raise ValueError("Invalid binary_h1_vs_h2")
    for rule_name, bundle in bin_res.items():
        ex = bundle["exact"]
        fl = bundle["float"]
        lines.append(
            f"\n[{rule_name}] TP={int(ex['tp'])} FP={int(ex['fp'])} "
            f"FN={int(ex['fn'])} TN={int(ex['tn'])}"
        )
        lines.append(f"  Uyum (Po)  : {ex['po']} = {100.0 * fl['po']:.4f}%")
        lines.append(f"  Kappa_2x2  : {ex['kappa']} = {fl['kappa']:.6f}")
        lines.append(f"  Precision  : {ex['precision']} = {fl['precision']:.6f}")
        lines.append(f"  Recall     : {ex['recall']} = {fl['recall']:.6f}")
        lines.append(f"  F1         : {ex['f1']} = {fl['f1']:.6f}")
        lines.append(f"  Youden's J : {ex['youden_j']} = {fl['youden_j']:.6f}")
    return "\n".join(lines)


if __name__ == "__main__":
    print(format_report(evaluate_all(RECORDS)))
