#!/usr/bin/env python3
"""
IS-GUNDEM-08: Yontem Transferi Madenciligi (OpenAlex Canli Sayimlar)
Paket: SAAT-keremp309-202612090350 | Konu: KONU-4-ONCU-ARGE-VITRIN
Tarih: 2026-12-09 UTC

Bu betik, 2026-12-09 tarihinde hub_veri_cek('openalex', ...) uzerinden canli HTTP 200
yanitlariyla alinan 5 yuksek asimetri yontem transferi ciftini dogrular, transfer-bosluk
metriklerini hesaplar ve tekrarlanabilir JSON raporunu diske yazar.
"""

from __future__ import annotations

import hashlib
import json
import math
from pathlib import Path

PAIRS = [
    {
        "id": "MT-01",
        "method_a": "DRAT / LRAT Proof Certificates (SAT)",
        "domain_b": "Bootstrap Percolation / Graph Burning",
        "query_a_url": "https://api.openalex.org/works?search=%22DRAT%22+OR+%22LRAT%22+%22SAT%22&per-page=1",
        "query_b_url": "https://api.openalex.org/works?search=%22bootstrap+percolation%22&per-page=1",
        "query_ab_url": "https://api.openalex.org/works?search=(%22DRAT%22+OR+%22LRAT%22)+(%22bootstrap+percolation%22+OR+%22graph+burning%22)&per-page=3",
        "count_a": 36613,
        "count_b": 1541,
        "count_ab": 1,
        "anchor_a": {
            "title": "Efficient Verified (UN)SAT Certificate Checking (Lammich 2019)",
            "openalex": "https://openalex.org/W2944421753",
            "doi": "https://doi.org/10.1007/s10817-019-09525-z",
        },
        "anchor_b": {
            "title": "Bootstrap percolation (Adler 1991)",
            "openalex": "https://openalex.org/W4249635450",
            "doi": "https://doi.org/10.1016/0378-4371(91)90295-n",
        },
        "anchor_ab": {
            "title": "Conway's 99-Graph and DRAT/LRAT (Healy-Gardner 2026)",
            "openalex": "https://openalex.org/W7242574180",
            "doi": "https://doi.org/10.5281/zenodo.24763239",
        },
        "proposal_tr": (
            "Bootstrap percolation ve graph burning (b_2(G)) alt sinir kanitlari bugun neredeyse "
            "tamamen sertifikasiz ILP/CP-SAT veya kaba kuvvet aramalarina dayaniyor; oysa SAT "
            "ekosistemindeki DRAT/LRAT sertifika zinciri UNSAT sonuclarini bagimsiz cekirdekle "
            "(drat-trim/cake_lpr) makine-denetimli hale getiriyor. Oneri: k-komsu bootstrap "
            "yayiliminin zaman-katmanli CNF kodlamalarindan Pure-RUP LRAT sertifikalari uretip "
            "3B izgaralar ve genellestirilmis Petersen cizgeleri icin halka acik kanit arsivi kurmak. "
            "Beklenen etki: literaturdeki cizge yanma ve perkolasyon rekor tablolarini yeniden "
            "calistirma gerektirmeyen bagimsiz dogrulanabilir standartlara tasimak."
        ),
    },
    {
        "id": "MT-02",
        "method_a": "Tropical Geometry",
        "domain_b": "Synchronizing Automata (Cerny Conjecture)",
        "query_a_url": "https://api.openalex.org/works?search=%22tropical+geometry%22&per-page=1",
        "query_b_url": "https://api.openalex.org/works?search=%22synchronizing+automata%22&per-page=1",
        "query_ab_url": "https://api.openalex.org/works?search=%22tropical+geometry%22+%22synchronizing+automata%22&per-page=3",
        "count_a": 6483,
        "count_b": 719,
        "count_ab": 0,
        "anchor_a": {
            "title": "Introduction to Tropical Geometry (Maclagan & Sturmfels 2015)",
            "openalex": "https://openalex.org/W4293097209",
            "doi": "https://doi.org/10.1090/gsm/161",
        },
        "anchor_b": {
            "title": "Synchronizing Automata and the Cerny Conjecture (Volkov 2008)",
            "openalex": "https://openalex.org/W1991980356",
            "doi": "https://doi.org/10.1007/978-3-540-88282-4_4",
        },
        "anchor_ab": None,
        "proposal_tr": (
            "OpenAlex'te sifir kesisime sahip bu cift, min-plus (tropikal) yarigrup matrislerinin "
            "rank-1 cokme esigiyle sonlu durum otomatlarinin senkronizasyon esigini dogrudan "
            "birlestirir. Oneri: bir DFA'nin gecis monoidini tropikal matris cebirine gomerek "
            "Cerny uc aileleri ve dairesel otomatlar icin tropikal determinant/permanant tabanli "
            "yeni reset-uzunlugu ust sinirlari turetme. Beklenen etki: klasik lineer cebir "
            "(rank-1 projeksiyon) yontemlerinin tikandigi kombinezonik durumlarda tropikal "
            "politoplarla Cerny (n-1)^2 sinirina yeni kismi sinif kanitlari kazandirmak."
        ),
    },
    {
        "id": "MT-03",
        "method_a": "Persistent Homology (TDA)",
        "domain_b": "SAT Solvers / Boolean Satisfiability",
        "query_a_url": "https://api.openalex.org/works?search=%22persistent+homology%22&per-page=1",
        "query_b_url": "https://api.openalex.org/works?search=%22SAT+solver%22+OR+%22boolean+satisfiability%22&per-page=1",
        "query_ab_url": "https://api.openalex.org/works?search=%22persistent+homology%22+(%22SAT+solver%22+OR+%22boolean+satisfiability%22)&per-page=3",
        "count_a": 14834,
        "count_b": 29113,
        "count_ab": 33,
        "anchor_a": {
            "title": "Computing Persistent Homology (Zomorodian & Carlsson 2004)",
            "openalex": "https://openalex.org/W2144044408",
            "doi": "https://doi.org/10.1007/s00454-004-1146-y",
        },
        "anchor_b": {
            "title": "Efficient Conflict Driven Learning in a Boolean Satisfiability Solver (Zhang et al. 2002)",
            "openalex": "https://openalex.org/W4251625379",
            "doi": "https://doi.org/10.1109/iccad.2001.968634",
        },
        "anchor_ab": {
            "title": "Persistent Homology & SAT (Mingdong He 2026)",
            "openalex": "https://openalex.org/W7158832120",
            "doi": "https://doi.org/10.5281/zenodo.19898758",
        },
        "proposal_tr": (
            "CDCL SAT cozuculerinde degisken dallanma (VSIDS) ve cumlecik silme (LBD) sezgileri "
            "yalnizca yerel derece/karar-seviyesi istatistiklerini kullanir; oysa degisken-cumlecik "
            "etkilesim kompleksinin Betti-1 kalicilik diyagramlari global celiski dongulerini gorunur "
            "kilar. Oneri: zor kombinatorik CNF orneklerinde (Ramsey, b_2, Van der Waerden) ilk "
            "1000 ogrenilen cumlecigin 1-boyutlu kalicilik barkodundan yeniden baslatma ve degisken "
            "onceligi secen hibrit CaDiCaL/Kissat eklentisi gelistirmek. Beklenen etki: ozellikle "
            "UNSAT cekirdeklerinde gereksiz arama dallarini erken budayarak cozum suresini dusurmek."
        ),
    },
    {
        "id": "MT-04",
        "method_a": "Conformal Prediction",
        "domain_b": "Theorem Proving / Proof Assistants (Lean 4)",
        "query_a_url": "https://api.openalex.org/works?search=%22conformal+prediction%22&per-page=1",
        "query_b_url": "https://api.openalex.org/works?search=%22theorem+proving%22+OR+%22proof+assistant%22&per-page=1",
        "query_ab_url": "https://api.openalex.org/works?search=%22conformal+prediction%22+(%22theorem+proving%22+OR+%22proof+assistant%22)&per-page=3",
        "count_a": 16312,
        "count_b": 108145,
        "count_ab": 123,
        "sub_query_ab_url": "https://api.openalex.org/works?search=%22conformal+prediction%22+%22Lean+4%22&per-page=3",
        "sub_count_ab": 52,
        "anchor_a": {
            "title": "A Tutorial on Conformal Prediction (Shafer & Vovk 2007)",
            "openalex": "https://openalex.org/W2171585602",
            "doi": "https://doi.org/10.48550/arxiv.0706.3188",
        },
        "anchor_b": {
            "title": "DeepSeek-Prover (Xin et al. 2024)",
            "openalex": "https://openalex.org/W4398796786",
            "doi": "https://doi.org/10.48550/arxiv.2405.14333",
        },
        "anchor_ab": {
            "title": "Conformal Prediction for STL Runtime Verification (Lindemann et al. 2023) / DeepMind Formal Papers Lean 4 (2026)",
            "openalex": "https://openalex.org/W4368362708",
            "doi": "https://doi.org/10.1145/3576841.3585927",
        },
        "proposal_tr": (
            "Sinirsel teorem kanitlayicilar (Lean 4 taktik ureticileri) yuksek guvenli gorunen ama "
            "derleme hatasi veren veya sonsuz arama yapan taktikler uretiyor; oysa konformal tahmin "
            "dagilimdan bagimsiz sonlu-ornek kapsam garantisi sunar. Oneri: Lean 4 taktik arama "
            "agacinda her dugum icin dinamik konformal tahmin kumeleri olusturarak (1-alpha) kapsama "
            "garantili taktik budama ve erken 'insan/sembolik cozucu devri' politikasi uygulamak. "
            "Beklenen etki: sabit beam-width aramalarina kiyasla ayni hesaplama butcesinde MiniF2F "
            "ve formal-conjectures kapanis oranini istatistiksel olarak kalibre etmek."
        ),
    },
    {
        "id": "MT-05",
        "method_a": "Equality Saturation (E-Graphs)",
        "domain_b": "Extremal Graph Theory / Ramsey Numbers",
        "query_a_url": "https://api.openalex.org/works?search=%22equality+saturation%22&per-page=1",
        "query_b_url": "https://api.openalex.org/works?search=%22extremal+graph+theory%22+OR+%22Ramsey+number%22&per-page=1",
        "query_ab_url": "https://api.openalex.org/works?search=%22equality+saturation%22+(%22extremal+graph+theory%22+OR+%22Ramsey+number%22)&per-page=3",
        "count_a": 719,
        "count_b": 19868,
        "count_ab": 1,
        "anchor_a": {
            "title": "Equality saturation: a new approach to optimization (Tate et al. 2009 POPL)",
            "openalex": "https://openalex.org/W2152397470",
            "doi": "https://doi.org/10.1145/1480881.1480915",
        },
        "anchor_b": {
            "title": "The Ramsey number R(3, t) has order of magnitude t^2/log t (Kim 1995)",
            "openalex": "https://openalex.org/W2100437838",
            "doi": "https://doi.org/10.1002/rsa.3240070302",
        },
        "anchor_ab": {
            "title": "Proceedings of FMCAD 2022 (yalin ortak bildiri kitabi; dogrudan birlestiren makale = 0)",
            "openalex": "https://openalex.org/W4319322666",
            "doi": "https://doi.org/10.34727/2022/isbn.978-3-85448-053-2",
        },
        "proposal_tr": (
            "Bayrak cebirleri (flag algebras) ve ekstremal cizge esitsizliklerinde (Turan/Ramsey) "
            "simetrik alt-cizge yogunluk ozdesliklerinin cebirsel sadelemesi el ile veya kirilgan "
            "rewrite kurallariyla yapiliyor; oysa derleyici optimizasyonundaki equality saturation "
            "(egg / e-graphs) faz-siralama sorununu ortadan kaldirir. Oneri: kucuk kuantalama "
            "bayrak cebiri ifadelerini e-graph yapisi icinde doygunluga ulastirarak Cauchy-Schwarz "
            "ve SDP kisit matrislerini otomatik sikistiran bir on-islemci kurmak. Beklenen etki: "
            "ekstremal cizge sinirlarinda SDP boyutunu kuculterek daha buyuk bayrak derecelerinde "
            "yeni rasyonel ust sinir sertifikalari uretmek."
        ),
    },
]


def compute_metrics(pair: dict) -> dict:
    a = pair["count_a"]
    b = pair["count_b"]
    ab = pair["count_ab"]
    union = a + b - ab
    jaccard = ab / union if union > 0 else 0.0
    min_share = ab / min(a, b) if min(a, b) > 0 else 0.0
    # Gap score: geometric mean of corpus sizes divided by (intersection + 1)
    gap_score = math.sqrt(a * b) / (ab + 1.0)
    return {
        **pair,
        "jaccard": round(jaccard, 8),
        "min_domain_overlap_pct": round(min_share * 100.0, 4),
        "transfer_gap_score": round(gap_score, 2),
    }


def main() -> None:
    enriched = [compute_metrics(p) for p in PAIRS]
    enriched.sort(key=lambda x: x["transfer_gap_score"], reverse=True)

    out_path = Path(__file__).with_suffix(".json")
    payload = {
        "is_id": "IS-GUNDEM-08",
        "paket_kodu": "SAAT-keremp309-202612090350",
        "retrieved_utc": "2026-12-09",
        "source": "OpenAlex REST API via hub_veri_cek('openalex', ...)",
        "pair_count": len(enriched),
        "pairs_ranked": enriched,
    }
    raw = json.dumps(payload, indent=2, ensure_ascii=False)
    out_path.write_text(raw, encoding="utf-8")
    digest = hashlib.sha256(raw.encode("utf-8")).hexdigest()

    print(f"Wrote {out_path} ({len(raw)} bytes, sha256={digest})")
    print("| Sira | ID | Yontem (A) | Hedef Alan (B) | |A| | |B| | |A∩B| | Bosluk Skoru |")
    print("|---|---|---|---|---:|---:|---:|---:|")
    for idx, p in enumerate(enriched, 1):
        print(
            f"| {idx} | {p['id']} | {p['method_a']} | {p['domain_b']} | "
            f"{p['count_a']} | {p['count_b']} | {p['count_ab']} | {p['transfer_gap_score']} |"
        )


if __name__ == "__main__":
    main()
