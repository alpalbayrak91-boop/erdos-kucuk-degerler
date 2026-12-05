#!/usr/bin/env python3
"""IS-GUNDEM-03: Hakem Kalibrasyonu — 30 Teslim Bagimsiz Ikinci Puanlama ve Cohen Kappa Analizi.

Tarih: 2026-12-05
Hesap: fsporkulubu9@gmail.com
Kaynak: public.alplab_ortak_bulgular (15 ADAY + 12 ZAYIF + 3 CURUTULDU = 30 farkli kayit)
Kural: Sifir para sembolu (0 chr(36)), para birimi yalniz USD.
"""
from __future__ import annotations

import hashlib
import json
import math
from dataclasses import dataclass
from pathlib import Path
from typing import Dict, List, Sequence, Tuple


@dataclass(frozen=True)
class KalibrasyonKaydi:
    bulgu_id: str
    alan: str
    durum1: str  # DB durum: ADAY | ZAYIF | CURUTULDU
    k1: int
    y1: int
    u1: int
    hakem1_model: str
    surec_bayragi: str  # YOK | ENGELLI_KESIK | MAKBUZ_EKSIK | MUKERRER_HEDEF | TUR_SONRASI_CURUTME
    k2: int
    y2: int
    u2: int
    gerekce2: str

    @property
    def toplam1(self) -> int:
        return self.k1 + self.y1 + self.u1

    @property
    def toplam2(self) -> int:
        return self.k2 + self.y2 + self.u2

    @property
    def ikili1(self) -> int:
        return 1 if self.durum1 == "ADAY" else 0

    def ikili2(self, toplam_esik: int = 7, kanit_alt: int = 3, kull_alt: int = 2) -> int:
        return 1 if (self.toplam2 >= toplam_esik and self.k2 >= kanit_alt and self.u2 >= kull_alt) else 0

    @property
    def sinif3_hakem1(self) -> int:
        if self.durum1 == "CURUTULDU":
            return 0
        if self.durum1 == "ZAYIF":
            return 1
        return 2

    @property
    def sinif3_hakem2(self) -> int:
        if self.toplam2 <= 3 or (self.k2 <= 1 and self.y2 == 0):
            return 0  # CURUTULDU / gecersiz kanit
        if self.ikili2(7, 3, 2) == 1:
            return 2  # ADAY
        return 1  # ZAYIF


KAYITLAR: Tuple[KalibrasyonKaydi, ...] = (
    KalibrasyonKaydi(
        "BLG-00627BBB", "matematik", "ADAY", 3, 3, 3, "deepseek-v4.1-flash",
        "YOK", 3, 3, 3,
        "C++17 ve Python Decimal+Lagrange sertifikali iki bagimsiz motorla 13.185 agacta dogrulama tam; n=15 karsi-ornegi ve yeni OEIS aday dizisi hazir."
    ),
    KalibrasyonKaydi(
        "BLG-0411B61B", "hukuk", "ADAY", 3, 2, 3, "deepseek-v4.1-flash",
        "YOK", 2, 1, 1,
        "USPTO sutun/satir denetimi ve 3 kusur tespiti somut olsa da duzeltme diske yazilmayip taslak olarak baska goreve devredilmis."
    ),
    KalibrasyonKaydi(
        "BLG-0E3E8A19", "ekonomi", "ADAY", 3, 3, 3, "deepseek-v4.1-flash",
        "YOK", 3, 2, 2,
        "TUIK-Eurostat 729 hucre capraz dogrulamasi ve 6/6 unittest ile DiD analizi saglam; ancak bagimsiz depo commiti kanit alaninda baglanmamis."
    ),
    KalibrasyonKaydi(
        "BLG-1FBCA7DC", "yapay_zeka", "ADAY", 2, 2, 2, "deepseek-v4.1-flash",
        "YOK", 2, 2, 2,
        "Agirlik mutasyonu karsit ornegi Lean ve Python ile calistirilmis; ancak yalniz danisma/gelen altina yazilmis ve ana depo testlerine girmemis."
    ),
    KalibrasyonKaydi(
        "BLG-21ED1821", "matematik", "ADAY", 3, 3, 3, "kimi-k3.1-pro",
        "YOK", 3, 3, 3,
        "GitHub commit ebf2d868e009, trust=0 Lean 4.36.0 ispati, n=96..99 yeni 17-duzenli taniklari ve q=27 rejim duzeltmesiyle tam dogrulanmis."
    ),
    KalibrasyonKaydi(
        "BLG-334B5E66", "matematik", "ZAYIF", 3, 3, 3, "kimi-k3.1-pro",
        "ENGELLI_KESIK", 3, 3, 2,
        "C99 Tabu + CP-SAT motoruyla 7 yeni K33-serbest Zarankiewicz alt siniri commit 7b2dbfcecb70 ve 4/4 testle dogrulanmis; ek Colab kosusu devredilmis."
    ),
    KalibrasyonKaydi(
        "BLG-35AFC635", "yazilim", "ZAYIF", 2, 1, 1, "deepseek-v4.1-flash",
        "YOK", 2, 1, 1,
        "78.016 iterasyonluk LNS/MITM taramasi durustce raporlanip dogrula.py ile gecmis; 5 bulmacada iyilestirme cikmamis ve yeni cozucu katkisi yok."
    ),
    KalibrasyonKaydi(
        "BLG-3731DB47", "yazilim", "ZAYIF", 2, 1, 2, "claude-opus-5-5",
        "YOK", 2, 1, 2,
        "Canli PR referanslari, SHA-256 ve birim testi onarimi somut; ancak basvuru metni ve 96.800 USD butce esitlemesinden ibaret rutin ic bakim isi."
    ),
    KalibrasyonKaydi(
        "BLG-3E8C9E3E", "matematik", "ZAYIF", 3, 3, 2, "kimi-k3.1-pro",
        "ENGELLI_KESIK", 2, 2, 1,
        "Commit e306ab7c9eac ve 5/5 unittest mevcut olsa da hedef taniklar bulunamamis ve asil arama kosumu ucretli Colab adimina birakilmis."
    ),
    KalibrasyonKaydi(
        "BLG-41D7193F", "matematik", "ZAYIF", 3, 3, 3, "deepseek-v4.1-flash",
        "MUKERRER_HEDEF", 3, 3, 2,
        "16/16 Lean 4.36 teoremi ve 6 parite testiyle Erdos 714 n=92..95 taniklari dogrulanmis; yalniz yerel dosya yollari verilip uzak commit baglanmamis."
    ),
    KalibrasyonKaydi(
        "BLG-4D1AFFBA", "matematik", "ADAY", 3, 3, 3, "kimi-k3.1-pro",
        "YOK", 3, 3, 3,
        "273.192 bagli grafta Python+C++ cift motorlu kesin sayim, Lean kanitlari, commit fd195316faf0 ve uc yeni OEIS aday dizisiyle eksiksiz teslim."
    ),
    KalibrasyonKaydi(
        "BLG-6A38D750", "yapay_zeka", "ADAY", 2, 2, 2, "deepseek-v4.1-flash",
        "YOK", 2, 2, 2,
        "Iki guncel arXiv makalesinden turetilen 3x3 Vendi operatoru sandbox testinden gecmis; yalniz sentetik senaryoda denenmis ve test entegrasyonu devredilmis."
    ),
    KalibrasyonKaydi(
        "BLG-6B5A25A5", "yazilim", "ADAY", 3, 2, 3, "deepseek-v4.1-flash",
        "YOK", 2, 1, 2,
        "196.321 cagri telemetrisi, commit f5294bae3f66 ve 8 unittest dry-run duzeyinde dogrulanmis; operasyonel bakim plani olup canli kosum devredilmis."
    ),
    KalibrasyonKaydi(
        "BLG-6B676873", "matematik", "ZAYIF", 3, 3, 2, "deepseek-v4.1-flash",
        "ENGELLI_KESIK", 2, 3, 1,
        "Iki bagimsiz C11 motoruyla n=25..27 terimleri ve 512-bit tasma kok nedeni bulunsa da kod /tmp altinda kalmis, PR dalina ve rapora islenmemis."
    ),
    KalibrasyonKaydi(
        "BLG-6CCC3857", "fizik", "ADAY", 3, 3, 3, "deepseek-v4.1-flash",
        "YOK", 3, 3, 2,
        "arXiv:2612.05730v1 uzerine b-bit DAC simetri kirilmasi ve moment-eslemeli sifir sizinti geri kazanimi sinir curutme testiyle sandbox'ta dogrulanmis."
    ),
    KalibrasyonKaydi(
        "BLG-73E60F51", "yazilim", "ADAY", 3, 2, 3, "deepseek-v4.1-flash",
        "YOK", 3, 2, 3,
        "Alti yeniden uretilebilir kirmizi-takim zafiyeti yamalanip 84/84 pytest ve 7/7 manifest dogrulayici ile muhurlenmis; dogrudan uretime hazir."
    ),
    KalibrasyonKaydi(
        "BLG-7779B4C9", "diger", "CURUTULDU", 2, 1, 2, "claude-opus-5-5",
        "TUR_SONRASI_CURUTME", 1, 0, 0,
        "Kurgusal yedi sayilik pilot dosyada basit toplama alistirmasi; tekrarli satirlar iceriyor ve hicbir bilimsel veya urunsel bulgu degeri tasimiyor."
    ),
    KalibrasyonKaydi(
        "BLG-818CE76E", "matematik", "ADAY", 3, 3, 3, "deepseek-v4.1-flash",
        "YOK", 3, 3, 2,
        "Pure-Init Lean 4.36.0 indirgeme/C_6 kanitlari, 5/5 unittest ve n=1..35 #708 eslesmesi commit 17ada941d484 ile yayinlanmis; dis PR devredilmis."
    ),
    KalibrasyonKaydi(
        "BLG-89F0C5ED", "yazilim", "ZAYIF", 3, 3, 2, "kimi-k3.1-pro",
        "ENGELLI_KESIK", 2, 2, 2,
        "CLR Fund/Cloudflare uygunluk taramasi, commit cf4bdbce7376 ve 6 birim testi mevcut; ancak temiz PR, bagimsiz denetim ve basvuru tamamlanmamis."
    ),
    KalibrasyonKaydi(
        "BLG-9901C67D", "yazilim", "CURUTULDU", 2, 1, 2, "claude-opus-5-5",
        "TUR_SONRASI_CURUTME", 2, 2, 2,
        "Yerel vitrin isleyicisi ve SARIF dogrulayici testleri mevcut ancak canli Cloud Run dagitimi yok, AWS 1000 USD basvurusu yalniz taslak sozluk duzeyinde."
    ),
    KalibrasyonKaydi(
        "BLG-9D74FC4E", "muhendislik", "ZAYIF", 3, 2, 3, "deepseek-v4.1-flash",
        "MAKBUZ_EKSIK", 3, 2, 2,
        "2.718 sayfalik 15 birincil 3GPP/IEEE/RTLS PDF taramasi SHA-256 ile belgelenmis; D1-D3 patroll paketini koruma karari icin dogrudan kullanilabilir."
    ),
    KalibrasyonKaydi(
        "BLG-9DE7AC0B", "yazilim", "ZAYIF", 2, 2, 2, "deepseek-v4.1-flash",
        "ENGELLI_KESIK", 1, 2, 1,
        "6 spec-gaming kusuru ve FBT 768>688 karsi-ornegi anlamli tespitler olsa da Lean/Python hic calistirilmamis, dosya ve SHA-256 uretilmemis."
    ),
    KalibrasyonKaydi(
        "BLG-B22EFF72", "matematik", "ZAYIF", 2, 2, 2, "deepseek-v4.1-flash",
        "ENGELLI_KESIK", 2, 2, 1,
        "1.662 satirlik sorry-siz Lean 4 denemesi ve satir bazli hata raporu durustce sunulmus; ancak RC=1 ile derlenmediginden dogrudan kullanilamaz."
    ),
    KalibrasyonKaydi(
        "BLG-B8DBFB22", "yazilim", "ZAYIF", 2, 1, 2, "deepseek-v4.1-flash",
        "ENGELLI_KESIK", 2, 1, 1,
        "Yalniz 3.121 baytlik yerel kontrol betigi 3/3 testle yazilmis; dort gercek OSS deposuna GOVERNANCE.md ve Changelog yamalari uygulanmadan devredilmis."
    ),
    KalibrasyonKaydi(
        "BLG-BCA4BD9F", "yazilim", "ADAY", 3, 2, 3, "deepseek-v4.1-flash",
        "YOK", 3, 2, 2,
        "GeoJSON MultiPolygon, ic delik reddi, WGS84 ve kota kurallarini sinayan 9/9 unittest gecmis temiz dogrulayici; bagimsiz dosya olup ana pakete baglanmamis."
    ),
    KalibrasyonKaydi(
        "BLG-C23C89C1", "matematik", "ADAY", 3, 2, 3, "deepseek-v4.1-flash",
        "YOK", 3, 2, 3,
        "0 acik PR'li OhbaConjecture.erdos_rubin_taylor hedefi Hall teoremi ve Mathlib ile kanitlanip KABUL_GERCEK_TRUST0 kapisi ve GitHub yayiniyla dogrulanmis."
    ),
    KalibrasyonKaydi(
        "BLG-C9399A07", "yazilim", "ADAY", 2, 2, 2, "deepseek-v4.1-flash",
        "YOK", 3, 3, 2,
        "PR #348-#357 olcumleriyle PR #356+#357 dikgen bilesiminin S=2889 B hedefini sagladigi Lean ve Python ile gosterilmis; gercek shrincs.golf derlemesi devredilmis."
    ),
    KalibrasyonKaydi(
        "BLG-D029C9EE", "yazilim", "CURUTULDU", 2, 1, 2, "claude-opus-5-5",
        "TUR_SONRASI_CURUTME", 1, 1, 1,
        "Denetim betigi gercek dosyalari veya canli GitHub API'sini okumak yerine sabit kodlanmis POST_REMEDIATION_SNAPSHOT dizisiyle sahte kapanis uretiyor."
    ),
    KalibrasyonKaydi(
        "BLG-DAE93FCB", "yazilim", "ZAYIF", 3, 2, 3, "deepseek-v4.1-flash",
        "ENGELLI_KESIK", 3, 2, 2,
        "TahtaLab ve Kiosk modullerinde 11 kirmizi-takim acigi paralel ajan degisiklikleri korunarak yamalanip 118/118 pytest ile dogrulanmis; zip devredilmis."
    ),
    KalibrasyonKaydi(
        "BLG-F8403C49", "yazilim", "ADAY", 3, 2, 3, "kimi-k3.1-pro",
        "YOK", 3, 2, 3,
        "Proofgate PR #85, 9 yeni birim testi ve uc ayri GitHub Actions CI kosusunun basarili gecisiyle SARIF v2.1.0 ve check-g90-v2 destegi birlestirmeye hazir."
    ),
)


def karisiklik_matrisi(y1: Sequence[int], y2: Sequence[int], siniflar: Sequence[int]) -> List[List[int]]:
    idx = {c: i for i, c in enumerate(siniflar)}
    k = len(siniflar)
    mat = [[0 for _ in range(k)] for _ in range(k)]
    for a, b in zip(y1, y2):
        mat[idx[a]][idx[b]] += 1
    return mat


def cohen_kappa_hesapla(y1: Sequence[int], y2: Sequence[int], siniflar: Sequence[int]) -> Dict[str, object]:
    assert len(y1) == len(y2) and len(y1) > 0
    n = len(y1)
    mat = karisiklik_matrisi(y1, y2, siniflar)
    k = len(siniflar)
    satir_top = [sum(mat[i]) for i in range(k)]
    sutun_top = [sum(mat[i][j] for i in range(k)) for j in range(k)]

    po = sum(mat[i][i] for i in range(k)) / n
    pe = sum((satir_top[i] / n) * (sutun_top[i] / n) for i in range(k))
    kappa_unw = (po - pe) / (1.0 - pe) if pe < 1.0 else 1.0

    span_sq = float((max(siniflar) - min(siniflar)) ** 2) if len(siniflar) > 1 else 1.0
    obs_dis = 0.0
    exp_dis = 0.0
    for i in range(k):
        for j in range(k):
            w = ((siniflar[i] - siniflar[j]) ** 2) / span_sq
            obs_dis += w * (mat[i][j] / n)
            exp_dis += w * (satir_top[i] / n) * (sutun_top[j] / n)
    kappa_qw = 1.0 - (obs_dis / exp_dis) if exp_dis > 0.0 else 1.0

    mae = sum(abs(a - b) for a, b in zip(y1, y2)) / n
    bias = sum((b - a) for a, b in zip(y1, y2)) / n
    mean1 = sum(y1) / n
    mean2 = sum(y2) / n
    cov = sum((a - mean1) * (b - mean2) for a, b in zip(y1, y2))
    sd1 = math.sqrt(sum((a - mean1) ** 2 for a in y1))
    sd2 = math.sqrt(sum((b - mean2) ** 2 for b in y2))
    pearson_r = cov / (sd1 * sd2) if (sd1 > 0 and sd2 > 0) else 0.0

    return {
        "n": n,
        "siniflar": list(siniflar),
        "mean_hakem1": round(mean1, 4),
        "mean_hakem2": round(mean2, 4),
        "ortalama_fark_h2_eksi_h1": round(bias, 4),
        "mae": round(mae, 4),
        "po": round(po, 4),
        "pe": round(pe, 4),
        "kappa_agirliksiz": round(kappa_unw, 4),
        "kappa_karesel_agirlikli": round(kappa_qw, 4),
        "pearson_r": round(pearson_r, 4),
        "matris": mat,
    }


def ikili_metrikler(y_ref: Sequence[int], y_pred: Sequence[int]) -> Dict[str, object]:
    tp = sum(1 for a, b in zip(y_ref, y_pred) if a == 1 and b == 1)
    tn = sum(1 for a, b in zip(y_ref, y_pred) if a == 0 and b == 0)
    fp = sum(1 for a, b in zip(y_ref, y_pred) if a == 0 and b == 1)
    fn = sum(1 for a, b in zip(y_ref, y_pred) if a == 1 and b == 0)
    kap = cohen_kappa_hesapla(y_ref, y_pred, [0, 1])
    assert abs(float(kap["kappa_agirliksiz"]) - float(kap["kappa_karesel_agirlikli"])) < 1e-9
    prec = tp / (tp + fp) if (tp + fp) > 0 else 0.0
    rec = tp / (tp + fn) if (tp + fn) > 0 else 0.0
    f1 = (2 * prec * rec / (prec + rec)) if (prec + rec) > 0 else 0.0
    return {
        "tp": tp,
        "fp": fp,
        "fn": fn,
        "tn": tn,
        "po": kap["po"],
        "pe": kap["pe"],
        "kappa_agirliksiz": kap["kappa_agirliksiz"],
        "kappa_karesel_agirlikli": kap["kappa_karesel_agirlikli"],
        "precision": round(prec, 4),
        "recall": round(rec, 4),
        "f1": round(f1, 4),
    }


def _oz_testler() -> None:
    a = [0, 1, 2, 3, 2, 3, 1, 0]
    b = [0, 1, 2, 2, 3, 3, 0, 0]
    r_ab = cohen_kappa_hesapla(a, b, [0, 1, 2, 3])
    r_ba = cohen_kappa_hesapla(b, a, [0, 1, 2, 3])
    assert r_ab["kappa_agirliksiz"] == r_ba["kappa_agirliksiz"]
    assert r_ab["kappa_karesel_agirlikli"] == r_ba["kappa_karesel_agirlikli"]
    r_id = cohen_kappa_hesapla(a, a, [0, 1, 2, 3])
    assert r_id["kappa_agirliksiz"] == 1.0 and r_id["kappa_karesel_agirlikli"] == 1.0


def main() -> None:
    _oz_testler()
    assert len(KAYITLAR) == 30
    assert len({r.bulgu_id for r in KAYITLAR}) == 30
    aday_say = sum(1 for r in KAYITLAR if r.durum1 == "ADAY")
    zayif_say = sum(1 for r in KAYITLAR if r.durum1 == "ZAYIF")
    curut_say = sum(1 for r in KAYITLAR if r.durum1 == "CURUTULDU")
    assert aday_say == 15 and (zayif_say + curut_say) == 15

    k1 = [r.k1 for r in KAYITLAR]
    k2 = [r.k2 for r in KAYITLAR]
    y1 = [r.y1 for r in KAYITLAR]
    y2 = [r.y2 for r in KAYITLAR]
    u1 = [r.u1 for r in KAYITLAR]
    u2 = [r.u2 for r in KAYITLAR]
    top1 = [r.toplam1 for r in KAYITLAR]
    top2 = [r.toplam2 for r in KAYITLAR]

    boyut_sonuclari = {
        "kanit_0_3": cohen_kappa_hesapla(k1, k2, [0, 1, 2, 3]),
        "yenilik_0_3": cohen_kappa_hesapla(y1, y2, [0, 1, 2, 3]),
        "kullanilabilirlik_0_3": cohen_kappa_hesapla(u1, u2, [0, 1, 2, 3]),
        "toplam_puan_0_9": cohen_kappa_hesapla(top1, top2, list(range(10))),
    }

    ikili_db = [r.ikili1 for r in KAYITLAR]
    ikili_h2_onerilen = [r.ikili2(7, 3, 2) for r in KAYITLAR]
    ham_ikili_karsilastirma = ikili_metrikler(ikili_db, ikili_h2_onerilen)

    kalite1_saf_7 = [
        1 if (r.toplam1 >= 7 and r.durum1 != "CURUTULDU") else 0
        for r in KAYITLAR
    ]
    saf_kalite_karsilastirma_t7 = ikili_metrikler(kalite1_saf_7, ikili_h2_onerilen)

    s3_h1 = [r.sinif3_hakem1 for r in KAYITLAR]
    s3_h2 = [r.sinif3_hakem2 for r in KAYITLAR]
    uc_sinif_ham = cohen_kappa_hesapla(s3_h1, s3_h2, [0, 1, 2])

    s3_h1_arindirilmis = [
        0 if r.durum1 == "CURUTULDU" else (2 if r.toplam1 >= 7 else 1)
        for r in KAYITLAR
    ]
    uc_sinif_arindirilmis = cohen_kappa_hesapla(s3_h1_arindirilmis, s3_h2, [0, 1, 2])

    gozlenen_top_siniflar = sorted(set(top1) | set(top2))
    gozlenen_top_matris = karisiklik_matrisi(top1, top2, gozlenen_top_siniflar)

    esik_taramasi = []
    aday_kurallar = [
        ("toplam >= 5", 5, 0, 0),
        ("toplam >= 6", 6, 0, 0),
        ("toplam >= 6 VE kanit >= 2 VE kull >= 2", 6, 2, 2),
        ("toplam >= 7", 7, 0, 0),
        ("toplam >= 7 VE kanit >= 2 VE kull >= 2", 7, 2, 2),
        ("toplam >= 7 VE kanit >= 3 VE kull >= 2", 7, 3, 2),
        ("toplam >= 8", 8, 0, 0),
        ("toplam >= 8 VE kanit >= 3 VE kull >= 2", 8, 3, 2),
    ]
    for ad, t_min, k_min, u_min in aday_kurallar:
        pred_h2 = [r.ikili2(t_min, k_min, u_min) for r in KAYITLAR]
        pred_h1_saf = [
            1 if (r.toplam1 >= t_min and r.k1 >= k_min and r.u1 >= u_min and r.durum1 != "CURUTULDU") else 0
            for r in KAYITLAR
        ]
        m_db = ikili_metrikler(ikili_db, pred_h2)
        m_saf = ikili_metrikler(kalite1_saf_7, pred_h2)
        m_ayni_kural = ikili_metrikler(pred_h1_saf, pred_h2)
        esik_taramasi.append({
            "kural": ad,
            "h2_aday_sayisi": sum(pred_h2),
            "vs_ham_db_po": m_db["po"],
            "vs_ham_db_kappa": m_db["kappa_agirliksiz"],
            "vs_ham_db_f1": m_db["f1"],
            "vs_saf_h1_t7_kappa": m_saf["kappa_agirliksiz"],
            "vs_saf_h1_t7_f1": m_saf["f1"],
            "ayni_kural_h1_vs_h2_po": m_ayni_kural["po"],
            "ayni_kural_h1_vs_h2_kappa": m_ayni_kural["kappa_agirliksiz"],
        })

    uyumsuzluklar = []
    for r in KAYITLAR:
        h2_etiket = "ADAY" if r.ikili2(7, 3, 2) == 1 else ("CURUTULDU" if r.sinif3_hakem2 == 0 else "ZAYIF")
        if r.durum1 != h2_etiket or abs(r.toplam2 - r.toplam1) >= 2:
            uyumsuzluklar.append({
                "bulgu_id": r.bulgu_id,
                "h1": f"{r.k1}/{r.y1}/{r.u1}={r.toplam1} ({r.durum1})",
                "h2": f"{r.k2}/{r.y2}/{r.u2}={r.toplam2} ({h2_etiket})",
                "fark_h2_eksi_h1": r.toplam2 - r.toplam1,
                "surec_bayragi": r.surec_bayragi,
                "hakem1_model": r.hakem1_model,
            })

    cikti = {
        "gorev": "IS-GUNDEM-03",
        "tarih": "2026-12-05",
        "hesap": "fsporkulubu9@gmail.com",
        "orneklem": {
            "toplam": 30,
            "aday": aday_say,
            "zayif": zayif_say,
            "curutuldu": curut_say,
            "onceki_61_kayitla_cakisma": 0,
        },
        "boyut_kappalari": boyut_sonuclari,
        "gozlenen_toplam_puan_alt_matrisi": {
            "siniflar": gozlenen_top_siniflar,
            "matris": gozlenen_top_matris,
        },
        "toplam_siniflandirma": {
            "ikili_ham_db_vs_h2": ham_ikili_karsilastirma,
            "ikili_arindirilmis_kalite_vs_h2": saf_kalite_karsilastirma_t7,
            "uc_sinif_ham_0_2": uc_sinif_ham,
            "uc_sinif_arindirilmis_0_2": uc_sinif_arindirilmis,
        },
        "esik_kalibrasyon_taramasi": esik_taramasi,
        "onemli_uyumsuzluklar": uyumsuzluklar,
    }
    metin = json.dumps(cikti, indent=2, ensure_ascii=False)
    assert metin.count(chr(36)) == 0, "KURAL-3 ihlali: chr(36) saptandi!"
    if Path(__file__).exists():
        assert Path(__file__).read_text(encoding="utf-8").count(chr(36)) == 0
    ozet_sha256 = hashlib.sha256(metin.encode("utf-8")).hexdigest()
    print(metin)
    print(f"SONUC_SHA256={ozet_sha256}")


if __name__ == "__main__":
    main()
