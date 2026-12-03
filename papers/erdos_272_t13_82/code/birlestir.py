#!/usr/bin/env python3
"""Tum oturum/parca kok gunluklerini birlestirir ve denetlenebilir dokum uretir. ONERI [Claude, 2026-12-02].
Kullanim: python3 birlestir.py n13_ns_N13_T82   (cikti/*/kok_<ad>*.jsonl ve cikti/*/cikti/work/<ad>*.log okunur)
Denetim: tek orderhash; kok kumesi = HEADER'daki kanonik_kok sayisi (eksik/fazla kok yok); her kok tek sonuc.
Cikti: dokum_<ad>.txt ('idx maske aday dugum sonuc' sirali) + sha256 + ozet JSON."""
import glob, hashlib, json, re, sys, pathlib
ad = sys.argv[1]; kok = pathlib.Path(__file__).resolve().parent
satirlar = []
for f in sorted(glob.glob(str(kok / "cikti" / "*" / f"kok_{ad}*.jsonl"))):
    for ln in open(f):
        try: satirlar.append(json.loads(ln)["satir"])
        except Exception: pass
for f in sorted(glob.glob(str(kok / "cikti" / "*" / "cikti" / "work" / f"{ad}*.log"))):
    satirlar += open(f).read().splitlines()
hashes, kanonik, d, celiski, tanik = set(), set(), {}, [], []
for s in satirlar:
    if s.startswith("HEADER"):
        hashes.add(re.search(r"orderhash=(\w+)", s)[1]); kanonik.add(int(re.search(r"kanonik_kok=(\d+)", s)[1]))
    m = re.match(r"ROOT idx=(\d+) mask=(\d+) cand=(\d+) nodes=(\d+) res=(\w+) sec=([\d.]+)", s)
    if m:
        k = int(m[1]); v = (int(m[2]), int(m[3]), int(m[4]), m[5], float(m[6]))
        if k in d and d[k][3] != v[3]: celiski.append(k)
        if k not in d or v[2] > d[k][2]: d[k] = v
    if s.startswith("WITNESS"): tanik.append(s)
dok = [f"{k} {v[0]} {v[1]} {v[2]} {v[3]}" for k, v in sorted(d.items())]
txt = "\n".join(dok) + "\n"
h = hashlib.sha256(txt.encode()).hexdigest()
(kok / f"dokum_{ad}.txt").write_text(txt)
beklenen = next(iter(kanonik)) if len(kanonik) == 1 else None
oz = {"ad": ad, "orderhash": sorted(hashes), "kanonik_kok_beklenen": beklenen, "kok_sayisi": len(d),
      "tamam": beklenen == len(d) and len(hashes) == 1, "UNSAT": sum(v[3] == "UNSAT" for v in d.values()),
      "SAT": sum(v[3] == "SAT" for v in d.values()), "celiski": celiski, "toplam_dugum": sum(v[2] for v in d.values()),
      "kok_sure_toplam_s": round(sum(v[4] for v in d.values()), 1), "en_uzun_kok_s": max((v[4] for v in d.values()), default=0),
      "sha256_dokum": h, "tanik": tanik[:3]}
print(json.dumps(oz, ensure_ascii=False))
(kok / f"dokum_{ad}.sha256").write_text(f"{h}  dokum_{ad}.txt\n")
