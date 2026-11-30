# OEIS ikili kapı sonucu (30 Kasım 2026, 12:45 TRT)

Hakemler birbirinin çıktısını görmeden aynı istemi aldı: Gemini 4 Carbon (High) ve Gemini 4 Neon (High), AGY CLI üzerinden.
Ham çıktılar VM'de: `~/alplab-devir/elmas_danis_carbon_agy_20261130.txt`, `~/alplab-devir/elmas_danis_neon_agy_20261130.txt`.

| # | Dizi | Carbon | Neon | Kapı |
|---|---|---|---|---|
| 1 | #13 C(N) | RED | RED | RED (N≥13'te 1,3,4 periyodu) |
| 2 | #13 F(N) | ONAY | DUZELT | GEÇMEDİ: tanım b=c serbest (upstream 13.lean'de b≠c yok); klasik a<b<c sürümüyle karar verilmeli |
| 3 | #34 T(n) | ONAY | ONAY | GEÇTİ, n=1..12 (n=12: 25465910680, iki hakem aynı) |
| 4 | #34 Cmin(n) | DUZELT | ONAY | GEÇMEDİ: ofset a(0)=1 + n=14..15'e uzatma istendi |
| 5 | #34 Cmax(n) | DUZELT | ONAY | GEÇMEDİ: aynı |
| 6 | #52 \|AA\|>\|A+A\| | ONAY | DUZELT | GEÇMEDİ: baskın tümleyen, ikinci dalga |
| 7 | #52 \|A+A\|=\|AA\| | ONAY | ONAY | ŞARTLI: n=23 teriminde hakemler ayrıştı (Carbon 30817, Neon 23801). Bizim paralel C sayımı 23801 ve n=24 için 34218 verdi, yani Carbon'un n=23 terimi yanlış. Yalnız n=1..22 terimleri üç hesapta da aynı |
| 8 | #52 \|A+A\|>\|AA\| | ONAY | ONAY | ŞARTLI: n=23'te Carbon 9439, Neon 3768. Bizim sayım 3768 ve n=24 için 6981 verdi. Yalnız n=1..22 ortak |
| 9 | #73 Reed k=1 graf sayısı | ONAY | ONAY | GEÇTİ, n=1..8 (n=7: 986787, üç hesap aynı; n=8: 55179262, iki hakem aynı). Carbon'un n=9,10 terimleri tek kaynaklı |

Gönderim durumu: OEIS hesabı aynı anda en fazla 3 aktif taslağa izin veriyor. A400028, A400041 ve A400042 hâlâ taslak
ve Erdős #934 sırada önde. Yer açılınca öncelik #934, ardından #9, #3, #8, #7 (#7 ve #8 Carbon'un n=23'ü yeniden doğrulamasından sonra).
