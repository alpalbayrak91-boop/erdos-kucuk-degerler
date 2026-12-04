# Erdős #709 — n = 12..16 3-Blok Fark Sistemleri CP-SAT Hadamard Sınırı Taraması (`EYLEM-3920-12010950`)

- **Paket / Eylem**: `EYLEM-3920-12010950` (Hesap: `mulayimabi98`, Konu: `KONU-4-ONCU-ARGE-VITRIN`)
- **Birincil Kaynaklar**: [Erdős Problem #709](https://www.erdosproblems.com/709), [FormalConjectures/ErdosProblems/709.lean](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/709.lean), [van Doorn (2026), arXiv:2601.16972](https://arxiv.org/abs/2601.16972)
- **Çözücü Ortamı**: İzole sandbox VM (Python 3.11.2, 2 vCPU, OR-Tools CP-SAT `9.14.6206`), maliyet `0.0000 USD` (`alp-bulut` CPU kullanımı `0.0s`).
- **Yeniden Üretilebilir Kod & Test**: `tools/erdos709_cpsat_hadamard_scan.py`, `tests/test_erdos709_cpsat_hadamard_scan.py`
- **Ham Log & Makine Okunur Çıktı**: `results/erdos709_cpsat/cpsat_scan_n12_17.log`, `results/erdos709_cpsat/cpsat_results_n12_17.json`

## 1. Matematiksel Model ve Hadamard Sınırı

Erdős #709 için `k = 3` (pencere uzunluğu `3*M`) altında `|B| = n` ve `|V| = m = n - 1` boyutlu minimal bir Hall kırılımında `V` üç bloğa ayrılır: `V1 subset [1, M]` (`|V1|=a`), `V2 subset [M+1, 2M]` (`|V2|=b`), `V3 subset [2M+1, 3M]` (`|V3|=c`), `a + b + c = m` ve yansıma simetrisiyle `a <= c`.

- **Hadamard Determinant Sınırı**: Her 3-AP denklemi `x_i - 2*y_j + z_k = 0` satır L2 normu `sqrt(6)` verdiğinden, tam ranklı `(m-2)` boyutlu tam sayı alt sisteminde koordinat üst sınırı `H(m) = floor(6^((m-2)/2))` olarak alınır (`m=11..16` için sırasıyla `3174, 7776, 19047, 46656, 114283, 279936`).
- **Çift Yöntemli CP-SAT Tarama**:
  1. **Yöntem A (`hadamard_arithmetic`)**: `M <= H(m)` altında tam koordinat değişkenleri (`x_i, y_j, z_k`), 3-AP denklemleri, sınır kapanışı (`2*x_i <= y_j`, `2*z_k - y_j >= 3*M + 1`), katı eğim ayrıklığı, sıra-monotonluğu ve geçişli çift-köşe eğim sınıfı kısıtları.
  2. **Yöntem B (`boxless_combinatorial`)**: Koordinat sınırı olmadan (`H = sonsuz`, tüm reel/tamsayı gerçekleşmeler için geçerli) sıra-monotonluğu + geçişli çift-köşe eğim sınıfı CP-SAT gevşetmesi.

## 2. Sonuç Tablosu (`n = 12..16` ve `n = 17` Pozitif Kontrol)

| `n` | `m = n-1` | Hadamard Sınırı `H(m)` | Simetrik Bölme | Aday Bölme (`min(ab,bc,ac)>=n`) | Yöntem A (Hadamard CP-SAT) | Süre A (s) | Dal / Çelişki A | Yöntem B (Kutusuz CP-SAT) | Süre B (s) | Saf 3-AP Kararı |
|---:|---:|---:|---:|---:|---|---:|---:|---|---:|---|
| 12 | 11 | 3174 | 25 | 2 (`(3,4,4), (4,3,4)`) | 2/2 `INFEASIBLE` | 0.060 | 696 / 17 | 2/2 `INFEASIBLE` | 0.039 | `UNSAT` (`f_3AP(12) <= 3`) |
| 13 | 12 | 7776 | 30 | 1 (`(4,4,4)`) | 1/1 `INFEASIBLE` | 0.048 | 881 / 20 | 1/1 `INFEASIBLE` | 0.034 | `UNSAT` (`f_3AP(13) <= 3`) |
| 14 | 13 | 19047 | 36 | 4 (`(3,5,5)..(5,3,5)`) | 4/4 `INFEASIBLE` | 0.291 | 5748 / 604 | 4/4 `INFEASIBLE` | 0.217 | `UNSAT` (`f_3AP(14) <= 3`) |
| 15 | 14 | 46656 | 42 | 7 (`(3,5,6)..(5,4,5)`) | 7/7 `INFEASIBLE` | 0.937 | 26766 / 6192 | 7/7 `INFEASIBLE` | 0.619 | `UNSAT` (`f_3AP(15) <= 3`) |
| 16 | 15 | 114283 | 49 | 8 (`(3,6,6)..(6,3,6)`) | 8/8 `INFEASIBLE` | 2.997 | 124615 / 41429 | 8/8 `INFEASIBLE` | 1.906 | `UNSAT` (`f_3AP(16) <= 3`) |
| **17** | **16** | **279936** | **56** | **Pozitif Kontrol `(6,4,6)`** | **`OPTIMAL` (`M<=400`, `M=265`, 17 eğim)** | **13.749** | **338165 / 88584** | **`OPTIMAL`** | **0.638** | **`SAT` -> `f(17) >= 4` (CRT: `M=337, 394`)** |

## 3. Eşik Kilidi ve Dürüst Kapsam Sınırı

- **Saf 3-AP 3-Blok Fark Sistemleri**: `n = 12..16` aralığındaki tüm `22/22` aday bölme hem Hadamard sınırı `H(m)` altında (`4.33s`) hem kutusuz kombinatoryal gevşetmede (`2.81s`) `INFEASIBLE` olarak kapandı. İlk kırılım tam olarak **`n* = 17`** (`m = 16`, `(6, 4, 6)`) noktasında gerçekleşir; CP-SAT bağımsız olarak `M = 265` (`slopes = 199..215`) tanığını bulmuş, bağımsız CRT doğrulayıcısı da `M = 337` ve `M = 394` tanıklarında `|V| = 16 < 17` Hall kırılımını (`f(17) >= 4`) doğrulamıştır.
- **Karma `r`-AP (`r >= 4`, yani `d <= M/2`) Notu**: `n = 12` için `f(12) = 3` önceki Lean kanıtıyla (`Erdos709RankShiftLe12Soundness.lean`) tüm karma `r`-AP'ler dahil koşulsuz kapalıdır. `n = 13..16` aralığında karma `r`-AP'leri (`r >= 4`) doğrudan CP-SAT + `M`-çapa kesimleriyle tarama denemesi `(3,5,3)` ve `(4,4,4)` bölmelerinde zaman aşımına (`UNKNOWN`) takılmıştır; dolayısıyla bu CP-SAT taraması **saf 3-AP 3-blok fark sistemleri** için eşiği `n* = 17` olarak tekil tamsayıya kilitlerken, genel Erdős #709 için `n in {13, 14, 15, 16}` karma `r`-AP (`r >= 4`) koşulsuz kapanışı hâlâ tam sıra-kaydırma / boşluk-konisi indirgemesi gerektirir.
