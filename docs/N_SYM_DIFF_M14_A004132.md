# N_sym_diff(m) ve OEIS A004132 İlişkisi: m = 14 Kesin Değeri, Tanıklar ve Ters Eşitsizlik Analizi

- **Paket:** `STRAT-1E5A08489A` (`KONU-4-ONCU-ARGE-VITRIN`)
- **İlgili OEIS Dizisi:** [OEIS A004132](https://oeis.org/A004132) (Modular postage stamp problem; Graham & Sloane 1980, Haanpää 2004, Bajnok 2017)
- **İlgili Lean 4 Dosyası:** `formal/MirrorSymCyclicDiffM14AndReverseBound.lean`
- **Doğrulayıcı & Tanıklar:** `tools/mirror_sym_cyclic_diff_m14_search.py`, `data/n_sym_diff_m14_verified_witnesses.json`, `tests/test_mirror_sym_cyclic_diff_m14.py`

## 1. Tanımlar

Her $m \ge 2$ tam sayısı ve $N \ge 1$ modülü için:

1. **Yansıma-Simetrik Alt Küme:** $M \subseteq \mathbb{Z}_N$ kümesi, öyle bir $s \in \mathbb{Z}_N$ ötelemesi varsa ki her $x \in \mathbb{Z}_N$ için $x \in M \iff (s - x) \bmod N \in M$ sağlanıyorsa ($M = s - M$), **yansıma-simetrik** olarak adlandırılır.
   - Tek $N$ için tüm $s \in \mathbb{Z}_N$ ötelemeleri öteleme altında $s = 0$ durumuna denktir.
   - Çift $N$ için iki ayrık öteleme sınıfı vardır: çift $s$ (kanonik $s = 0$, sabit nokta sayısı $f \in \{0, 1, 2\}$) ve tek $s$ (kanonik $s = 1$, sabit noktasız, $m$ çift olmak zorundadır).
2. **Simetrik Döngüsel Fark Tabanı Maksimum Modülü ($N_{\text{sym\_diff}}(m)$):**
   $$N_{\text{sym\_diff}}(m) := \max \left\{ N \in \mathbb{Z}_{>0} : \exists M \subseteq \mathbb{Z}_N,\ |M| = m,\ \exists s \in \mathbb{Z}_N\ (M = s - M),\ M - M = \mathbb{Z}_N \right\}.$$
3. **Modüler 2-Toplam Tabanı Maksimum Modülü (OEIS [A004132](https://oeis.org/A004132)):**
   $$A004132(m) := \max \left\{ N \in \mathbb{Z}_{>0} : \exists M \subseteq \mathbb{Z}_N,\ |M| = m,\ M + M = \mathbb{Z}_N \right\}.$$
   *(Burada $M + M = \{(a + b) \bmod N : a, b \in M\}$, tekrarlı $a = b$ çiftleri dahildir.)*

## 2. İleri Yön Eşdeğerliği ve Evrensel Eşitsizlik

Her yansıma-simetrik $M = s - M \subseteq \mathbb{Z}_N$ için:
$$M - M = M - (s - M) = (M + M) - s \pmod N.$$
Dolayısıyla $M - M = \mathbb{Z}_N \iff M + M = \mathbb{Z}_N$ (`mirror_sym_diff_cover_iff_add_basis`, Lean 4.36.0'da genel olarak kanıtlı). Buradan:
1. **Evrensel İleri Eşitsizlik (`KANITLI`):** Tüm $m \ge 1$ için $N_{\text{sym\_diff}}(m) \le A004132(m)$.
2. **Eşlenik Çift Üst Sınırı (`KANITLI`):** $m = f + 2p$ ayrışımı ile $N_{\text{sym\_diff}}(m) \le \lfloor m^2/2 \rfloor + 1$. Özel olarak $m = 14$ için $N_{\text{sym\_diff}}(14) \le \lfloor 196/2 \rfloor + 1 = 99$.

## 3. OEIS A004132 ile Karşılaştırma ($m = 2 \dots 14$)

[OEIS A004132](https://oeis.org/A004132) mevcut kayıtları $m = 2 \dots 13$ terimlerini içerir (`a(14)` OEIS'te henüz yoktur):

| $m$ | $\lfloor m^2/2 \rfloor + 1$ | $N_{\text{sym\_diff}}(m)$ | OEIS A004132($m$) | Durum |
|---:|---:|---:|---:|---|
| 2 | 3 | 3 | 3 | Eşit (KANITLI) |
| 3 | 5 | 5 | 5 | Eşit (KANITLI) |
| 4 | 9 | 9 | 9 | Eşit (KANITLI) |
| 5 | 13 | 13 | 13 | Eşit (KANITLI) |
| 6 | 19 | 19 | 19 | Eşit (KANITLI) |
| 7 | 25 | 21 | 21 | Eşit (KANITLI) |
| 8 | 33 | 30 | 30 | Eşit (KANITLI) |
| 9 | 41 | 35 | 35 | Eşit (KANITLI) |
| 10 | 51 | 43 | 43 | Eşit (KANITLI) |
| 11 | 61 | 51 | 51 | Eşit (KANITLI) |
| 12 | 73 | 63 | 63 | Eşit (KANITLI) |
| 13 | 85 | 67 | 67 | Eşit (KANITLI) |
| **14** | **99** | **80** | **OEIS'te yok ($\ge 80$)** | **$N_{\text{sym\_diff}}(14) = 80$ KANITLI; $A004132(14) = 80$ ACIK** |

## 4. $m = 14$ Daraltılmış Arama, CP-SAT / Tabu ve Kesin Doğrulama

Arama uzayı, Lean 4'te `unit_mul_preserves_diff_basis` ile biçimsel olarak doğrulanan birim çarpımı ($\mathbb{Z}_N^\times$) yörünge indirgemesi kullanılarak kayıpsız daraltıldı: seçilen çiftlerin $\min \gcd(a, N) = g$ (ve $s=1$ için $\min \gcd(2a-1, N) = g$) değerine göre tek bir kanonik çapa çifti sabitlendi.

1. **Tabu Araması (`tools/mirror_sym_cyclic_diff_m14_search.py`):**
   - Yansıma-simetrik aramada $N = 70 \dots 77, 79, 80$ için geçerli tabanlar bulundu (`N=80` tanığı: `[10, 15, 23, 29, 30, 33, 39, 41, 47, 50, 51, 57, 65, 70]`).
   - Genel (simetrik olmayan) $M + M = \mathbb{Z}_N$ tabu aramasında $N = 81 \dots 86$ için tam örtme bulunamadı (en iyi örtmeler: `79/81`, `79/82`, `79/83`, `81/84`, `83/85`, `82/86`).
2. **Bağımsız OR-Tools CP-SAT Doğrulaması (gcd simetri kırması olmadan):**
   - $N = 80$, `s0_f0`: **OPTIMAL** (`0.56 s`), tanık `[3, 5, 10, 21, 29, 30, 33, 47, 50, 51, 59, 70, 75, 77]`.
   - $N = 80$, `s0_f2`: **OPTIMAL** (`0.47 s`), tanık `[0, 20, 21, 23, 25, 31, 33, 40, 47, 49, 55, 57, 59, 60]`.
   - $N = 82$, `s0_f2`: **INFEASIBLE** (`11.11 s`).
   - $N \ge 81$ `k = 7` çiftli dallarda CP-SAT 10-12 s içinde `UNKNOWN` kaldığı için kesin üst sınır C++17 bitmask taramasıyla tamamlandı.
3. **Kesin Üst Sınır Tarama ($N = 81 \dots 99$, tüm simetri sınıfları `s0_odd`, `s0_f0`, `s0_f2`, `s1`):**
   - **Budamalı C++17 `__uint128_t` çözücü:** `0.25 s`, tüm $N = 81 \dots 99$ için **SIFIR** çözüm; $N = 80$ için tanık `[1, 3, 9, 10, 25, 30, 33, 47, 50, 55, 70, 71, 77, 79]` (`0.003 s`).
   - **Budamasız (tam yaprak) C++17 doğrulayıcı:** $N = 81 \dots 99$ aralığında toplam **208,199,455** kanonik yörünge yaprağının tamamı `1.316 s` içinde tarandı; **SIFIR** çözüm bulundu.
   - Dolayısıyla **$N_{\text{sym\_diff}}(14) = 80$ KESİN KANITLI**dır ve $A004132(14) \ge 80$ **KANITLI**dır.

## 5. Ters Eşitsizlik Analizi ve Kanıt Durumu

1. **Kanıtlı Zayıf Ters Eşitsizlik (`KANITLI` — Lean 4.36.0):**
   Herhangi bir modüler 2-toplam tabanı $M \subseteq \mathbb{Z}_N$ ($|M| = m$, $M + M = \mathbb{Z}_N$) ve herhangi bir $s \in \mathbb{Z}_N$ için simetrizasyon $S_{N,s}(M) := M \cup (s - M)$ her zaman yansıma-simetriktir (`symmetrization_is_reflection_symmetric`) ve $S_{N,s}(M) - S_{N,s}(M) = \mathbb{Z}_N$ sağlar (`add_basis_implies_symmetrization_diff_basis`). Ayrıca $|S_{N,s}(M)| = 2m - |M \cap (s - M)| \le 2m$ (`symmetrize_list_length`). Buradan evrensel olarak:
   $$A004132(m) \le N_{\text{sym\_diff}}(2m) \quad \text{ve} \quad A004132(m) \le N_{\text{sym\_diff}}(2m - k),\quad k = \max_{s \in \mathbb{Z}_N} |M \cap (s - M)|.$$
2. **Tam Ters Eşitsizlik $A004132(m) \le N_{\text{sym\_diff}}(m)$ (`ACIK`):**
   - $m = 2 \dots 13$ için eşitlik sağlanmaktadır.
   - Ancak genel bir $M + M = \mathbb{Z}_N$ tabanını kardinaliteyi artırmadan ($|M'| \le |M|$) yansıma-simetrik bir $M'$ tabanına dönüştüren bir işlem (örneğin yeniden düzenleme veya enerji artışı) tam örtme koşulunu ($|M+M| = N$) genel olarak korumaz.
   - Ayrıca $m = 14$ için simetrik olmayan $N \ge 81$ arama uzayı $\binom{80}{13} \approx 3.4 \times 10^{14}$ büyüklüğündedir; tabu araması $N = 81 \dots 86$'da çözüm bulamasa da kesin dışlama (exact UNSAT) için büyük ölçekli Colab Pro/Ultra veya dağıtık SAT/branch-and-bound hesabı gereklidir.

## 6. Özet Karar Etiketleri

- **$N_{\text{sym\_diff}}(14) = 80$:** **KANITLI** (budamasız 208,199,455 yapraklı kesin tarama $N=81 \dots 99$ UNSAT + $N=80$ çoklu tanık + Lean 4.36.0 tanık doğrulaması).
- **$A004132(14) \ge 80$:** **KANITLI** (`mirror_sym_diff_cover_iff_add_basis` + `N=80` tanıkları).
- **$A004132(m) \le N_{\text{sym\_diff}}(2m)$:** **KANITLI** (Lean 4.36.0 pure-Init genel teorem `add_basis_implies_symmetrization_diff_basis`).
- **$A004132(m) \le N_{\text{sym\_diff}}(m)$ (tüm $m$) ve $A004132(14) = 80$ üst sınırı:** **ACIK**.
