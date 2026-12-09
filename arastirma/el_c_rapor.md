# Erdős #272 — EL-c ve Tek-Nokta `(*)` Eşitsizliği: Karşı-Örnek Denetimi, Adversarial Arama ve Lean 4 Yapısal İndirgemeler

- **Paket:** `EYLEM-74999-12041950` (`KONU-4-ONCU-ARGE-VITRIN`, hesap: `hortazork`)
- **Tarih:** 2026-12-09
- **Maliyet:** `0.0000 USD`
- **Doğrulayıcı kod:** `arastirma/el_c_adversarial.py` (4/4 `unittest` PASS)
- **Lean 4 modülü:** `lean/el_c_uc_nokta.lean` (Saf-Init Lean 4, `exit_code=0`, 7/7 genel-$N$ teorem, `sorryAx` yok, `decide` yok)

## 1. Ana Hüküm: Koşulsuz EL-c ve Koşulsuz `(*)` YANLIŞTIR; EL-large Hâlâ Açıktır

Hedef eşitsizlik (`G4_fable_20261204-1734.md` §1 `(*)`):
$$a_c(z) + e_c(z) \le c_\cup(c) + [z \in P_c] + \kappa_c(z) \quad \Longleftrightarrow \quad b_c(z) \le N - 1$$
burada $c = \arg\max_x \deg(x)$ maksimum dereceli nokta, $z \in \{1, N\} \setminus \{c\}$ bir uç nokta, $P_c = \bigcap_{c \notin A} A$, $c_\cup(c) = N - 1 - |P_c|$ ve $\kappa_c(z) = \#\{v \in P_c \setminus \{z\} : \{c, v, z\} \notin F\}$.

Önceki filo bulguları (`e272/teslim/G4_fable_20261204-1734.md` §6b ve `e272/kod/uc/RAPOR_arama.md`) ile bu turda çalıştırılan bağımsız `arastirma/el_c_adversarial.py` denetiminin ortak sonucu şudur:

1. **Koşulsuz `(*)` eşitsizliği $N = 10$'da ÇÖKER (yeni ayrım tanığı):**
   - `FOUND_N10_STAR_VIOLATOR` ($N = 10$, $|F| = 31$, $B(10) = 48$): tam $2^{10}$ taramayla yasal, içerme-maksimal, yıldızsız ve çarpık (`[3,6,9,10]` AP değil).
   - Uç kayıpları $L_1 = 8 \le 9$ ve $L_{10} = 15$ olup **EL-c ($\min(L_1, L_{10}) \le 9$) TUTAR**, buna karşın tek maksimum dereceli nokta $c = 10$ ($\deg = 24$, $P_{10} = \{1, 3, 5\}$, $c_\cup = 6$) için tek kullanılabilir uç $z = 1$'de:
     $$a_{10}(1) = 7, \quad e_{10}(1) = 1, \quad [1 \in P_{10}] = 1, \quad \kappa_{10}(1) = 0 \implies 7 + 1 = 8 > 7 = 6 + 1 + 0 \quad (b_{10}(1) = 10 > 9).$$
   - Bu örnek, tek-nokta `(*)` eşitsizliğinin $\min(L_1, L_N) \le N - 1$'den kesin olarak daha güçlü olduğunu ve daha küçük $N$'de bozulduğunu gösterir.
2. **Koşulsuz EL-c ($\min(L_1, L_N) \le N - 1$) $N = 11$'de (uç $c$) ve $N = 13, 14$'te (kesin iç $c$) ÇÖKER:**
   - **Bilinen $N = 11$ tanığı** (`RAPOR_arama.md`, bağımsız yeniden doğrulandı): $|F| = 34 < B(11) = 58$, yasal, maksimal, yıldızsız, çarpık; $L_1 = L_{11} = 12 > 10$ (fazla $+2$); maksimum dereceli noktalar $c \in \{1, 11\}$ ($\deg = 22$, $P_1 = \{11\}$, $a_1(11) = 12, e_1(11) = 0, \text{RHS} = 10$, `(*)` fazlası $+2$).
   - **Yeni $N = 13$ ızgara tanığı** (`mode_large_L`, bağımsız doğrulandı): $|F| = 58 < B(13) = 82$, yasal, maksimal, yıldızsız, çarpık; **tek maksimum dereceli nokta kesin içerde $c = 7$** ($\deg = 37$, $P_7 = \{1\}$, $c_\cup = 11$); $L_1 = 21, L_{13} = 13 > 12$; `(*)` **HER İKİ UÇTA BİRDEN** bozulur:
     - $z = 1$: $a_7(1) + e_7(1) = 21 + 0 = 21 > 12 = 11 + 1 + 0$ (fazla $+9$),
     - $z = 13$: $a_7(13) + e_7(13) = 2 + 10 = 12 > 11 = 11 + 0 + 0$ (fazla $+1$).
   - **G4 §6b $N = 14$ ızgara tanığı** (bağımsız yeniden doğrulandı): $|F| = 65 < B(14) = 95$, yasal, maksimal, yıldızsız, çarpık; tüm maksimum dereceli noktalar kesin içerde $c \in \{8, 10, 12\}$ ($\deg = 42$, $P_8 = \{1\}$, $c_\cup = 12$); $L_1 = 23, L_{14} = 14 > 13$; `(*)` her iki uçta da bozulur ($z = 1$: $23 > 13$, fazla $+10$; $z = 14$: $13 > 12$, fazla $+1$).
3. **Büyük aileler (`EL-large`: $|F| \ge \binom{N}{2} + 2$ veya $|F| > B(N)$) için karşı-örnek BULUNAMADI:**
   - $N = 7..14$ adversarial yerel aramada bulunan tüm EL-c ve `(*)` ihlalleri küçüktür ($|F| \le 0.72\,\binom{N}{2}$, $B(N)$'den $17..30$ üye aşağıda).
   - Dolayısıyla büyüklük koşulu olmadan `(*)` veya EL-c ispatı **matematiksel olarak imkânsızdır**; açık hedef yalnızca **EL-large** rejimidir.

## 2. Adversarial Yerel Arama Özeti (`arastirma/el_c_adversarial.py`)

| $N$ | $B(N)$ | $\binom{N}{2}+2$ | Mod `star` en iyi `min_star_ex` ($\|F\|$, $c$) | Mod `L` en iyi `min_L_ex` ($\|F\|$) | Mod `large_L` en büyük ihlal $\|F\|$ ($L_1, L_N$) |
|---:|---:|---:|---|---|---|
| 7 | 23 | 23 | `+0` ($\|F\|=22$, $c=1$) | — | — |
| 8 | 30 | 30 | `+0` ($\|F\|=29$, $c=8$) | `+0` ($\|F\|=29$) | — |
| 9 | 39 | 38 | `+0` ($\|F\|=37$, $c=2$) | `+0` ($\|F\|=37$) | — |
| 10 | 48 | 47 | **`+1`** ($\|F\|=31$, $c=10$, $L=(8,15)$) | `+0` ($\|F\|=46$) | ihlal yok ($\|F\|=46$) |
| 11 | 58 | 57 | `+0` (bilinen tanık: **`+2`**, $\|F\|=34$) | `+0` (bilinen: **`+2`**) | ihlal yok (bilinen: $\|F\|=34$) |
| 12 | 69 | 68 | `+0` ($\|F\|=67$, $c=12$) | `+0` ($\|F\|=67$) | ihlal yok ($\|F\|=67$) |
| 13 | 82 | 80 | — | `+0` ($\|F\|=79$) | **`+1`** ($\|F\|=58$, $c=7$, $L=(21,13)$) |
| 14 | 95 | 93 | — | — | **`+1`** ($\|F\|=65$, $c=8$, $L=(23,14)$) |

Ek yansıtılmış ızgara taraması ($N = 7, 8, 9$, 100 tamamlama/tohum): $N \le 9$'da hiçbir `(*)` veya EL-c ihlali bulunmadı (`best_star_excess = 0`).

## 3. Lean 4 Formelleştirmesi (`lean/el_c_uc_nokta.lean`)

Saf-Init Lean 4'te (sıfır Mathlib bağımlılığı, sıfır `sorryAx`, sıfır `decide`, `hub_sandbox_lean` `exit_code=0`) tüm $N \in \mathbb{N}$ için 7 genel teorem kanıtlandı:

1. `Erdos272ELc.one_point_star_equivalence`: $L_z \le b_c(z)$ ve $b_c(z) \le N - 1 \iff a_c(z) + e_c(z) \le c_\cup + [z \in P] + \kappa_P(z)$ kesin cebirsel denkliği.
2. `Erdos272ELc.countP_partition_three`: Uç noktadan geçen üyelerin kaçınanlar, kopyalar ve kopya-olmayanlar biçiminde ayrık liste bölünmesi.
3. `Erdos272ELc.two_minus_one_intervals_only_crooked_triples`: Her $N \ge 4$ için $[1..N-1]$ ve $[2..N]$ üyelerini içeren yasal bir ailede AP olmayan (çarpık) her üye $A$ zorunlu olarak $1 \in A$, $N \in A$ ve en fazla 1 iç nokta içerir (yalnız çarpık üçlüler $\{1, x, N\}$ kalır).
4. `Erdos272ELc.far_endpoint_avoider_unique_left` ve `far_endpoint_avoider_unique_right`: $1 < c < N$ ve her $c$-kaçınanı $c$'nin bir tarafında ardışık $p, p+1$ noktalarını içeriyorsa ($g_P = 1$), karşı uç noktada en fazla bir $c$-kaçınanı bulunabilir ($a_c(1) \le 1$ veya $a_c(N) \le 1$).
5. `Erdos272ELc.duplicate_trace_isNonemptyAP` ve `nested_rays_of_same_step`: Her $z$-kopyasının izi $A \setminus \{z\}$ boş olmayan bir AP'dir; aynı $M$ üst ucunu paylaşan ve aynı $d \ge 1$ adımına sahip iki AP zorunlu olarak iç içedir ($A \subseteq B \lor B \subseteq A$).

## 4. YAPILMAYAN
- Koşulsuz `(*)` eşitsizliğinin genel $N$ için ispatı yapılmadı, çünkü yukarıdaki $N = 10, 11, 13, 14$ karşı-örnekleriyle **koşulsuz hâliyle YANLIŞ** olduğu doğrulandı.
- Büyüklük koşullu **EL-large** ($|F| \ge \binom{N}{2} + 2$) eşitsizliğinin genel $N$ için ispatı tamamlanmadı; bunun için $g_P \ge 2$ rejimindeki iki-farklı kopya ızgaralarının $\binom{\lfloor(N-1)/2\rfloor}{2} \approx N^2/8$ çift kaybıyla elenmesi ve $g_P = 1$ rejiminde $D_{\mathrm{big}}(z)$ üst sınırının kanıtlanması gerekiyor.

## 5. OLUMSUZ_BULGU
- $N = 7, 8, 9$ için hem benzetilmiş tavlama (Mod `star` ve `L`) hem yansıtılmış ızgara tohumlarıyla ($P \in \{\{1,3\}, \{1,3,5\}, \{1,4\}, \{2,4\}\}$) hiçbir `(*)` veya EL-c ihlali üretilemedi (`best_star_excess = 0`).
- `hub_sandbox_lean` üzerinde `import Mathlib.Data.Finset.Sort` ile soğuk Mathlib derlemesi zaman aşımına (`DEADLINE_EXCEEDED`) düştü; modül sıfır bağımlılıklı Saf-Init Lean 4'e çevrilerek 2 saniyede `exit_code=0` ile derlendi.
- `|F| >= C(N,2) + 2` bölgesinde ($N = 10..14$, `mode_large_L`) iki uçlu kötü aile bulunamadı.
