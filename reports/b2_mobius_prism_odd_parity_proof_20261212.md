# Tek-n Prizmalar GP(2k+1,1) ve Möbius Merdivenleri M_{2(2k+1)} için 2-Komşu Bootstrap Yakma b_2(G) +1 Parite Kusurunun Evrensel Analitik ve Lean 4 Kanıtı

- **Paket Kodu:** `FLEX-202612081625-042E2B`
- **Konu:** `KONU-4-ONCU-ARGE-VITRIN`
- **Hesap:** `veira8897`
- **Tarih:** 2026-12-12
- **Dayanak Önceki Turlar:** `V15-TUR-20261208162524-C3060F` (n=3..12 kesin CP-SAT ve n=4..100 fermuar üst sınırı), `V15-TUR-20261211011941-7E08F7` (T4 kesit-potansiyeli ve M_6 / Y_3 ayrımı), `BLG-FD9E1D97`
- **Literatür Dayanağı:** Jacobs, Messinger, Trenk, *Bootstrap Burning in Graphs*, https://arxiv.org/abs/2411.02050
- **İlgili Depo:** https://github.com/alpalbayrak91-boop/erdos-kucuk-degerler/tree/feat/STRAT-D08E411FB8

---

## 1. Yönetici Özeti ve Ana Sonuçlar

Önceki `V15-TUR-20261208162524-C3060F` turunda, 3-düzenli prizmalar $GP(n,1) = C_n \square K_2$ ve Möbius merdivenleri $M_{2n}$ için 2-komşu bootstrap yakma sayısı $b_2(G)$ sayısal olarak ($n=3..12$ CP-SAT) ve üst sınır olarak ($n=4..100$ fermuar kurgusu) incelenmiş; çift $n = 2k \ge 4$ için $b_2 = k + 2$ kesinleşmiş ancak tek $n = 2k + 1$ durumunda genel kübik alt sınır $\lceil (2n+6)/4 \rceil = k + 2$ değerinin 1 üzerinde ($k + 3$) kalındığı gözlemlenmiş, bu $+1$ parite kusurunun genel analitik ve makine-kanıtlı ispatı açık problem olarak bırakılmıştı.

Bu turda söz konusu $+1$ parite kusuru **tüm $k \in \mathbb{N}$ değerleri için evrensel olarak** (sonlu `decide` sayımı olmadan) analitik biçimde kanıtlandı ve Lean 4 + Mathlib ile makine-doğrulandı. Üstelik elmas ($K_4 - e$) keskinlik taraması sırasında yapılan bağımsız denetimle daha güçlü ve **tam keskin (necessary and sufficient)** bir teoreme ulaşıldı:

1. **Keskin Kübik Kardinalite Özyinelemesi (`burnSet_card_le_cubic`):** Her sonlu 3-düzenli $G$ grafı, her $s : \mathbb{N} \to V$ tohum dizisi ve her $t \ge 2$ için:
   $$|B_t| \le 4t - 6.$$
   Bu sınır her turda tam ulaşılabilir (keskindir): $M_6 = K_{3,3}$ dizisi $[0,1,2,6]$ ve 10-düğümlü `Double-K23` grafı $[0,1,2,6,10]$ ile $t=2,3,4$ turlarının tümünde $|B_t| = 4t - 6$ eşitliğini yakalar.

2. **Keskin Tek-Yarı Kübik Sıfır-Bolluk Engelleme Teoremi (`cubic_odd_half_lower_bound`):** $|V| = 4k + 2$ düğümlü her sonlu 3-düzenli $G$ grafında, $G$ grafı **$K_{2,3}$ altgrafı içermiyorsa** (yani aynı 3 komşuyu paylaşan iki farklı düğüm yoksa), her 2-komşu bootstrap yakma dizisi en az
   $$b_2(G) \ge k + 3$$
   tur gerektirir.
   - **Kritik Güçlendirme:** Başlangıçta elmas-yokluğu (`¬ HasDiamond G`) da varsayım olarak düşünülmüştü; ancak `|B_t| <= 4t - 6` özyinelemesi $t = k + 1 \ge 2$ anında $|U| = |V| - |B_{k+1}| \ge 4$ zorladığından $|U| = 3$ (elmas) dalı **koşulsuz olarak imkansızdır**. Dolayısıyla üçgen veya elmas yokluğu varsayımına gerek yoktur; yalnızca `¬ HasK23 G` yeterlidir.
   - **Keskinlik:** `¬ HasK23 G` varsayımı kaldırılamaz: $k=1$ için $M_6 = K_{3,3}$ ($b_2 = 3 = k+2$) ve $k=2$ için 10-düğümlü bağlantılı, üçgensiz, kübik `Double-K23` ($b_2 = 4 = k+2$) bu sınırı $K_{2,3}$ üzerinden aşar.

3. **Evrensel Sonuçlar (Tüm $k$ İçin):**
   - **Tek Prizmalar (`prism_odd_b2_lower_bound`):** Her $k \ge 1$ için $b_2(GP(2k+1, 1)) \ge k + 3$. Önceki fermuar üst sınırı ($n \ge 4$ için $b_2 \le \lceil n/2 \rceil + 2$) ve $GP(3,1)$ kesin hesabı ($b_2 = 4$) ile birleştiğinde tüm $n \ge 3$ için tam formül:
     $$b_2(GP(n,1)) = \lceil n/2 \rceil + 2 \quad (\forall n \ge 3).$$
   - **Tek Möbius Merdivenleri (`mobius_odd_b2_lower_bound`):** Her $k \ge 2$ için $b_2(M_{2(2k+1)}) \ge k + 3$. Fermuar üst sınırı ve $M_6 = K_{3,3}$ ($b_2 = 3$) istisnası ile birleştiğinde tüm $n \ge 4$ için tam formül:
     $$b_2(M_{2n}) = \lceil n/2 \rceil + 2 \quad (\forall n \ge 4), \qquad b_2(M_6) = 3.$$
   - **$C_4$-İçermeyen Kübik Graflar (`cubic_c4free_odd_half_lower_bound`):** $|V| = 4k+2$ düğümlü ve $C_4$ içermeyen her kübik grafta (çevresi $\ge 5$ olan Petersen $GP(5,2)$, Heawood $N=14$ vb. dahil) $b_2(G) \ge k + 3$.

---

## 2. Analitik İspat Özeti

Let $G = (V, E)$ be a finite 3-regular simple graph. Define the directed internal edges $D(S) = \sum_{u \in S} |N(u) \cap S| = 2|E(G[S])|$ and potential $\Psi(S) = 4|S| - D(S)$.

1. **Potansiyel Monotonluğu ve Bütçe (`potential_propStep_le`, `potential_burnSet_le`):**
   - Bir $v \notin S$ düğümü eklendiğinde $\Psi(S \cup \{v\}) = \Psi(S) + 4 - 2|N(v) \cap S|$.
   - Bootstrap yayılım adımında eklenen her $v$ için $|N(v) \cap S| \ge 2$ olduğundan $\Psi(\text{propStep}(B)) \le \Psi(B)$.
   - Her turda yeni tohum $s_t$ en çok $+4$ potansiyel ekler (eşitlik ancak ve ancak $s_t$ yeni yakılan kümede yalıtık ise, yani $N(s_t) \cap B_{t+1} = \emptyset$ ise sağlanır). Dolayısıyla $\Psi(B_t) \le 4t$.

2. **Keskin Kardinalite Özyinelemesi (`card_propStep_le_cubic`, `burnSet_card_le_cubic`):**
   - $B$ kümesinden $U = V \setminus B$ kümesine çıkan kesit kenar sayısı $e(B, U) = 3|B| - D(B) = \Psi(B) - |B|$.
   - $F = \text{propStep}(B) \setminus B$ kümesindeki her düğüm $B$ içinde en az 2 komşuya sahip olduğundan $2|F| \le e(B, U) = \Psi(B) - |B|$.
   - Böylece $2|\text{propStep}(B)| = 2|B| + 2|F| \le \Psi(B) + |B|$.
   - $t = 2$ için $|B_1| = 1 \implies \text{propStep}(B_1) = B_1 \implies |B_2| \le 2 = 4(2) - 6$.
   - Tümevarım ($t \ge 2$): $|B_t| \le 4t - 6$ ve $\Psi(B_t) \le 4t$ iken $2|\text{propStep}(B_t)| \le 4t + (4t - 6) = 8t - 6 \implies |\text{propStep}(B_t)| \le 4t - 3$, dolayısıyla $|B_{t+1}| \le 4t - 2 = 4(t+1) - 6$.

3. **Tümleyen Özdeşliği ve Son Tur Sınırı (`complement_potential_eq`, `final_round_dirEdges_le`):**
   - $|V| + 2|U| = \Psi(B) + D(U)$.
   - $B_{t+1} = V$ ve $U = V \setminus B_t \neq \emptyset$ ise, $U \setminus \{s_t\}$ içindeki her düğümün $B_t$ içinde en az 2, dolayısıyla $U$ içinde en çok 1 komşusu vardır. $s_t$'nin $U$ içindeki komşu sayısı $\le \min(3, |U|-1)$ olduğundan $D(U) + 2 \le 2|U|$.
   - Bu iki eşitsizlik birleştirildiğinde genel kübik alt sınır $|V| + 6 \le 4T$ elde edilir.

4. **Tek-Yarı Sıfır-Bolluk Kapanışı (`cubic_odd_half_lower_bound`):**
   - $|V| = 4k + 2$ ve çelişki varsayımı olarak $T = k + 2$ alınsın ($G$ kübik olduğundan $|V| \ge 4 \implies k \ge 1$).
   - $t = k + 1 \ge 2$ anında $|B_{k+1}| \le 4(k+1) - 6 = 4k - 2$, dolayısıyla $|U| = |V| - |B_{k+1}| \ge 4$.
   - Tümleyen özdeşliğinde $4k + 2 + 2|U| = \Psi(B_{k+1}) + D(U) \le 4(k+1) + (2|U| - 2) = 4k + 2 + 2|U|$ olduğundan **sıfır bolluk** zorlanır:
     - $\Psi(B_{k+1}) = 4(k+1) \implies s_k \in B_{k+1}$ düğümünün tüm 3 komşusu $U$ içindedir ($N(s_k) \subseteq U$).
     - $D(U) + 2 = 2|U| \implies s_{k+1} \in U$, $|U| \le 4$ ve $|N(s_{k+1}) \cap U| = 3$.
   - $|U| \ge 4$ ve $|U| \le 4$ birlikte $|U| = 4$ zorlar.
   - O halde $N(s_{k+1}) = U \setminus \{s_{k+1}\}$ (3 elemanlı). $s_k \notin U$ olduğundan $s_k \not\sim s_{k+1}$, dolayısıyla $N(s_k) \subseteq U \setminus \{s_{k+1}\}$ ve $|N(s_k)| = 3$ olduğundan $N(s_k) = N(s_{k+1}) = U \setminus \{s_{k+1}\}$.
   - Bu ise $\{s_k, s_{k+1}\}$ ve $U \setminus \{s_{k+1}\}$ arasında bir **$K_{2,3}$** altgrafı oluşturur; çelişki.

---

## 3. Lean 4 + Mathlib Makine Doğrulama Özeti

- **Dosya:** `bootstrap_burning/CubicOddParityDefectB2.lean`
- **Derleme Sonucu:** `exit_code=0`, `stderr=""`, 0 uyarı, 0 hata.
- **Yöntem:** Tüm $k : \mathbb{N}$ üzerinde evrensel ispat (sonlu `decide` veya `native_decide` yok).
- **Aksiyom Denetimi (`#print axioms`):** Aşağıdaki tüm 8 teorem yalnızca standart çekirdek aksiyomlarına (`[propext, Classical.choice, Quot.sound]`) dayanır; `sorryAx` ve `Lean.ofReduceBool` bulunmaz.

| Teorem Adı | İfade Özeti | Kapsam | Aksiyomlar |
|---|---|---|---|
| `burnSet_card_le_cubic` | $t \ge 2 \implies |B_t| \le 4t - 6$ | Evrensel ($\forall G, s, t$) | `[propext, Classical.choice, Quot.sound]` |
| `cubic_b2_lower_bound` | $|V| + 6 \le 4T$ | Evrensel ($\forall G, s, T$) | `[propext, Classical.choice, Quot.sound]` |
| `cubic_odd_half_lower_bound` | $|V|=4k+2 \land \neg \text{HasK23}(G) \implies k+3 \le T$ | Evrensel ($\forall G, k, s, T$) | `[propext, Classical.choice, Quot.sound]` |
| `cubic_c4free_odd_half_lower_bound` | $|V|=4k+2 \land \neg \text{HasC4}(G) \implies k+3 \le T$ | Evrensel ($\forall G, k, s, T$) | `[propext, Classical.choice, Quot.sound]` |
| `prism_odd_b2_lower_bound` | $k \ge 1 \implies k+3 \le T$ ($GP(2k+1,1)$) | Evrensel ($\forall k \ge 1$) | `[propext, Classical.choice, Quot.sound]` |
| `prism_even_b2_lower_bound` | $k \ge 2 \implies k+2 \le T$ ($GP(2k,1)$) | Evrensel ($\forall k \ge 2$) | `[propext, Classical.choice, Quot.sound]` |
| `mobius_odd_b2_lower_bound` | $k \ge 2 \implies k+3 \le T$ ($M_{2(2k+1)}$) | Evrensel ($\forall k \ge 2$) | `[propext, Classical.choice, Quot.sound]` |
| `mobius_even_b2_lower_bound` | $k \ge 2 \implies k+2 \le T$ ($M_{4k}$) | Evrensel ($\forall k \ge 2$) | `[propext, Classical.choice, Quot.sound]` |

---

## 4. Bağımsız Python Doğrulamaları, Keskinlik Sayımı ve OEIS Kontrolü

### 4.1 `bootstrap_burning/cubic_odd_parity_defect_verify_20261212.py` (`exit_code=0`)
- **Özet SHA-256:** `81751bbe33210849e6a7fae96701c5af9b6204bf8db3f1dda7d0fad9761f8ced`
- **Yapısal Tarama ($n=3..201$):**
  - Tüm $GP(n,1)$ ($n=3..201$) grafları kübik, elmas-yok ve $K_{2,3}$-yok (`prism_hypotheses_n3_to_201_all_pass: true`).
  - $M_6 = K_{3,3}$ elmas-yok ama $K_{2,3}$ içerir (`mobius_m6_has_k23: true`).
  - Tüm $M_{2n}$ ($n=4..201$) grafları kübik, elmas-yok ve $K_{2,3}$-yok (`mobius_hypotheses_n4_to_201_all_pass: true`).
- **Kesin $b_2$ Sayımı (BFS/DFS):**
  - $M_6 = K_{3,3}$ ($N=6, k=1, K_{2,3}=\text{True}$): $b_2 = 3$, tanık `[0, 2, 4]`.
  - $GP(3,1)$ ($N=6, k=1, K_{2,3}=\text{False}$): $b_2 = 4$, tanık `[0, 1, 3, 0]`.
  - $M_{10}$ ($N=10, k=2, K_{2,3}=\text{False}$): $b_2 = 5$, tanık `[0, 1, 4, 3, 7]`.
  - $GP(5,1)$ ($N=10, k=2, K_{2,3}=\text{False}$): $b_2 = 5$, tanık `[0, 1, 7, 3, 9]`.
  - Petersen $GP(5,2)$ ($N=10, k=2, \text{girth}=5$): $b_2 = 5$, tanık `[0, 2, 8, 4, 0]`.
  - `Double-K23` ($N=10, k=2$, bağlantılı, üçgensiz, $K_{2,3}=\text{True}$): $b_2 = 4 = k+2$, tanık `[0, 1, 5, 6]`.
- **Statik Perkolasyon Ayrımı ($m_2(G)$):** $n \in \{3, 5, 7, 9\}$ için hem $GP(n,1)$ hem $M_{2n}$ statik 2-komşu perkolasyon sayısı $m_2(G) = k + 1$; dolayısıyla $b_2$'deki $+1$ parite kusuru tamamen **dinamik (tur-zamanlı)** bir olgudur.
- **Fermuar Üst Sınırı ($n=4..200$):** Hem $GP(n,1)$ hem $M_{2n}$ için `197/197` PASS ($T = \lceil n/2 \rceil + 2$).

### 4.2 `bootstrap_burning/cubic_sharpness_and_card_bound_verify_20261212.py` (`exit_code=0`)
- **Özet SHA-256:** `e421a518efb7271e6170da4a48b8decdf3ebca15b8bba1938bb08ad9effe87f0`
- **Kardinalite Sınırı Keskinliği (`|B_t| <= 4t - 6`):**
  - $M_6$: $[0, 1, 2, 6]$ ($t=2,3$ için tam eşitlik).
  - `Double-K23`: $[0, 1, 2, 6, 10]$ ($t=2,3,4$ için tam eşitlik).
- **Elmas ($K_4 - e$) Tüketici Tarama ($N=10$):** Elmas içeren, bağlantılı, kübik, $K_{2,3}$-yok tüm **48/48** grafın hiçbiri $T=4$ turda yanmadı (`0/48`), bu da güçlendirilmiş `¬ HasK23 G` teoremini bağımsız olarak doğruladı.

### 4.3 OEIS Kontrolü (`hub_oeis_ara`)
- `3,4,5,5,6,6,7,7,8,8,9,9` dizisi yerel OEIS kopyasında (392.167 dizi, Ocak 2026) arandı; 6 ilgisiz eşleşme (`A027923`, `A276656`, `A276796`, `A309250`, `A365339`, `A373119`) döndü. $n \ge 4$ için basit kapalı form $\lceil n/2 \rceil + 2$ olduğundan ayrı bir OEIS aday kaydı açılmadı.
