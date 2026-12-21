# IS-GUNDEM-01: OEIS'te Karsiligi Olmayan 3 Yeni Erdos Problemi (2026-12-21)

`google-deepmind/formal-conjectures` deposundan secilen, yerel OEIS (Ocak 2026, 392.167 dizi) taramasinda tam dizi ve kuyruk (basta 0/1 atilmis) aramalarinda **0 eslesme** veren 3 Erdos problemi iki bagimsiz Python motoru ve Pure-Init Lean 4 sonlu tanik dosyasiyla dogrulandi.

## 1. Erdos #1080 (C4/C6-serbest iki parcali graflar)
- **Kaynak**: `FormalConjectures/ErdosProblems/1080.lean` (`theorem erdos_1080`, de Caen-Szekely 1992).
- **Lean ifadesi (duz)**: `theorem erdos_1080 : ¬ ∃ c > (0 : ℝ), ∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V) (X Y : Set V), IsBipartition G X Y → X.ncard = ⌊(Fintype.card V : ℝ) ^ (2/3 : ℝ)⌋₊ → G.edgeSet.ncard ≥ c * Fintype.card V → ∃ (v : V) (walk : G.Walk v v), walk.IsCycle ∧ walk.length = 6`
- **Kucuk degerler (n = 1..12, iki bagimsiz motor esit)**:
  - `f_1080(n, floor(n^(2/3)))` ({C4, C6}-serbest `(n, floor(n^(2/3)))` iki parcali graf azami kenar): `1, 2, 4, 5, 6, 8, 9, 12, 13, 14, 15, 18`
  - `g_1080(n)` (toplam `n` dugum, `floor(n^(2/3))` ve `n - floor(n^(2/3))` parcali C6-serbest graf azami kenar): `0, 1, 2, 4, 6, 7, 9, 10, 12, 14, 16, 18`
- **OEIS taramasi**: Her iki dizi ve kuyruklari icin **0 eslesme**.

## 2. Erdos #490 (Ayrik carpimli A, B altkumeleri — Acik limit problemi)
- **Kaynak**: `FormalConjectures/ErdosProblems/490.lean` (`theorem erdos_490.variants.limit`, Erdos 1972 / Szemeredi 1976).
- **Lean ifadesi (duz)**: `theorem erdos_490.variants.limit : ∃ L : ℝ, Tendsto (fun N : ℕ => (sSup {x : ℝ | ∃ A B : Finset ℕ, A ⊆ Finset.Icc 1 N ∧ B ⊆ Finset.Icc 1 N ∧ (∀ a₁ ∈ A, ∀ b₁ ∈ B, ∀ a₂ ∈ A, ∀ b₂ ∈ B, a₁ * b₁ = a₂ * b₂ → a₁ = a₂ ∧ b₁ = b₂) ∧ x = A.card * B.card}) * Real.log N / N ^ 2) atTop (nhds L)`
- **Kucuk degerler (N = 1..14, N <= 12 iki bagimsiz motor esit; N = 13..14 oran-graf motoru + acik tanik dogrulamasi)**:
  - `M_490(N) = max |A|*|B|`: `1, 2, 4, 6, 9, 12, 16, 20, 25, 28, 35, 40, 48, 50`
  - Ornek taniklar: `N=8: A={1,2,3,4,6}, B={1,5,7,8} (20)`; `N=10: A={1,2,3,4,5,6,8}, B={1,7,9,10} (28)`; `N=12: A={1,2,3,4,5,6,8,12}, B={1,7,9,10,11} (40)`; `N=14: A={1,2,3,4,5,6,7,8,10,12}, B={1,9,11,13,14} (50)`.
- **OEIS taramasi**: `1,2,4,6,9,12,16,20,25,28,35,40`, `2,4,6,9,12,16,20,25,28,35,40` ve `4,6,9,12,16,20,25,28,35,40` icin **0 eslesme**.

## 3. Erdos #1017 (Kilik kenar boluntusu sayisi f(n, k) — Acik problem)
- **Kaynak**: `FormalConjectures/ErdosProblems/1017.lean` (`def f (n k : ℕ)`, `erdos_1017.lower_bound`, `erdos_1017.upper_bound`, Erdos-Goodman-Posa 1966 / Erdos 1971).
- **Lean ifadesi (duz)**: `noncomputable def f (n k : ℕ) : ℕ := sInf {m : ℕ | ∀ G : SimpleGraph (Fin n), G.edgeSet.ncard = k → ∃ P : Finset (Finset (Fin n)), G.IsCliqueEdgePartition P ∧ P.card ≤ m}`
- **Kucuk degerler (duzensiz ucgen n = 1..6, 0 <= k <= C(n, 2), iki bagimsiz motor esit)**:
  - `n=1`: `0`
  - `n=2`: `0, 1`
  - `n=3`: `0, 1, 2, 1`
  - `n=4`: `0, 1, 2, 3, 4, 3, 1`
  - `n=5`: `0, 1, 2, 3, 4, 5, 6, 5, 4, 4, 1`
  - `n=6`: `0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 8, 7, 6, 5, 5, 1`
- **OEIS taramasi**: Duzlestirilmis ucgen, 5. satir ve 6. satir icin **0 eslesme**.

## OEIS Aday Satirlari (Yalniz Aday; Gonderim Insan Onayina Tabidir)
- `OEIS_ADAY: 1, 2, 4, 5, 6, 8, 9, 12, 13, 14, 15, 18 | Erdos #1080: Maximum number of edges in a {C4, C6}-free bipartite graph with parts of sizes n and floor(n^(2/3)) | tools/erdos_gundem01_3probs_20261221.py`
- `OEIS_ADAY: 0, 1, 2, 4, 6, 7, 9, 10, 12, 14, 16, 18 | Erdos #1080: Maximum number of edges in a C6-free bipartite graph on n vertices with parts of sizes floor(n^(2/3)) and n - floor(n^(2/3)) | tools/erdos_gundem01_3probs_20261221.py`
- `OEIS_ADAY: 1, 2, 4, 6, 9, 12, 16, 20, 25, 28, 35, 40, 48, 50 | Erdos #490: Maximum of |A|*|B| over subsets A, B of {1..N} such that all products a*b (a in A, b in B) are distinct | tools/erdos_gundem01_3probs_20261221.py`
- `OEIS_ADAY: 0, 0, 1, 0, 1, 2, 1, 0, 1, 2, 3, 4, 3, 1, 0, 1, 2, 3, 4, 5, 6, 5, 4, 4, 1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 8, 7, 6, 5, 5, 1 | Erdos #1017: Irregular triangle T(n, k) (n>=1, 0<=k<=C(n,2)) giving the worst-case minimum number of edge-disjoint cliques needed to partition an n-vertex, k-edge simple graph | tools/erdos_gundem01_3probs_20261221.py`
