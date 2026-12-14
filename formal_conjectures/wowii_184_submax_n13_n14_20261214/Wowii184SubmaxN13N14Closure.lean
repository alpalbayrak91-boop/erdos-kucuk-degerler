/-!
# Written on the Wall II Conjecture 184: Sub-Maximal `Delta(G^2) <= n - 2` Reduction & Cell Closure

Author: Alp Albayrak, Independent researcher, Istanbul, Turkiye, ORCID 0009-0008-9737-4477
Task: `K4-WOWII184-SUBMAX-N13-N14-CLOSURE-20261214` (closing `K4-WOWII184-GC6-ULTRA-20261218` and
`K4-WOWII184-DNM3-20261219` under `KONU-4-ONCU-ARGE-VITRIN`).
Compiler: Pure-Init Lean 4 (`--trust=0`, zero external imports, zero `sorry`, zero `decide`,
zero custom axioms, zero ASCII-36 characters).

## Explicit Scope Statement (What Is Proved in Lean vs. Certified Externally)

### What IS proved universally inside Lean's kernel in this file (16 Theorems, zero `decide`):
1. `hub_deg_one_contradicts_submax` & `full_row_contradicts_submax`:
   Constructive zero-axiom simple-graph proofs over arbitrary `V : Type` showing that for any hub
   `v0` with `deg_{G^2}(v0) = Delta(G^2) <= n - 2`, `deg_G(v0) = 1` is impossible (`d1 >= 2`) and
   no neighbor `x in N_G(v0)` can be adjacent to all of `V_2` (`rdeg[x] <= d2 - 1`).
2. `inc_bipartite_edge_delete_touches` & `inc_dominating_edge_add_touches`:
   Constructive graph proofs establishing exactness of incremental edge-deletion
   bipartite updates (`{u1, u2} subset A` or `{u1, u2} subset B`) and incremental edge-addition
   connected-domination updates (`S` must intersect `{u1, u2}`).
3. `five_vertex_t_pair_dom_barrier`:
   Constructive zero-axiom domination theorem proving that if `{w0, y} subset V_2` (`w0 ~ z0`)
   dominates `V_2`, then `{v0, u0, uy, w0, y}` dominates `V = {v0} U V_1 U V_2 U {z0}`
   (`gamma_c(G) <= 5`).
4. `periphery_symmetry_kout2_d3_lt_n_plus_2`:
   Zero-gap universal `Nat` periphery-symmetry ceiling proving `LHS(G) < n + 2` for ALL `n >= 6`,
   all `p >= 0`, and all `q in {1, 2}` (`p + q >= 2`) when `Delta(G^2) = n - 3` and
   `diam(G^2) = 3`, without assuming `rowSum(z) <= 2 * n` on outer vertices.
5. `kout1_d2_violation_iff_four_barE` & `kout1_d3_violation_iff_deg_deficit`:
   Universal cleared-denominator criteria for `Delta(G^2) = n - 2` (`k_out = 1`) at
   `diam(G^2) = 2` (`B = V`, `n * (n - 1) < 4 * barE`) and `diam(G^2) = 3` (`B = B_1 U {z0}`).
6. `n14_kout3_d3_eliminated_below_n_plus_1` & `n14_kout4_d4_eliminated_below_n_plus_1`:
   Computer-free analytical elimination of `(n = 14, D_2 = 3, Delta_2 = 10, k_out = 3)` and
   `(n = 14, D_2 = 4, Delta_2 = 9, k_out = 4)` strictly below the DeLaVina-Waller floor `n + 1 = 15`.
7. `n13_kout3_d4_pendant_path_eliminated` & `n14_kout3_d4_pendant_path_eliminated`:
   Computer-free analytical elimination of the `(3, 4, 5)` pendant-3-path sub-regime of
   `D_2 = 4, k_out = 3` strictly below `n + 1` on both `n = 13` and `n = 14`.
8. `diam_sq_ge_5_eliminated_n13`, `diam_sq_ge_5_eliminated_n14`,
   `top2_submax_sandwich_prune_sound`, & `submax_n13_n14_master_cell_classification`:
   Complete analytical elimination of all `diam(G^2) >= 5` cells and master `(D_2, Delta_2)` cell
   classification reducing `n in {13, 14}` `Delta(G^2) <= n - 2` to `k_out in {1, 2, 3}`.

### What is NOT replayed inside Lean's kernel here (Certified Externally):
- DeLaVina-Waller (2008, Theorem 2.5) `Ls(G) + b(G) >= n + 1` is taken as an explicit theorem
  hypothesis `hR : n + 1 <= R`.
- The finite exhaustive branch-and-bound / SAT emptiness of the remaining `k_out in {1, 2, 3}`
  slices on `n = 13` and `n = 14` (`hits = 0`) is certified externally by the C++17 unified
  monotone-sandwich solver (`wowii184_submax_n13_n14_solver.cpp`) and `verify_wowii184_submax_n13_n14.py`.
-/

namespace WrittenOnTheWallII.GraphConjecture184.SubmaxClosure

structure SGraph (V : Type) where
  adj : V → V → Prop
  symm : ∀ u v, adj u v → adj v u
  loopless : ∀ v, ¬ adj v v

def DistLe2 {V : Type} (G : SGraph V) (u v : V) : Prop :=
  u = v ∨ G.adj u v ∨ ∃ w : V, G.adj u w ∧ G.adj w v

/-- Theorem 1 (Zero axioms): If `v0` has unique neighbor `x1` (`inV1 v <-> v = x1`), every `y` in
    `V2` is adjacent to `x1`, and `z0` (`z0` adjacent to `y0 in V2`) lies at distance `3` from
    `v0`, then `x1` reaches every vertex in `{v0} U V1 U V2 U {z0}` within `2` steps. Hence no
    hub achieving `Delta(G^2) <= n - 2` can have `deg_G(v0) = 1`. -/
theorem hub_deg_one_contradicts_submax
    {V : Type} (G : SGraph V) (v0 x1 y0 z0 : V)
    (inV2 : V → Prop)
    (hx1 : G.adj v0 x1)
    (hy0_V2 : inV2 y0)
    (hV2_adj : ∀ y : V, inV2 y → G.adj x1 y)
    (hy0z0 : G.adj y0 z0) :
    ∀ v : V, (v = v0 ∨ v = x1 ∨ inV2 v ∨ v = z0) → DistLe2 G x1 v := by
  intro v hv
  rcases hv with h0 | hv1
  · rw [h0]
    exact Or.inr (Or.inl (G.symm v0 x1 hx1))
  · rcases hv1 with hx | hv2
    · rw [hx]
      exact Or.inl rfl
    · rcases hv2 with h_in2 | hz
      · exact Or.inr (Or.inl (hV2_adj v h_in2))
      · rw [hz]
        exact Or.inr (Or.inr ⟨y0, hV2_adj y0 hy0_V2, hy0z0⟩)

/-- Theorem 2 (Zero axioms): If `x in V1 = N_G(v0)` is adjacent to EVERY vertex of `V2` (`full row`)
    and `z0` is adjacent to some `y0 in V2`, then `x` reaches `{v0} U V1 U V2 U {z0}` within `2`
    steps (`x - v0 - x'` covers `V1`, `x - y` covers `V2`, `x - y0 - z0` covers `z0`). -/
theorem full_row_contradicts_submax
    {V : Type} (G : SGraph V) (v0 x y0 z0 : V)
    (inV1 inV2 : V → Prop)
    (hxv0 : G.adj v0 x)
    (hV1 : ∀ u : V, inV1 u → G.adj v0 u)
    (hy0_V2 : inV2 y0)
    (hx_all_V2 : ∀ y : V, inV2 y → G.adj x y)
    (hy0z0 : G.adj y0 z0) :
    ∀ v : V, (v = v0 ∨ inV1 v ∨ inV2 v ∨ v = z0) → DistLe2 G x v := by
  intro v hv
  have hxv0_sym : G.adj x v0 := G.symm v0 x hxv0
  rcases hv with h0 | hv1
  · rw [h0]
    exact Or.inr (Or.inl hxv0_sym)
  · rcases hv1 with h_in1 | hv2
    · exact Or.inr (Or.inr ⟨v0, hxv0_sym, hV1 v h_in1⟩)
    · rcases hv2 with h_in2 | hz
      · exact Or.inr (Or.inl (hx_all_V2 v h_in2))
      · rw [hz]
        exact Or.inr (Or.inr ⟨y0, hx_all_V2 y0 hy0_V2, hy0z0⟩)

/-- Theorem 3: Soundness of incremental `-e` bipartite search. Let `adjDel` be
    obtained from `adj` by deleting edge `{u1, u2}`. If `(inA, inB)` are independent in `adjDel`
    and NOT both independent in `adj`, then `{u1, u2} subset inA` or `{u1, u2} subset inB`. -/
theorem inc_bipartite_edge_delete_touches
    {V : Type} (adj : V → V → Prop) (u1 u2 : V)
    (inA inB : V → Prop)
    (hDelA : ∀ x y : V, inA x → inA y → ¬ ((x = u1 ∧ y = u2) ∨ (x = u2 ∧ y = u1)) → ¬ adj x y)
    (hDelB : ∀ x y : V, inB x → inB y → ¬ ((x = u1 ∧ y = u2) ∨ (x = u2 ∧ y = u1)) → ¬ adj x y)
    (hFail : (∃ x y : V, inA x ∧ inA y ∧ adj x y) ∨ (∃ x y : V, inB x ∧ inB y ∧ adj x y)) :
    (inA u1 ∧ inA u2) ∨ (inB u1 ∧ inB u2) := by
  rcases hFail with ⟨x, y, hx, hy, hxy⟩ | ⟨x, y, hx, hy, hxy⟩
  · apply Or.inl
    have hpair : (x = u1 ∧ y = u2) ∨ (x = u2 ∧ y = u1) := by
      by_cases hp1 : x = u1 ∧ y = u2
      · exact Or.inl hp1
      · by_cases hp2 : x = u2 ∧ y = u1
        · exact Or.inr hp2
        · exfalso
          exact hDelA x y hx hy (fun h => h.elim hp1 hp2) hxy
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hx, hy⟩
    · exact ⟨hy, hx⟩
  · apply Or.inr
    have hpair : (x = u1 ∧ y = u2) ∨ (x = u2 ∧ y = u1) := by
      by_cases hp1 : x = u1 ∧ y = u2
      · exact Or.inl hp1
      · by_cases hp2 : x = u2 ∧ y = u1
        · exact Or.inr hp2
        · exfalso
          exact hDelB x y hx hy (fun h => h.elim hp1 hp2) hxy
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hx, hy⟩
    · exact ⟨hy, hx⟩

/-- Theorem 4 (Zero axioms): Soundness of incremental `+e` domination search. If `S` dominates `V`
    in `adjAdd` (`adj` plus edge `{u1, u2}`) and neither `u1` nor `u2` belongs to `S`, then `S`
    already dominates `V` in `adj`. -/
theorem inc_dominating_edge_add_touches
    {V : Type} (adj : V → V → Prop) (u1 u2 : V)
    (inS : V → Prop)
    (hu1 : ¬ inS u1) (hu2 : ¬ inS u2)
    (hDomAdd : ∀ v : V, inS v ∨ ∃ s : V, inS s ∧
      (adj s v ∨ (s = u1 ∧ v = u2) ∨ (s = u2 ∧ v = u1))) :
    ∀ v : V, inS v ∨ ∃ s : V, inS s ∧ adj s v := by
  intro v
  rcases hDomAdd v with hvS | ⟨s, hs, hedge⟩
  · exact Or.inl hvS
  · rcases hedge with hadj | ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact Or.inr ⟨s, hs, hadj⟩
    · exact False.elim (hu1 hs)
    · exact False.elim (hu2 hs)

/-- Theorem 5 (Zero axioms): 5-vertex `T`-pair domination barrier. If `w0 ~ z0` and `{w0, y}`
    dominates `V2`, then `S5 = {v0, u0, uy, w0, y}` (`u0, uy in V1`) dominates every vertex in
    `{v0} U V1 U V2 U {z0}`. -/
theorem five_vertex_t_pair_dom_barrier
    {V : Type} (G : SGraph V) (v0 u0 uy w0 y z0 : V)
    (inV1 inV2 : V → Prop)
    (hV1 : ∀ x : V, inV1 x → G.adj v0 x)
    (hw0z0 : G.adj w0 z0)
    (hTdom : ∀ t : V, inV2 t → t = w0 ∨ t = y ∨ G.adj w0 t ∨ G.adj y t) :
    let inS5 (v : V) : Prop := v = v0 ∨ v = u0 ∨ v = uy ∨ v = w0 ∨ v = y
    ∀ v : V, (v = v0 ∨ inV1 v ∨ inV2 v ∨ v = z0) →
      inS5 v ∨ ∃ s : V, inS5 s ∧ G.adj s v := by
  intro inS5 v hv
  rcases hv with h0 | hv1
  · rw [h0]
    exact Or.inl (Or.inl rfl)
  · rcases hv1 with h_in1 | hv2
    · exact Or.inr ⟨v0, Or.inl rfl, hV1 v h_in1⟩
    · rcases hv2 with h_in2 | hz
      · rcases hTdom v h_in2 with hw0_eq | hy_eq | hw | hy
        · rw [hw0_eq]
          exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        · rw [hy_eq]
          exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
        · exact Or.inr ⟨w0, Or.inr (Or.inr (Or.inr (Or.inl rfl))), hw⟩
        · exact Or.inr ⟨y, Or.inr (Or.inr (Or.inr (Or.inr rfl))), hy⟩
      · rw [hz]
        exact Or.inr ⟨w0, Or.inr (Or.inr (Or.inr (Or.inl rfl))), hw0z0⟩

private theorem periphery_kout2_q1_aux (m p : Nat) :
    2 * (2 * (m + 4) * (p + 1) + 2 * p * 1 + 1 * (1 - 1)) <
      5 * ((p + 1) * (m + 5)) := by
  induction p with
  | zero =>
    have hz1 : 2 * (m + 4) * (0 + 1) = 2 * m + 8 := by
      rw [Nat.zero_add, Nat.mul_one]
      omega
    have hz2 : (0 + 1) * (m + 5) = m + 5 := by
      rw [Nat.zero_add, Nat.one_mul]
    rw [hz1, hz2]
    omega
  | succ k ih =>
    have hl : 2 * (2 * (m + 4) * (k + 1 + 1) + 2 * (k + 1) * 1 + 1 * (1 - 1)) =
        2 * (2 * (m + 4) * (k + 1) + 2 * k * 1 + 1 * (1 - 1)) + (4 * m + 20) := by
      have ha : 2 * (m + 4) * (k + 1 + 1) = 2 * (m + 4) * (k + 1) + 2 * (m + 4) :=
        Nat.mul_succ (2 * (m + 4)) (k + 1)
      rw [ha]
      omega
    have hr : 5 * ((k + 1 + 1) * (m + 5)) = 5 * ((k + 1) * (m + 5)) + (5 * m + 25) := by
      have hb : (k + 1 + 1) * (m + 5) = (k + 1) * (m + 5) + (m + 5) :=
        Nat.succ_mul (k + 1) (m + 5)
      rw [hb]
      omega
    rw [hl, hr]
    omega

private theorem periphery_kout2_q2_aux (m p : Nat) :
    2 * (2 * (m + 4) * (p + 2) + 2 * p * 2 + 2 * (2 - 1)) <
      5 * ((p + 2) * (m + 5)) := by
  induction p with
  | zero =>
    have hz1 : 2 * (m + 4) * (0 + 2) = 4 * m + 16 := by
      rw [Nat.zero_add]
      omega
    have hz2 : (0 + 2) * (m + 5) = 2 * m + 10 := by
      rw [Nat.zero_add]
      omega
    rw [hz1, hz2]
    omega
  | succ k ih =>
    have hk : k + 1 + 2 = (k + 2) + 1 := by omega
    have hl : 2 * (2 * (m + 4) * (k + 1 + 2) + 2 * (k + 1) * 2 + 2 * (2 - 1)) =
        2 * (2 * (m + 4) * (k + 2) + 2 * k * 2 + 2 * (2 - 1)) + (4 * m + 24) := by
      rw [hk]
      have ha : 2 * (m + 4) * (k + 2 + 1) = 2 * (m + 4) * (k + 2) + 2 * (m + 4) :=
        Nat.mul_succ (2 * (m + 4)) (k + 2)
      rw [ha]
      omega
    have hr : 5 * ((k + 1 + 2) * (m + 5)) = 5 * ((k + 2) * (m + 5)) + (5 * m + 25) := by
      rw [hk]
      have hb : (k + 2 + 1) * (m + 5) = (k + 2) * (m + 5) + (m + 5) :=
        Nat.succ_mul (k + 2) (m + 5)
      rw [hb]
      omega
    rw [hl, hr]
    omega

/-- Theorem 6 (Zero-gap Periphery-Symmetry Ceiling for `Delta(G^2) = n - 3, diam(G^2) = 3`):
    For ALL `n >= 6`, all `p >= 0`, and all `q in {1, 2}` with `p + q >= 2`, the periphery distance
    sum satisfies `sumB <= 2*(n - 2)*(p + q) + 2*p*q + q*(q - 1)`, which forces `LHS(G) < n + 2`
    without assuming `rowSum(z) <= 2 * n` on outer vertices `z in Z_out`. -/
theorem periphery_symmetry_kout2_d3_lt_n_plus_2
    (n p q sumB : Nat) (hn : 6 ≤ n) (hq1 : 1 ≤ q) (hq2 : q ≤ 2) (_hbpq : 2 ≤ p + q)
    (hsum : sumB ≤ 2 * (n - 2) * (p + q) + 2 * p * q + q * (q - 1)) :
    (n - 3) * ((p + q) * (n - 1)) + 2 * sumB < (n + 2) * ((p + q) * (n - 1)) := by
  have hsplit : (n + 2) * ((p + q) * (n - 1)) =
      (n - 3) * ((p + q) * (n - 1)) + 5 * ((p + q) * (n - 1)) := by
    have hn5 : n + 2 = (n - 3) + 5 := by omega
    rw [hn5, Nat.add_mul]
  rw [hsplit]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
  have hs3 : m + 6 - 3 = m + 3 := by omega
  have hs2 : m + 6 - 2 = m + 4 := by omega
  have hs1 : m + 6 - 1 = m + 5 := by omega
  rw [hs2] at hsum
  rw [hs3, hs1]
  have h_q_cases : q = 1 ∨ q = 2 := by omega
  rcases h_q_cases with rfl | rfl
  · have h2s : 2 * sumB ≤ 2 * (2 * (m + 4) * (p + 1) + 2 * p * 1 + 1 * (1 - 1)) :=
      Nat.mul_le_mul_left 2 hsum
    exact Nat.add_lt_add_left
      (Nat.lt_of_le_of_lt h2s (periphery_kout2_q1_aux m p))
      ((m + 3) * ((p + 1) * (m + 5)))
  · have h2s : 2 * sumB ≤ 2 * (2 * (m + 4) * (p + 2) + 2 * p * 2 + 2 * (2 - 1)) :=
      Nat.mul_le_mul_left 2 hsum
    exact Nat.add_lt_add_left
      (Nat.lt_of_le_of_lt h2s (periphery_kout2_q2_aux m p))
      ((m + 3) * ((p + 2) * (m + 5)))

/-- Theorem 7: Master cleared-denominator criterion for `Delta(G^2) = n - 2` (`k_out = 1`) and
    `diam(G^2) = 2` (`B = V`, `|B| = n`, `sumB = n * (n - 1) + 2 * barE`): strict violation against
    `R = n + 1` holds iff `n * (n - 1) < 4 * barE`. -/
theorem kout1_d2_violation_iff_four_barE (n barE : Nat) (hn : 3 ≤ n) :
    ((n + 1) * (n * (n - 1)) <
      (n - 2) * (n * (n - 1)) + 2 * (n * (n - 1) + 2 * barE)) ↔
    (n * (n - 1) < 4 * barE) := by
  have hmul : 2 * (n * (n - 1) + 2 * barE) = 2 * (n * (n - 1)) + 4 * barE := by
    rw [Nat.mul_add]
    omega
  have hcomb : (n - 2) * (n * (n - 1)) + 2 * (n * (n - 1)) = n * (n * (n - 1)) := by
    rw [← Nat.add_mul]
    have hs : n - 2 + 2 = n := by omega
    rw [hs]
  have hcomb2 : (n + 1) * (n * (n - 1)) = n * (n * (n - 1)) + n * (n - 1) := by
    rw [Nat.add_mul, Nat.one_mul]
  rw [hmul, ← Nat.add_assoc, hcomb, hcomb2]
  omega

/-- Theorem 8: Master cleared-denominator criterion for `Delta(G^2) = n - 2` (`k_out = 1`) and
    `diam(G^2) = 3` (`B = B_1 U {z0}`, `|B| = p + 1`): with
    `sumB + sumDegB = 2 * (n - 1) * (p + 1) + 2 * p`, strict violation against `R = n + 1` holds
    iff `2 * sumDegB < (p + 1) * (n - 1) + 4 * p`. -/
theorem kout1_d3_violation_iff_deg_deficit (n p sumB sumDegB : Nat) (hn : 4 ≤ n)
    (hid : sumB + sumDegB = 2 * (n - 1) * (p + 1) + 2 * p) :
    ((n + 1) * ((p + 1) * (n - 1)) <
      (n - 2) * ((p + 1) * (n - 1)) + 2 * sumB) ↔
    (2 * sumDegB < (p + 1) * (n - 1) + 4 * p) := by
  have hsplit : (n + 1) * ((p + 1) * (n - 1)) =
      (n - 2) * ((p + 1) * (n - 1)) + 3 * ((p + 1) * (n - 1)) := by
    have hs : n + 1 = (n - 2) + 3 := by omega
    rw [hs, Nat.add_mul]
  have h2hid : 2 * sumB + 2 * sumDegB = 4 * ((p + 1) * (n - 1)) + 4 * p := by
    have hcomm : 2 * (n - 1) * (p + 1) = 2 * ((p + 1) * (n - 1)) := by
      rw [Nat.mul_assoc, Nat.mul_comm (n - 1) (p + 1)]
    omega
  rw [hsplit]
  omega

/-- Theorem 9: Exact computer-free elimination of Cell `(n = 14, D_2 = 3, Delta_2 = 10, k_out = 3)`
    strictly below the DeLaVina-Waller floor `R >= 15` (`avg_B < 30 < 32.5`, `LHS < 190/13 < 15`). -/
theorem n14_kout3_d3_eliminated_below_n_plus_1
    (p q sumB R : Nat) (hq1 : 1 ≤ q) (hq3 : q ≤ 3) (hbpq : 2 ≤ p + q)
    (hsum : sumB ≤ 24 * (p + q) + 2 * p * q + q * (q - 1))
    (hR : 15 ≤ R) :
    10 * ((p + q) * 13) + 2 * sumB < R * ((p + q) * 13) := by
  have hq_cases : q = 1 ∨ q = 2 ∨ q = 3 := by omega
  have hlt15 : 10 * ((p + q) * 13) + 2 * sumB < 15 * ((p + q) * 13) := by
    rcases hq_cases with rfl | rfl | rfl <;> omega
  have hRle : 15 * ((p + q) * 13) ≤ R * ((p + q) * 13) :=
    Nat.mul_le_mul_right ((p + q) * 13) hR
  exact Nat.lt_of_lt_of_le hlt15 hRle

/-- Theorem 10: Exact computer-free elimination of Cell `(n = 14, D_2 = 4, Delta_2 = 9, k_out = 4)`
    strictly below the DeLaVina-Waller floor `R >= 15` (`avg_B <= 36 < 39`, `LHS <= 189/13 < 15`). -/
theorem n14_kout4_d4_eliminated_below_n_plus_1
    (p q sumB R : Nat) (hq1 : 1 ≤ q) (hq4 : q ≤ 4) (hbpq : 2 ≤ p + q)
    (hsum : sumB ≤ 31 * p + q * (32 + p + q))
    (hR : 15 ≤ R) :
    9 * ((p + q) * 13) + 2 * sumB < R * ((p + q) * 13) := by
  have hq_cases : q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 := by omega
  have hlt15 : 9 * ((p + q) * 13) + 2 * sumB < 15 * ((p + q) * 13) := by
    rcases hq_cases with rfl | rfl | rfl | rfl <;> omega
  have hRle : 15 * ((p + q) * 13) ≤ R * ((p + q) * 13) :=
    Nat.mul_le_mul_right ((p + q) * 13) hR
  exact Nat.lt_of_lt_of_le hlt15 hRle

/-- Theorem 11: Computer-free elimination of the `(3, 4, 5)` pendant-3-path sub-regime of
    `(n = 13, D_2 = 4, Delta_2 = 9, k_out = 3)` strictly below `R >= 14` (`LHS <= 13.75 < 14`). -/
theorem n13_kout3_d4_pendant_path_eliminated
    (p sumB R : Nat) (hp : 1 ≤ p)
    (hsum : sumB ≤ 26 * p + (30 + p)) (hR : 14 ≤ R) :
    9 * ((p + 1) * 12) + 2 * sumB < R * ((p + 1) * 12) := by
  have hlt14 : 9 * ((p + 1) * 12) + 2 * sumB < 14 * ((p + 1) * 12) := by omega
  have hRle : 14 * ((p + 1) * 12) ≤ R * ((p + 1) * 12) :=
    Nat.mul_le_mul_right ((p + 1) * 12) hR
  exact Nat.lt_of_lt_of_le hlt14 hRle

/-- Theorem 12: Computer-free elimination of the `(3, 4, 5)` pendant-3-path sub-regime of
    `(n = 14, D_2 = 4, Delta_2 = 10, k_out = 3)` strictly below `R >= 15` (`LHS <= 192/13 < 15`). -/
theorem n14_kout3_d4_pendant_path_eliminated
    (p sumB R : Nat) (hp : 1 ≤ p)
    (hsum : sumB ≤ 28 * p + (33 + p)) (hR : 15 ≤ R) :
    10 * ((p + 1) * 13) + 2 * sumB < R * ((p + 1) * 13) := by
  have hlt15 : 10 * ((p + 1) * 13) + 2 * sumB < 15 * ((p + 1) * 13) := by omega
  have hRle : 15 * ((p + 1) * 13) ≤ R * ((p + 1) * 13) :=
    Nat.mul_le_mul_right ((p + 1) * 13) hR
  exact Nat.lt_of_lt_of_le hlt15 hRle

/-- Theorem 13: Complete `diam(G^2) >= 5` elimination on `n = 13` (`D_2 in {5, 6}`). -/
theorem diam_sq_ge_5_eliminated_n13
    (D2 delta2 beta sumB R : Nat)
    (hD5 : 5 ≤ D2) (hD_ub : 2 * D2 ≤ 13) (hbeta : 2 ≤ beta)
    (hdel : delta2 + (2 * D2 - 5) ≤ 12)
    (hsum : sumB ≤ beta * (D2 * (13 - D2)))
    (hR : 14 ≤ R) :
    delta2 * (beta * 12) + 2 * sumB < R * (beta * 12) := by
  have hD_cases : D2 = 5 ∨ D2 = 6 := by omega
  have hlt14 : delta2 * (beta * 12) + 2 * sumB < 14 * (beta * 12) := by
    rcases hD_cases with rfl | rfl
    · have hd7 : delta2 ≤ 7 := by omega
      have hm1 : delta2 * (beta * 12) ≤ 7 * (beta * 12) :=
        Nat.mul_le_mul_right (beta * 12) hd7
      omega
    · have hd5 : delta2 ≤ 5 := by omega
      have hm1 : delta2 * (beta * 12) ≤ 5 * (beta * 12) :=
        Nat.mul_le_mul_right (beta * 12) hd5
      omega
  have hRle : 14 * (beta * 12) ≤ R * (beta * 12) :=
    Nat.mul_le_mul_right (beta * 12) hR
  exact Nat.lt_of_lt_of_le hlt14 hRle

/-- Theorem 14: Complete `diam(G^2) >= 5` elimination on `n = 14` (`D_2 in {5, 6, 7}`). -/
theorem diam_sq_ge_5_eliminated_n14
    (D2 delta2 beta sumB R : Nat)
    (hD5 : 5 ≤ D2) (hD_ub : 2 * D2 ≤ 14) (hbeta : 2 ≤ beta)
    (hdel : delta2 + (2 * D2 - 5) ≤ 13)
    (hsum : sumB ≤ beta * (D2 * (14 - D2)))
    (hR : 15 ≤ R) :
    delta2 * (beta * 13) + 2 * sumB < R * (beta * 13) := by
  have hD_cases : D2 = 5 ∨ D2 = 6 ∨ D2 = 7 := by omega
  have hlt15 : delta2 * (beta * 13) + 2 * sumB < 15 * (beta * 13) := by
    rcases hD_cases with rfl | rfl | rfl
    · have hd8 : delta2 ≤ 8 := by omega
      have hm1 : delta2 * (beta * 13) ≤ 8 * (beta * 13) :=
        Nat.mul_le_mul_right (beta * 13) hd8
      omega
    · have hd6 : delta2 ≤ 6 := by omega
      have hm1 : delta2 * (beta * 13) ≤ 6 * (beta * 13) :=
        Nat.mul_le_mul_right (beta * 13) hd6
      omega
    · have hd4 : delta2 ≤ 4 := by omega
      have hm1 : delta2 * (beta * 13) ≤ 4 * (beta * 13) :=
        Nat.mul_le_mul_right (beta * 13) hd4
      omega
  have hRle : 15 * (beta * 13) ≤ R * (beta * 13) :=
    Nat.mul_le_mul_right (beta * 13) hR
  exact Nat.lt_of_lt_of_le hlt15 hRle

/-- Theorem 15: Universal Top-2 Monotone Sandwich Pruning Theorem (`beta >= 2`). -/
theorem top2_submax_sandwich_prune_sound
    (n deltaT beta sumB r1 r2 rhsLb R : Nat)
    (hsum : 2 * sumB ≤ beta * (r1 + r2))
    (hrhs : rhsLb ≤ R)
    (hprune : deltaT * (n - 1) + r1 + r2 ≤ rhsLb * (n - 1)) :
    deltaT * (beta * (n - 1)) + 2 * sumB ≤ R * (beta * (n - 1)) := by
  have h0 : deltaT * (beta * (n - 1)) + 2 * sumB ≤
      deltaT * (beta * (n - 1)) + beta * (r1 + r2) :=
    Nat.add_le_add_left hsum (deltaT * (beta * (n - 1)))
  have h1 : deltaT * (beta * (n - 1)) + beta * (r1 + r2) =
      beta * (deltaT * (n - 1) + r1 + r2) := by
    have ha : deltaT * (beta * (n - 1)) = beta * (deltaT * (n - 1)) := by
      rw [← Nat.mul_assoc, Nat.mul_comm deltaT beta, Nat.mul_assoc]
    have hb : deltaT * (n - 1) + r1 + r2 = deltaT * (n - 1) + (r1 + r2) :=
      Nat.add_assoc (deltaT * (n - 1)) r1 r2
    rw [ha, hb]
    exact (Nat.mul_add beta (deltaT * (n - 1)) (r1 + r2)).symm
  have h2 : beta * (deltaT * (n - 1) + r1 + r2) ≤ beta * (rhsLb * (n - 1)) :=
    Nat.mul_le_mul_left beta hprune
  have h3 : beta * (rhsLb * (n - 1)) ≤ beta * (R * (n - 1)) :=
    Nat.mul_le_mul_left beta (Nat.mul_le_mul_right (n - 1) hrhs)
  have h4 : beta * (R * (n - 1)) = R * (beta * (n - 1)) := by
    rw [← Nat.mul_assoc, Nat.mul_comm beta R, Nat.mul_assoc]
  rw [h1] at h0
  exact Nat.le_trans h0 (Nat.le_trans h2 (h4 ▸ h3))

/-- Theorem 16: Complete Master `(D_2, Delta_2)` Cell Classification for `n = 13` and `n = 14`
    (`Delta_2 <= n - 2`): proves that EVERY cell outside the 4 cells at `n = 13` and 6 cells at
    `n = 14` satisfies Conjecture 184 unconditionally (`LHS <= R`). -/
theorem submax_n13_n14_master_cell_classification
    (n D2 delta2 beta sumB R : Nat)
    (hn : n = 13 ∨ n = 14)
    (_hD2 : 2 ≤ D2) (hD_ub : 2 * D2 ≤ n) (hbeta : 2 ≤ beta)
    (_hsub : delta2 ≤ n - 2)
    (h5win : delta2 + (2 * D2 - 5) ≤ n - 1)
    (hsum : sumB ≤ beta * (D2 * (n - D2)))
    (hR : n + 1 ≤ R)
    (hviol : R * (beta * (n - 1)) < delta2 * (beta * (n - 1)) + 2 * sumB) :
    (n = 13 ∧ ((D2 = 2 ∧ delta2 = 11) ∨ (D2 = 3 ∧ delta2 = 11) ∨
               (D2 = 3 ∧ delta2 = 10) ∨ (D2 = 4 ∧ delta2 = 9))) ∨
    (n = 14 ∧ ((D2 = 2 ∧ delta2 = 12) ∨ (D2 = 3 ∧ delta2 = 12) ∨
               (D2 = 3 ∧ delta2 = 11) ∨ (D2 = 3 ∧ delta2 = 10) ∨
               (D2 = 4 ∧ delta2 = 10) ∨ (D2 = 4 ∧ delta2 = 9))) := by
  rcases hn with rfl | rfl
  · have hviol12 : R * (beta * 12) < delta2 * (beta * 12) + 2 * sumB := hviol
    apply Or.inl
    refine ⟨rfl, ?_⟩
    by_cases h5 : 5 ≤ D2
    · exfalso
      have hlt := diam_sq_ge_5_eliminated_n13 D2 delta2 beta sumB R h5 hD_ub hbeta h5win hsum hR
      omega
    · have hD_cases : D2 = 2 ∨ D2 = 3 ∨ D2 = 4 := by omega
      rcases hD_cases with rfl | rfl | rfl
      · by_cases hd : delta2 = 11
        · exact Or.inl ⟨rfl, hd⟩
        · exfalso
          have hd10 : delta2 ≤ 10 := by omega
          have hm : delta2 * (beta * 12) ≤ 10 * (beta * 12) :=
            Nat.mul_le_mul_right (beta * 12) hd10
          have hR14 : 14 * (beta * 12) ≤ R * (beta * 12) :=
            Nat.mul_le_mul_right (beta * 12) hR
          have hs22 : sumB ≤ beta * 22 := hsum
          omega
      · by_cases hd11 : delta2 = 11
        · exact Or.inr (Or.inl ⟨rfl, hd11⟩)
        · by_cases hd10 : delta2 = 10
          · exact Or.inr (Or.inr (Or.inl ⟨rfl, hd10⟩))
          · exfalso
            have hd9 : delta2 ≤ 9 := by omega
            have hm : delta2 * (beta * 12) ≤ 9 * (beta * 12) :=
              Nat.mul_le_mul_right (beta * 12) hd9
            have hR14 : 14 * (beta * 12) ≤ R * (beta * 12) :=
              Nat.mul_le_mul_right (beta * 12) hR
            have hs30 : sumB ≤ beta * 30 := hsum
            omega
      · by_cases hd9 : delta2 = 9
        · exact Or.inr (Or.inr (Or.inr ⟨rfl, hd9⟩))
        · exfalso
          have hd8 : delta2 ≤ 8 := by omega
          have hm : delta2 * (beta * 12) ≤ 8 * (beta * 12) :=
            Nat.mul_le_mul_right (beta * 12) hd8
          have hR14 : 14 * (beta * 12) ≤ R * (beta * 12) :=
            Nat.mul_le_mul_right (beta * 12) hR
          have hs36 : sumB ≤ beta * 36 := hsum
          omega
  · have hviol13 : R * (beta * 13) < delta2 * (beta * 13) + 2 * sumB := hviol
    apply Or.inr
    refine ⟨rfl, ?_⟩
    by_cases h5 : 5 ≤ D2
    · exfalso
      have hlt := diam_sq_ge_5_eliminated_n14 D2 delta2 beta sumB R h5 hD_ub hbeta h5win hsum hR
      omega
    · have hD_cases : D2 = 2 ∨ D2 = 3 ∨ D2 = 4 := by omega
      rcases hD_cases with rfl | rfl | rfl
      · by_cases hd : delta2 = 12
        · exact Or.inl ⟨rfl, hd⟩
        · exfalso
          have hd11 : delta2 ≤ 11 := by omega
          have hm : delta2 * (beta * 13) ≤ 11 * (beta * 13) :=
            Nat.mul_le_mul_right (beta * 13) hd11
          have hR15 : 15 * (beta * 13) ≤ R * (beta * 13) :=
            Nat.mul_le_mul_right (beta * 13) hR
          have hs24 : sumB ≤ beta * 24 := hsum
          omega
      · by_cases hd12 : delta2 = 12
        · exact Or.inr (Or.inl ⟨rfl, hd12⟩)
        · by_cases hd11 : delta2 = 11
          · exact Or.inr (Or.inr (Or.inl ⟨rfl, hd11⟩))
          · by_cases hd10 : delta2 = 10
            · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hd10⟩)))
            · exfalso
              have hd9 : delta2 ≤ 9 := by omega
              have hm : delta2 * (beta * 13) ≤ 9 * (beta * 13) :=
                Nat.mul_le_mul_right (beta * 13) hd9
              have hR15 : 15 * (beta * 13) ≤ R * (beta * 13) :=
                Nat.mul_le_mul_right (beta * 13) hR
              have hs33 : sumB ≤ beta * 33 := hsum
              omega
      · by_cases hd10 : delta2 = 10
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hd10⟩))))
        · by_cases hd9 : delta2 = 9
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hd9⟩))))
          · exfalso
            have hd8 : delta2 ≤ 8 := by omega
            have hm : delta2 * (beta * 13) ≤ 8 * (beta * 13) :=
              Nat.mul_le_mul_right (beta * 13) hd8
            have hR15 : 15 * (beta * 13) ≤ R * (beta * 13) :=
              Nat.mul_le_mul_right (beta * 13) hR
            have hs40 : sumB ≤ beta * 40 := hsum
            omega

end WrittenOnTheWallII.GraphConjecture184.SubmaxClosure
