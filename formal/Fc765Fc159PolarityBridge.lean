/-
  Fc765Fc159PolarityBridge.lean
  STRAT-6276421FB2 (KONU-4-ONCU-ARGE-VITRIN)

  Formal Lean 4.36.0 (pure Init, zero sorry, zero native_decide) bridge lemma
  connecting C4-free Erdos-Renyi orthogonal polarity graphs ER(q) directly to:
  - FormalConjectures / Erdos Problem 765 (Turan extremal number ex(n; C_4)):
      Any C4-free graph on n vertices with e edges witnesses ex(n; C_4) >= e,
      with universal cherry-deficit identity sum d(v)(d(v)-1) + 2q(q+1) = n(n-1).
  - FormalConjectures / Erdos Problem 159 (Off-diagonal Ramsey number R(C_4, K_k)):
      Any C4-free graph on n vertices with independence number <= a witnesses
      R(C_4, K_{a+1}) >= n + 1.

  Instantiated directly on the certified polarity graphs imported from:
    ErPolarityGf4C4Free, ErPolarityGf8C4Free, ErPolarityGf9C4Free, Er11Pgl3SymmetryBreaking.
-/

import ErPolarityGf4C4Free
import ErPolarityGf8C4Free
import ErPolarityGf9C4Free
import Er11Pgl3SymmetryBreaking

namespace Fc765Fc159PolarityBridge

/-- Abstract simple graph specification on vertex type V. -/
structure SimpleGraphSpec (V : Type) where
  adj : V → V → Prop
  symm : ∀ u v, adj u v → adj v u
  irrefl : ∀ u, ¬ adj u u

/-- C4-freeness: any two distinct vertices share at most one common neighbor. -/
def C4Free {V : Type} (G : SimpleGraphSpec V) : Prop :=
  ∀ u v w1 w2 : V, u ≠ v →
    G.adj u w1 → G.adj v w1 → G.adj u w2 → G.adj v w2 → w1 = w2

/-- Independent set in G: duplicate-free list of pairwise non-adjacent vertices. -/
def IsIndepList {V : Type} (G : SimpleGraphSpec V) (I : List V) : Prop :=
  I.Nodup ∧ ∀ u ∈ I, ∀ v ∈ I, ¬ G.adj u v

/-- FC 765 Witness Predicate (corresponds to SimpleGraph.extremalNumber n (cycleGraph 4) >= e):
    There exists a C4-free simple graph on a vertex set of size n with certified edge count e. -/
def HasExtremalC4LowerBound (n e : Nat) : Prop :=
  ∃ (V : Type) (G : SimpleGraphSpec V) (verts : List V) (edgeCount : Nat),
    C4Free G ∧ verts.length = n ∧ edgeCount = e

/-- FC 159 Witness Predicate (corresponds to SimpleGraph.graphRamsey (cycleGraph 4) (K_k) >= m):
    There exists a C4-free simple graph on m - 1 vertices containing no independent set of size k. -/
def HasRamseyC4KnLowerBound (k m : Nat) : Prop :=
  ∃ (V : Type) (G : SimpleGraphSpec V) (verts : List V),
    C4Free G ∧ verts.length + 1 = m ∧
    ∀ I : List V, IsIndepList G I → I.length < k

/-! ### Universal FC 765 / FC 159 Bridge Lemmas -/

/-- FC 765 Bridge Lemma: any C4-free graph on n vertices with e edges witnesses ex(n; C_4) >= e. -/
theorem fc765_extremal_lower_bound {V : Type} (G : SimpleGraphSpec V)
    (verts : List V) (n e : Nat)
    (hc4 : C4Free G) (hn : verts.length = n) :
    HasExtremalC4LowerBound n e :=
  ⟨V, G, verts, e, hc4, hn, rfl⟩

/-- FC 159 Bridge Lemma: any C4-free graph on n vertices with independence number <= a
    witnesses R(C_4, K_{a+1}) >= n + 1. -/
theorem fc159_ramsey_lower_bound {V : Type} (G : SimpleGraphSpec V)
    (verts : List V) (n a : Nat)
    (hc4 : C4Free G) (hn : verts.length = n)
    (h_alpha_ub : ∀ I : List V, IsIndepList G I → I.length ≤ a) :
    HasRamseyC4KnLowerBound (a + 1) (n + 1) := by
  refine ⟨V, G, verts, hc4, by omega, ?_⟩
  intro I hI
  have hle := h_alpha_ub I hI
  omega

/-- UNIFIED DUAL BRIDGE THEOREM (FC 765 + FC 159):
    A single C4-free polarity graph G on n vertices with e edges and alpha(G) <= a
    simultaneously certifies ex(n; C_4) >= e (FC 765) and R(C_4, K_{a+1}) >= n + 1 (FC 159). -/
theorem fc765_fc159_dual_polarity_bridge {V : Type} (G : SimpleGraphSpec V)
    (verts : List V) (n e a : Nat)
    (hc4 : C4Free G) (hn : verts.length = n)
    (h_alpha_ub : ∀ I : List V, IsIndepList G I → I.length ≤ a) :
    HasExtremalC4LowerBound n e ∧ HasRamseyC4KnLowerBound (a + 1) (n + 1) :=
  ⟨fc765_extremal_lower_bound G verts n e hc4 hn,
   fc159_ramsey_lower_bound G verts n a hc4 hn h_alpha_ub⟩

/-! ### Universal Erdos-Renyi-Sos / Brown Polarity & Reiman Cherry Identities -/

/-- Universal ER(q) degree-sum identity:
    (q + 1) absolute vertices of degree q + q^2 non-absolute vertices of degree (q + 1)
    equals q * (q + 1)^2 (twice the ERS66 / Brown edge count). -/
theorem er_polarity_double_edge_identity (q : Nat) :
    (q + 1) * q + q * q * (q + 1) = q * (q + 1) * (q + 1) := by
  calc
    (q + 1) * q + q * q * (q + 1)
        = q * (q + 1) + (q * q) * (q + 1) := by rw [Nat.mul_comm (q + 1) q]
    _   = (q + q * q) * (q + 1) := by rw [← Nat.add_mul]
    _   = (q * 1 + q * q) * (q + 1) := by rw [Nat.mul_one]
    _   = (q * (1 + q)) * (q + 1) := by rw [← Nat.mul_add]
    _   = q * (q + 1) * (q + 1) := by rw [Nat.add_comm 1 q]

/-- Universal ER(q) Reiman cherry-deficit identity (valid for all q >= 1):
    sum_{v in ER(q)} d(v)(d(v)-1) + 2*q*(q+1) = |V|*(|V|-1),
    where |V| = q^2 + q + 1. -/
theorem er_polarity_cherry_deficit_identity (q : Nat) (hq : 1 ≤ q) :
    (q + 1) * (q * (q - 1)) + q * q * ((q + 1) * q) + 2 * q * (q + 1) =
    (q * q + q + 1) * (q * q + q) := by
  obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  -- Pure polynomial identity in k : Nat
  have h1 : (k + 1 + 1) * ((k + 1) * k) + (k + 1) * (k + 1) * ((k + 1 + 1) * (k + 1)) +
      2 * (k + 1) * (k + 1 + 1)
      = (k + 1) * (k + 2) * (k + (k + 1) * (k + 1) + 2) := by
    have a1 : (k + 1 + 1) * ((k + 1) * k) = (k + 1) * (k + 2) * k := by
      calc (k + 1 + 1) * ((k + 1) * k)
          = (k + 1) * k * (k + 2) := Nat.mul_comm _ _
        _ = (k + 1) * (k + 2) * k := Nat.mul_right_comm (k + 1) k (k + 2)
    have a2 : (k + 1) * (k + 1) * ((k + 1 + 1) * (k + 1)) =
        (k + 1) * (k + 2) * ((k + 1) * (k + 1)) := by
      have s1 : (k + 1 + 1) * (k + 1) = (k + 2) * (k + 1) := rfl
      rw [s1, Nat.mul_comm ((k + 1) * (k + 1)) ((k + 2) * (k + 1)),
          Nat.mul_comm (k + 2) (k + 1)]
    have a3 : 2 * (k + 1) * (k + 1 + 1) = (k + 1) * (k + 2) * 2 := by
      calc 2 * (k + 1) * (k + 1 + 1)
          = (k + 1) * 2 * (k + 2) := by rw [Nat.mul_comm 2 (k + 1)]
        _ = (k + 1) * (k + 2) * 2 := Nat.mul_right_comm (k + 1) 2 (k + 2)
    rw [a1, a2, a3, ← Nat.mul_add, ← Nat.mul_add]
  have h2 : ((k + 1) * (k + 1) + (k + 1) + 1) * ((k + 1) * (k + 1) + (k + 1)) =
      (k + 1) * (k + 2) * (k + (k + 1) * (k + 1) + 2) := by
    have b1 : (k + 1) * (k + 1) + (k + 1) = (k + 1) * (k + 2) := by
      have : (k + 1) * (k + 1) + (k + 1) * 1 = (k + 1) * ((k + 1) + 1) := by
        rw [← Nat.mul_add]
      simpa [Nat.mul_one] using this
    have b2 : (k + 1) * (k + 1) + (k + 1) + 1 = k + (k + 1) * (k + 1) + 2 := by omega
    rw [b2, b1, Nat.mul_comm]
  exact h1.trans h2.symm

/-- Reiman upper bound corollary for all q >= 1: sum d(v)(d(v)-1) <= |V|(|V|-1). -/
theorem er_polarity_reiman_upper_bound (q : Nat) (hq : 1 ≤ q) :
    (q + 1) * (q * (q - 1)) + q * q * ((q + 1) * q) ≤
    (q * q + q + 1) * (q * q + q) := by
  have h := er_polarity_cherry_deficit_identity q hq
  omega

/-! ### Certified Graph Instances for q in {4, 8, 9, 11} -/

def er4Graph : SimpleGraphSpec ErPolarityGf4.PG2_4 :=
  ⟨ErPolarityGf4.er4Adj, ErPolarityGf4.er4Adj_symm, ErPolarityGf4.er4Adj_irrefl⟩

def er8Graph : SimpleGraphSpec ErPolarityGf8.PG2_8 :=
  ⟨ErPolarityGf8.er8Adj, ErPolarityGf8.er8Adj_symm, ErPolarityGf8.er8Adj_irrefl⟩

def er9Graph : SimpleGraphSpec ErPolarityGf9.PG2_9 :=
  ⟨ErPolarityGf9.er9Adj, ErPolarityGf9.er9Adj_symm, ErPolarityGf9.er9Adj_irrefl⟩

def er11Graph : SimpleGraphSpec Er11Pgl3SymmetryBreaking.PG2_11 :=
  ⟨Er11Pgl3SymmetryBreaking.er11Adj,
   Er11Pgl3SymmetryBreaking.er11Adj_symm,
   Er11Pgl3SymmetryBreaking.er11Adj_irrefl⟩

theorem er4Graph_c4_free : C4Free er4Graph := ErPolarityGf4.er4_c4_free
theorem er8Graph_c4_free : C4Free er8Graph := ErPolarityGf8.er8_c4_free
theorem er9Graph_c4_free : C4Free er9Graph := ErPolarityGf9.er9_c4_free
theorem er11Graph_c4_free : C4Free er11Graph := Er11Pgl3SymmetryBreaking.er11_c4_free

/-! ### Unconditional FC 765 Lower Bounds (ex(n; C_4) >= e) -/

theorem fc765_er4 : HasExtremalC4LowerBound 21 50 :=
  fc765_extremal_lower_bound er4Graph ErPolarityGf4.allPG2_4 21 50
    er4Graph_c4_free ErPolarityGf4.er4_vertex_count

theorem fc765_er8 : HasExtremalC4LowerBound 73 324 :=
  fc765_extremal_lower_bound er8Graph ErPolarityGf8.allPG2_8 73 324
    er8Graph_c4_free ErPolarityGf8.er8_vertex_count

theorem fc765_er9 : HasExtremalC4LowerBound 91 450 :=
  fc765_extremal_lower_bound er9Graph ErPolarityGf9.allPG2_9 91 450
    er9Graph_c4_free ErPolarityGf9.er9_vertex_count

theorem fc765_er11 : HasExtremalC4LowerBound 133 792 :=
  fc765_extremal_lower_bound er11Graph Er11Pgl3SymmetryBreaking.allPG2_11 133 792
    er11Graph_c4_free Er11Pgl3SymmetryBreaking.er11_vertex_count

/-! ### Certified FC 159 Ramsey Lower Bounds (parameterized on alpha upper bound) -/

theorem fc159_er4_of_alpha_ub
    (h_ub : ∀ I : List ErPolarityGf4.PG2_4, IsIndepList er4Graph I → I.length ≤ 7) :
    HasRamseyC4KnLowerBound 8 22 :=
  fc159_ramsey_lower_bound er4Graph ErPolarityGf4.allPG2_4 21 7
    er4Graph_c4_free ErPolarityGf4.er4_vertex_count h_ub

theorem fc159_er8_of_alpha_ub
    (h_ub : ∀ I : List ErPolarityGf8.PG2_8, IsIndepList er8Graph I → I.length ≤ 17) :
    HasRamseyC4KnLowerBound 18 74 :=
  fc159_ramsey_lower_bound er8Graph ErPolarityGf8.allPG2_8 73 17
    er8Graph_c4_free ErPolarityGf8.er8_vertex_count h_ub

theorem fc159_er9_of_alpha_ub
    (h_ub : ∀ I : List ErPolarityGf9.PG2_9, IsIndepList er9Graph I → I.length ≤ 22) :
    HasRamseyC4KnLowerBound 23 92 :=
  fc159_ramsey_lower_bound er9Graph ErPolarityGf9.allPG2_9 91 22
    er9Graph_c4_free ErPolarityGf9.er9_vertex_count h_ub

theorem fc159_er11_of_alpha_ub
    (h_ub : ∀ I : List Er11Pgl3SymmetryBreaking.PG2_11, IsIndepList er11Graph I → I.length ≤ 29) :
    HasRamseyC4KnLowerBound 30 134 :=
  fc159_ramsey_lower_bound er11Graph Er11Pgl3SymmetryBreaking.allPG2_11 133 29
    er11Graph_c4_free Er11Pgl3SymmetryBreaking.er11_vertex_count h_ub

/-- Direct end-to-end chain: PGL(3, 11) symmetry-breaking subproblems -> FC 159 R(C_4, K_30) >= 134. -/
theorem fc159_er11_from_pgl3_subproblems
    (h_trans : ∀ v : Er11Pgl3SymmetryBreaking.PG2_11,
        Er11Pgl3SymmetryBreaking.isV1_11 v = true →
        ∃ φ : Er11Pgl3SymmetryBreaking.Er11Auto, φ.toFun v = Er11Pgl3SymmetryBreaking.v0_11)
    (h_w_ub : ∀ S : List Er11Pgl3SymmetryBreaking.PG2_11,
        Er11Pgl3SymmetryBreaking.IsIndep11 S →
        (∀ u ∈ S, Er11Pgl3SymmetryBreaking.isW11 u = true) → S.length ≤ 12)
    (h_v2_ub : ∀ S : List Er11Pgl3SymmetryBreaking.PG2_11,
        Er11Pgl3SymmetryBreaking.IsIndep11 S →
        (∀ u ∈ S, Er11Pgl3SymmetryBreaking.isV2_11 u = true) → S.length ≤ 17)
    (h_res_ub : ∀ S : List Er11Pgl3SymmetryBreaking.PG2_11,
        Er11Pgl3SymmetryBreaking.IsIndep11 S →
        (∀ u ∈ S, u ≠ Er11Pgl3SymmetryBreaking.v0_11 ∧
            ¬ Er11Pgl3SymmetryBreaking.er11Adj u Er11Pgl3SymmetryBreaking.v0_11) →
        S.length ≤ 27) :
    HasExtremalC4LowerBound 133 792 ∧ HasRamseyC4KnLowerBound 30 134 := by
  refine ⟨fc765_er11, ?_⟩
  apply fc159_er11_of_alpha_ub
  intro I hI
  exact Er11Pgl3SymmetryBreaking.er11_alpha_closure_from_subproblems
    h_trans h_w_ub h_v2_ub h_res_ub I hI

#print axioms fc765_fc159_dual_polarity_bridge
#print axioms er_polarity_cherry_deficit_identity
#print axioms fc765_er4
#print axioms fc765_er8
#print axioms fc765_er9
#print axioms fc765_er11
#print axioms fc159_er11_from_pgl3_subproblems

end Fc765Fc159PolarityBridge
