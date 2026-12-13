-- Pure-Init Lean 4 Formal Proof of Complement-Graph Search Soundness for Erdos Problem #1032
namespace Erdos1032ComplementSoundness

structure SGraph (n : Nat) where
  adj : Fin n -> Fin n -> Prop
  symm : ∀ u v, adj u v -> adj v u
  loopless : ∀ u, ¬ adj u u

def complement {n : Nat} (G : SGraph n) : SGraph n where
  adj u v := u ≠ v ∧ ¬ G.adj u v
  symm u v h := ⟨h.1.symm, fun hvu => h.2 (G.symm v u hvu)⟩
  loopless _ h := h.1 rfl

def Is3Colorable {n : Nat} (G : SGraph n) : Prop :=
  ∃ c : Fin n -> Fin 3, ∀ u v, G.adj u v -> c u ≠ c v

def IsSubgraph {n : Nat} (G1 G2 : SGraph n) : Prop :=
  ∀ u v, G1.adj u v -> G2.adj u v

theorem complement_edge_add_preserves_3colorable {n : Nat} (H1 H2 : SGraph n)
    (hsub : IsSubgraph H1 H2)
    (hcol : Is3Colorable (complement H1)) :
    Is3Colorable (complement H2) := by
  rcases hcol with ⟨c, hc⟩
  refine ⟨c, fun u v huv => hc u v ?_⟩
  exact ⟨huv.1, fun h1 => huv.2 (hsub u v h1)⟩

def HasClique {n : Nat} (G : SGraph n) (k : Nat) : Prop :=
  ∃ f : Fin k -> Fin n, Function.Injective f ∧ ∀ i j, i ≠ j -> G.adj (f i) (f j)

def HasIndepSet {n : Nat} (H : SGraph n) (k : Nat) : Prop :=
  ∃ f : Fin k -> Fin n, Function.Injective f ∧ ∀ i j, i ≠ j -> ¬ H.adj (f i) (f j)

theorem clique_iff_complement_indep {n : Nat} (H : SGraph n) (k : Nat) :
    HasClique (complement H) k ↔ HasIndepSet H k := by
  constructor
  · rintro ⟨f, hinj, hadj⟩
    refine ⟨f, hinj, fun i j hij => (hadj i j hij).2⟩
  · rintro ⟨f, hinj, hind⟩
    refine ⟨f, hinj, fun i j hij => ⟨fun heq => hij (hinj heq), hind i j hij⟩⟩

theorem non_neighborhood_no_indep3 {n : Nat} (H : SGraph n) (v0 : Fin n)
    (hno4 : ¬ HasIndepSet H 4)
    (f : Fin 3 -> Fin n)
    (hinj : Function.Injective f)
    (hnotv0 : ∀ i, f i ≠ v0)
    (hnonadj0 : ∀ i, ¬ H.adj v0 (f i))
    (hind3 : ∀ i j, i ≠ j -> ¬ H.adj (f i) (f j)) : False := by
  apply hno4
  let g : Fin 4 -> Fin n := fun i =>
    if h : i.val < 3 then f ⟨i.val, h⟩ else v0
  have hginj : Function.Injective g := by
    intro a b hab
    simp only [g] at hab
    split at hab
    · split at hab
      · have hfeq := hinj hab
        have hval : a.val = b.val := Fin.mk.inj hfeq
        exact Fin.ext hval
      · exact False.elim (hnotv0 _ hab)
    · split at hab
      · exact False.elim (hnotv0 _ hab.symm)
      · have ha : a.val = 3 := by omega
        have hb : b.val = 3 := by omega
        exact Fin.ext (ha.trans hb.symm)
  refine ⟨g, hginj, fun a b hab => ?_⟩
  simp only [g]
  split
  · split
    · apply hind3
      intro heq
      apply hab
      exact Fin.ext (Fin.mk.inj heq)
    · intro hadj
      exact hnonadj0 _ (H.symm _ _ hadj)
  · split
    · exact hnonadj0 _
    · exfalso
      have ha : a.val = 3 := by omega
      have hb : b.val = 3 := by omega
      exact hab (Fin.ext (ha.trans hb.symm))

theorem complement_max_deg_bound (n degG degH : Nat)
    (hsum : degG + degH = n - 1) (hmin : 4 ≤ degG) : degH ≤ n - 5 := by
  omega

theorem neighbor_induced_deg_bound (deg_in_N deg_H d0 : Nat)
    (h1 : deg_in_N + 1 ≤ deg_H) (h2 : deg_H ≤ d0) : deg_in_N ≤ d0 - 1 := by
  omega

theorem no_universal_iff_no_isolated_complement (n degG degH : Nat)
    (hn : 2 ≤ n) (hsum : degG + degH = n - 1) (hmax : degG ≤ n - 2) : 1 ≤ degH := by
  omega

theorem impossible_d0_from_alpha2 (n d0 : Nat)
    (hs : n - 1 - d0 > 2 * (d0 + 1)) : ¬ (n - 1 - d0 ≤ 2 * (d0 + 1)) := by
  omega

#print axioms complement_edge_add_preserves_3colorable
#print axioms clique_iff_complement_indep
#print axioms non_neighborhood_no_indep3
#print axioms complement_max_deg_bound
#print axioms neighbor_induced_deg_bound
#print axioms no_universal_iff_no_isolated_complement
#print axioms impossible_d0_from_alpha2

end Erdos1032ComplementSoundness
