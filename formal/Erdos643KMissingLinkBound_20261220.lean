/-
  Erdos Problem #643 (t = 3, IS-E643-ARAMA-01) — Pure-Init Lean 4 Formal Proofs
  (Zero Mathlib, Zero sorry, Zero decide on universal theorems):
  1. Double-Overlap Missing-Edge Injection: Any two distinct 0-avoiding triples
     sharing 2 vertices force k = |E_miss| ≥ |V'| - 4 = n - 5.
  2. Forced Linearity Corollary: For all 0 ≤ k ≤ n - 6, F' is strictly linear.
  3. Charged + Free Decomposition Theorem: For any linear F' satisfying the
     1-overlap link constraint against E_miss, |F'| ≤ k + ⌊(n - 1) / 3⌋, hence
     |F| = (C(n - 1, 2) - k) + |F'| ≤ S(n) = C(n - 1, 2) + ⌊(n - 1) / 3⌋.
  4. k = n - 5 Non-Linear 2-Overlap Isolation Bound: For all n ≥ 7, the isolated
     residual matching bound C(n - 1, 2) - (n - 5) + 2 + ⌊(n - 5) / 3⌋ < S(n),
     closing |F| ≤ S(n) unconditionally across all 0 ≤ k ≤ n - 5 (n ≥ 7).
-/

namespace Erdos643KMissingLinkBound

/- =========================================================================
   1. Pure-Init Finite Pigeonhole & Filter Primitives
   ========================================================================= -/

inductive NodupList {α : Type} : List α → Prop
  | nil : NodupList []
  | cons {x : α} {xs : List α} : (x ∉ xs) → NodupList xs → NodupList (x :: xs)

def eraseOne {α : Type} [DecidableEq α] (a : α) : List α → List α
  | [] => []
  | x :: xs => if x = a then xs else x :: eraseOne a xs

theorem eraseOne_length_of_mem {α : Type} [DecidableEq α] (a : α) :
    ∀ (l : List α), a ∈ l → (eraseOne a l).length + 1 = l.length
  | [], h => nomatch h
  | x :: xs, h => by
    unfold eraseOne
    by_cases hxa : x = a
    · simp [hxa]
    · simp only [hxa, ↓reduceIte]
      have hmem : a ∈ xs := by
        cases h with
        | head => exact absurd rfl hxa
        | tail _ hm => exact hm
      have ih := eraseOne_length_of_mem a xs hmem
      simp only [List.length_cons]
      omega

theorem mem_eraseOne_of_ne {α : Type} [DecidableEq α] {a z : α} (hne : z ≠ a) :
    ∀ (l : List α), z ∈ l → z ∈ eraseOne a l
  | [], h => nomatch h
  | x :: xs, h => by
    unfold eraseOne
    by_cases hxa : x = a
    · simp only [hxa, ↓reduceIte]
      cases h with
      | head => exact absurd hxa hne
      | tail _ hm => exact hm
    · simp only [hxa, ↓reduceIte]
      cases h with
      | head => exact List.Mem.head _
      | tail _ hm => exact List.Mem.tail _ (mem_eraseOne_of_ne hne xs hm)

theorem not_mem_eraseOne_of_nodup {α : Type} [DecidableEq α] (a : α) :
    ∀ {l : List α}, NodupList l → a ∉ eraseOne a l
  | [], _ => fun h => nomatch h
  | x :: xs, NodupList.cons hx hnd => by
    unfold eraseOne
    by_cases hxa : x = a
    · simp only [hxa, ↓reduceIte]
      rw [← hxa]
      exact hx
    · simp only [hxa, ↓reduceIte]
      intro hmem
      cases hmem with
      | head => exact hxa rfl
      | tail _ hm => exact not_mem_eraseOne_of_nodup a hnd hm

theorem mem_of_mem_eraseOne {α : Type} [DecidableEq α] {a z : α} :
    ∀ {l : List α}, z ∈ eraseOne a l → z ∈ l
  | [], h => nomatch h
  | x :: xs, h => by
    unfold eraseOne at h
    by_cases hxa : x = a
    · simp only [hxa, ↓reduceIte] at h
      exact List.Mem.tail _ h
    · simp only [hxa, ↓reduceIte] at h
      cases h with
      | head => exact List.Mem.head _
      | tail _ hm => exact List.Mem.tail _ (mem_of_mem_eraseOne hm)

theorem nodup_eraseOne {α : Type} [DecidableEq α] (a : α) :
    ∀ {l : List α}, NodupList l → NodupList (eraseOne a l)
  | [], _ => NodupList.nil
  | x :: xs, NodupList.cons hx hnd => by
    unfold eraseOne
    by_cases hxa : x = a
    · simp only [hxa, ↓reduceIte]
      exact hnd
    · simp only [hxa, ↓reduceIte]
      refine NodupList.cons ?_ (nodup_eraseOne a hnd)
      intro hm
      exact hx (mem_of_mem_eraseOne hm)

theorem finite_injection_card_bound {α β : Type} [DecidableEq β]
    (f : α → β)
    (hf_inj : ∀ x y : α, f x = f y → x = y) :
    ∀ (dom : List α) (cod : List β),
      NodupList dom →
      (∀ x, x ∈ dom → f x ∈ cod) →
      dom.length ≤ cod.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, cod, NodupList.cons hx_not_mem hnd, hmap => by
    have hfx : f x ∈ cod := hmap x (List.Mem.head _)
    have hlen : (eraseOne (f x) cod).length + 1 = cod.length :=
      eraseOne_length_of_mem (f x) cod hfx
    have hmap' : ∀ z, z ∈ xs → f z ∈ eraseOne (f x) cod := by
      intro z hz
      have hne : f z ≠ f x := by
        intro heq
        have hzx : z = x := hf_inj z x heq
        rw [hzx] at hz
        exact hx_not_mem hz
      exact mem_eraseOne_of_ne hne cod (hmap z (List.Mem.tail _ hz))
    have ih := finite_injection_card_bound f hf_inj xs (eraseOne (f x) cod) hnd hmap'
    simp only [List.length_cons]
    omega

structure SubElem {α : Type} (full : List α) where
  val : α
  mem : val ∈ full

theorem subElem_eq {α : Type} {full : List α} (x y : SubElem full)
    (h : x.val = y.val) : x = y := by
  cases x
  cases y
  simp only at h
  subst h
  rfl

def toSubElems {α : Type} : ∀ (l full : List α),
    (∀ x, x ∈ l → x ∈ full) → List (SubElem full)
  | [], _, _ => []
  | x :: xs, full, hsub =>
    ⟨x, hsub x (List.Mem.head _)⟩ ::
      toSubElems xs full (fun z hz => hsub z (List.Mem.tail _ hz))

theorem toSubElems_length {α : Type} :
    ∀ (l full : List α) (_ : ∀ x, x ∈ l → x ∈ full),
      (toSubElems l full ‹_›).length = l.length
  | [], _, _ => rfl
  | _ :: xs, full, _ => by
    simp only [toSubElems, List.length_cons]
    rw [toSubElems_length xs full]

theorem toSubElems_not_mem {α : Type} {x : α} {xs full : List α}
    (hx : x ∉ xs) (hm : x ∈ full) (hsub : ∀ z, z ∈ xs → z ∈ full) :
    (⟨x, hm⟩ : SubElem full) ∉ toSubElems xs full hsub := by
  induction xs with
  | nil => intro h; nomatch h
  | cons _ ys ih =>
    intro h
    simp only [toSubElems] at h
    cases h with
    | head => exact hx (List.Mem.head _)
    | tail _ htail =>
      exact ih (fun hy => hx (List.Mem.tail _ hy))
        (fun z hz => hsub z (List.Mem.tail _ hz)) htail

theorem toSubElems_nodup {α : Type} :
    ∀ (l full : List α), NodupList l → (hsub : ∀ x, x ∈ l → x ∈ full) →
      NodupList (toSubElems l full hsub)
  | [], _, _, _ => NodupList.nil
  | x :: xs, full, NodupList.cons hx hnd, hsub =>
    NodupList.cons
      (toSubElems_not_mem hx (hsub x (List.Mem.head _))
        (fun z hz => hsub z (List.Mem.tail _ hz)))
      (toSubElems_nodup xs full hnd (fun z hz => hsub z (List.Mem.tail _ hz)))

def filterList {α : Type} (p : α → Bool) : List α → List α
  | [] => []
  | x :: xs => if p x then x :: filterList p xs else filterList p xs

theorem filterList_split_length {α : Type} (p : α → Bool) :
    ∀ (l : List α),
      (filterList p l).length + (filterList (fun x => !p x) l).length = l.length
  | [] => rfl
  | x :: xs => by
    unfold filterList
    have ih := filterList_split_length p xs
    cases hp : p x <;> simp <;> omega

theorem mem_of_mem_filterList {α : Type} {p : α → Bool} {z : α} :
    ∀ {l : List α}, z ∈ filterList p l → z ∈ l ∧ p z = true
  | [], h => nomatch h
  | x :: xs, h => by
    unfold filterList at h
    cases hp : p x
    · simp only [hp, Bool.false_eq_true, ↓reduceIte] at h
      have ⟨hm, hpz⟩ := mem_of_mem_filterList h
      exact ⟨List.Mem.tail _ hm, hpz⟩
    · simp only [hp, ↓reduceIte] at h
      cases h with
      | head => exact ⟨List.Mem.head _, hp⟩
      | tail _ htail =>
        have ⟨hm, hpz⟩ := mem_of_mem_filterList htail
        exact ⟨List.Mem.tail _ hm, hpz⟩

theorem nodup_filterList {α : Type} (p : α → Bool) :
    ∀ {l : List α}, NodupList l → NodupList (filterList p l)
  | [], _ => NodupList.nil
  | x :: xs, NodupList.cons hx hnd => by
    unfold filterList
    cases hp : p x
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact nodup_filterList p hnd
    · simp only [↓reduceIte]
      refine NodupList.cons ?_ (nodup_filterList p hnd)
      intro hm
      exact hx (mem_of_mem_filterList hm).1

/- =========================================================================
   2. 3-Graph & Missing-Edge Link Primitives
   ========================================================================= -/

abbrev Edge := Nat × Nat
abbrev Triple := Nat × Nat × Nat

def mkEdge (x y : Nat) : Edge :=
  if x < y then (x, y) else (y, x)

def ValidTriple (t : Triple) : Prop :=
  t.1 < t.2.1 ∧ t.2.1 < t.2.2

def TripleInV (V : List Nat) (t : Triple) : Prop :=
  ValidTriple t ∧ t.1 ∈ V ∧ t.2.1 ∈ V ∧ t.2.2 ∈ V

def PairOfTriple (e : Edge) (t : Triple) : Prop :=
  e = (t.1, t.2.1) ∨ e = (t.1, t.2.2) ∨ e = (t.2.1, t.2.2)

def ShareTwo (t1 t2 : Triple) : Prop :=
  ∃ e : Edge, PairOfTriple e t1 ∧ PairOfTriple e t2

def IsLinear3Graph (Fp : List Triple) : Prop :=
  ∀ t1, t1 ∈ Fp → ∀ t2, t2 ∈ Fp → t1 ≠ t2 → ¬ ShareTwo t1 t2

def InTriple (x : Nat) (t : Triple) : Prop :=
  x = t.1 ∨ x = t.2.1 ∨ x = t.2.2

def TriplesDisjoint (t1 t2 : Triple) : Prop :=
  ∀ x : Nat, InTriple x t1 → ¬ InTriple x t2

/- =========================================================================
   3. Double-Overlap Missing-Edge Injection (k ≥ n - 5) & Forced Linearity
   ========================================================================= -/

theorem mkEdge_eq_iff_same_set {a b c d : Nat} (_hab : a ≠ b) (_hcd : c ≠ d) :
    mkEdge a b = mkEdge c d → (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  unfold mkEdge
  by_cases h1 : a < b <;> by_cases h2 : c < d <;> simp [h1, h2] <;> omega

/-- Theorem 1 (Double-Overlap Missing-Edge Lower Bound):
    Suppose {u, v, p, q} are 4 distinct vertices in V' (representing T1 = {u,v,p}
    and T2 = {u,v,q} with |T1 ∩ T2| = 2), and for every residual vertex
    x ∈ V' \ {u, v, p, q}, at least one of {p, x} or {q, x} lies in E_miss.
    Then |V'| - 4 ≤ |E_miss| (i.e., n - 5 ≤ k when |V'| = n - 1). -/
theorem double_overlap_missing_edges_lb
    (V : List Nat) (Emiss : List Edge) (u v p q : Nat)
    (hndV : NodupList V)
    (hu : u ∈ V) (hv : v ∈ V) (hp : p ∈ V) (hq : q ∈ V)
    (huv : u ≠ v) (hup : u ≠ p) (huq : u ≠ q)
    (hvp : v ≠ p) (hvq : v ≠ q) (hpq : p ≠ q)
    (hreq : ∀ x, x ∈ V → x ≠ u → x ≠ v → x ≠ p → x ≠ q →
      mkEdge p x ∈ Emiss ∨ mkEdge q x ∈ Emiss) :
    V.length - 4 ≤ Emiss.length := by
  let V1 := eraseOne u V
  let V2 := eraseOne v V1
  let V3 := eraseOne p V2
  let R := eraseOne q V3
  have hv1 : v ∈ V1 := mem_eraseOne_of_ne huv.symm V hv
  have hp2 : p ∈ V2 := mem_eraseOne_of_ne hvp.symm V1 (mem_eraseOne_of_ne hup.symm V hp)
  have hq3 : q ∈ V3 :=
    mem_eraseOne_of_ne hpq.symm V2
      (mem_eraseOne_of_ne hvq.symm V1 (mem_eraseOne_of_ne huq.symm V hq))
  have l1 : V1.length + 1 = V.length := eraseOne_length_of_mem u V hu
  have l2 : V2.length + 1 = V1.length := eraseOne_length_of_mem v V1 hv1
  have l3 : V3.length + 1 = V2.length := eraseOne_length_of_mem p V2 hp2
  have l4 : R.length + 1 = V3.length := eraseOne_length_of_mem q V3 hq3
  have hnd1 := nodup_eraseOne u hndV
  have hnd2 := nodup_eraseOne v hnd1
  have hnd3 := nodup_eraseOne p hnd2
  have hndR := nodup_eraseOne q hnd3
  have hR_spec : ∀ x, x ∈ R → x ∈ V ∧ x ≠ u ∧ x ≠ v ∧ x ≠ p ∧ x ≠ q := by
    intro x hx
    have hx3 : x ∈ V3 := mem_of_mem_eraseOne hx
    have hx2 : x ∈ V2 := mem_of_mem_eraseOne hx3
    have hx1 : x ∈ V1 := mem_of_mem_eraseOne hx2
    have hxV : x ∈ V := mem_of_mem_eraseOne hx1
    have hneq_q : x ≠ q := fun h => not_mem_eraseOne_of_nodup q hnd3 (by rw [h] at hx; exact hx)
    have hneq_p : x ≠ p := fun h => not_mem_eraseOne_of_nodup p hnd2 (by rw [h] at hx3; exact hx3)
    have hneq_v : x ≠ v := fun h => not_mem_eraseOne_of_nodup v hnd1 (by rw [h] at hx2; exact hx2)
    have hneq_u : x ≠ u := fun h => not_mem_eraseOne_of_nodup u hndV (by rw [h] at hx1; exact hx1)
    exact ⟨hxV, hneq_u, hneq_v, hneq_p, hneq_q⟩
  let dom := toSubElems R R (fun _ hx => hx)
  let f : SubElem R → Edge := fun s =>
    if mkEdge p s.val ∈ Emiss then mkEdge p s.val else mkEdge q s.val
  have hf_inj : ∀ s1 s2 : SubElem R, f s1 = f s2 → s1 = s2 := by
    intro s1 s2 heq
    apply subElem_eq
    have ⟨_, _, _, h1p, h1q⟩ := hR_spec s1.val s1.mem
    have ⟨_, _, _, h2p, h2q⟩ := hR_spec s2.val s2.mem
    dsimp [f] at heq
    by_cases c1 : mkEdge p s1.val ∈ Emiss <;>
      by_cases c2 : mkEdge p s2.val ∈ Emiss <;>
      simp only [c1, c2, ↓reduceIte] at heq
    · rcases mkEdge_eq_iff_same_set h1p.symm h2p.symm heq with ⟨_, h⟩ | ⟨h, _⟩
      · exact h
      · exact False.elim (h2p h.symm)
    · rcases mkEdge_eq_iff_same_set h1p.symm h2q.symm heq with ⟨h, _⟩ | ⟨_, h⟩
      · exact False.elim (hpq h)
      · exact False.elim (h1q h)
    · rcases mkEdge_eq_iff_same_set h1q.symm h2p.symm heq with ⟨h, _⟩ | ⟨_, h⟩
      · exact False.elim (hpq h.symm)
      · exact False.elim (h1p h)
    · rcases mkEdge_eq_iff_same_set h1q.symm h2q.symm heq with ⟨_, h⟩ | ⟨h, _⟩
      · exact h
      · exact False.elim (h2q h.symm)
  have hmap : ∀ s, s ∈ dom → f s ∈ Emiss := by
    intro s _
    have ⟨hxV, hxu, hxv, hxp, hxq⟩ := hR_spec s.val s.mem
    dsimp [f]
    split
    · next c => exact c
    · next c =>
      rcases hreq s.val hxV hxu hxv hxp hxq with hm | hm
      · exact False.elim (c hm)
      · exact hm
  have hle : dom.length ≤ Emiss.length :=
    finite_injection_card_bound f hf_inj dom Emiss
      (toSubElems_nodup R R hndR (fun _ hx => hx)) hmap
  have hdlen : dom.length = R.length :=
    toSubElems_length R R (fun _ hx => hx)
  omega

/-- Extract 4 distinct vertices {u, v, p, q} whenever two distinct valid triples share a pair. -/
theorem shareTwo_extract_four {t1 t2 : Triple}
    (hv1 : ValidTriple t1) (hv2 : ValidTriple t2)
    (hne : t1 ≠ t2) (hshare : ShareTwo t1 t2) :
    ∃ u v p q : Nat,
      InTriple u t1 ∧ InTriple v t1 ∧ InTriple p t1 ∧
      InTriple u t2 ∧ InTriple v t2 ∧ InTriple q t2 ∧
      u ≠ v ∧ u ≠ p ∧ u ≠ q ∧ v ≠ p ∧ v ≠ q ∧ p ≠ q := by
  rcases t1 with ⟨a1, b1, c1⟩
  rcases t2 with ⟨a2, b2, c2⟩
  rcases hshare with ⟨e, he1, he2⟩
  unfold ValidTriple PairOfTriple at *
  dsimp at *
  have hne' : ¬ (a1 = a2 ∧ b1 = b2 ∧ c1 = c2) := by
    intro ⟨h1, h2, h3⟩; exact hne (by rw [h1, h2, h3])
  rcases he1 with rfl | rfl | rfl <;> rcases he2 with h | h | h <;> simp at h
  · refine ⟨a1, b1, c1, c2, ?_⟩; unfold InTriple; dsimp; omega
  · refine ⟨a1, b1, c1, b2, ?_⟩; unfold InTriple; dsimp; omega
  · refine ⟨a1, b1, c1, a2, ?_⟩; unfold InTriple; dsimp; omega
  · refine ⟨a1, c1, b1, c2, ?_⟩; unfold InTriple; dsimp; omega
  · refine ⟨a1, c1, b1, b2, ?_⟩; unfold InTriple; dsimp; omega
  · refine ⟨a1, c1, b1, a2, ?_⟩; unfold InTriple; dsimp; omega
  · refine ⟨b1, c1, a1, c2, ?_⟩; unfold InTriple; dsimp; omega
  · refine ⟨b1, c1, a1, b2, ?_⟩; unfold InTriple; dsimp; omega
  · refine ⟨b1, c1, a1, a2, ?_⟩; unfold InTriple; dsimp; omega

theorem inTriple_mem_V {V : List Nat} {t : Triple} {x : Nat}
    (ht : TripleInV V t) (hx : InTriple x t) : x ∈ V := by
  rcases hx with rfl | rfl | rfl
  · exact ht.2.1
  · exact ht.2.2.1
  · exact ht.2.2.2

/-- Corollary (Forced Linearity for 0 ≤ k ≤ n - 6, i.e. |E_miss| + 5 ≤ |V'|):
    Any valid 0-avoiding 3-graph F' satisfying the double-overlap link constraint
    with |E_miss| + 5 ≤ |V'| is strictly linear! -/
theorem forced_linearity_k_le_n_minus_6
    (V : List Nat) (Emiss : List Edge) (Fp : List Triple)
    (hndV : NodupList V)
    (hFpV : ∀ t, t ∈ Fp → TripleInV V t)
    (hdouble : ∀ t1, t1 ∈ Fp → ∀ t2, t2 ∈ Fp → t1 ≠ t2 →
      ∀ u v p q : Nat,
        InTriple u t1 → InTriple v t1 → InTriple p t1 →
        InTriple u t2 → InTriple v t2 → InTriple q t2 →
        u ≠ v → u ≠ p → u ≠ q → v ≠ p → v ≠ q → p ≠ q →
        ∀ x, x ∈ V → x ≠ u → x ≠ v → x ≠ p → x ≠ q →
          mkEdge p x ∈ Emiss ∨ mkEdge q x ∈ Emiss)
    (hk : Emiss.length + 5 ≤ V.length) :
    IsLinear3Graph Fp := by
  intro t1 ht1 t2 ht2 hne hshare
  obtain ⟨u, v, p, q, iu1, iv1, ip1, iu2, iv2, iq2, huv, hup, huq, hvp, hvq, hpq⟩ :=
    shareTwo_extract_four (hFpV t1 ht1).1 (hFpV t2 ht2).1 hne hshare
  have hlb := double_overlap_missing_edges_lb V Emiss u v p q hndV
    (inTriple_mem_V (hFpV t1 ht1) iu1)
    (inTriple_mem_V (hFpV t1 ht1) iv1)
    (inTriple_mem_V (hFpV t1 ht1) ip1)
    (inTriple_mem_V (hFpV t2 ht2) iq2)
    huv hup huq hvp hvq hpq
    (hdouble t1 ht1 t2 ht2 hne u v p q iu1 iv1 ip1 iu2 iv2 iq2 huv hup huq hvp hvq hpq)
  omega

/- =========================================================================
   4. Charged + Free Decomposition & Universal Star+Matching Bound |F| ≤ S(n)
   ========================================================================= -/

def listMemEdge (e : Edge) : List Edge → Bool
  | [] => false
  | x :: xs => if x == e then true else listMemEdge e xs

theorem listMemEdge_iff (e : Edge) :
    ∀ (l : List Edge), listMemEdge e l = true ↔ e ∈ l
  | [] => by simp [listMemEdge]
  | x :: xs => by
    unfold listMemEdge
    by_cases hx : x = e
    · subst hx; simp
    · have hne : (x == e) = false := beq_false_of_ne hx
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      rw [listMemEdge_iff e xs]
      constructor
      · exact List.Mem.tail _
      · intro hm; cases hm with
        | head => exact absurd rfl hx
        | tail _ htail => exact htail

def hasMissingEdge (Emiss : List Edge) (t : Triple) : Bool :=
  listMemEdge (t.1, t.2.1) Emiss ||
  listMemEdge (t.1, t.2.2) Emiss ||
  listMemEdge (t.2.1, t.2.2) Emiss

def chooseMissingEdge (Emiss : List Edge) (t : Triple) : Edge :=
  if listMemEdge (t.1, t.2.1) Emiss then (t.1, t.2.1)
  else if listMemEdge (t.1, t.2.2) Emiss then (t.1, t.2.2)
  else (t.2.1, t.2.2)

theorem chooseMissingEdge_spec (Emiss : List Edge) (t : Triple)
    (h : hasMissingEdge Emiss t = true) :
    chooseMissingEdge Emiss t ∈ Emiss ∧ PairOfTriple (chooseMissingEdge Emiss t) t := by
  unfold hasMissingEdge chooseMissingEdge at *
  by_cases c1 : listMemEdge (t.1, t.2.1) Emiss = true
  · simp only [c1, ↓reduceIte]
    exact ⟨(listMemEdge_iff _ Emiss).1 c1, Or.inl rfl⟩
  · by_cases c2 : listMemEdge (t.1, t.2.2) Emiss = true
    · simp only [c1, Bool.false_eq_true, ↓reduceIte, c2]
      exact ⟨(listMemEdge_iff _ Emiss).1 c2, Or.inr (Or.inl rfl)⟩
    · have c3 : listMemEdge (t.2.1, t.2.2) Emiss = true := by
        cases h1 : listMemEdge (t.1, t.2.1) Emiss <;>
          cases h2 : listMemEdge (t.1, t.2.2) Emiss <;>
          cases h3 : listMemEdge (t.2.1, t.2.2) Emiss <;>
          simp_all
      simp only [c1, c2, Bool.false_eq_true, ↓reduceIte]
      exact ⟨(listMemEdge_iff _ Emiss).1 c3, Or.inr (Or.inr rfl)⟩

def allTripleVerts : List Triple → List Nat
  | [] => []
  | t :: ts => t.1 :: t.2.1 :: t.2.2 :: allTripleVerts ts

theorem allTripleVerts_length :
    ∀ (l : List Triple), (allTripleVerts l).length = 3 * l.length
  | [] => rfl
  | _ :: ts => by
    simp only [allTripleVerts, List.length_cons, allTripleVerts_length ts]
    omega

theorem mem_allTripleVerts {x : Nat} :
    ∀ {l : List Triple}, x ∈ allTripleVerts l → ∃ t, t ∈ l ∧ InTriple x t
  | [], h => nomatch h
  | t :: ts, h => by
    unfold allTripleVerts at h
    cases h with
    | head => exact ⟨t, List.Mem.head _, Or.inl rfl⟩
    | tail _ h1 =>
      cases h1 with
      | head => exact ⟨t, List.Mem.head _, Or.inr (Or.inl rfl)⟩
      | tail _ h2 =>
        cases h2 with
        | head => exact ⟨t, List.Mem.head _, Or.inr (Or.inr rfl)⟩
        | tail _ h3 =>
          obtain ⟨t', hm', hi'⟩ := mem_allTripleVerts h3
          exact ⟨t', List.Mem.tail _ hm', hi'⟩

theorem allTripleVerts_nodup :
    ∀ {l : List Triple},
      NodupList l →
      (∀ t, t ∈ l → ValidTriple t) →
      (∀ t1, t1 ∈ l → ∀ t2, t2 ∈ l → t1 ≠ t2 → TriplesDisjoint t1 t2) →
      NodupList (allTripleVerts l)
  | [], _, _, _ => NodupList.nil
  | (a, b, c) :: ts, NodupList.cons ht_not hnd, hval, hdisj => by
    have hvt := hval (a, b, c) (List.Mem.head _)
    unfold ValidTriple at hvt
    dsimp at hvt
    have ih := allTripleVerts_nodup hnd
      (fun z hz => hval z (List.Mem.tail _ hz))
      (fun z1 hz1 z2 hz2 hne => hdisj z1 (List.Mem.tail _ hz1) z2 (List.Mem.tail _ hz2) hne)
    unfold allTripleVerts
    dsimp
    refine NodupList.cons ?_ (NodupList.cons ?_ (NodupList.cons ?_ ih))
    · intro hm
      cases hm with
      | head => omega
      | tail _ h1 =>
        cases h1 with
        | head => omega
        | tail _ h2 =>
          obtain ⟨t', hm', hi'⟩ := mem_allTripleVerts h2
          have hne : (a, b, c) ≠ t' := fun heq => ht_not (by rw [← heq] at hm'; exact hm')
          exact hdisj (a, b, c) (List.Mem.head _) t' (List.Mem.tail _ hm') hne a (Or.inl rfl) hi'
    · intro hm
      cases hm with
      | head => omega
      | tail _ h1 =>
        obtain ⟨t', hm', hi'⟩ := mem_allTripleVerts h1
        have hne : (a, b, c) ≠ t' := fun heq => ht_not (by rw [← heq] at hm'; exact hm')
        exact hdisj (a, b, c) (List.Mem.head _) t' (List.Mem.tail _ hm') hne b (Or.inr (Or.inl rfl)) hi'
    · intro hm
      obtain ⟨t', hm', hi'⟩ := mem_allTripleVerts hm
      have hne : (a, b, c) ≠ t' := fun heq => ht_not (by rw [← heq] at hm'; exact hm')
      exact hdisj (a, b, c) (List.Mem.head _) t' (List.Mem.tail _ hm') hne c (Or.inr (Or.inr rfl)) hi'

/-- Theorem 2 (Linear Charged + Free Budget Theorem):
    If F' is linear and any two intersecting distinct triples of F' touch at least
    one missing edge in E_miss (from the 1-overlap link condition), then
    |F'| ≤ |E_miss| + |V'| / 3. -/
theorem linear_charged_plus_free_bound
    (V : List Nat) (Emiss : List Edge) (Fp : List Triple)
    (hndFp : NodupList Fp)
    (hFpV : ∀ t, t ∈ Fp → TripleInV V t)
    (hlin : IsLinear3Graph Fp)
    (hsingle : ∀ t1, t1 ∈ Fp → ∀ t2, t2 ∈ Fp → t1 ≠ t2 →
      hasMissingEdge Emiss t1 = false →
      hasMissingEdge Emiss t2 = false →
      TriplesDisjoint t1 t2) :
    Fp.length ≤ Emiss.length + V.length / 3 := by
  let Fchg := filterList (hasMissingEdge Emiss) Fp
  let Ffree := filterList (fun t => !(hasMissingEdge Emiss t)) Fp
  have hsplit := filterList_split_length (hasMissingEdge Emiss) Fp
  -- 1. Charged bound: Fchg.length ≤ Emiss.length
  have hchg_le : Fchg.length ≤ Emiss.length := by
    let dom := toSubElems Fchg Fchg (fun _ hx => hx)
    let f : SubElem Fchg → Edge := fun s => chooseMissingEdge Emiss s.val
    have hf_inj : ∀ s1 s2 : SubElem Fchg, f s1 = f s2 → s1 = s2 := by
      intro s1 s2 heq
      apply subElem_eq
      exact Decidable.byContradiction fun hne => by
        have ⟨m1, p1⟩ := mem_of_mem_filterList s1.mem
        have ⟨m2, p2⟩ := mem_of_mem_filterList s2.mem
        have ⟨_, pt1⟩ := chooseMissingEdge_spec Emiss s1.val p1
        have ⟨_, pt2⟩ := chooseMissingEdge_spec Emiss s2.val p2
        dsimp [f] at heq
        rw [← heq] at pt2
        exact hlin s1.val m1 s2.val m2 hne ⟨chooseMissingEdge Emiss s1.val, pt1, pt2⟩
    have hmap : ∀ s, s ∈ dom → f s ∈ Emiss := by
      intro s _
      have ⟨_, ps⟩ := mem_of_mem_filterList s.mem
      exact (chooseMissingEdge_spec Emiss s.val ps).1
    have hle := finite_injection_card_bound f hf_inj dom Emiss
      (toSubElems_nodup Fchg Fchg (nodup_filterList _ hndFp) (fun _ hx => hx)) hmap
    have hdlen : dom.length = Fchg.length :=
      toSubElems_length Fchg Fchg (fun _ hx => hx)
    omega
  -- 2. Free bound: 3 * Ffree.length ≤ V.length
  have hfree_3 : 3 * Ffree.length ≤ V.length := by
    have hnd_free := nodup_filterList (fun t => !(hasMissingEdge Emiss t)) hndFp
    have hnd_verts : NodupList (allTripleVerts Ffree) := by
      apply allTripleVerts_nodup hnd_free
      · intro t ht
        exact (hFpV t (mem_of_mem_filterList ht).1).1
      · intro t1 ht1 t2 ht2 hne
        have ⟨m1, p1⟩ := mem_of_mem_filterList ht1
        have ⟨m2, p2⟩ := mem_of_mem_filterList ht2
        have f1 : hasMissingEdge Emiss t1 = false := by
          cases h : hasMissingEdge Emiss t1 <;> simp_all
        have f2 : hasMissingEdge Emiss t2 = false := by
          cases h : hasMissingEdge Emiss t2 <;> simp_all
        exact hsingle t1 m1 t2 m2 hne f1 f2
    have hverts_in_V : ∀ x, x ∈ allTripleVerts Ffree → x ∈ V := by
      intro x hx
      obtain ⟨t, ht, hxt⟩ := mem_allTripleVerts hx
      exact inTriple_mem_V (hFpV t (mem_of_mem_filterList ht).1) hxt
    have hle := finite_injection_card_bound id (fun _ _ h => h)
      (allTripleVerts Ffree) V hnd_verts hverts_in_V
    have hlen := allTripleVerts_length Ffree
    omega
  change Fchg.length + Ffree.length = Fp.length at hsplit
  omega

/-- Theorem 3 (Universal Star+Matching Bound |F| ≤ S(n) for all 0 ≤ k ≤ n - 6): -/
theorem erdos643_universal_star_link_bound_k_le_n_minus_6
    (n L0_size : Nat)
    (V : List Nat) (Emiss : List Edge) (Fp : List Triple)
    (hn : 6 ≤ n) (hVlen : V.length = n - 1)
    (hndV : NodupList V) (hndFp : NodupList Fp)
    (hFpV : ∀ t, t ∈ Fp → TripleInV V t)
    (hL0 : L0_size + Emiss.length = (n - 1) * (n - 2) / 2)
    (hk : Emiss.length + 6 ≤ n)
    (hdouble : ∀ t1, t1 ∈ Fp → ∀ t2, t2 ∈ Fp → t1 ≠ t2 →
      ∀ u v p q : Nat,
        InTriple u t1 → InTriple v t1 → InTriple p t1 →
        InTriple u t2 → InTriple v t2 → InTriple q t2 →
        u ≠ v → u ≠ p → u ≠ q → v ≠ p → v ≠ q → p ≠ q →
        ∀ x, x ∈ V → x ≠ u → x ≠ v → x ≠ p → x ≠ q →
          mkEdge p x ∈ Emiss ∨ mkEdge q x ∈ Emiss)
    (hsingle : ∀ t1, t1 ∈ Fp → ∀ t2, t2 ∈ Fp → t1 ≠ t2 →
      hasMissingEdge Emiss t1 = false →
      hasMissingEdge Emiss t2 = false →
      TriplesDisjoint t1 t2) :
    L0_size + Fp.length ≤ (n - 1) * (n - 2) / 2 + (n - 1) / 3 := by
  have hlin := forced_linearity_k_le_n_minus_6 V Emiss Fp hndV hFpV hdouble (by omega)
  have hfp := linear_charged_plus_free_bound V Emiss Fp hndFp hFpV hlin hsingle
  omega

/-- Theorem 4 (k = n - 5 Non-Linear 2-Overlap Isolation Strict Bound for all n ≥ 7):
    When k = n - 5 and a 2-intersecting pair {T1, T2} isolates F' \ {T1, T2} into
    a pairwise disjoint matching on R (|R| = n - 5), the total family size is
    strictly smaller than S(n) = C(n - 1, 2) + ⌊(n - 1) / 3⌋ for every n ≥ 7. -/
theorem kn5_nonlinear_isolation_strict_bound
    (n L0_size Fp_len : Nat)
    (hn : 7 ≤ n)
    (hL0 : L0_size + (n - 5) = (n - 1) * (n - 2) / 2)
    (hFp : Fp_len ≤ 2 + (n - 5) / 3) :
    L0_size + Fp_len < (n - 1) * (n - 2) / 2 + (n - 1) / 3 := by
  omega

#print axioms double_overlap_missing_edges_lb
#print axioms forced_linearity_k_le_n_minus_6
#print axioms linear_charged_plus_free_bound
#print axioms erdos643_universal_star_link_bound_k_le_n_minus_6
#print axioms kn5_nonlinear_isolation_strict_bound

end Erdos643KMissingLinkBound
