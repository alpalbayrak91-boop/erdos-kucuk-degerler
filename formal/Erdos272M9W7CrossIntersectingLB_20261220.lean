/-
  Erdos Problem #272 — IS-E272-HPP-M9W7 Unconditional L-B Cross-Intersecting 2-Graph
  Hilton-Milner Dichotomy (LB1 & LB2) and High-Degree Cross-Edge (c = 1) Deficit
  Closures in Pure Lean 4 Init (Zero Mathlib, Zero sorry, Zero decide).
-/

namespace Erdos272M9W7CrossIntersectingLB

/- =========================================================================
   1. Pure-Init Finite Pigeonhole Primitives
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
  | nil =>
    intro h
    nomatch h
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

theorem nodup_subset_length_le {α : Type} [DecidableEq α]
    (G S : List α) (hnd : NodupList G) (hsub : ∀ x, x ∈ G → x ∈ S) :
    G.length ≤ S.length :=
  finite_injection_card_bound id (fun _ _ h => h) G S hnd hsub

theorem nodup_two_subset_both_mem {α : Type} [DecidableEq α]
    (G : List α) (x y : α) (hnd : NodupList G) (hlen : 2 ≤ G.length)
    (hsub : ∀ e, e ∈ G → e = x ∨ e = y) :
    x ∈ G ∧ y ∈ G := by
  constructor
  · exact Decidable.byContradiction fun hnx => by
      have h1 : G.length ≤ 1 := by
        have hle := nodup_subset_length_le G [y] hnd (fun e he => by
          rcases hsub e he with rfl | rfl
          · exact False.elim (hnx he)
          · exact List.Mem.head _)
        exact hle
      omega
  · exact Decidable.byContradiction fun hny => by
      have h1 : G.length ≤ 1 := by
        have hle := nodup_subset_length_le G [x] hnd (fun e he => by
          rcases hsub e he with rfl | rfl
          · exact List.Mem.head _
          · exact False.elim (hny he))
        exact hle
      omega

/- =========================================================================
   2. 2-Graph Primitives & Star / Cherry / Triangle / Bipartite Cover Lemmas
   ========================================================================= -/

def mkEdge (x y : Nat) : Nat × Nat :=
  if x < y then (x, y) else (y, x)

def EdgeInU (U : List Nat) (e : Nat × Nat) : Prop :=
  e.1 < e.2 ∧ e.1 ∈ U ∧ e.2 ∈ U

def ContainsV (v : Nat) (e : Nat × Nat) : Prop :=
  e.1 = v ∨ e.2 = v

def EdgesMeet (e1 e2 : Nat × Nat) : Prop :=
  e1.1 = e2.1 ∨ e1.1 = e2.2 ∨ e1.2 = e2.1 ∨ e1.2 = e2.2

def CrossIntersecting (G1 G2 : List (Nat × Nat)) : Prop :=
  ∀ e1, e1 ∈ G1 → ∀ e2, e2 ∈ G2 → EdgesMeet e1 e2

def otherEnd (v : Nat) (e : Nat × Nat) : Nat :=
  if e.1 = v then e.2 else e.1

theorem eq_mkEdge_of_contains {e : Nat × Nat} {x y : Nat}
    (hlt : e.1 < e.2) (hx : ContainsV x e) (hy : ContainsV y e) (hxy : x ≠ y) :
    e = mkEdge x y := by
  rcases e with ⟨a, b⟩
  unfold ContainsV mkEdge at *
  dsimp at *
  by_cases h : x < y <;> simp [h] <;> omega

theorem otherEnd_spec {v : Nat} {e : Nat × Nat}
    (hlt : e.1 < e.2) (hc : ContainsV v e) :
    otherEnd v e ≠ v ∧ e = mkEdge v (otherEnd v e) := by
  rcases e with ⟨a, b⟩
  unfold ContainsV otherEnd mkEdge at *
  dsimp at *
  by_cases ha : a = v
  · subst ha
    simp [hlt]
    omega
  · have hbv : b = v := by omega
    subst hbv
    have hnlt : ¬ (b < a) := by omega
    simp [ha, hnlt]

theorem otherEnd_mem_U {v : Nat} {U : List Nat} {e : Nat × Nat}
    (he : EdgeInU U e) : otherEnd v e ∈ U := by
  unfold otherEnd
  by_cases ha : e.1 = v
  · simp [ha, he.2.2]
  · simp [ha, he.2.1]

theorem star_card_le (v : Nat) (U : List Nat) (G : List (Nat × Nat))
    (hnd : NodupList G) (hU : ∀ e, e ∈ G → EdgeInU U e)
    (hstar : ∀ e, e ∈ G → ContainsV v e) :
    G.length ≤ U.length - 1 := by
  cases G with
  | nil => simp
  | cons e0 es =>
    have he0 := hU e0 (List.Mem.head _)
    have hc0 := hstar e0 (List.Mem.head _)
    have hvU : v ∈ U := by
      rcases hc0 with h1 | h2
      · rw [← h1]; exact he0.2.1
      · rw [← h2]; exact he0.2.2
    let dom := toSubElems (e0 :: es) (e0 :: es) (fun _ hx => hx)
    let f : SubElem (e0 :: es) → Nat := fun s => otherEnd v s.val
    have hf_inj : ∀ s1 s2 : SubElem (e0 :: es), f s1 = f s2 → s1 = s2 := by
      intro s1 s2 heq
      apply subElem_eq
      have ⟨_, eq1⟩ := otherEnd_spec (hU s1.val s1.mem).1 (hstar s1.val s1.mem)
      have ⟨_, eq2⟩ := otherEnd_spec (hU s2.val s2.mem).1 (hstar s2.val s2.mem)
      dsimp [f] at heq
      rw [eq1, eq2, heq]
    have hmap : ∀ s, s ∈ dom → f s ∈ eraseOne v U := by
      intro s _
      have ⟨hne, _⟩ := otherEnd_spec (hU s.val s.mem).1 (hstar s.val s.mem)
      exact mem_eraseOne_of_ne hne U (otherEnd_mem_U (hU s.val s.mem))
    have hdom_nd := toSubElems_nodup (e0 :: es) (e0 :: es) hnd (fun _ hx => hx)
    have hle : dom.length ≤ (eraseOne v U).length :=
      finite_injection_card_bound f hf_inj dom (eraseOne v U) hdom_nd hmap
    have hdlen : dom.length = (e0 :: es).length :=
      toSubElems_length (e0 :: es) (e0 :: es) (fun _ hx => hx)
    have helen : (eraseOne v U).length + 1 = U.length :=
      eraseOne_length_of_mem v U hvU
    omega

theorem avoid_v_eq_pq {v p q : Nat} {e : Nat × Nat}
    (hpq : p ≠ q)
    (hlt : e.1 < e.2)
    (hm1 : EdgesMeet e (mkEdge v p))
    (hm2 : EdgesMeet e (mkEdge v q))
    (hnot : ¬ ContainsV v e) :
    e = mkEdge p q := by
  have hp : ContainsV p e := by
    rcases e with ⟨a, b⟩
    unfold EdgesMeet ContainsV mkEdge at *
    by_cases h : v < p <;> simp [h] at hm1 hnot ⊢ <;> omega
  have hq : ContainsV q e := by
    rcases e with ⟨a, b⟩
    unfold EdgesMeet ContainsV mkEdge at *
    by_cases h : v < q <;> simp [h] at hm2 hnot ⊢ <;> omega
  exact eq_mkEdge_of_contains hlt hp hq hpq

theorem mem_map_of_mem {α β : Type} (f : α → β) {x : α} :
    ∀ {l : List α}, x ∈ l → f x ∈ l.map f
  | _ :: _, List.Mem.head _ => List.Mem.head _
  | _ :: _, List.Mem.tail _ hm => List.Mem.tail _ (mem_map_of_mem f hm)

theorem hm_cherry_cover_le (v p q : Nat) (U : List Nat) (G : List (Nat × Nat))
    (hpq : p ≠ q)
    (hnd : NodupList G) (hU : ∀ e, e ∈ G → EdgeInU U e)
    (hcov : ∀ e, e ∈ G → EdgesMeet e (mkEdge v p) ∧ EdgesMeet e (mkEdge v q))
    (hU_pos : 1 ≤ U.length) :
    G.length ≤ U.length := by
  by_cases hvU : v ∈ U
  · let cod : List (Option Nat) := none :: (eraseOne v U).map some
    let dom := toSubElems G G (fun _ hx => hx)
    let f : SubElem G → Option Nat := fun s =>
      if s.val.1 = v ∨ s.val.2 = v then some (otherEnd v s.val) else none
    have hf_inj : ∀ s1 s2 : SubElem G, f s1 = f s2 → s1 = s2 := by
      intro s1 s2 heq
      apply subElem_eq
      dsimp [f] at heq
      by_cases hc1 : s1.val.1 = v ∨ s1.val.2 = v <;>
        by_cases hc2 : s2.val.1 = v ∨ s2.val.2 = v <;>
        simp [hc1, hc2] at heq
      · have ⟨_, eq1⟩ := otherEnd_spec (hU s1.val s1.mem).1 hc1
        have ⟨_, eq2⟩ := otherEnd_spec (hU s2.val s2.mem).1 hc2
        rw [eq1, eq2, heq]
      · have e1 := avoid_v_eq_pq hpq (hU s1.val s1.mem).1
          (hcov s1.val s1.mem).1 (hcov s1.val s1.mem).2 hc1
        have e2 := avoid_v_eq_pq hpq (hU s2.val s2.mem).1
          (hcov s2.val s2.mem).1 (hcov s2.val s2.mem).2 hc2
        rw [e1, e2]
    have hmap : ∀ s, s ∈ dom → f s ∈ cod := by
      intro s _
      dsimp [f, cod]
      by_cases hc : s.val.1 = v ∨ s.val.2 = v
      · simp only [hc, ↓reduceIte]
        have ⟨hne, _⟩ := otherEnd_spec (hU s.val s.mem).1 hc
        have hm := mem_eraseOne_of_ne hne U (otherEnd_mem_U (hU s.val s.mem))
        exact List.Mem.tail _ (mem_map_of_mem some hm)
      · simp only [hc, ↓reduceIte]
        exact List.Mem.head _
    have hle : dom.length ≤ cod.length :=
      finite_injection_card_bound f hf_inj dom cod
        (toSubElems_nodup G G hnd (fun _ hx => hx)) hmap
    have hdlen : dom.length = G.length :=
      toSubElems_length G G (fun _ hx => hx)
    have helen : (eraseOne v U).length + 1 = U.length :=
      eraseOne_length_of_mem v U hvU
    have hclen : cod.length = (eraseOne v U).length + 1 := by
      simp [cod, List.length_map]
    omega
  · have hsub : ∀ e, e ∈ G → e ∈ [mkEdge p q] := by
      intro e he
      have hnot : ¬ ContainsV v e := by
        intro hc
        rcases hc with h1 | h2
        · apply hvU; rw [← h1]; exact (hU e he).2.1
        · apply hvU; rw [← h2]; exact (hU e he).2.2
      rw [avoid_v_eq_pq hpq (hU e he).1 (hcov e he).1 (hcov e he).2 hnot]
      exact List.Mem.head _
    have hle : G.length ≤ 1 := nodup_subset_length_le G [mkEdge p q] hnd hsub
    omega

theorem triangle_cover_le_three (x y z : Nat) (G : List (Nat × Nat))
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hnd : NodupList G) (hvalid : ∀ e, e ∈ G → e.1 < e.2)
    (hcov : ∀ e, e ∈ G →
      EdgesMeet e (mkEdge x y) ∧ EdgesMeet e (mkEdge x z) ∧ EdgesMeet e (mkEdge y z)) :
    G.length ≤ 3 := by
  let tri : List (Nat × Nat) := [mkEdge x y, mkEdge x z, mkEdge y z]
  have hsub : ∀ e, e ∈ G → e ∈ tri := by
    intro e he
    have hlt := hvalid e he
    have ⟨m1, m2, m3⟩ := hcov e he
    by_cases hx : ContainsV x e
    · by_cases hy : ContainsV y e
      · rw [eq_mkEdge_of_contains hlt hx hy hxy]
        exact List.Mem.head _
      · have hz : ContainsV z e := by
          rcases e with ⟨a, b⟩
          unfold EdgesMeet ContainsV mkEdge at *
          by_cases h : y < z <;> simp [h] at m3 hy ⊢ <;> omega
        rw [eq_mkEdge_of_contains hlt hx hz hxz]
        exact List.Mem.tail _ (List.Mem.head _)
    · rw [avoid_v_eq_pq hyz hlt m1 m2 hx]
      exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
  exact nodup_subset_length_le G tri hnd hsub

theorem disjoint_edges_bip_mem {f1 f2 e : Nat × Nat}
    (hf1 : f1.1 < f1.2) (hf2 : f2.1 < f2.2) (hdisj : ¬ EdgesMeet f1 f2)
    (he : e.1 < e.2) (hm1 : EdgesMeet e f1) (hm2 : EdgesMeet e f2) :
    e = mkEdge f1.1 f2.1 ∨ e = mkEdge f1.1 f2.2 ∨
    e = mkEdge f1.2 f2.1 ∨ e = mkEdge f1.2 f2.2 := by
  rcases f1 with ⟨a, b⟩
  rcases f2 with ⟨c, d⟩
  unfold EdgesMeet at hdisj hm1 hm2
  dsimp at hf1 hf2 hdisj hm1 hm2 ⊢
  have h1 : ContainsV a e ∨ ContainsV b e := by
    unfold ContainsV; omega
  have h2 : ContainsV c e ∨ ContainsV d e := by
    unfold ContainsV; omega
  rcases h1 with ha | hb <;> rcases h2 with hc | hd
  · left; exact eq_mkEdge_of_contains he ha hc (by omega)
  · right; left; exact eq_mkEdge_of_contains he ha hd (by omega)
  · right; right; left; exact eq_mkEdge_of_contains he hb hc (by omega)
  · right; right; right; exact eq_mkEdge_of_contains he hb hd (by omega)

theorem not_meet_mkEdge_disjoint {x y u w : Nat}
    (hx_ne_u : x ≠ u) (hx_ne_w : x ≠ w) (hy_ne_u : y ≠ u) (hy_ne_w : y ≠ w) :
    ¬ EdgesMeet (mkEdge x y) (mkEdge u w) := by
  unfold EdgesMeet mkEdge
  by_cases h1 : x < y <;> by_cases h2 : u < w <;> simp [h1, h2] <;> omega

theorem mkEdge_symm (x y : Nat) : mkEdge x y = mkEdge y x := by
  unfold mkEdge
  by_cases h1 : x < y <;> by_cases h2 : y < x <;> simp [h1, h2] <;> omega

theorem edgesMeet_symm {e1 e2 : Nat × Nat} (h : EdgesMeet e1 e2) : EdgesMeet e2 e1 := by
  unfold EdgesMeet at h ⊢
  omega

theorem contains_of_meet_mkEdge {f : Nat × Nat} {u w : Nat}
    (h : EdgesMeet f (mkEdge u w)) : ContainsV u f ∨ ContainsV w f := by
  rcases f with ⟨x, y⟩
  unfold EdgesMeet mkEdge at h
  unfold ContainsV
  dsimp at *
  by_cases hlt : u < w <;> simp [hlt] at h <;> omega

theorem disjoint_pair_in_G2_bounds
    (U1 U2 : List Nat) (G1 G2 : List (Nat × Nat))
    (hnd1 : NodupList G1) (hnd2 : NodupList G2)
    (hU1 : ∀ e, e ∈ G1 → EdgeInU U1 e) (hU2 : ∀ e, e ∈ G2 → EdgeInU U2 e)
    (hcross : CrossIntersecting G1 G2)
    (f1 f2 : Nat × Nat) (hf1_mem : f1 ∈ G2) (hf2_mem : f2 ∈ G2)
    (hdisj : ¬ EdgesMeet f1 f2)
    (hG1_2 : 2 ≤ G1.length) (hU2_pos : 1 ≤ U2.length) :
    (3 ≤ G1.length → G1.length + G2.length ≤ 6) ∧
    (4 ≤ U1.length → G1.length + G2.length ≤ U1.length + U2.length - 2) := by
  have hab : f1.1 < f1.2 := (hU2 f1 hf1_mem).1
  have hcd : f2.1 < f2.2 := (hU2 f2 hf2_mem).1
  let a := f1.1; let b := f1.2; let c := f2.1; let d := f2.2
  have hac_ne : a ≠ c := by unfold EdgesMeet at hdisj; omega
  have had_ne : a ≠ d := by unfold EdgesMeet at hdisj; omega
  have hbc_ne : b ≠ c := by unfold EdgesMeet at hdisj; omega
  have hbd_ne : b ≠ d := by unfold EdgesMeet at hdisj; omega
  have hab_ne : a ≠ b := by omega
  have hcd_ne : c ≠ d := by omega
  let e_ac := mkEdge a c
  let e_ad := mkEdge a d
  let e_bc := mkEdge b c
  let e_bd := mkEdge b d
  have hG1_bip : ∀ e, e ∈ G1 → e = e_ac ∨ e = e_ad ∨ e = e_bc ∨ e = e_bd := by
    intro e he
    exact disjoint_edges_bip_mem hab hcd hdisj (hU1 e he).1
      (hcross e he f1 hf1_mem) (hcross e he f2 hf2_mem)
  have hopp_ac_bd : e_ac ∈ G1 → e_bd ∈ G1 → G1.length + G2.length ≤ 6 := by
    intro hac hbd
    have hG2_bip : ∀ f, f ∈ G2 →
        f = mkEdge a b ∨ f = mkEdge a d ∨ f = mkEdge c b ∨ f = mkEdge c d := by
      intro f hf
      have h1 := contains_of_meet_mkEdge (edgesMeet_symm (hcross e_ac hac f hf))
      have h2 := contains_of_meet_mkEdge (edgesMeet_symm (hcross e_bd hbd f hf))
      have hflt := (hU2 f hf).1
      rcases h1 with ha | hc <;> rcases h2 with hb | hd
      · left; exact eq_mkEdge_of_contains hflt ha hb hab_ne
      · right; left; exact eq_mkEdge_of_contains hflt ha hd had_ne
      · right; right; left; exact eq_mkEdge_of_contains hflt hc hb hbc_ne.symm
      · right; right; right; exact eq_mkEdge_of_contains hflt hc hd hcd_ne
    by_cases had : e_ad ∈ G1 <;> by_cases hbc : e_bc ∈ G1
    · have h1 : G1.length ≤ 4 :=
        nodup_subset_length_le G1 [e_ac, e_ad, e_bc, e_bd] hnd1 (fun e he => by
          rcases hG1_bip e he with rfl | rfl | rfl | rfl <;> simp)
      have h2 : G2.length ≤ 2 :=
        nodup_subset_length_le G2 [mkEdge a b, mkEdge c d] hnd2 (fun f hf => by
          rcases hG2_bip f hf with rfl | rfl | rfl | rfl
          · exact List.Mem.head _
          · exact False.elim (not_meet_mkEdge_disjoint (by omega) (by omega) (by omega) (by omega)
              (hcross e_bc hbc (mkEdge a d) hf))
          · exact False.elim (not_meet_mkEdge_disjoint (by omega) (by omega) (by omega) (by omega)
              (hcross e_ad had (mkEdge c b) hf))
          · exact List.Mem.tail _ (List.Mem.head _))
      omega
    · have h1 : G1.length ≤ 3 :=
        nodup_subset_length_le G1 [e_ac, e_ad, e_bd] hnd1 (fun e he => by
          rcases hG1_bip e he with rfl | rfl | rfl | rfl
          · simp
          · simp
          · exact False.elim (hbc he)
          · simp)
      have h2 : G2.length ≤ 3 :=
        nodup_subset_length_le G2 [mkEdge a b, mkEdge a d, mkEdge c d] hnd2 (fun f hf => by
          rcases hG2_bip f hf with rfl | rfl | rfl | rfl
          · simp
          · simp
          · exact False.elim (not_meet_mkEdge_disjoint (by omega) (by omega) (by omega) (by omega)
              (hcross e_ad had (mkEdge c b) hf))
          · simp)
      omega
    · have h1 : G1.length ≤ 3 :=
        nodup_subset_length_le G1 [e_ac, e_bc, e_bd] hnd1 (fun e he => by
          rcases hG1_bip e he with rfl | rfl | rfl | rfl
          · simp
          · exact False.elim (had he)
          · simp
          · simp)
      have h2 : G2.length ≤ 3 :=
        nodup_subset_length_le G2 [mkEdge a b, mkEdge c b, mkEdge c d] hnd2 (fun f hf => by
          rcases hG2_bip f hf with rfl | rfl | rfl | rfl
          · simp
          · exact False.elim (not_meet_mkEdge_disjoint (by omega) (by omega) (by omega) (by omega)
              (hcross e_bc hbc (mkEdge a d) hf))
          · simp
          · simp)
      omega
    · have h1 : G1.length ≤ 2 :=
        nodup_subset_length_le G1 [e_ac, e_bd] hnd1 (fun e he => by
          rcases hG1_bip e he with rfl | rfl | rfl | rfl
          · simp
          · exact False.elim (had he)
          · exact False.elim (hbc he)
          · simp)
      have h2 : G2.length ≤ 4 :=
        nodup_subset_length_le G2 [mkEdge a b, mkEdge a d, mkEdge c b, mkEdge c d] hnd2 (fun f hf => by
          rcases hG2_bip f hf with rfl | rfl | rfl | rfl <;> simp)
      omega
  have hopp_ad_bc : e_ad ∈ G1 → e_bc ∈ G1 → G1.length + G2.length ≤ 6 := by
    intro had hbc
    have hG2_bip : ∀ f, f ∈ G2 →
        f = mkEdge a b ∨ f = mkEdge a c ∨ f = mkEdge d b ∨ f = mkEdge d c := by
      intro f hf
      have h1 := contains_of_meet_mkEdge (edgesMeet_symm (hcross e_ad had f hf))
      have h2 := contains_of_meet_mkEdge (edgesMeet_symm (hcross e_bc hbc f hf))
      have hflt := (hU2 f hf).1
      rcases h1 with ha | hd <;> rcases h2 with hb | hc
      · left; exact eq_mkEdge_of_contains hflt ha hb hab_ne
      · right; left; exact eq_mkEdge_of_contains hflt ha hc hac_ne
      · right; right; left; exact eq_mkEdge_of_contains hflt hd hb hbd_ne.symm
      · right; right; right; exact eq_mkEdge_of_contains hflt hd hc hcd_ne.symm
    by_cases hac : e_ac ∈ G1 <;> by_cases hbd : e_bd ∈ G1
    · exact hopp_ac_bd hac hbd
    · have h1 : G1.length ≤ 3 :=
        nodup_subset_length_le G1 [e_ac, e_ad, e_bc] hnd1 (fun e he => by
          rcases hG1_bip e he with rfl | rfl | rfl | rfl
          · simp
          · simp
          · simp
          · exact False.elim (hbd he))
      have h2 : G2.length ≤ 3 :=
        nodup_subset_length_le G2 [mkEdge a b, mkEdge a c, mkEdge d c] hnd2 (fun f hf => by
          rcases hG2_bip f hf with rfl | rfl | rfl | rfl
          · simp
          · simp
          · exact False.elim (not_meet_mkEdge_disjoint (by omega) (by omega) (by omega) (by omega)
              (hcross e_ac hac (mkEdge d b) hf))
          · simp)
      omega
    · have h1 : G1.length ≤ 3 :=
        nodup_subset_length_le G1 [e_ad, e_bc, e_bd] hnd1 (fun e he => by
          rcases hG1_bip e he with rfl | rfl | rfl | rfl
          · exact False.elim (hac he)
          · simp
          · simp
          · simp)
      have h2 : G2.length ≤ 3 :=
        nodup_subset_length_le G2 [mkEdge a b, mkEdge d b, mkEdge d c] hnd2 (fun f hf => by
          rcases hG2_bip f hf with rfl | rfl | rfl | rfl
          · simp
          · exact False.elim (not_meet_mkEdge_disjoint (by omega) (by omega) (by omega) (by omega)
              (hcross e_bd hbd (mkEdge a c) hf))
          · simp
          · simp)
      omega
    · have h1 : G1.length ≤ 2 :=
        nodup_subset_length_le G1 [e_ad, e_bc] hnd1 (fun e he => by
          rcases hG1_bip e he with rfl | rfl | rfl | rfl
          · exact False.elim (hac he)
          · simp
          · simp
          · exact False.elim (hbd he))
      have h2 : G2.length ≤ 4 :=
        nodup_subset_length_le G2 [mkEdge a b, mkEdge a c, mkEdge d b, mkEdge d c] hnd2 (fun f hf => by
          rcases hG2_bip f hf with rfl | rfl | rfl | rfl <;> simp)
      omega
  have hU2_4 : 4 ≤ U2.length := by
    have hnd4 : NodupList [a, b, c, d] :=
      NodupList.cons (by simp; omega)
        (NodupList.cons (by simp; omega)
          (NodupList.cons (by simp; omega)
            (NodupList.cons (by simp) NodupList.nil)))
    have hsub4 : ∀ x, x ∈ [a, b, c, d] → x ∈ U2 := by
      intro x hx
      simp at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (hU2 f1 hf1_mem).2.1
      · exact (hU2 f1 hf1_mem).2.2
      · exact (hU2 f2 hf2_mem).2.1
      · exact (hU2 f2 hf2_mem).2.2
    exact nodup_subset_length_le [a, b, c, d] U2 hnd4 hsub4
  by_cases h1 : e_ac ∈ G1 ∧ e_bd ∈ G1
  · have h6 := hopp_ac_bd h1.1 h1.2
    exact ⟨fun _ => h6, fun _ => by omega⟩
  · by_cases h2 : e_ad ∈ G1 ∧ e_bc ∈ G1
    · have h6 := hopp_ad_bc h2.1 h2.2
      exact ⟨fun _ => h6, fun _ => by omega⟩
    · by_cases hac : e_ac ∈ G1 <;> by_cases had : e_ad ∈ G1 <;>
        by_cases hbc : e_bc ∈ G1 <;> by_cases hbd : e_bd ∈ G1
      · exact False.elim (h1 ⟨hac, hbd⟩)
      · exact False.elim (h2 ⟨had, hbc⟩)
      · exact False.elim (h1 ⟨hac, hbd⟩)
      · have hlen1 : G1.length ≤ 2 :=
          nodup_subset_length_le G1 [e_ac, e_ad] hnd1 (fun e he => by
            rcases hG1_bip e he with rfl | rfl | rfl | rfl
            · simp
            · simp
            · exact False.elim (hbc he)
            · exact False.elim (hbd he))
        have hlen2 : G2.length ≤ U2.length :=
          hm_cherry_cover_le a c d U2 G2 hcd_ne hnd2 hU2
            (fun f hf => ⟨edgesMeet_symm (hcross e_ac hac f hf),
                          edgesMeet_symm (hcross e_ad had f hf)⟩) hU2_pos
        exact ⟨fun _ => by omega, fun _ => by omega⟩
      · exact False.elim (h1 ⟨hac, hbd⟩)
      · have hlen1 : G1.length ≤ 2 :=
          nodup_subset_length_le G1 [e_ac, e_bc] hnd1 (fun e he => by
            rcases hG1_bip e he with rfl | rfl | rfl | rfl
            · simp
            · exact False.elim (had he)
            · simp
            · exact False.elim (hbd he))
        have hlen2 : G2.length ≤ U2.length :=
          hm_cherry_cover_le c a b U2 G2 hab_ne hnd2 hU2
            (fun f hf => by
              rw [mkEdge_symm c a, mkEdge_symm c b]
              exact ⟨edgesMeet_symm (hcross e_ac hac f hf),
                     edgesMeet_symm (hcross e_bc hbc f hf)⟩) hU2_pos
        exact ⟨fun _ => by omega, fun _ => by omega⟩
      · exact False.elim (h1 ⟨hac, hbd⟩)
      · have hlen1 : G1.length ≤ 1 :=
          nodup_subset_length_le G1 [e_ac] hnd1 (fun e he => by
            rcases hG1_bip e he with rfl | rfl | rfl | rfl
            · simp
            · exact False.elim (had he)
            · exact False.elim (hbc he)
            · exact False.elim (hbd he))
        omega
      · exact False.elim (h2 ⟨had, hbc⟩)
      · exact False.elim (h2 ⟨had, hbc⟩)
      · have hlen1 : G1.length ≤ 2 :=
          nodup_subset_length_le G1 [e_ad, e_bd] hnd1 (fun e he => by
            rcases hG1_bip e he with rfl | rfl | rfl | rfl
            · exact False.elim (hac he)
            · simp
            · exact False.elim (hbc he)
            · simp)
        have hlen2 : G2.length ≤ U2.length :=
          hm_cherry_cover_le d a b U2 G2 hab_ne hnd2 hU2
            (fun f hf => by
              rw [mkEdge_symm d a, mkEdge_symm d b]
              exact ⟨edgesMeet_symm (hcross e_ad had f hf),
                     edgesMeet_symm (hcross e_bd hbd f hf)⟩) hU2_pos
        exact ⟨fun _ => by omega, fun _ => by omega⟩
      · have hlen1 : G1.length ≤ 1 :=
          nodup_subset_length_le G1 [e_ad] hnd1 (fun e he => by
            rcases hG1_bip e he with rfl | rfl | rfl | rfl
            · exact False.elim (hac he)
            · simp
            · exact False.elim (hbc he)
            · exact False.elim (hbd he))
        omega
      · have hlen1 : G1.length ≤ 2 :=
          nodup_subset_length_le G1 [e_bc, e_bd] hnd1 (fun e he => by
            rcases hG1_bip e he with rfl | rfl | rfl | rfl
            · exact False.elim (hac he)
            · exact False.elim (had he)
            · simp
            · simp)
        have hlen2 : G2.length ≤ U2.length :=
          hm_cherry_cover_le b c d U2 G2 hcd_ne hnd2 hU2
            (fun f hf => ⟨edgesMeet_symm (hcross e_bc hbc f hf),
                          edgesMeet_symm (hcross e_bd hbd f hf)⟩) hU2_pos
        exact ⟨fun _ => by omega, fun _ => by omega⟩
      · have hlen1 : G1.length ≤ 1 :=
          nodup_subset_length_le G1 [e_bc] hnd1 (fun e he => by
            rcases hG1_bip e he with rfl | rfl | rfl | rfl
            · exact False.elim (hac he)
            · exact False.elim (had he)
            · simp
            · exact False.elim (hbd he))
        omega
      · have hlen1 : G1.length ≤ 1 :=
          nodup_subset_length_le G1 [e_bd] hnd1 (fun e he => by
            rcases hG1_bip e he with rfl | rfl | rfl | rfl
            · exact False.elim (hac he)
            · exact False.elim (had he)
            · exact False.elim (hbc he)
            · simp)
        omega
      · have hlen1 : G1.length ≤ 0 :=
          nodup_subset_length_le G1 [] hnd1 (fun e he => by
            rcases hG1_bip e he with rfl | rfl | rfl | rfl
            · exact False.elim (hac he)
            · exact False.elim (had he)
            · exact False.elim (hbc he)
            · exact False.elim (hbd he))
        omega

/- =========================================================================
   3. Decidable Structural Search on Finite Edge Lists & Master L-B Theorems
   ========================================================================= -/

def edgesMeetBool (e1 e2 : Nat × Nat) : Bool :=
  e1.1 == e2.1 || e1.1 == e2.2 || e1.2 == e2.1 || e1.2 == e2.2

theorem edgesMeetBool_iff (e1 e2 : Nat × Nat) :
    edgesMeetBool e1 e2 = true ↔ EdgesMeet e1 e2 := by
  unfold edgesMeetBool EdgesMeet
  simp [beq_iff_eq, or_assoc]

def findDisjointAgainst (f1 : Nat × Nat) : List (Nat × Nat) → Option (Nat × Nat)
  | [] => none
  | f2 :: fs => if edgesMeetBool f1 f2 then findDisjointAgainst f1 fs else some f2

theorem findDisjointAgainst_some {f1 f2 : Nat × Nat} :
    ∀ {l : List (Nat × Nat)},
      findDisjointAgainst f1 l = some f2 → f2 ∈ l ∧ ¬ EdgesMeet f1 f2
  | [], h => nomatch h
  | x :: xs, h => by
    unfold findDisjointAgainst at h
    by_cases hm : edgesMeetBool f1 x = true
    · simp only [hm, ↓reduceIte] at h
      have ⟨hmem, hnot⟩ := findDisjointAgainst_some h
      exact ⟨List.Mem.tail _ hmem, hnot⟩
    · simp only [hm, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
      subst h
      refine ⟨List.Mem.head _, ?_⟩
      intro hmeet
      exact hm ((edgesMeetBool_iff f1 x).2 hmeet)

theorem findDisjointAgainst_none {f1 : Nat × Nat} :
    ∀ {l : List (Nat × Nat)},
      findDisjointAgainst f1 l = none → ∀ f2, f2 ∈ l → EdgesMeet f1 f2
  | [], _, _, hf => nomatch hf
  | x :: xs, h, f2, hf => by
    unfold findDisjointAgainst at h
    by_cases hm : edgesMeetBool f1 x = true
    · simp only [hm, ↓reduceIte] at h
      cases hf with
      | head => exact (edgesMeetBool_iff f1 x).1 hm
      | tail _ htail => exact findDisjointAgainst_none h f2 htail
    · simp only [hm, Bool.false_eq_true, ↓reduceIte] at h
      nomatch h

def findDisjointPair : List (Nat × Nat) → Option ((Nat × Nat) × (Nat × Nat))
  | [] => none
  | f1 :: fs =>
    match findDisjointAgainst f1 fs with
    | some f2 => some (f1, f2)
    | none => findDisjointPair fs

theorem findDisjointPair_some {p : (Nat × Nat) × (Nat × Nat)} :
    ∀ {l : List (Nat × Nat)},
      findDisjointPair l = some p → p.1 ∈ l ∧ p.2 ∈ l ∧ ¬ EdgesMeet p.1 p.2
  | [], h => nomatch h
  | f1 :: fs, h => by
    unfold findDisjointPair at h
    cases hfd : findDisjointAgainst f1 fs with
    | some f2 =>
      rw [hfd] at h
      simp only [Option.some.injEq] at h
      subst h
      have ⟨hm2, hnot⟩ := findDisjointAgainst_some hfd
      exact ⟨List.Mem.head _, List.Mem.tail _ hm2, hnot⟩
    | none =>
      rw [hfd] at h
      have ⟨hm1, hm2, hnot⟩ := findDisjointPair_some h
      exact ⟨List.Mem.tail _ hm1, List.Mem.tail _ hm2, hnot⟩

theorem findDisjointPair_none :
    ∀ {l : List (Nat × Nat)},
      findDisjointPair l = none →
        ∀ f1, f1 ∈ l → ∀ f2, f2 ∈ l → f1 ≠ f2 → EdgesMeet f1 f2
  | [], _, _, hf1, _, _, _ => nomatch hf1
  | x :: xs, h, f1, hf1, f2, hf2, hne => by
    unfold findDisjointPair at h
    cases hfd : findDisjointAgainst x xs with
    | some _ => rw [hfd] at h; nomatch h
    | none =>
      rw [hfd] at h
      have hall := findDisjointAgainst_none hfd
      cases hf1 with
      | head =>
        cases hf2 with
        | head => exact absurd rfl hne
        | tail _ hm2 => exact hall f2 hm2
      | tail _ hm1 =>
        cases hf2 with
        | head => exact edgesMeet_symm (hall f1 hm1)
        | tail _ hm2 => exact findDisjointPair_none h f1 hm1 f2 hm2 hne

def findAvoiding (v : Nat) : List (Nat × Nat) → Option (Nat × Nat)
  | [] => none
  | e :: es => if e.1 == v || e.2 == v then findAvoiding v es else some e

theorem findAvoiding_some {v : Nat} {e : Nat × Nat} :
    ∀ {l : List (Nat × Nat)},
      findAvoiding v l = some e → e ∈ l ∧ ¬ ContainsV v e
  | [], h => nomatch h
  | x :: xs, h => by
    unfold findAvoiding at h
    by_cases hc : (x.1 == v || x.2 == v) = true
    · simp only [hc, ↓reduceIte] at h
      have ⟨hm, hn⟩ := findAvoiding_some h
      exact ⟨List.Mem.tail _ hm, hn⟩
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
      subst h
      refine ⟨List.Mem.head _, ?_⟩
      unfold ContainsV
      simp [beq_iff_eq] at hc
      omega

theorem findAvoiding_none {v : Nat} :
    ∀ {l : List (Nat × Nat)},
      findAvoiding v l = none → ∀ e, e ∈ l → ContainsV v e
  | [], _, _, he => nomatch he
  | x :: xs, h, e, he => by
    unfold findAvoiding at h
    by_cases hc : (x.1 == v || x.2 == v) = true
    · simp only [hc, ↓reduceIte] at h
      cases he with
      | head =>
        unfold ContainsV
        simp [beq_iff_eq] at hc
        exact hc
      | tail _ hm => exact findAvoiding_none h e hm
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      nomatch h

theorem two_meeting_edges_cherry {f1 f2 : Nat × Nat}
    (h1 : f1.1 < f1.2) (h2 : f2.1 < f2.2) (hne : f1 ≠ f2) (hm : EdgesMeet f1 f2) :
    ∃ v x y : Nat, x ≠ y ∧ v ≠ x ∧ v ≠ y ∧ f1 = mkEdge v x ∧ f2 = mkEdge v y := by
  rcases f1 with ⟨a, b⟩
  rcases f2 with ⟨c, d⟩
  unfold EdgesMeet at hm
  dsimp at h1 h2 hm
  by_cases hac : a = c
  · have hbd_ne : b ≠ d := fun h => hne (by rw [hac, h])
    refine ⟨a, b, d, hbd_ne, by omega, by omega, ?_, ?_⟩
    · unfold mkEdge; simp [h1]
    · subst hac; unfold mkEdge; simp [h2]
  · by_cases had : a = d
    · refine ⟨a, b, c, by omega, by omega, by omega, ?_, ?_⟩
      · unfold mkEdge; simp [h1]
      · subst had; unfold mkEdge; split <;> simp <;> omega
    · by_cases hbc : b = c
      · refine ⟨b, a, d, by omega, by omega, by omega, ?_, ?_⟩
        · unfold mkEdge; split <;> simp <;> omega
        · subst hbc; unfold mkEdge; simp [h2]
      · have hbd : b = d := by omega
        refine ⟨b, a, c, hac, by omega, by omega, ?_, ?_⟩
        · unfold mkEdge; split <;> simp <;> omega
        · subst hbd; unfold mkEdge; split <;> simp <;> omega

theorem pairwise_intersecting_master
    (U1 U2 : List Nat) (G1 G2 : List (Nat × Nat))
    (hnd1 : NodupList G1) (hnd2 : NodupList G2)
    (hU1 : ∀ e, e ∈ G1 → EdgeInU U1 e) (hU2 : ∀ e, e ∈ G2 → EdgeInU U2 e)
    (hcross : CrossIntersecting G1 G2)
    (hpw2 : ∀ f1, f1 ∈ G2 → ∀ f2, f2 ∈ G2 → f1 ≠ f2 → EdgesMeet f1 f2)
    (_ : 2 ≤ G1.length) (hG2_2 : 2 ≤ G2.length)
    (hU1_pos : 1 ≤ U1.length) :
    (3 ≤ G1.length → 3 ≤ G2.length → 8 ≤ U1.length + U2.length →
      G1.length + G2.length ≤ U1.length + U2.length - 2) ∧
    (4 ≤ U1.length → 4 ≤ U2.length →
      G1.length + G2.length ≤ U1.length + U2.length - 2) := by
  cases G2 with
  | nil => simp at hG2_2
  | cons f1 rest =>
    cases rest with
    | nil => simp at hG2_2
    | cons f2 fs =>
      cases hnd2 with
      | cons hf1_not hnd_rest =>
        have hf1_ne_f2 : f1 ≠ f2 := fun h => hf1_not (by rw [h]; exact List.Mem.head _)
        have hf1_mem : f1 ∈ f1 :: f2 :: fs := List.Mem.head _
        have hf2_mem : f2 ∈ f1 :: f2 :: fs := List.Mem.tail _ (List.Mem.head _)
        have hm12 := hpw2 f1 hf1_mem f2 hf2_mem hf1_ne_f2
        obtain ⟨v, x, y, hxy, hvx, hvy, eq_f1, eq_f2⟩ :=
          two_meeting_edges_cherry (hU2 f1 hf1_mem).1 (hU2 f2 hf2_mem).1 hf1_ne_f2 hm12
        cases hfa2 : findAvoiding v (f1 :: f2 :: fs) with
        | some f3 =>
          have ⟨hf3_mem, hf3_not_v⟩ := findAvoiding_some hfa2
          have hf3_ne_f1 : f3 ≠ f1 := by
            intro h; subst h; apply hf3_not_v; rw [eq_f1]; unfold ContainsV mkEdge
            by_cases hlt : v < x <;> simp [hlt]
          have hf3_ne_f2 : f3 ≠ f2 := by
            intro h; subst h; apply hf3_not_v; rw [eq_f2]; unfold ContainsV mkEdge
            by_cases hlt : v < y <;> simp [hlt]
          have hm31 : EdgesMeet f3 (mkEdge v x) := by
            rw [← eq_f1]; exact hpw2 f3 hf3_mem f1 hf1_mem hf3_ne_f1
          have hm32 : EdgesMeet f3 (mkEdge v y) := by
            rw [← eq_f2]; exact hpw2 f3 hf3_mem f2 hf2_mem hf3_ne_f2
          have eq_f3 : f3 = mkEdge x y :=
            avoid_v_eq_pq hxy (hU2 f3 hf3_mem).1 hm31 hm32 hf3_not_v
          have hG1_le3 : G1.length ≤ 3 := by
            apply triangle_cover_le_three v x y G1 hvx hvy hxy hnd1
              (fun e he => (hU1 e he).1)
            intro e he
            refine ⟨?_, ?_, ?_⟩
            · rw [← eq_f1]; exact hcross e he f1 hf1_mem
            · rw [← eq_f2]; exact hcross e he f2 hf2_mem
            · rw [← eq_f3]; exact hcross e he f3 hf3_mem
          have hG2_le3 : (f1 :: f2 :: fs).length ≤ 3 := by
            apply triangle_cover_le_three v x y (f1 :: f2 :: fs) hvx hvy hxy
              (NodupList.cons hf1_not hnd_rest) (fun e he => (hU2 e he).1)
            intro e he
            have m1 : EdgesMeet e (mkEdge v x) := by
              by_cases he1 : e = f1
              · subst he1; rw [eq_f1]; unfold EdgesMeet; left; rfl
              · rw [← eq_f1]; exact hpw2 e he f1 hf1_mem he1
            have m2 : EdgesMeet e (mkEdge v y) := by
              by_cases he2 : e = f2
              · subst he2; rw [eq_f2]; unfold EdgesMeet; left; rfl
              · rw [← eq_f2]; exact hpw2 e he f2 hf2_mem he2
            have m3 : EdgesMeet e (mkEdge x y) := by
              by_cases he3 : e = f3
              · subst he3; rw [eq_f3]; unfold EdgesMeet; left; rfl
              · rw [← eq_f3]; exact hpw2 e he f3 hf3_mem he3
            exact ⟨m1, m2, m3⟩
          exact ⟨fun _ _ _ => by omega, fun _ _ => by omega⟩
        | none =>
          have hstar2 := findAvoiding_none hfa2
          have hG2_star_le := star_card_le v U2 (f1 :: f2 :: fs)
            (NodupList.cons hf1_not hnd_rest) hU2 hstar2
          cases hfa1 : findAvoiding v G1 with
          | none =>
            have hstar1 := findAvoiding_none hfa1
            have hG1_star_le := star_card_le v U1 G1 hnd1 hU1 hstar1
            have hU2_pos : 1 ≤ U2.length := by
              have := (hU2 f1 hf1_mem).2.1
              cases U2 with
              | nil => nomatch this
              | cons _ _ => simp
            exact ⟨fun _ _ _ => by omega, fun _ _ => by omega⟩
          | some e_star =>
            have ⟨he_mem, he_not_v⟩ := findAvoiding_some hfa1
            let p := e_star.1; let q := e_star.2
            have hpq : p < q := (hU1 e_star he_mem).1
            have hvp : v ≠ p := fun h => he_not_v (Or.inl h.symm)
            have hvq : v ≠ q := fun h => he_not_v (Or.inr h.symm)
            have hG2_sub2 : ∀ f, f ∈ (f1 :: f2 :: fs) → f = mkEdge v p ∨ f = mkEdge v q := by
              intro f hf
              have hcv := hstar2 f hf
              have hmf := hcross e_star he_mem f hf
              have hp_or_q : ContainsV p f ∨ ContainsV q f := by
                unfold EdgesMeet at hmf
                unfold ContainsV; omega
              rcases hp_or_q with hp | hq
              · left; exact eq_mkEdge_of_contains (hU2 f hf).1 hcv hp hvp
              · right; exact eq_mkEdge_of_contains (hU2 f hf).1 hcv hq hvq
            have hG2_le2 : (f1 :: f2 :: fs).length ≤ 2 :=
              nodup_subset_length_le (f1 :: f2 :: fs) [mkEdge v p, mkEdge v q]
                (NodupList.cons hf1_not hnd_rest) (fun f hf => by
                  rcases hG2_sub2 f hf with rfl | rfl <;> simp)
            have ⟨hvp_in, hvq_in⟩ := nodup_two_subset_both_mem (f1 :: f2 :: fs)
              (mkEdge v p) (mkEdge v q) (NodupList.cons hf1_not hnd_rest) hG2_2 hG2_sub2
            have hG1_le_U1 : G1.length ≤ U1.length :=
              hm_cherry_cover_le v p q U1 G1 (by omega) hnd1 hU1
                (fun e he => ⟨hcross e he (mkEdge v p) hvp_in,
                              hcross e he (mkEdge v q) hvq_in⟩) hU1_pos
            exact ⟨fun _ h3 _ => by omega, fun _ _ => by omega⟩

/-- Unconditional L-B1 Theorem: For any cross-intersecting 2-graphs G1 ⊆ C(U1,2),
    G2 ⊆ C(U2,2) with |G1| ≥ 3, |G2| ≥ 3, and |U1| + |U2| ≥ 8,
    |G1| + |G2| ≤ |U1| + |U2| - 2. -/
theorem cross_intersecting_2graph_LB1
    (U1 U2 : List Nat) (G1 G2 : List (Nat × Nat))
    (hnd1 : NodupList G1) (hnd2 : NodupList G2)
    (hU1 : ∀ e, e ∈ G1 → EdgeInU U1 e) (hU2 : ∀ e, e ∈ G2 → EdgeInU U2 e)
    (hcross : CrossIntersecting G1 G2)
    (hG1 : 3 ≤ G1.length) (hG2 : 3 ≤ G2.length)
    (hsumU : 8 ≤ U1.length + U2.length) :
    G1.length + G2.length ≤ U1.length + U2.length - 2 := by
  have hU1_pos : 1 ≤ U1.length := by
    cases G1 with
    | nil => simp at hG1
    | cons e0 _ =>
      have hm := (hU1 e0 (List.Mem.head _)).2.1
      cases U1 with
      | nil => nomatch hm
      | cons _ _ => simp
  have hU2_pos : 1 ≤ U2.length := by
    cases G2 with
    | nil => simp at hG2
    | cons f0 _ =>
      have hm := (hU2 f0 (List.Mem.head _)).2.1
      cases U2 with
      | nil => nomatch hm
      | cons _ _ => simp
  cases hdp : findDisjointPair G2 with
  | some p =>
    have ⟨hp1, hp2, hdisj⟩ := findDisjointPair_some hdp
    have h6 := (disjoint_pair_in_G2_bounds U1 U2 G1 G2 hnd1 hnd2 hU1 hU2 hcross
      p.1 p.2 hp1 hp2 hdisj (by omega) hU2_pos).1 hG1
    omega
  | none =>
    have hpw2 := findDisjointPair_none hdp
    exact (pairwise_intersecting_master U1 U2 G1 G2 hnd1 hnd2 hU1 hU2 hcross
      hpw2 (by omega) (by omega) hU1_pos).1 hG1 hG2 hsumU

/-- Unconditional L-B2 Theorem: For any cross-intersecting 2-graphs G1 ⊆ C(U1,2),
    G2 ⊆ C(U2,2) with |G1| ≥ 2, |G2| ≥ 2, and |U1| ≥ 4, |U2| ≥ 4,
    |G1| + |G2| ≤ |U1| + |U2| - 2 (covers all 14 open profiles of m=9, w=7!). -/
theorem cross_intersecting_2graph_LB2
    (U1 U2 : List Nat) (G1 G2 : List (Nat × Nat))
    (hnd1 : NodupList G1) (hnd2 : NodupList G2)
    (hU1 : ∀ e, e ∈ G1 → EdgeInU U1 e) (hU2 : ∀ e, e ∈ G2 → EdgeInU U2 e)
    (hcross : CrossIntersecting G1 G2)
    (hG1 : 2 ≤ G1.length) (hG2 : 2 ≤ G2.length)
    (hU1_4 : 4 ≤ U1.length) (hU2_4 : 4 ≤ U2.length) :
    G1.length + G2.length ≤ U1.length + U2.length - 2 := by
  cases hdp : findDisjointPair G2 with
  | some p =>
    have ⟨hp1, hp2, hdisj⟩ := findDisjointPair_some hdp
    exact (disjoint_pair_in_G2_bounds U1 U2 G1 G2 hnd1 hnd2 hU1 hU2 hcross
      p.1 p.2 hp1 hp2 hdisj hG1 (by omega)).2 hU1_4
  | none =>
    have hpw2 := findDisjointPair_none hdp
    exact (pairwise_intersecting_master U1 U2 G1 G2 hnd1 hnd2 hU1 hU2 hcross
      hpw2 hG1 hG2 (by omega)).2 hU1_4 hU2_4

/-- Unconditional High-Degree Cross-Edge (c = 1) Bridge for the 5 Remaining Open
    Profiles (u1, u2) ∈ {(6,5), (7,5), (6,6), (7,6), (7,7)} of IS-E272-HPP-M9W7:
    Whenever e1, e2 ≥ 2, LB2 proves (e1 + e2) + 3 ≤ u1 + u2 + 1 without assuming H2! -/
theorem m9w7_high_deg_c1_unconditional_e12_deficit
    (U1 U2 : List Nat) (G1 G2 : List (Nat × Nat))
    (hnd1 : NodupList G1) (hnd2 : NodupList G2)
    (hU1 : ∀ e, e ∈ G1 → EdgeInU U1 e) (hU2 : ∀ e, e ∈ G2 → EdgeInU U2 e)
    (hcross : CrossIntersecting G1 G2)
    (hG1 : 2 ≤ G1.length) (hG2 : 2 ≤ G2.length)
    (hprofile : (U1.length = 6 ∧ U2.length = 5) ∨
                (U1.length = 7 ∧ U2.length = 5) ∨
                (U1.length = 6 ∧ U2.length = 6) ∨
                (U1.length = 7 ∧ U2.length = 6) ∨
                (U1.length = 7 ∧ U2.length = 7)) :
    G1.length + G2.length + 3 ≤ U1.length + U2.length + 1 := by
  have hlb2 := cross_intersecting_2graph_LB2 U1 U2 G1 G2 hnd1 hnd2 hU1 hU2 hcross
    hG1 hG2 (by omega) (by omega)
  omega

#print axioms star_card_le
#print axioms hm_cherry_cover_le
#print axioms triangle_cover_le_three
#print axioms cross_intersecting_2graph_LB1
#print axioms cross_intersecting_2graph_LB2
#print axioms m9w7_high_deg_c1_unconditional_e12_deficit

end Erdos272M9W7CrossIntersectingLB
