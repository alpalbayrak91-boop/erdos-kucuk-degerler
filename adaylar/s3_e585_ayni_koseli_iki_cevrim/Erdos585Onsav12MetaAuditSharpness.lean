/-
  Erdos 585 — COI=0 Meta-Audit, Decidable-Branch Re-Certification,
  5-Witness Graph-Level Sharpness / Non-Vacuity, Universal deg_B <= 4
  Threshold (a >= 11), and Fin-SimpleGraph Representation Bridge.
  Package: FLEX-202612112245-38E873 | Account: gugilokan7 | Date: 2026-12-14
  Pure-Init Lean 4: zero Mathlib, zero sorry, zero native_decide, zero custom axioms.
-/

namespace Erdos585Onsav12MetaAudit

def b2n (b : Bool) : Nat := if b then 1 else 0

def sumMap {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => f x + sumMap f xs

theorem sumMap_nil {α : Type} (f : α → Nat) : sumMap f [] = 0 := rfl

theorem sumMap_cons {α : Type} (f : α → Nat) (x : α) (xs : List α) :
    sumMap f (x :: xs) = f x + sumMap f xs := rfl

theorem sumMap_le {α : Type} {f g : α → Nat} :
    ∀ {l : List α}, (∀ x ∈ l, f x ≤ g x) → sumMap f l ≤ sumMap g l
  | [], _ => Nat.le_refl 0
  | x :: _, h =>
    Nat.add_le_add
      (h x (List.mem_cons_self ..))
      (sumMap_le (fun y hy => h y (List.mem_cons_of_mem x hy)))

theorem sumMap_eq {α : Type} {f g : α → Nat} :
    ∀ {l : List α}, (∀ x ∈ l, f x = g x) → sumMap f l = sumMap g l
  | [], _ => rfl
  | x :: _, h => by
    simp only [sumMap_cons]
    rw [h x (List.mem_cons_self ..), sumMap_eq (fun y hy => h y (List.mem_cons_of_mem x hy))]

theorem sumMap_add {α : Type} (f g : α → Nat) :
    ∀ (l : List α), sumMap (fun x => f x + g x) l = sumMap f l + sumMap g l
  | [] => rfl
  | x :: xs => by
    simp only [sumMap_cons, sumMap_add f g xs]
    omega

theorem sumMap_const {α : Type} (c : Nat) :
    ∀ (l : List α), sumMap (fun _ => c) l = c * l.length
  | [] => by simp [sumMap]
  | x :: xs => by
    simp only [sumMap_cons, List.length_cons, sumMap_const c xs, Nat.mul_succ]
    omega

theorem sumMap_zero {α : Type} : ∀ (l : List α), sumMap (fun _ => 0) l = 0
  | [] => rfl
  | _ :: xs => by simp [sumMap_cons, sumMap_zero xs]

theorem sumMap_comm {α β : Type} (f : α → β → Nat) :
    ∀ (l1 : List α) (l2 : List β),
      sumMap (fun x => sumMap (fun y => f x y) l2) l1 =
      sumMap (fun y => sumMap (fun x => f x y) l1) l2
  | [], l2 => by simp [sumMap, sumMap_zero]
  | x :: xs, l2 => by
    simp only [sumMap_cons]
    rw [sumMap_comm f xs l2, ← sumMap_add]

theorem sumMap_scale {α : Type} (c : Nat) (f : α → Nat) :
    ∀ (l : List α), sumMap (fun x => c * f x) l = c * sumMap f l
  | [] => by simp [sumMap]
  | x :: xs => by simp [sumMap_cons, sumMap_scale c f xs, Nat.mul_add]

theorem sumMap_map {α β : Type} (f : β → Nat) (g : α → β) :
    ∀ (l : List α), sumMap f (l.map g) = sumMap (fun x => f (g x)) l
  | [] => rfl
  | x :: xs => by simp [sumMap_cons, sumMap_map f g xs]

theorem sumMap_b2n_le_length {α : Type} (p : α → Bool) (l : List α) :
    sumMap (fun x => b2n (p x)) l ≤ l.length := by
  have h1 : sumMap (fun x => b2n (p x)) l ≤ sumMap (fun _ => 1) l :=
    sumMap_le (fun x _ => by cases p x <;> simp [b2n])
  rw [sumMap_const] at h1
  omega

theorem sumMap_b2n_irrefl_le (e : Nat → Nat → Bool) (hirr : ∀ u, e u u = false) :
    ∀ (u : Nat) (l : List Nat), u ∈ l → sumMap (fun v => b2n (e u v)) l + 1 ≤ l.length
  | u, [], h => by cases h
  | u, a :: t, h => by
    simp only [sumMap_cons, List.length_cons]
    cases List.mem_cons.mp h with
    | inl hEq =>
      subst hEq
      have h0 : b2n (e u u) = 0 := by simp [b2n, hirr u]
      have ht : sumMap (fun v => b2n (e u v)) t ≤ t.length := sumMap_b2n_le_length _ t
      omega
    | inr hMem =>
      have h1 : b2n (e u a) ≤ 1 := by cases e u a <;> simp [b2n]
      have ht := sumMap_b2n_irrefl_le e hirr u t hMem
      omega

def unorderedEdges (e : Nat → Nat → Bool) : List Nat → Nat
  | [] => 0
  | a :: t => sumMap (fun v => b2n (e a v)) t + unorderedEdges e t

theorem handshaking (e : Nat → Nat → Bool)
    (hsym : ∀ u v, e u v = e v u)
    (hirr : ∀ u, e u u = false) :
    ∀ (l : List Nat),
      sumMap (fun u => sumMap (fun v => b2n (e u v)) l) l = 2 * unorderedEdges e l
  | [] => rfl
  | a :: t => by
    simp only [sumMap_cons, unorderedEdges]
    have h0 : b2n (e a a) = 0 := by simp [b2n, hirr a]
    have hsplit :
        sumMap (fun u => b2n (e u a) + sumMap (fun v => b2n (e u v)) t) t =
        sumMap (fun u => b2n (e u a)) t + sumMap (fun u => sumMap (fun v => b2n (e u v)) t) t :=
      sumMap_add _ _ t
    have hsym_sum : sumMap (fun u => b2n (e u a)) t = sumMap (fun v => b2n (e a v)) t :=
      sumMap_eq (fun u _ => by rw [hsym u a])
    have ih := handshaking e hsym hirr t
    omega

theorem unorderedEdges_mono (e1 e2 : Nat → Nat → Bool)
    (hsub : ∀ u v, e1 u v = true → e2 u v = true) :
    ∀ (l : List Nat), unorderedEdges e1 l ≤ unorderedEdges e2 l
  | [] => Nat.le_refl 0
  | a :: t => by
    simp only [unorderedEdges]
    have h1 : sumMap (fun v => b2n (e1 a v)) t ≤ sumMap (fun v => b2n (e2 a v)) t :=
      sumMap_le (fun v _ => by
        cases h : e1 a v
        · simp [b2n]
        · rw [hsub a v h]; simp [b2n])
    have h2 := unorderedEdges_mono e1 e2 hsub t
    omega

theorem b2n_eq_one_iff (b : Bool) : b2n b = 1 ↔ b = true := by
  cases b <;> simp [b2n]

theorem sumMap_b2n_le_one_of_unique {α : Type} (p : α → Bool) :
    ∀ (l : List α), l.Nodup →
      (∀ x ∈ l, ∀ y ∈ l, p x = true → p y = true → x = y) →
      sumMap (fun x => b2n (p x)) l ≤ 1
  | [], _, _ => Nat.zero_le 1
  | a :: t, hnd, huniq => by
    simp only [sumMap_cons]
    have ⟨ha_not, ht_nd⟩ := List.nodup_cons.mp hnd
    cases hpa : p a
    · have h0 : b2n false = 0 := rfl
      rw [h0, Nat.zero_add]
      exact sumMap_b2n_le_one_of_unique p t ht_nd
        (fun x hx y hy => huniq x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy))
    · have h1 : b2n true = 1 := rfl
      have ht0 : sumMap (fun x => b2n (p x)) t = 0 := by
        rw [← sumMap_zero t]
        apply sumMap_eq
        intro y hy
        cases hpy : p y
        · rfl
        · have heq := huniq a (List.mem_cons_self ..) y (List.mem_cons_of_mem a hy) hpa hpy
          subst heq
          exact False.elim (ha_not hy)
      rw [h1, ht0]
      exact Nat.le_refl 1

theorem sumMap_mem_bound :
    ∀ (xs : List Nat) (p : Nat → Bool),
      (∀ a, p a = true → a ∈ xs) →
      ∀ (S : List Nat), S.Nodup → sumMap (fun a => b2n (p a)) S ≤ xs.length
  | [], p, hsub, S, _ => by
    have hz : sumMap (fun a => b2n (p a)) S = 0 := by
      rw [← sumMap_zero S]
      apply sumMap_eq
      intro a _
      cases hp : p a
      · rfl
      · exact False.elim (List.not_mem_nil (hsub a hp))
    omega
  | x :: rest, p, hsub, S, hnd => by
    have hsplit : sumMap (fun a => b2n (p a)) S ≤
        sumMap (fun a => b2n (a == x)) S + sumMap (fun a => b2n (p a && !(a == x))) S := by
      rw [← sumMap_add]
      apply sumMap_le
      intro a _
      cases hp : p a <;> cases hax : (a == x) <;> simp [b2n]
    have h1 : sumMap (fun a => b2n (a == x)) S ≤ 1 := by
      apply sumMap_b2n_le_one_of_unique (fun a => a == x) S hnd
      intro u _ v _ hu hv
      have hu' : u = x := beq_iff_eq.mp hu
      have hv' : v = x := beq_iff_eq.mp hv
      rw [hu', hv']
    have h2 : sumMap (fun a => b2n (p a && !(a == x))) S ≤ rest.length := by
      apply sumMap_mem_bound rest (fun a => p a && !(a == x))
      · intro a ha
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at ha
        have hmem := hsub a ha.1
        cases List.mem_cons.mp hmem with
        | inl heq =>
          subst heq
          simp at ha
        | inr hr => exact hr
      · exact hnd
    simp only [List.length_cons]
    omega

theorem sumMap_lt_bound :
    ∀ (k : Nat) (S : List Nat), S.Nodup →
      sumMap (fun u => b2n (decide (u < k))) S ≤ k
  | 0, S, _ => by
    have hz : sumMap (fun u => b2n (decide (u < 0))) S = sumMap (fun _ => 0) S :=
      sumMap_eq (fun u _ => by simp [b2n])
    rw [hz, sumMap_zero]
    exact Nat.le_refl 0
  | k + 1, S, hnd => by
    have hsplit : sumMap (fun u => b2n (decide (u < k + 1))) S =
        sumMap (fun u => b2n (decide (u < k))) S + sumMap (fun u => b2n (u == k)) S := by
      rw [← sumMap_add]
      apply sumMap_eq
      intro u _
      if hlt : u < k then
        have hne : (u == k) = false := beq_false_of_ne (by omega)
        have hlt1 : u < k + 1 := by omega
        simp [hlt, hlt1, hne, b2n]
      else if heq : u = k then
        subst heq
        simp [b2n]
      else
        have hne : (u == k) = false := beq_false_of_ne heq
        have hnlt1 : ¬ (u < k + 1) := by omega
        simp [hlt, hnlt1, hne, b2n]
    have h1 := sumMap_lt_bound k S hnd
    have h2 : sumMap (fun u => b2n (u == k)) S ≤ 1 := by
      apply sumMap_b2n_le_one_of_unique (fun u => u == k) S hnd
      intro u _ v _ hu hv
      rw [beq_iff_eq.mp hu, beq_iff_eq.mp hv]
    omega

/- =========================================================================
   PART A: DECIDABLE-BRANCH RE-CERTIFICATION OF CONJECTURES 1 & 2
   Exact structures from formal/Erdos585Onsav12Universal.lean.
   ========================================================================= -/

structure FourRegSubgraphK2Join (adjH : Nat → Nat → Bool) where
  SK : List Nat
  SH : List Nat
  hSK_le : SK.length ≤ 2
  hSH_nodup : SH.Nodup
  hNonempty : SK.length + SH.length ≥ 1
  eKK : Nat → Nat → Bool
  eKH : Nat → Nat → Bool
  eHH : Nat → Nat → Bool
  heKK_sym : ∀ u v, eKK u v = eKK v u
  heKK_irr : ∀ u, eKK u u = false
  heHH_sym : ∀ u v, eHH u v = eHH v u
  heHH_irr : ∀ u, eHH u u = false
  heHH_sub : ∀ u v, eHH u v = true → adjH u v = true
  hdegK : ∀ k ∈ SK,
    sumMap (fun k' => b2n (eKK k k')) SK + sumMap (fun u => b2n (eKH k u)) SH = 4
  hdegH : ∀ u ∈ SH,
    sumMap (fun k => b2n (eKH k u)) SK + sumMap (fun v => b2n (eHH u v)) SH = 4

theorem conjecture1_no_4regular_recert
    (adjH : Nat → Nat → Bool)
    (hTriFree : ∀ u v w, adjH u v = true → adjH v w = true → adjH u w = false)
    (hSparse : ∀ S : List Nat, S.Nodup → S.length ≥ 4 → unorderedEdges adjH S ≤ 2 * S.length - 5)
    (G : FourRegSubgraphK2Join adjH) : False := by
  if h4 : G.SH.length ≥ 4 then
    have hsumH :
        sumMap (fun u => sumMap (fun k => b2n (G.eKH k u)) G.SK +
                         sumMap (fun v => b2n (G.eHH u v)) G.SH) G.SH =
        4 * G.SH.length := by
      rw [sumMap_eq (fun u hu => G.hdegH u hu), sumMap_const]
    rw [sumMap_add] at hsumH
    rw [handshaking G.eHH G.heHH_sym G.heHH_irr G.SH] at hsumH
    have hsumK :
        sumMap (fun k => sumMap (fun k' => b2n (G.eKK k k')) G.SK +
                         sumMap (fun u => b2n (G.eKH k u)) G.SH) G.SK =
        4 * G.SK.length := by
      rw [sumMap_eq (fun k hk => G.hdegK k hk), sumMap_const]
    rw [sumMap_add] at hsumK
    have hcomm :
        sumMap (fun u => sumMap (fun k => b2n (G.eKH k u)) G.SK) G.SH =
        sumMap (fun k => sumMap (fun u => b2n (G.eKH k u)) G.SH) G.SK :=
      sumMap_comm (fun u k => b2n (G.eKH k u)) G.SH G.SK
    have hEdgeSub : unorderedEdges G.eHH G.SH ≤ unorderedEdges adjH G.SH :=
      unorderedEdges_mono G.eHH adjH G.heHH_sub G.SH
    have hSp : unorderedEdges adjH G.SH ≤ 2 * G.SH.length - 5 :=
      hSparse G.SH G.hSH_nodup h4
    have hSK : G.SK.length ≤ 2 := G.hSK_le
    omega
  else
    have hle3 : G.SH.length ≤ 3 := by omega
    match hSH : G.SH with
    | [] =>
      match hSK : G.SK with
      | [] =>
        have := G.hNonempty
        simp [hSH, hSK] at this
      | k :: ks =>
        have hk := G.hdegK k (by rw [hSK]; exact List.mem_cons_self ..)
        rw [hSH, sumMap_nil] at hk
        have hlt := sumMap_b2n_irrefl_le G.eKK G.heKK_irr k G.SK (by rw [hSK]; exact List.mem_cons_self ..)
        have hSKle := G.hSK_le
        omega
    | [u] =>
      have hu := G.hdegH u (by rw [hSH]; exact List.mem_cons_self ..)
      have hK := sumMap_b2n_le_length (fun k => G.eKH k u) G.SK
      have hH := sumMap_b2n_irrefl_le G.eHH G.heHH_irr u G.SH (by rw [hSH]; exact List.mem_cons_self ..)
      have hSKle := G.hSK_le
      rw [hSH] at hu hH
      simp at hH
      omega
    | [u, v] =>
      have hu := G.hdegH u (by rw [hSH]; exact List.mem_cons_self ..)
      have hK := sumMap_b2n_le_length (fun k => G.eKH k u) G.SK
      have hH := sumMap_b2n_irrefl_le G.eHH G.heHH_irr u G.SH (by rw [hSH]; exact List.mem_cons_self ..)
      have hSKle := G.hSK_le
      rw [hSH] at hu hH
      simp at hH
      omega
    | [u, v, w] =>
      have hu := G.hdegH u (by rw [hSH]; simp)
      have hv := G.hdegH v (by rw [hSH]; simp)
      have hKu := sumMap_b2n_le_length (fun k => G.eKH k u) G.SK
      have hKv := sumMap_b2n_le_length (fun k => G.eKH k v) G.SK
      have hSKle := G.hSK_le
      rw [hSH] at hu hv
      simp only [sumMap_cons, sumMap_nil, G.heHH_irr] at hu hv
      have h0 : b2n false = 0 := rfl
      rw [h0] at hu hv
      have huv_le : b2n (G.eHH u v) ≤ 1 := by cases G.eHH u v <;> simp [b2n]
      have huw_le : b2n (G.eHH u w) ≤ 1 := by cases G.eHH u w <;> simp [b2n]
      have hvu_le : b2n (G.eHH v u) ≤ 1 := by cases G.eHH v u <;> simp [b2n]
      have hvw_le : b2n (G.eHH v w) ≤ 1 := by cases G.eHH v w <;> simp [b2n]
      have huv1 : b2n (G.eHH u v) = 1 := by omega
      have huw1 : b2n (G.eHH u w) = 1 := by omega
      have hvw1 : b2n (G.eHH v w) = 1 := by omega
      have huv : G.eHH u v = true := (b2n_eq_one_iff _).mp huv1
      have huw : G.eHH u w = true := (b2n_eq_one_iff _).mp huw1
      have hvw : G.eHH v w = true := (b2n_eq_one_iff _).mp hvw1
      have hBad := hTriFree u v w (G.heHH_sub u v huv) (G.heHH_sub v w hvw)
      have hGood := G.heHH_sub u w huw
      rw [hGood] at hBad
      cases hBad
    | _ :: _ :: _ :: _ :: _ =>
      rw [hSH] at hle3
      simp at hle3

def pairCount (p : Nat → Bool) : List Nat → Nat
  | [] => 0
  | a :: t => (if p a then sumMap (fun x => b2n (p x)) t else 0) + pairCount p t

theorem two_mul_pairCount (p : Nat → Bool) :
    ∀ (l : List Nat),
      2 * pairCount p l = sumMap (fun x => b2n (p x)) l * (sumMap (fun x => b2n (p x)) l - 1)
  | [] => rfl
  | a :: t => by
    simp only [pairCount, sumMap_cons]
    have ih := two_mul_pairCount p t
    generalize sumMap (fun x => b2n (p x)) t = d at ih ⊢
    cases hpa : p a
    · simp [b2n, ih]
    · simp only [b2n, ↓reduceIte, Nat.add_sub_cancel_left]
      have hmul : (1 + d) * d = 2 * d + d * (d - 1) := by
        cases d with
        | zero => simp
        | succ k =>
          simp only [Nat.add_sub_cancel]
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_succ, Nat.succ_mul]
          omega
      omega

theorem coveredPairs_le_totalPairs_recert
    (eAB : Nat → Nat → Bool)
    (hC4Free : ∀ a1 a2 b1 b2, a1 ≠ a2 → b1 ≠ b2 →
      eAB a1 b1 = true → eAB a2 b1 = true → eAB a1 b2 = true → eAB a2 b2 = false) :
    ∀ (SA SB : List Nat), SA.Nodup → SB.Nodup →
      sumMap (fun b => pairCount (fun a => eAB a b) SA) SB ≤ pairCount (fun _ => true) SA
  | [], SB, _, _ => by simp [pairCount, sumMap_zero]
  | a :: t, SB, hndA, hndB => by
    have ⟨ha_not, ht_nd⟩ := List.nodup_cons.mp hndA
    simp only [pairCount]
    rw [sumMap_add]
    have hfirst :
        sumMap (fun b => if eAB a b = true then sumMap (fun x => b2n (eAB x b)) t else 0) SB ≤
        sumMap (fun _ => b2n true) t := by
      have hrew :
          sumMap (fun b => if eAB a b = true then sumMap (fun x => b2n (eAB x b)) t else 0) SB =
          sumMap (fun b => sumMap (fun x => b2n (eAB a b && eAB x b)) t) SB := by
        apply sumMap_eq
        intro b _
        cases hab : eAB a b
        · simp [b2n, sumMap_zero]
        · simp [b2n]
      rw [hrew, sumMap_comm]
      apply sumMap_le
      intro x hx
      have hne : a ≠ x := fun h => ha_not (h ▸ hx)
      have hle1 : sumMap (fun b => b2n (eAB a b && eAB x b)) SB ≤ 1 := by
        apply sumMap_b2n_le_one_of_unique (fun b => eAB a b && eAB x b) SB hndB
        intro b1 _ b2 _ h1 h2
        simp only [Bool.and_eq_true] at h1 h2
        if hbeq : b1 = b2 then
          exact hbeq
        else
          have hbad := hC4Free a x b1 b2 hne hbeq h1.1 h1.2 h2.1
          rw [h2.2] at hbad
          cases hbad
      simpa [b2n] using hle1
    have hrest := coveredPairs_le_totalPairs_recert eAB hC4Free t SB ht_nd hndB
    exact Nat.add_le_add hfirst hrest

structure FourRegSubgraphK2Bip (adjAB : Nat → Nat → Bool) where
  SK : List Nat
  SA : List Nat
  SB : List Nat
  hSK_le : SK.length ≤ 2
  hSA_nodup : SA.Nodup
  hSB_nodup : SB.Nodup
  hNonempty : SK.length + SA.length + SB.length ≥ 1
  eKK : Nat → Nat → Bool
  eKA : Nat → Nat → Bool
  eKB : Nat → Nat → Bool
  eAB : Nat → Nat → Bool
  heKK_sym : ∀ u v, eKK u v = eKK v u
  heKK_irr : ∀ u, eKK u u = false
  heAB_sub : ∀ a b, eAB a b = true → adjAB a b = true
  hdegK : ∀ k ∈ SK,
    sumMap (fun k' => b2n (eKK k k')) SK +
    sumMap (fun a => b2n (eKA k a)) SA +
    sumMap (fun b => b2n (eKB k b)) SB = 4
  hdegA : ∀ a ∈ SA,
    sumMap (fun k => b2n (eKA k a)) SK +
    sumMap (fun b => b2n (eAB a b)) SB = 4
  hdegB : ∀ b ∈ SB,
    sumMap (fun k => b2n (eKB k b)) SK +
    sumMap (fun a => b2n (eAB a b)) SA = 4

theorem conjecture2_no_4regular_recert
    (adjAB : Nat → Nat → Bool)
    (hC4Free : ∀ a1 a2 b1 b2, a1 ≠ a2 → b1 ≠ b2 →
      adjAB a1 b1 = true → adjAB a2 b1 = true → adjAB a1 b2 = true → adjAB a2 b2 = false)
    (hDegB3 : ∀ b S, S.Nodup → sumMap (fun a => b2n (adjAB a b)) S ≤ 3)
    (G : FourRegSubgraphK2Bip adjAB) : False := by
  let dA : Nat → Nat := fun b => sumMap (fun a => b2n (G.eAB a b)) G.SA
  let dKB : Nat → Nat := fun b => sumMap (fun k => b2n (G.eKB k b)) G.SK
  have hdA_bounds : ∀ b ∈ G.SB, (dA b = 2 ∧ dKB b = 2) ∨ (dA b = 3 ∧ dKB b = 1) := by
    intro b hb
    have hdeg := G.hdegB b hb
    have hKle : dKB b ≤ 2 := Nat.le_trans (sumMap_b2n_le_length _ G.SK) G.hSK_le
    have hAle : dA b ≤ 3 := by
      have h1 : dA b ≤ sumMap (fun a => b2n (adjAB a b)) G.SA :=
        sumMap_le (fun a _ => by
          cases h : G.eAB a b
          · simp [b2n]
          · rw [G.heAB_sub a b h]; simp [b2n])
      exact Nat.le_trans h1 (hDegB3 b G.SA G.hSA_nodup)
    change dKB b + dA b = 4 at hdeg
    omega
  let b2 : Nat := sumMap (fun b => if dA b == 2 then 1 else 0) G.SB
  let b3 : Nat := sumMap (fun b => if dA b == 3 then 1 else 0) G.SB
  have heAB_eq : sumMap dA G.SB = 2 * b2 + 3 * b3 := by
    have h : sumMap dA G.SB =
        sumMap (fun b => 2 * (if dA b == 2 then 1 else 0) + 3 * (if dA b == 3 then 1 else 0)) G.SB := by
      apply sumMap_eq
      intro b hb
      rcases hdA_bounds b hb with ⟨h2, _⟩ | ⟨h3, _⟩
      · simp [h2]
      · simp [h3]
    rw [h, sumMap_add, sumMap_scale 2, sumMap_scale 3]
  have heKB_eq : sumMap dKB G.SB = 2 * b2 + b3 := by
    have h : sumMap dKB G.SB =
        sumMap (fun b => 2 * (if dA b == 2 then 1 else 0) + (if dA b == 3 then 1 else 0)) G.SB := by
      apply sumMap_eq
      intro b hb
      rcases hdA_bounds b hb with ⟨h2, hk2⟩ | ⟨h3, hk1⟩
      · simp [h2, hk2]
      · simp [h3, hk1]
    rw [h, sumMap_add, sumMap_scale 2]
  have hpairs_eq :
      2 * sumMap (fun b => pairCount (fun a => G.eAB a b) G.SA) G.SB = 2 * b2 + 6 * b3 := by
    rw [← sumMap_scale 2]
    have h : sumMap (fun b => 2 * pairCount (fun a => G.eAB a b) G.SA) G.SB =
        sumMap (fun b => 2 * (if dA b == 2 then 1 else 0) + 6 * (if dA b == 3 then 1 else 0)) G.SB := by
      apply sumMap_eq
      intro b hb
      rw [two_mul_pairCount]
      rcases hdA_bounds b hb with ⟨h2, _⟩ | ⟨h3, _⟩
      · change dA b * (dA b - 1) = _; simp [h2]
      · change dA b * (dA b - 1) = _; simp [h3]
    rw [h, sumMap_add, sumMap_scale 2, sumMap_scale 6]
  have heAB_C4 : ∀ a1 a2 b1 b2, a1 ≠ a2 → b1 ≠ b2 →
      G.eAB a1 b1 = true → G.eAB a2 b1 = true → G.eAB a1 b2 = true → G.eAB a2 b2 = false := by
    intro a1 a2 b1 b2 hna hnb h1 h2 h3
    cases h4 : G.eAB a2 b2
    · rfl
    · have hbad := hC4Free a1 a2 b1 b2 hna hnb (G.heAB_sub _ _ h1) (G.heAB_sub _ _ h2) (G.heAB_sub _ _ h3)
      rw [G.heAB_sub _ _ h4] at hbad
      cases hbad
  have hpack := coveredPairs_le_totalPairs_recert G.eAB heAB_C4 G.SA G.SB G.hSA_nodup G.hSB_nodup
  have htot : 2 * pairCount (fun _ => true) G.SA = G.SA.length * (G.SA.length - 1) := by
    have h := two_mul_pairCount (fun _ => true) G.SA
    have hlen : sumMap (fun _ => b2n true) G.SA = G.SA.length := by
      have := sumMap_const 1 G.SA
      simpa [b2n] using this
    rw [hlen] at h
    exact h
  have hPackIneq : 2 * b2 + 6 * b3 ≤ G.SA.length * (G.SA.length - 1) := by omega
  have hsumA :
      sumMap (fun a => sumMap (fun k => b2n (G.eKA k a)) G.SK) G.SA +
      sumMap (fun a => sumMap (fun b => b2n (G.eAB a b)) G.SB) G.SA = 4 * G.SA.length := by
    rw [← sumMap_add, sumMap_eq (fun a ha => G.hdegA a ha), sumMap_const]
  have hcommAB :
      sumMap (fun a => sumMap (fun b => b2n (G.eAB a b)) G.SB) G.SA = sumMap dA G.SB :=
    sumMap_comm (fun a b => b2n (G.eAB a b)) G.SA G.SB
  have heKA_le_2a : sumMap (fun a => sumMap (fun k => b2n (G.eKA k a)) G.SK) G.SA ≤ 2 * G.SA.length := by
    have h1 : sumMap (fun a => sumMap (fun k => b2n (G.eKA k a)) G.SK) G.SA ≤
              sumMap (fun _ => 2) G.SA :=
      sumMap_le (fun a _ => Nat.le_trans (sumMap_b2n_le_length _ G.SK) G.hSK_le)
    rw [sumMap_const] at h1
    exact h1
  have hsumK :
      sumMap (fun k => sumMap (fun k' => b2n (G.eKK k k')) G.SK) G.SK +
      sumMap (fun k => sumMap (fun a => b2n (G.eKA k a)) G.SA) G.SK +
      sumMap (fun k => sumMap (fun b => b2n (G.eKB k b)) G.SB) G.SK = 4 * G.SK.length := by
    rw [← sumMap_add, ← sumMap_add, sumMap_eq (fun k hk => G.hdegK k hk), sumMap_const]
  have hcommKA :
      sumMap (fun a => sumMap (fun k => b2n (G.eKA k a)) G.SK) G.SA =
      sumMap (fun k => sumMap (fun a => b2n (G.eKA k a)) G.SA) G.SK :=
    sumMap_comm (fun a k => b2n (G.eKA k a)) G.SA G.SK
  have hcommKB :
      sumMap (fun k => sumMap (fun b => b2n (G.eKB k b)) G.SB) G.SK = sumMap dKB G.SB :=
    sumMap_comm (fun k b => b2n (G.eKB k b)) G.SK G.SB
  have hSKle := G.hSK_le
  have hLin1 : 2 * b2 + b3 ≤ 8 := by omega
  have hLin2 : 4 * G.SA.length ≤ 8 + 2 * b3 := by omega
  have hLin3 : 2 * G.SA.length ≤ 2 * b2 + 3 * b3 := by omega
  if ha0 : G.SA.length = 0 then
    have hSA_nil : G.SA = [] := List.eq_nil_of_length_eq_zero ha0
    have hSB_nil : G.SB = [] := by
      cases hsb : G.SB with
      | nil => rfl
      | cons b bs =>
        have hb := hdA_bounds b (by rw [hsb]; exact List.mem_cons_self ..)
        have hda0 : dA b = 0 := by simp [dA, hSA_nil, sumMap]
        omega
    match hSK : G.SK with
    | [] =>
      have := G.hNonempty
      simp [hSA_nil, hSB_nil, hSK] at this
    | k :: ks =>
      have hk := G.hdegK k (by rw [hSK]; exact List.mem_cons_self ..)
      rw [hSA_nil, hSB_nil, sumMap_nil, sumMap_nil] at hk
      have hlt := sumMap_b2n_irrefl_le G.eKK G.heKK_irr k G.SK (by rw [hSK]; exact List.mem_cons_self ..)
      omega
  else
    have ha_cases : G.SA.length = 1 ∨ G.SA.length = 2 ∨ G.SA.length = 3 ∨
                    G.SA.length = 4 ∨ G.SA.length = 5 ∨ G.SA.length = 6 := by omega
    rcases ha_cases with h | h | h | h | h | h <;> rw [h] at hPackIneq hLin2 hLin3 <;> omega

/- =========================================================================
   PART B: UNIVERSAL GRAPH-LEVEL THRESHOLD FOR RELAXED CONJECTURE 2 (deg_B <= 4)
   Any C_4-free bipartite graph with deg_B <= 4 admitting a FourRegSubgraphK2Bip
   MUST have G.SA.length >= 11 (tight at W2: a=11, b=12, N=25).
   ========================================================================= -/

theorem conjecture2_degB4_requires_a_ge_11
    (adjAB : Nat → Nat → Bool)
    (hC4Free : ∀ a1 a2 b1 b2, a1 ≠ a2 → b1 ≠ b2 →
      adjAB a1 b1 = true → adjAB a2 b1 = true → adjAB a1 b2 = true → adjAB a2 b2 = false)
    (hDegB4 : ∀ b S, S.Nodup → sumMap (fun a => b2n (adjAB a b)) S ≤ 4)
    (G : FourRegSubgraphK2Bip adjAB) : G.SA.length ≥ 11 := by
  let dA : Nat → Nat := fun b => sumMap (fun a => b2n (G.eAB a b)) G.SA
  let dKB : Nat → Nat := fun b => sumMap (fun k => b2n (G.eKB k b)) G.SK
  have hdA_bounds : ∀ b ∈ G.SB,
      (dA b = 2 ∧ dKB b = 2) ∨ (dA b = 3 ∧ dKB b = 1) ∨ (dA b = 4 ∧ dKB b = 0) := by
    intro b hb
    have hdeg := G.hdegB b hb
    have hKle : dKB b ≤ 2 := Nat.le_trans (sumMap_b2n_le_length _ G.SK) G.hSK_le
    have hAle : dA b ≤ 4 := by
      have h1 : dA b ≤ sumMap (fun a => b2n (adjAB a b)) G.SA :=
        sumMap_le (fun a _ => by
          cases h : G.eAB a b
          · simp [b2n]
          · rw [G.heAB_sub a b h]; simp [b2n])
      exact Nat.le_trans h1 (hDegB4 b G.SA G.hSA_nodup)
    change dKB b + dA b = 4 at hdeg
    omega
  let b2 : Nat := sumMap (fun b => if dA b == 2 then 1 else 0) G.SB
  let b3 : Nat := sumMap (fun b => if dA b == 3 then 1 else 0) G.SB
  let b4 : Nat := sumMap (fun b => if dA b == 4 then 1 else 0) G.SB
  have heAB_eq : sumMap dA G.SB = 2 * b2 + 3 * b3 + 4 * b4 := by
    have h : sumMap dA G.SB =
        sumMap (fun b =>
          2 * (if dA b == 2 then 1 else 0) +
          3 * (if dA b == 3 then 1 else 0) +
          4 * (if dA b == 4 then 1 else 0)) G.SB := by
      apply sumMap_eq
      intro b hb
      rcases hdA_bounds b hb with ⟨h2, _⟩ | ⟨h3, _⟩ | ⟨h4, _⟩
      · simp [h2]
      · simp [h3]
      · simp [h4]
    rw [h, sumMap_add, sumMap_add, sumMap_scale 2, sumMap_scale 3, sumMap_scale 4]
  have heKB_eq : sumMap dKB G.SB = 2 * b2 + b3 := by
    have h : sumMap dKB G.SB =
        sumMap (fun b => 2 * (if dA b == 2 then 1 else 0) + (if dA b == 3 then 1 else 0)) G.SB := by
      apply sumMap_eq
      intro b hb
      rcases hdA_bounds b hb with ⟨h2, hk2⟩ | ⟨h3, hk1⟩ | ⟨h4, hk0⟩
      · simp [h2, hk2]
      · simp [h3, hk1]
      · simp [h4, hk0]
    rw [h, sumMap_add, sumMap_scale 2]
  have hpairs_eq :
      2 * sumMap (fun b => pairCount (fun a => G.eAB a b) G.SA) G.SB = 2 * b2 + 6 * b3 + 12 * b4 := by
    rw [← sumMap_scale 2]
    have h : sumMap (fun b => 2 * pairCount (fun a => G.eAB a b) G.SA) G.SB =
        sumMap (fun b =>
          2 * (if dA b == 2 then 1 else 0) +
          6 * (if dA b == 3 then 1 else 0) +
          12 * (if dA b == 4 then 1 else 0)) G.SB := by
      apply sumMap_eq
      intro b hb
      rw [two_mul_pairCount]
      rcases hdA_bounds b hb with ⟨h2, _⟩ | ⟨h3, _⟩ | ⟨h4, _⟩
      · change dA b * (dA b - 1) = _; simp [h2]
      · change dA b * (dA b - 1) = _; simp [h3]
      · change dA b * (dA b - 1) = _; simp [h4]
    rw [h, sumMap_add, sumMap_add, sumMap_scale 2, sumMap_scale 6, sumMap_scale 12]
  have heAB_C4 : ∀ a1 a2 b1 b2, a1 ≠ a2 → b1 ≠ b2 →
      G.eAB a1 b1 = true → G.eAB a2 b1 = true → G.eAB a1 b2 = true → G.eAB a2 b2 = false := by
    intro a1 a2 b1 b2 hna hnb h1 h2 h3
    cases h4 : G.eAB a2 b2
    · rfl
    · have hbad := hC4Free a1 a2 b1 b2 hna hnb (G.heAB_sub _ _ h1) (G.heAB_sub _ _ h2) (G.heAB_sub _ _ h3)
      rw [G.heAB_sub _ _ h4] at hbad
      cases hbad
  have hpack := coveredPairs_le_totalPairs_recert G.eAB heAB_C4 G.SA G.SB G.hSA_nodup G.hSB_nodup
  have htot : 2 * pairCount (fun _ => true) G.SA = G.SA.length * (G.SA.length - 1) := by
    have h := two_mul_pairCount (fun _ => true) G.SA
    have hlen : sumMap (fun _ => b2n true) G.SA = G.SA.length := by
      have := sumMap_const 1 G.SA
      simpa [b2n] using this
    rw [hlen] at h
    exact h
  have hPackIneq : 2 * b2 + 6 * b3 + 12 * b4 ≤ G.SA.length * (G.SA.length - 1) := by omega
  have hsumA :
      sumMap (fun a => sumMap (fun k => b2n (G.eKA k a)) G.SK) G.SA +
      sumMap (fun a => sumMap (fun b => b2n (G.eAB a b)) G.SB) G.SA = 4 * G.SA.length := by
    rw [← sumMap_add, sumMap_eq (fun a ha => G.hdegA a ha), sumMap_const]
  have hcommAB :
      sumMap (fun a => sumMap (fun b => b2n (G.eAB a b)) G.SB) G.SA = sumMap dA G.SB :=
    sumMap_comm (fun a b => b2n (G.eAB a b)) G.SA G.SB
  have heKA_le_2a : sumMap (fun a => sumMap (fun k => b2n (G.eKA k a)) G.SK) G.SA ≤ 2 * G.SA.length := by
    have h1 : sumMap (fun a => sumMap (fun k => b2n (G.eKA k a)) G.SK) G.SA ≤
              sumMap (fun _ => 2) G.SA :=
      sumMap_le (fun a _ => Nat.le_trans (sumMap_b2n_le_length _ G.SK) G.hSK_le)
    rw [sumMap_const] at h1
    exact h1
  have hsumK :
      sumMap (fun k => sumMap (fun k' => b2n (G.eKK k k')) G.SK) G.SK +
      sumMap (fun k => sumMap (fun a => b2n (G.eKA k a)) G.SA) G.SK +
      sumMap (fun k => sumMap (fun b => b2n (G.eKB k b)) G.SB) G.SK = 4 * G.SK.length := by
    rw [← sumMap_add, ← sumMap_add, sumMap_eq (fun k hk => G.hdegK k hk), sumMap_const]
  have hcommKA :
      sumMap (fun a => sumMap (fun k => b2n (G.eKA k a)) G.SK) G.SA =
      sumMap (fun k => sumMap (fun a => b2n (G.eKA k a)) G.SA) G.SK :=
    sumMap_comm (fun a k => b2n (G.eKA k a)) G.SA G.SK
  have hcommKB :
      sumMap (fun k => sumMap (fun b => b2n (G.eKB k b)) G.SB) G.SK = sumMap dKB G.SB :=
    sumMap_comm (fun k b => b2n (G.eKB k b)) G.SK G.SB
  have hSKle := G.hSK_le
  have hLin2 : 4 * G.SA.length ≤ 8 + 2 * b3 + 4 * b4 := by omega
  have hLin3 : 2 * G.SA.length ≤ 2 * b2 + 3 * b3 + 4 * b4 := by omega
  if ha11 : G.SA.length ≥ 11 then
    exact ha11
  else if ha0 : G.SA.length = 0 then
    have hSA_nil : G.SA = [] := List.eq_nil_of_length_eq_zero ha0
    have hSB_nil : G.SB = [] := by
      cases hsb : G.SB with
      | nil => rfl
      | cons b bs =>
        have hb := hdA_bounds b (by rw [hsb]; exact List.mem_cons_self ..)
        have hda0 : dA b = 0 := by simp [dA, hSA_nil, sumMap]
        omega
    match hSK : G.SK with
    | [] =>
      have := G.hNonempty
      simp [hSA_nil, hSB_nil, hSK] at this
    | k :: ks =>
      have hk := G.hdegK k (by rw [hSK]; exact List.mem_cons_self ..)
      rw [hSA_nil, hSB_nil, sumMap_nil, sumMap_nil] at hk
      have hlt := sumMap_b2n_irrefl_le G.eKK G.heKK_irr k G.SK (by rw [hSK]; exact List.mem_cons_self ..)
      omega
  else
    have ha_cases : G.SA.length = 1 ∨ G.SA.length = 2 ∨ G.SA.length = 3 ∨
                    G.SA.length = 4 ∨ G.SA.length = 5 ∨ G.SA.length = 6 ∨
                    G.SA.length = 7 ∨ G.SA.length = 8 ∨ G.SA.length = 9 ∨
                    G.SA.length = 10 := by omega
    rcases ha_cases with h | h | h | h | h | h | h | h | h | h <;>
      rw [h] at hPackIneq hLin2 hLin3 <;> omega

/- =========================================================================
   PART C: 5 GRAPH-LEVEL NON-VACUITY & EXACT SHARPNESS WITNESSES
   Every single hypothesis of Conjecture 1 and Conjecture 2 is sharp!
   ========================================================================= -/

-- Witness 1: H = C_4 (N = 6, K_2 v C_4 = K_{2,2,2}) — relaxing 2t-5 to 2t-4 fails.
def adjC4 (u v : Nat) : Bool :=
  (u == 0 && v == 1) || (u == 1 && v == 0) ||
  (u == 1 && v == 2) || (u == 2 && v == 1) ||
  (u == 2 && v == 3) || (u == 3 && v == 2) ||
  (u == 3 && v == 0) || (u == 0 && v == 3)

theorem adjC4_sym : ∀ u v, adjC4 u v = adjC4 v u := by
  intro u v; unfold adjC4; cases (u == 0) <;> cases (v == 0) <;> cases (u == 1) <;> cases (v == 1) <;>
  cases (u == 2) <;> cases (v == 2) <;> cases (u == 3) <;> cases (v == 3) <;> rfl

theorem adjC4_irr : ∀ u, adjC4 u u = false := by
  intro u; unfold adjC4
  if h0 : u = 0 then subst h0; rfl
  else if h1 : u = 1 then subst h1; rfl
  else if h2 : u = 2 then subst h2; rfl
  else if h3 : u = 3 then subst h3; rfl
  else
    simp [beq_false_of_ne h0, beq_false_of_ne h1, beq_false_of_ne h2, beq_false_of_ne h3]

theorem adjC4_trifree : ∀ u v w, adjC4 u v = true → adjC4 v w = true → adjC4 u w = false := by
  intro u v w huv hvw
  have hlt : u < 4 ∧ v < 4 ∧ w < 4 := by
    unfold adjC4 at huv hvw
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at huv hvw
    omega
  rcases hlt with ⟨hu, hv, hw⟩
  match u, v, w, hu, hv, hw, huv, hvw with
  | 0, 1, 0, _, _, _, _, _ => rfl
  | 0, 1, 2, _, _, _, _, _ => rfl
  | 0, 3, 0, _, _, _, _, _ => rfl
  | 0, 3, 2, _, _, _, _, _ => rfl
  | 1, 0, 1, _, _, _, _, _ => rfl
  | 1, 0, 3, _, _, _, _, _ => rfl
  | 1, 2, 1, _, _, _, _, _ => rfl
  | 1, 2, 3, _, _, _, _, _ => rfl
  | 2, 1, 0, _, _, _, _, _ => rfl
  | 2, 1, 2, _, _, _, _, _ => rfl
  | 2, 3, 0, _, _, _, _, _ => rfl
  | 2, 3, 2, _, _, _, _, _ => rfl
  | 3, 0, 1, _, _, _, _, _ => rfl
  | 3, 0, 3, _, _, _, _, _ => rfl
  | 3, 2, 1, _, _, _, _, _ => rfl
  | 3, 2, 3, _, _, _, _, _ => rfl

theorem adjC4_deg_le : ∀ u S, S.Nodup → sumMap (fun v => b2n (adjC4 u v)) S ≤ 2 * b2n (decide (u < 4)) := by
  intro u S hnd
  match u with
  | 0 =>
    have h := sumMap_mem_bound [1, 3] (adjC4 0) (by
      intro v hv; unfold adjC4 at hv
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hv
      simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) S hnd
    simpa [b2n] using h
  | 1 =>
    have h := sumMap_mem_bound [0, 2] (adjC4 1) (by
      intro v hv; unfold adjC4 at hv
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hv
      simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) S hnd
    simpa [b2n] using h
  | 2 =>
    have h := sumMap_mem_bound [1, 3] (adjC4 2) (by
      intro v hv; unfold adjC4 at hv
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hv
      simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) S hnd
    simpa [b2n] using h
  | 3 =>
    have h := sumMap_mem_bound [0, 2] (adjC4 3) (by
      intro v hv; unfold adjC4 at hv
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hv
      simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) S hnd
    simpa [b2n] using h
  | n + 4 =>
    have h := sumMap_mem_bound [] (adjC4 (n + 4)) (by
      intro v hv; unfold adjC4 at hv
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hv; omega) S hnd
    have hnot : ¬ (n + 4 < 4) := by omega
    simpa [b2n, hnot] using h

theorem adjC4_sparse_2t_minus_4 :
    ∀ S : List Nat, S.Nodup → S.length ≥ 4 → unorderedEdges adjC4 S ≤ 2 * S.length - 4 := by
  intro S hnd hlen
  have hhs := handshaking adjC4 adjC4_sym adjC4_irr S
  have hle : sumMap (fun u => sumMap (fun v => b2n (adjC4 u v)) S) S ≤
             sumMap (fun u => 2 * b2n (decide (u < 4))) S :=
    sumMap_le (fun u _ => adjC4_deg_le u S hnd)
  rw [sumMap_scale 2] at hle
  have hlt := sumMap_lt_bound 4 S hnd
  omega

def witness_C4_K2Join : FourRegSubgraphK2Join adjC4 where
  SK := [0, 1]
  SH := [0, 1, 2, 3]
  hSK_le := by decide
  hSH_nodup := by decide
  hNonempty := by decide
  eKK := fun _ _ => false
  eKH := fun _ _ => true
  eHH := adjC4
  heKK_sym := fun _ _ => rfl
  heKK_irr := fun _ => rfl
  heHH_sym := adjC4_sym
  heHH_irr := adjC4_irr
  heHH_sub := fun _ _ h => h
  hdegK := by intro k hk; simp at hk; rcases hk with rfl | rfl <;> rfl
  hdegH := by intro u hu; simp at hu; rcases hu with rfl | rfl | rfl | rfl <;> rfl

theorem sharp_conj1_relax_sparsity_C4 :
    (∀ u v w, adjC4 u v = true → adjC4 v w = true → adjC4 u w = false) ∧
    (∀ S : List Nat, S.Nodup → S.length ≥ 4 → unorderedEdges adjC4 S ≤ 2 * S.length - 4) ∧
    Nonempty (FourRegSubgraphK2Join adjC4) :=
  ⟨adjC4_trifree, adjC4_sparse_2t_minus_4, ⟨witness_C4_K2Join⟩⟩

-- Witness 2: H = K_3 (N = 5, K_2 v K_3 = K_5) — dropping TriangleFree fails.
def adjK3 (u v : Nat) : Bool :=
  (u == 0 && v == 1) || (u == 1 && v == 0) ||
  (u == 1 && v == 2) || (u == 2 && v == 1) ||
  (u == 2 && v == 0) || (u == 0 && v == 2)

theorem adjK3_sym : ∀ u v, adjK3 u v = adjK3 v u := by
  intro u v; unfold adjK3; cases (u == 0) <;> cases (v == 0) <;> cases (u == 1) <;> cases (v == 1) <;>
  cases (u == 2) <;> cases (v == 2) <;> rfl

theorem adjK3_irr : ∀ u, adjK3 u u = false := by
  intro u; unfold adjK3
  if h0 : u = 0 then subst h0; rfl
  else if h1 : u = 1 then subst h1; rfl
  else if h2 : u = 2 then subst h2; rfl
  else simp [beq_false_of_ne h0, beq_false_of_ne h1, beq_false_of_ne h2]

theorem adjK3_deg_le : ∀ u S, S.Nodup → sumMap (fun v => b2n (adjK3 u v)) S ≤ 2 * b2n (decide (u < 3)) := by
  intro u S hnd
  match u with
  | 0 =>
    have h := sumMap_mem_bound [1, 2] (adjK3 0) (by
      intro v hv; unfold adjK3 at hv
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hv
      simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) S hnd
    simpa [b2n] using h
  | 1 =>
    have h := sumMap_mem_bound [0, 2] (adjK3 1) (by
      intro v hv; unfold adjK3 at hv
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hv
      simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) S hnd
    simpa [b2n] using h
  | 2 =>
    have h := sumMap_mem_bound [0, 1] (adjK3 2) (by
      intro v hv; unfold adjK3 at hv
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hv
      simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) S hnd
    simpa [b2n] using h
  | n + 3 =>
    have h := sumMap_mem_bound [] (adjK3 (n + 3)) (by
      intro v hv; unfold adjK3 at hv
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hv; omega) S hnd
    have hnot : ¬ (n + 3 < 3) := by omega
    simpa [b2n, hnot] using h

theorem adjK3_sparse_2t_minus_5 :
    ∀ S : List Nat, S.Nodup → S.length ≥ 4 → unorderedEdges adjK3 S ≤ 2 * S.length - 5 := by
  intro S hnd hlen
  have hhs := handshaking adjK3 adjK3_sym adjK3_irr S
  have hle : sumMap (fun u => sumMap (fun v => b2n (adjK3 u v)) S) S ≤
             sumMap (fun u => 2 * b2n (decide (u < 3))) S :=
    sumMap_le (fun u _ => adjK3_deg_le u S hnd)
  rw [sumMap_scale 2] at hle
  have hlt := sumMap_lt_bound 3 S hnd
  omega

def witness_K3_K2Join : FourRegSubgraphK2Join adjK3 where
  SK := [0, 1]
  SH := [0, 1, 2]
  hSK_le := by decide
  hSH_nodup := by decide
  hNonempty := by decide
  eKK := fun u v => (u == 0 && v == 1) || (u == 1 && v == 0)
  eKH := fun _ _ => true
  eHH := adjK3
  heKK_sym := by intro u v; cases (u == 0) <;> cases (v == 0) <;> cases (u == 1) <;> cases (v == 1) <;> rfl
  heKK_irr := by
    intro u
    if h0 : u = 0 then subst h0; rfl
    else if h1 : u = 1 then subst h1; rfl
    else simp [beq_false_of_ne h0, beq_false_of_ne h1]
  heHH_sym := adjK3_sym
  heHH_irr := adjK3_irr
  heHH_sub := fun _ _ h => h
  hdegK := by intro k hk; simp at hk; rcases hk with rfl | rfl <;> rfl
  hdegH := by intro u hu; simp at hu; rcases hu with rfl | rfl | rfl <;> rfl

theorem sharp_conj1_drop_trifree_K3 :
    (∀ S : List Nat, S.Nodup → S.length ≥ 4 → unorderedEdges adjK3 S ≤ 2 * S.length - 5) ∧
    Nonempty (FourRegSubgraphK2Join adjK3) :=
  ⟨adjK3_sparse_2t_minus_5, ⟨witness_K3_K2Join⟩⟩

-- Witness 3: H = K_{3,3} (a=3, b=3, N=8) — dropping C_4-free in Conjecture 2 fails.
def adjK33 (a b : Nat) : Bool := decide (a < 3) && decide (b < 3)

theorem adjK33_degB3 : ∀ b S, S.Nodup → sumMap (fun a => b2n (adjK33 a b)) S ≤ 3 := by
  intro b S hnd
  exact sumMap_mem_bound [0, 1, 2] (fun a => adjK33 a b) (by
    intro a ha
    unfold adjK33 at ha
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ha
    have : a = 0 ∨ a = 1 ∨ a = 2 := by omega
    rcases this with rfl | rfl | rfl <;> simp) S hnd

def witness_K33_K2Bip : FourRegSubgraphK2Bip adjK33 where
  SK := [0, 1]
  SA := [0, 1, 2]
  SB := [0, 1, 2]
  hSK_le := by decide
  hSA_nodup := by decide
  hSB_nodup := by decide
  hNonempty := by decide
  eKK := fun u v => (u == 0 && v == 1) || (u == 1 && v == 0)
  eKA := fun k a => (k == 0) && decide (a < 3)
  eKB := fun k b => (k == 1) && decide (b < 3)
  eAB := adjK33
  heKK_sym := by intro u v; cases (u == 0) <;> cases (v == 0) <;> cases (u == 1) <;> cases (v == 1) <;> rfl
  heKK_irr := by
    intro u
    if h0 : u = 0 then subst h0; rfl
    else if h1 : u = 1 then subst h1; rfl
    else simp [beq_false_of_ne h0, beq_false_of_ne h1]
  heAB_sub := fun _ _ h => h
  hdegK := by intro k hk; simp at hk; rcases hk with rfl | rfl <;> rfl
  hdegA := by intro a ha; simp at ha; rcases ha with rfl | rfl | rfl <;> rfl
  hdegB := by intro b hb; simp at hb; rcases hb with rfl | rfl | rfl <;> rfl

theorem sharp_conj2_drop_c4free_K33 :
    (∀ b S, S.Nodup → sumMap (fun a => b2n (adjK33 a b)) S ≤ 3) ∧
    Nonempty (FourRegSubgraphK2Bip adjK33) :=
  ⟨adjK33_degB3, ⟨witness_K33_K2Bip⟩⟩

-- Finite C_4-free checker with universal soundness bridge
def allLt (n : Nat) (p : Nat → Bool) : Bool :=
  match n with
  | 0 => true
  | m + 1 => p m && allLt m p

theorem allLt_sound (p : Nat → Bool) :
    ∀ n, allLt n p = true → ∀ i, i < n → p i = true
  | 0, _, _, hi => by omega
  | m + 1, h, i, hi => by
    simp only [allLt, Bool.and_eq_true] at h
    if heq : i = m then
      subst heq; exact h.1
    else
      exact allLt_sound p m h.2 i (by omega)

def checkC4Free (adj : Nat → Nat → Bool) (na nb : Nat) : Bool :=
  allLt na (fun a1 =>
    allLt na (fun a2 =>
      if a1 == a2 then true
      else allLt nb (fun b1 =>
        allLt nb (fun b2 =>
          if b1 == b2 then true
          else !(adj a1 b1 && adj a2 b1 && adj a1 b2 && adj a2 b2)))))

theorem checkC4Free_sound (adj : Nat → Nat → Bool) (na nb : Nat)
    (hcheck : checkC4Free adj na nb = true)
    (hdom : ∀ a b, adj a b = true → a < na ∧ b < nb) :
    ∀ a1 a2 b1 b2, a1 ≠ a2 → b1 ≠ b2 →
      adj a1 b1 = true → adj a2 b1 = true → adj a1 b2 = true → adj a2 b2 = false := by
  intro a1 a2 b1 b2 hna hnb h1 h2 h3
  have ha1 := (hdom a1 b1 h1).1
  have hb1 := (hdom a1 b1 h1).2
  have ha2 := (hdom a2 b1 h2).1
  have hb2 := (hdom a1 b2 h3).2
  have p1 := allLt_sound _ na hcheck a1 ha1
  have p2 := allLt_sound _ na p1 a2 ha2
  have hnea : (a1 == a2) = false := beq_false_of_ne hna
  rw [hnea] at p2
  simp only [Bool.false_eq_true, ↓reduceIte] at p2
  have p3 := allLt_sound _ nb p2 b1 hb1
  have p4 := allLt_sound _ nb p3 b2 hb2
  have hneb : (b1 == b2) = false := beq_false_of_ne hnb
  rw [hneb] at p4
  simp only [Bool.false_eq_true, ↓reduceIte, h1, h2, h3, Bool.true_and, Bool.not_eq_true'] at p4
  exact p4

-- Witness 4: W1 = PG(2,3) - 1 pt - 2 lines (a = 12, b = 11, N = 25)
def blocksW1 (b : Nat) : List Nat :=
  match b with
  | 0  => [1, 4, 7, 10]
  | 1  => [0, 4, 5, 6]
  | 2  => [3, 4, 9, 11]
  | 3  => [0, 1, 2, 3]
  | 4  => [1, 5, 8, 11]
  | 5  => [3, 6, 8, 10]
  | 6  => [2, 5, 9, 10]
  | 7  => [0, 7, 8, 9]
  | 8  => [2, 6, 7, 11]
  | 9  => [2, 4, 8]
  | 10 => [1, 6, 9]
  | _  => []

def adjW1 (a b : Nat) : Bool := (blocksW1 b).elem a

theorem adjW1_dom : ∀ a b, adjW1 a b = true → a < 12 ∧ b < 11 := by
  intro a b h
  unfold adjW1 at h
  match b with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 =>
    simp [blocksW1] at h
    omega
  | n + 11 => simp [blocksW1] at h

theorem adjW1_c4free :
    ∀ a1 a2 b1 b2, a1 ≠ a2 → b1 ≠ b2 →
      adjW1 a1 b1 = true → adjW1 a2 b1 = true → adjW1 a1 b2 = true → adjW1 a2 b2 = false :=
  checkC4Free_sound adjW1 12 11 (by decide) adjW1_dom

theorem adjW1_degB4 : ∀ b S, S.Nodup → sumMap (fun a => b2n (adjW1 a b)) S ≤ 4 := by
  intro b S hnd
  have h1 := sumMap_mem_bound (blocksW1 b) (fun a => adjW1 a b)
    (fun a ha => by unfold adjW1 at ha; exact List.mem_of_elem_eq_true ha) S hnd
  have hlen : (blocksW1 b).length ≤ 4 := by
    match b with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 => decide
    | n + 11 => simp [blocksW1]
  exact Nat.le_trans h1 hlen

def witness_W1_K2Bip : FourRegSubgraphK2Bip adjW1 where
  SK := [0, 1]
  SA := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  SB := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]
  hSK_le := by decide
  hSA_nodup := by decide
  hSB_nodup := by decide
  hNonempty := by decide
  eKK := fun _ _ => false
  eKA := fun k a =>
    if k == 0 then [0, 3, 5, 7].elem a
    else if k == 1 then [10, 11].elem a
    else false
  eKB := fun k b =>
    if k == 1 then [9, 10].elem b
    else false
  eAB := adjW1
  heKK_sym := fun _ _ => rfl
  heKK_irr := fun _ => rfl
  heAB_sub := fun _ _ h => h
  hdegK := by intro k hk; simp at hk; rcases hk with rfl | rfl <;> rfl
  hdegA := by
    intro a ha; simp at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  hdegB := by
    intro b hb; simp at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem sharp_conj2_relax_degB4_W1_N25 :
    (∀ a1 a2 b1 b2, a1 ≠ a2 → b1 ≠ b2 →
      adjW1 a1 b1 = true → adjW1 a2 b1 = true → adjW1 a1 b2 = true → adjW1 a2 b2 = false) ∧
    (∀ b S, S.Nodup → sumMap (fun a => b2n (adjW1 a b)) S ≤ 4) ∧
    Nonempty (FourRegSubgraphK2Bip adjW1) :=
  ⟨adjW1_c4free, adjW1_degB4, ⟨witness_W1_K2Bip⟩⟩

-- Witness 5: W2 = PG(2,3) - 2 pts - 1 line (a = 11, b = 12, N = 25, achieves min a = 11)
def blocksW2 (b : Nat) : List Nat :=
  match b with
  | 0  => [1, 4, 7, 10]
  | 1  => [0, 4, 5, 6]
  | 2  => [3, 4, 9]
  | 3  => [2, 4, 8]
  | 4  => [0, 1, 2, 3]
  | 5  => [1, 6, 9]
  | 6  => [1, 5, 8]
  | 7  => [3, 6, 8, 10]
  | 8  => [2, 5, 9, 10]
  | 9  => [0, 7, 8, 9]
  | 10 => [2, 6, 7]
  | 11 => [3, 5, 7]
  | _  => []

def adjW2 (a b : Nat) : Bool := (blocksW2 b).elem a

theorem adjW2_dom : ∀ a b, adjW2 a b = true → a < 11 ∧ b < 12 := by
  intro a b h
  unfold adjW2 at h
  match b with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 =>
    simp [blocksW2] at h
    omega
  | n + 12 => simp [blocksW2] at h

theorem adjW2_c4free :
    ∀ a1 a2 b1 b2, a1 ≠ a2 → b1 ≠ b2 →
      adjW2 a1 b1 = true → adjW2 a2 b1 = true → adjW2 a1 b2 = true → adjW2 a2 b2 = false :=
  checkC4Free_sound adjW2 11 12 (by decide) adjW2_dom

theorem adjW2_degB4 : ∀ b S, S.Nodup → sumMap (fun a => b2n (adjW2 a b)) S ≤ 4 := by
  intro b S hnd
  have h1 := sumMap_mem_bound (blocksW2 b) (fun a => adjW2 a b)
    (fun a ha => by unfold adjW2 at ha; exact List.mem_of_elem_eq_true ha) S hnd
  have hlen : (blocksW2 b).length ≤ 4 := by
    match b with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 => decide
    | n + 12 => simp [blocksW2]
  exact Nat.le_trans h1 hlen

def witness_W2_K2Bip : FourRegSubgraphK2Bip adjW2 where
  SK := [0, 1]
  SA := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]
  SB := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  hSK_le := by decide
  hSA_nodup := by decide
  hSB_nodup := by decide
  hNonempty := by decide
  eKK := fun _ _ => false
  eKA := fun k a =>
    if k == 0 then [0, 10].elem a
    else false
  eKB := fun k b =>
    if k == 0 then [2, 3].elem b
    else if k == 1 then [5, 6, 10, 11].elem b
    else false
  eAB := adjW2
  heKK_sym := fun _ _ => rfl
  heKK_irr := fun _ => rfl
  heAB_sub := fun _ _ h => h
  hdegK := by intro k hk; simp at hk; rcases hk with rfl | rfl <;> rfl
  hdegA := by
    intro a ha; simp at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  hdegB := by
    intro b hb; simp at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem sharp_conj2_relax_degB4_W2_N25 :
    (∀ a1 a2 b1 b2, a1 ≠ a2 → b1 ≠ b2 →
      adjW2 a1 b1 = true → adjW2 a2 b1 = true → adjW2 a1 b2 = true → adjW2 a2 b2 = false) ∧
    (∀ b S, S.Nodup → sumMap (fun a => b2n (adjW2 a b)) S ≤ 4) ∧
    (∃ G : FourRegSubgraphK2Bip adjW2, G.SA.length = 11 ∧ G.SB.length = 12) :=
  ⟨adjW2_c4free, adjW2_degB4, ⟨witness_W2_K2Bip, rfl, rfl⟩⟩

/- =========================================================================
   PART D: FORMAL REPRESENTATION-EQUIVALENCE BRIDGE (Fin SimpleGraph -> List Nat)
   Closes the meta-audit representation gap between Fin-indexed SimpleGraph
   formulations (E585TwoConjecturesNoFourRegular.lean) and List-Nat split-edge
   formulations (Erdos585Onsav12Universal.lean).
   ========================================================================= -/

structure FinSimpleGraph (n : Nat) where
  adj : Fin n → Fin n → Bool
  sym : ∀ u v, adj u v = adj v u
  irr : ∀ u, adj u u = false

def joinK2Adj {n : Nat} (H : FinSimpleGraph n) (u v : Fin (n + 2)) : Bool :=
  if h1 : u.val < 2 then
    if h2 : v.val < 2 then !(u.val == v.val)
    else true
  else
    if h2 : v.val < 2 then true
    else H.adj ⟨u.val - 2, by omega⟩ ⟨v.val - 2, by omega⟩

structure FinFourRegSubgraphK2Join {n : Nat} (H : FinSimpleGraph n) where
  V : List (Fin (n + 2))
  hV_nodup : V.Nodup
  hV_nonempty : V.length ≥ 1
  sub : FinSimpleGraph (n + 2)
  hsub : ∀ u v, sub.adj u v = true → joinK2Adj H u v = true
  hdeg4 : ∀ u ∈ V, sumMap (fun v => b2n (sub.adj u v)) V = 4

def liftFinAdj {n : Nat} (H : FinSimpleGraph n) (u v : Nat) : Bool :=
  if hu : u < n then
    if hv : v < n then H.adj ⟨u, hu⟩ ⟨v, hv⟩ else false
  else false

theorem list_nodup_filter {α : Type} (p : α → Bool) :
    ∀ {l : List α}, l.Nodup → (l.filter p).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, hnd => by
    have ⟨hx, hxs⟩ := List.nodup_cons.mp hnd
    simp only [List.filter_cons]
    cases p x
    · exact list_nodup_filter p hxs
    · apply List.nodup_cons.mpr
      refine ⟨?_, list_nodup_filter p hxs⟩
      intro hmem
      exact hx (List.mem_filter.mp hmem).1

theorem list_nodup_map_inj {α β : Type} (f : α → β) (hinj : ∀ a b, f a = f b → a = b) :
    ∀ {l : List α}, l.Nodup → (l.map f).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, hnd => by
    have ⟨hx, hxs⟩ := List.nodup_cons.mp hnd
    simp only [List.map_cons]
    apply List.nodup_cons.mpr
    refine ⟨?_, list_nodup_map_inj f hinj hxs⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨y, hy, hfy⟩
    have heq := hinj y x hfy
    subst heq
    exact hx hy

theorem sumMap_filter_split {α : Type} (p : α → Bool) (f : α → Nat) :
    ∀ (l : List α), sumMap f l = sumMap f (l.filter p) + sumMap f (l.filter (fun x => !p x))
  | [] => rfl
  | x :: xs => by
    have ih := sumMap_filter_split p f xs
    simp only [List.filter_cons, sumMap_cons]
    cases p x <;> simp [sumMap_cons] <;> omega

theorem length_filter_split {α : Type} (p : α → Bool) :
    ∀ (l : List α), l.length = (l.filter p).length + (l.filter (fun x => !p x)).length
  | [] => rfl
  | x :: xs => by
    have ih := length_filter_split p xs
    simp only [List.filter_cons, List.length_cons]
    cases p x <;> simp [List.length_cons] <;> omega

def finSimpleGraph_to_list_bridge {n : Nat} (H : FinSimpleGraph n)
    (G : FinFourRegSubgraphK2Join H) : FourRegSubgraphK2Join (liftFinAdj H) :=
  let VK := G.V.filter (fun u => decide (u.val < 2))
  let VH := G.V.filter (fun u => !decide (u.val < 2))
  let SK := VK.map (fun u => u.val)
  let SH := VH.map (fun u => u.val - 2)
  let eKK : Nat → Nat → Bool := fun a b =>
    if ha : a < 2 then
      if hb : b < 2 then G.sub.adj ⟨a, by omega⟩ ⟨b, by omega⟩ else false
    else false
  let eKH : Nat → Nat → Bool := fun k u =>
    if hk : k < 2 then
      if hu : u < n then G.sub.adj ⟨k, by omega⟩ ⟨u + 2, by omega⟩ else false
    else false
  let eHH : Nat → Nat → Bool := fun u v =>
    if hu : u < n then
      if hv : v < n then G.sub.adj ⟨u + 2, by omega⟩ ⟨v + 2, by omega⟩ else false
    else false
  { SK := SK
    SH := SH
    hSK_le := by
      have hndK : SK.Nodup :=
        list_nodup_map_inj (fun u : Fin (n + 2) => u.val) (fun a b h => Fin.ext h)
          (list_nodup_filter _ G.hV_nodup)
      have hlt2 : sumMap (fun u => b2n (decide (u < 2))) SK = SK.length := by
        have h1 : sumMap (fun u => b2n (decide (u < 2))) SK = sumMap (fun _ => 1) SK := by
          apply sumMap_eq
          intro x hx
          rcases List.mem_map.mp hx with ⟨u, hu, rfl⟩
          have hfu := (List.mem_filter.mp hu).2
          simp only [decide_eq_true_eq] at hfu
          simp [hfu, b2n]
        rw [h1, sumMap_const]
        omega
      have hbd := sumMap_lt_bound 2 SK hndK
      omega
    hSH_nodup := by
      have hndVH : VH.Nodup := list_nodup_filter _ G.hV_nodup
      have hge2 : ∀ u ∈ VH, u.val ≥ 2 := by
        intro u hu
        have hfu := (List.mem_filter.mp hu).2
        simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hfu
        omega
      have aux : ∀ (l : List (Fin (n + 2))), l.Nodup → (∀ u ∈ l, u.val ≥ 2) → (l.map (fun u => u.val - 2)).Nodup := by
        intro l
        induction l with
        | nil => intro _ _; exact List.nodup_nil
        | cons x xs ih =>
          intro hnd hge
          have ⟨hx, hxs⟩ := List.nodup_cons.mp hnd
          simp only [List.map_cons]
          apply List.nodup_cons.mpr
          refine ⟨?_, ih hxs (fun y hy => hge y (List.mem_cons_of_mem x hy))⟩
          intro hmem
          rcases List.mem_map.mp hmem with ⟨y, hy, heq⟩
          have hgx := hge x (List.mem_cons_self ..)
          have hgy := hge y (List.mem_cons_of_mem x hy)
          have hxy : y = x := Fin.ext (by omega)
          subst hxy
          exact hx hy
      exact aux VH hndVH hge2
    hNonempty := by
      have hsp := length_filter_split (fun u : Fin (n + 2) => decide (u.val < 2)) G.V
      have hne := G.hV_nonempty
      simp only [SK, SH, VK, VH, List.length_map]
      omega
    eKK := eKK
    eKH := eKH
    eHH := eHH
    heKK_sym := by
      intro a b; simp only [eKK]
      if ha : a < 2 then
        if hb : b < 2 then
          simp only [ha, hb, ↓reduceDIte]
          exact G.sub.sym ⟨a, by omega⟩ ⟨b, by omega⟩
        else simp [ha, hb]
      else simp [ha]
    heKK_irr := by
      intro a; simp only [eKK]
      if ha : a < 2 then simp [ha, G.sub.irr] else simp [ha]
    heHH_sym := by
      intro u v; simp only [eHH]
      if hu : u < n then
        if hv : v < n then
          simp only [hu, hv, ↓reduceDIte]
          exact G.sub.sym ⟨u + 2, by omega⟩ ⟨v + 2, by omega⟩
        else simp [hu, hv]
      else simp [hu]
    heHH_irr := by
      intro u; simp only [eHH]
      if hu : u < n then simp [hu, G.sub.irr] else simp [hu]
    heHH_sub := by
      intro u v h
      simp only [eHH, liftFinAdj] at h ⊢
      if hu : u < n then
        if hv : v < n then
          simp only [hu, hv, ↓reduceDIte] at h ⊢
          have hj := G.hsub ⟨u + 2, by omega⟩ ⟨v + 2, by omega⟩ h
          simp only [joinK2Adj] at hj
          have hn1 : ¬ (u + 2 < 2) := by omega
          have hn2 : ¬ (v + 2 < 2) := by omega
          simp only [hn1, hn2, ↓reduceDIte] at hj
          have h1 : (⟨u + 2 - 2, by omega⟩ : Fin n) = ⟨u, hu⟩ := Fin.ext (by dsimp; omega)
          have h2 : (⟨v + 2 - 2, by omega⟩ : Fin n) = ⟨v, hv⟩ := Fin.ext (by dsimp; omega)
          rw [h1, h2] at hj
          exact hj
        else simp [hu, hv] at h
      else simp [hu] at h
    hdegK := by
      intro k hk
      rcases List.mem_map.mp hk with ⟨u, hu, rfl⟩
      have huV := (List.mem_filter.mp hu).1
      have hu2 : u.val < 2 := by
        have hfu := (List.mem_filter.mp hu).2
        simpa using hfu
      have h4 := G.hdeg4 u huV
      rw [sumMap_filter_split (fun v : Fin (n + 2) => decide (v.val < 2))] at h4
      simp only [SK, SH, sumMap_map]
      have hKeq : sumMap (fun v => b2n (eKK u.val v.val)) VK = sumMap (fun v => b2n (G.sub.adj u v)) VK := by
        apply sumMap_eq
        intro v hv
        have hv2 : v.val < 2 := by simpa using (List.mem_filter.mp hv).2
        simp only [eKK, hu2, hv2, ↓reduceDIte]
      have hHeq : sumMap (fun v => b2n (eKH u.val (v.val - 2))) VH = sumMap (fun v => b2n (G.sub.adj u v)) VH := by
        apply sumMap_eq
        intro v hv
        have hv2 : ¬ (v.val < 2) := by
          have hfv := (List.mem_filter.mp hv).2
          simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hfv
          exact hfv
        have hvn : v.val - 2 < n := by omega
        simp only [eKH, hu2, hvn, ↓reduceDIte]
        have heq1 : (⟨u.val, by omega⟩ : Fin (n + 2)) = u := Fin.ext rfl
        have heq2 : (⟨v.val - 2 + 2, by omega⟩ : Fin (n + 2)) = v := Fin.ext (by dsimp; omega)
        rw [heq1, heq2]
      rw [hKeq, hHeq]
      exact h4
    hdegH := by
      intro x hx
      rcases List.mem_map.mp hx with ⟨u, hu, rfl⟩
      have huV := (List.mem_filter.mp hu).1
      have hu2 : ¬ (u.val < 2) := by
        have hfu := (List.mem_filter.mp hu).2
        simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hfu
        exact hfu
      have hun : u.val - 2 < n := by omega
      have h4 := G.hdeg4 u huV
      rw [sumMap_filter_split (fun v : Fin (n + 2) => decide (v.val < 2))] at h4
      simp only [SK, SH, sumMap_map]
      have hKeq : sumMap (fun v => b2n (eKH v.val (u.val - 2))) VK = sumMap (fun v => b2n (G.sub.adj u v)) VK := by
        apply sumMap_eq
        intro v hv
        have hv2 : v.val < 2 := by simpa using (List.mem_filter.mp hv).2
        simp only [eKH, hv2, hun, ↓reduceDIte]
        have heq1 : (⟨v.val, by omega⟩ : Fin (n + 2)) = v := Fin.ext rfl
        have heq2 : (⟨u.val - 2 + 2, by omega⟩ : Fin (n + 2)) = u := Fin.ext (by dsimp; omega)
        rw [heq1, heq2, G.sub.sym v u]
      have hHeq : sumMap (fun v => b2n (eHH (u.val - 2) (v.val - 2))) VH = sumMap (fun v => b2n (G.sub.adj u v)) VH := by
        apply sumMap_eq
        intro v hv
        have hv2 : ¬ (v.val < 2) := by
          have hfv := (List.mem_filter.mp hv).2
          simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hfv
          exact hfv
        have hvn : v.val - 2 < n := by omega
        simp only [eHH, hun, hvn, ↓reduceDIte]
        have heq1 : (⟨u.val - 2 + 2, by omega⟩ : Fin (n + 2)) = u := Fin.ext (by dsimp; omega)
        have heq2 : (⟨v.val - 2 + 2, by omega⟩ : Fin (n + 2)) = v := Fin.ext (by dsimp; omega)
        rw [heq1, heq2]
      rw [hKeq, hHeq]
      exact h4 }

theorem conjecture1_fin_simplegraph_no_4regular {n : Nat} (H : FinSimpleGraph n)
    (hTriFree : ∀ u v w : Fin n, H.adj u v = true → H.adj v w = true → H.adj u w = false)
    (hSparse : ∀ S : List Nat, S.Nodup → S.length ≥ 4 → unorderedEdges (liftFinAdj H) S ≤ 2 * S.length - 5)
    (G : FinFourRegSubgraphK2Join H) : False := by
  apply conjecture1_no_4regular_recert (liftFinAdj H) _ hSparse (finSimpleGraph_to_list_bridge H G)
  intro u v w huv hvw
  simp only [liftFinAdj] at huv hvw ⊢
  if hu : u < n then
    if hv : v < n then
      if hw : w < n then
        simp only [hu, hv, hw, ↓reduceDIte] at huv hvw ⊢
        exact hTriFree ⟨u, hu⟩ ⟨v, hv⟩ ⟨w, hw⟩ huv hvw
      else simp [hv, hw] at hvw
    else simp [hu, hv] at huv
  else simp [hu] at huv

#print axioms conjecture1_no_4regular_recert
#print axioms conjecture2_no_4regular_recert
#print axioms conjecture2_degB4_requires_a_ge_11
#print axioms sharp_conj1_relax_sparsity_C4
#print axioms sharp_conj1_drop_trifree_K3
#print axioms sharp_conj2_drop_c4free_K33
#print axioms sharp_conj2_relax_degB4_W1_N25
#print axioms sharp_conj2_relax_degB4_W2_N25
#print axioms conjecture1_fin_simplegraph_no_4regular

end Erdos585Onsav12MetaAudit
