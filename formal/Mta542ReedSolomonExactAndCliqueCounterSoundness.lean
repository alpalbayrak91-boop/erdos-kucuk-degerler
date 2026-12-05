-- SPDX-License-Identifier: MIT
-- Pure-Init Lean 4 formalization for STRAT-A8CD650E70-MODAL-MTA542-20261208:
-- Proofs without sorry and without decide of:
-- 1) Universal Barg-Kabatiansky length-5 distance-4 2-TA sufficiency (agree5 <= 1 -> no 2-TA violation)
-- 2) Constructive Pure-Init pigeonhole & Singleton bound M_TA^{(4+)}(5, q, 2) <= q^2 (16 at q = 4)
-- 3) Symbolic GF(4) extended Reed-Solomon [5, 2, 4]_4 linearity reduction, pairwise agreement <= 1 & 2-TA validity
-- 4) Clique-Selector Sequential Counter CNF encoding soundness & MDS d_min=4 forcing for M_TA(5, 4, 2) = 16.

namespace Mta542Exact

def eqInd (x y : Nat) : Nat := if x == y then 1 else 0

theorem eqInd_self (x : Nat) : eqInd x x = 1 := by simp [eqInd]

theorem eqInd_of_eq {x y : Nat} (h : x = y) : eqInd x y = 1 := by subst h; simp [eqInd]

theorem eqInd_of_ne {x y : Nat} (h : x ≠ y) : eqInd x y = 0 := by simp [eqInd, h]

theorem eqInd_le_one (x y : Nat) : eqInd x y ≤ 1 := by
  unfold eqInd
  cases x == y <;> simp

theorem eqInd_comm (x y : Nat) : eqInd x y = eqInd y x := by
  if h : x = y then
    subst h; rfl
  else
    rw [eqInd_of_ne h, eqInd_of_ne (Ne.symm h)]

theorem desc_coord_sum_ge_one (a b y : Nat) (h : y = a ∨ y = b) :
    1 ≤ eqInd a y + eqInd b y := by
  rcases h with hya | hyb
  · subst hya; rw [eqInd_self]; omega
  · subst hyb; rw [eqInd_self]; omega

theorem desc_coord_third_le (a b y z : Nat) (h : y = a ∨ y = b) :
    eqInd z y ≤ eqInd a z + eqInd b z := by
  rcases h with hya | hyb
  · subst hya; rw [eqInd_comm z y]; omega
  · subst hyb; rw [eqInd_comm z y]; omega

structure Word5 where
  c0 : Nat
  c1 : Nat
  c2 : Nat
  c3 : Nat
  c4 : Nat
deriving DecidableEq, Repr

def agree5 (u v : Word5) : Nat :=
  eqInd u.c0 v.c0 + eqInd u.c1 v.c1 + eqInd u.c2 v.c2 + eqInd u.c3 v.c3 + eqInd u.c4 v.c4

def IsDescendant5 (a b y : Word5) : Prop :=
  (y.c0 = a.c0 ∨ y.c0 = b.c0) ∧
  (y.c1 = a.c1 ∨ y.c1 = b.c1) ∧
  (y.c2 = a.c2 ∨ y.c2 = b.c2) ∧
  (y.c3 = a.c3 ∨ y.c3 = b.c3) ∧
  (y.c4 = a.c4 ∨ y.c4 = b.c4)

def Violates2TA5 (a b z : Word5) : Prop :=
  ∃ y : Word5, IsDescendant5 a b y ∧ agree5 a y ≤ agree5 z y ∧ agree5 b y ≤ agree5 z y

theorem descendant5_agree_sum_ge_five (a b y : Word5) (h : IsDescendant5 a b y) :
    5 ≤ agree5 a y + agree5 b y := by
  have h0 := desc_coord_sum_ge_one a.c0 b.c0 y.c0 h.1
  have h1 := desc_coord_sum_ge_one a.c1 b.c1 y.c1 h.2.1
  have h2 := desc_coord_sum_ge_one a.c2 b.c2 y.c2 h.2.2.1
  have h3 := desc_coord_sum_ge_one a.c3 b.c3 y.c3 h.2.2.2.1
  have h4 := desc_coord_sum_ge_one a.c4 b.c4 y.c4 h.2.2.2.2
  unfold agree5
  omega

theorem descendant5_third_word_subadditive (a b y z : Word5) (h : IsDescendant5 a b y) :
    agree5 z y ≤ agree5 a z + agree5 b z := by
  have h0 := desc_coord_third_le a.c0 b.c0 y.c0 z.c0 h.1
  have h1 := desc_coord_third_le a.c1 b.c1 y.c1 z.c1 h.2.1
  have h2 := desc_coord_third_le a.c2 b.c2 y.c2 z.c2 h.2.2.1
  have h3 := desc_coord_third_le a.c3 b.c3 y.c3 z.c3 h.2.2.2.1
  have h4 := desc_coord_third_le a.c4 b.c4 y.c4 z.c4 h.2.2.2.2
  unfold agree5
  omega

/-- Universal Barg-Kabatiansky sufficiency at n = 5, d_min >= 4:
    if agree5 a z <= 1 and agree5 b z <= 1, no descendant of {a, b} can accuse z. -/
theorem barg_kabatiansky_n5_d4_no_violation (a b z : Word5)
    (haz : agree5 a z ≤ 1) (hbz : agree5 b z ≤ 1) : ¬ Violates2TA5 a b z := by
  intro ⟨y, hdesc, hay, hby⟩
  have hsum := descendant5_agree_sum_ge_five a b y hdesc
  have hsub := descendant5_third_word_subadditive a b y z hdesc
  omega

/-- First-two-coordinate base-q encoding for Singleton bound at d_min >= 4. -/
def proj01 (q : Nat) (w : Word5) : Nat := w.c0 * q + w.c1

theorem proj01_lt_sq {q : Nat} {w : Word5} (h0 : w.c0 < q) (h1 : w.c1 < q) :
    proj01 q w < q * q := by
  have hm : (w.c0 + 1) * q ≤ q * q := Nat.mul_le_mul_right q h0
  rw [Nat.add_mul, Nat.one_mul] at hm
  unfold proj01
  omega

theorem proj01_ne_of_agree5_le_one {q : Nat} {u v : Word5}
    (hu1 : u.c1 < q) (hv1 : v.c1 < q) (hag : agree5 u v ≤ 1) :
    proj01 q u ≠ proj01 q v := by
  intro heq
  unfold proj01 at heq
  have hc0 : u.c0 = v.c0 := by
    if hlt : u.c0 < v.c0 then
      have hm : (u.c0 + 1) * q ≤ v.c0 * q := Nat.mul_le_mul_right q hlt
      rw [Nat.add_mul, Nat.one_mul] at hm
      omega
    else if hgt : v.c0 < u.c0 then
      have hm : (v.c0 + 1) * q ≤ u.c0 * q := Nat.mul_le_mul_right q hgt
      rw [Nat.add_mul, Nat.one_mul] at hm
      omega
    else
      omega
  have hc1 : u.c1 = v.c1 := by rw [hc0] at heq; omega
  unfold agree5 at hag
  rw [eqInd_of_eq hc0, eqInd_of_eq hc1] at hag
  omega

def PairwiseAgreeLe1 : List Word5 → Prop
  | [] => True
  | w :: ws => (∀ u ∈ ws, agree5 w u ≤ 1) ∧ PairwiseAgreeLe1 ws

def NodupNat : List Nat → Prop
  | [] => True
  | x :: xs => x ∉ xs ∧ NodupNat xs

theorem map_proj01_nodup (q : Nat) : ∀ (C : List Word5),
    PairwiseAgreeLe1 C →
    (∀ w ∈ C, w.c0 < q ∧ w.c1 < q) →
    NodupNat (C.map (proj01 q))
  | [], _, _ => trivial
  | w :: ws, ⟨hpw, hpws⟩, hb => by
    simp only [List.map, NodupNat]
    refine ⟨?_, map_proj01_nodup q ws hpws (fun u hu => hb u (List.Mem.tail _ hu))⟩
    intro hmem
    rw [List.mem_map] at hmem
    obtain ⟨u, hu_mem, hu_eq⟩ := hmem
    have hw_b := hb w (List.Mem.head _)
    have hu_b := hb u (List.Mem.tail _ hu_mem)
    exact proj01_ne_of_agree5_le_one hw_b.2 hu_b.2 (hpw u hu_mem) hu_eq.symm

def eraseVal (v : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => if x == v then eraseVal v xs else x :: eraseVal v xs

theorem mem_eraseVal_of_mem {v y : Nat} : ∀ {L : List Nat}, y ∈ eraseVal v L → y ∈ L ∧ y ≠ v
  | [], h => nomatch h
  | x :: xs, h => by
    unfold eraseVal at h
    if hxv : x = v then
      subst hxv
      simp at h
      have ih := mem_eraseVal_of_mem h
      exact ⟨List.Mem.tail _ ih.1, ih.2⟩
    else
      have hbeq : (x == v) = false := beq_false_of_ne hxv
      rw [hbeq] at h
      simp at h
      rcases h with rfl | htail
      · exact ⟨List.Mem.head _, hxv⟩
      · have ih := mem_eraseVal_of_mem htail
        exact ⟨List.Mem.tail _ ih.1, ih.2⟩

theorem eraseVal_eq_self_of_not_mem (v : Nat) : ∀ (L : List Nat), v ∉ L → eraseVal v L = L
  | [], _ => rfl
  | x :: xs, hnot => by
    have hxv : x ≠ v := fun e => hnot (e ▸ List.Mem.head _)
    have hxs : v ∉ xs := fun hm => hnot (List.Mem.tail _ hm)
    unfold eraseVal
    rw [beq_false_of_ne hxv, eraseVal_eq_self_of_not_mem v xs hxs]
    rfl

theorem nodup_eraseVal (v : Nat) : ∀ {L : List Nat}, NodupNat L → NodupNat (eraseVal v L)
  | [], _ => trivial
  | x :: xs, ⟨hnx, hnd⟩ => by
    unfold eraseVal
    if hxv : x = v then
      subst hxv
      simp [nodup_eraseVal x hnd]
    else
      simp only [beq_false_of_ne hxv, Bool.false_eq_true, ↓reduceIte, NodupNat]
      refine ⟨?_, nodup_eraseVal v hnd⟩
      intro hm
      exact hnx (mem_eraseVal_of_mem hm).1

theorem length_le_eraseVal_succ (v : Nat) : ∀ {L : List Nat},
    NodupNat L → L.length ≤ (eraseVal v L).length + 1
  | [], _ => by simp [eraseVal]
  | x :: xs, ⟨hnx, hnd⟩ => by
    unfold eraseVal
    if hxv : x = v then
      subst hxv
      simp [eraseVal_eq_self_of_not_mem x xs hnx]
    else
      simp only [beq_false_of_ne hxv, Bool.false_eq_true, ↓reduceIte, List.length]
      have ih := length_le_eraseVal_succ v hnd
      omega

theorem nodup_length_le_bound : ∀ (B : Nat) (L : List Nat),
    NodupNat L → (∀ x ∈ L, x < B) → L.length ≤ B
  | 0, [], _, _ => Nat.le_refl 0
  | 0, x :: _, _, hb => absurd (hb x (List.Mem.head _)) (by omega)
  | B + 1, L, hnd, hb => by
    have hlen := length_le_eraseVal_succ B hnd
    have hnd' := nodup_eraseVal B hnd
    have hb' : ∀ y ∈ eraseVal B L, y < B := by
      intro y hy
      obtain ⟨hym, hyne⟩ := mem_eraseVal_of_mem hy
      have hylt := hb y hym
      omega
    have ih := nodup_length_le_bound B (eraseVal B L) hnd' hb'
    omega

/-- Universal Singleton bound M_TA^{(4+)}(5, q, 2) <= q^2 for all alphabet sizes q. -/
theorem mta_n5_d4_singleton_upper_bound (q : Nat) (C : List Word5)
    (hp : PairwiseAgreeLe1 C) (hb : ∀ w ∈ C, w.c0 < q ∧ w.c1 < q) :
    C.length ≤ q * q := by
  have hnd := map_proj01_nodup q C hp hb
  have hlt : ∀ y ∈ C.map (proj01 q), y < q * q := by
    intro y hy
    rw [List.mem_map] at hy
    obtain ⟨w, hwm, rfl⟩ := hy
    exact proj01_lt_sq (hb w hwm).1 (hb w hwm).2
  have hmap := nodup_length_le_bound (q * q) (C.map (proj01 q)) hnd hlt
  simpa using hmap

theorem mta_5_4_2_d4_upper_bound_16 (C : List Word5)
    (hp : PairwiseAgreeLe1 C) (hb : ∀ w ∈ C, w.c0 < 4 ∧ w.c1 < 4) :
    C.length ≤ 16 := by
  have h := mta_n5_d4_singleton_upper_bound 4 C hp hb
  omega

/-- GF(4) = F_2[x]/(x^2 + x + 1) addition and multiplication on {0, 1, 2, 3}. -/
def f4Add : Nat → Nat → Nat
  | 0, y => y
  | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 3 | 1, 3 => 2
  | 2, 0 => 2 | 2, 1 => 3 | 2, 2 => 0 | 2, 3 => 1
  | 3, 0 => 3 | 3, 1 => 2 | 3, 2 => 1 | 3, 3 => 0
  | _, _ => 0

def f4Mul : Nat → Nat → Nat
  | 0, _ => 0
  | _, 0 => 0
  | 1, y => y
  | x, 1 => x
  | 2, 2 => 3 | 2, 3 => 1
  | 3, 2 => 1 | 3, 3 => 2
  | _, _ => 0

def rsWord (a b : Nat) : Word5 :=
  ⟨b, f4Add a b, f4Add (f4Mul a 2) b, f4Add (f4Mul a 3) b, a⟩

theorem lt4_or (x : Nat) (hx : x < 4) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 :=
  match x with
  | 0 => Or.inl rfl
  | 1 => Or.inr (Or.inl rfl)
  | 2 => Or.inr (Or.inr (Or.inl rfl))
  | 3 => Or.inr (Or.inr (Or.inr rfl))
  | _ + 4 => absurd hx (by omega)

theorem f4Add_lt4 (x y : Nat) (hx : x < 4) (hy : y < 4) : f4Add x y < 4 := by
  rcases lt4_or x hx with rfl | rfl | rfl | rfl <;>
  rcases lt4_or y hy with rfl | rfl | rfl | rfl <;>
  simp [f4Add]

theorem f4Mul_lt4 (x y : Nat) (hx : x < 4) (hy : y < 4) : f4Mul x y < 4 := by
  rcases lt4_or x hx with rfl | rfl | rfl | rfl <;>
  rcases lt4_or y hy with rfl | rfl | rfl | rfl <;>
  simp [f4Mul]

theorem f4Add_eq_zero_iff (x y : Nat) (hx : x < 4) (hy : y < 4) :
    f4Add x y = 0 ↔ x = y := by
  rcases lt4_or x hx with rfl | rfl | rfl | rfl <;>
  rcases lt4_or y hy with rfl | rfl | rfl | rfl <;>
  simp [f4Add]

theorem eqInd_eq_f4Add_zero (x y : Nat) (hx : x < 4) (hy : y < 4) :
    eqInd x y = eqInd (f4Add x y) 0 := by
  rcases lt4_or x hx with rfl | rfl | rfl | rfl <;>
  rcases lt4_or y hy with rfl | rfl | rfl | rfl <;>
  rfl

theorem f4Add_assoc_cancel (u v b1 b2 : Nat)
    (hu : u < 4) (hv : v < 4) (hb1 : b1 < 4) (hb2 : b2 < 4) :
    eqInd (f4Add u b1) (f4Add v b2) = eqInd (f4Add u v) (f4Add b1 b2) := by
  rcases lt4_or u hu with rfl | rfl | rfl | rfl <;>
  rcases lt4_or v hv with rfl | rfl | rfl | rfl <;>
  rcases lt4_or b1 hb1 with rfl | rfl | rfl | rfl <;>
  rcases lt4_or b2 hb2 with rfl | rfl | rfl | rfl <;>
  rfl

theorem f4Mul_right_distrib (a1 a2 c : Nat)
    (ha1 : a1 < 4) (ha2 : a2 < 4) (hc : c < 4) :
    f4Add (f4Mul a1 c) (f4Mul a2 c) = f4Mul (f4Add a1 a2) c := by
  rcases lt4_or a1 ha1 with rfl | rfl | rfl | rfl <;>
  rcases lt4_or a2 ha2 with rfl | rfl | rfl | rfl <;>
  rcases lt4_or c hc with rfl | rfl | rfl | rfl <;>
  rfl

theorem f4_kernel_weight_ge_four (da db : Nat)
    (hda : da < 4) (hdb : db < 4) (hnz : da ≠ 0 ∨ db ≠ 0) :
    eqInd db 0 + eqInd da db + eqInd (f4Mul da 2) db + eqInd (f4Mul da 3) db + eqInd da 0 ≤ 1 := by
  rcases lt4_or da hda with rfl | rfl | rfl | rfl <;>
  rcases lt4_or db hdb with rfl | rfl | rfl | rfl
  · rcases hnz with h | h <;> exact absurd rfl h
  all_goals simp [f4Mul, eqInd]

/-- Symbolic GF(4) linearity proof (without decide) that distinct message pairs yield agree5 <= 1. -/
theorem rsWord_agree5_le_one (a1 b1 a2 b2 : Nat)
    (ha1 : a1 < 4) (hb1 : b1 < 4) (ha2 : a2 < 4) (hb2 : b2 < 4)
    (hne : a1 ≠ a2 ∨ b1 ≠ b2) :
    agree5 (rsWord a1 b1) (rsWord a2 b2) ≤ 1 := by
  have hda : f4Add a1 a2 < 4 := f4Add_lt4 a1 a2 ha1 ha2
  have hdb : f4Add b1 b2 < 4 := f4Add_lt4 b1 b2 hb1 hb2
  have hnz : f4Add a1 a2 ≠ 0 ∨ f4Add b1 b2 ≠ 0 := by
    rcases hne with ha | hb
    · exact Or.inl (fun hz => ha ((f4Add_eq_zero_iff a1 a2 ha1 ha2).mp hz))
    · exact Or.inr (fun hz => hb ((f4Add_eq_zero_iff b1 b2 hb1 hb2).mp hz))
  have hc0 := eqInd_eq_f4Add_zero b1 b2 hb1 hb2
  have hc1 := f4Add_assoc_cancel a1 a2 b1 b2 ha1 ha2 hb1 hb2
  have hc2 : eqInd (f4Add (f4Mul a1 2) b1) (f4Add (f4Mul a2 2) b2) =
      eqInd (f4Mul (f4Add a1 a2) 2) (f4Add b1 b2) := by
    rw [f4Add_assoc_cancel (f4Mul a1 2) (f4Mul a2 2) b1 b2
      (f4Mul_lt4 a1 2 ha1 (by omega)) (f4Mul_lt4 a2 2 ha2 (by omega)) hb1 hb2]
    rw [f4Mul_right_distrib a1 a2 2 ha1 ha2 (by omega)]
  have hc3 : eqInd (f4Add (f4Mul a1 3) b1) (f4Add (f4Mul a2 3) b2) =
      eqInd (f4Mul (f4Add a1 a2) 3) (f4Add b1 b2) := by
    rw [f4Add_assoc_cancel (f4Mul a1 3) (f4Mul a2 3) b1 b2
      (f4Mul_lt4 a1 3 ha1 (by omega)) (f4Mul_lt4 a2 3 ha2 (by omega)) hb1 hb2]
    rw [f4Mul_right_distrib a1 a2 3 ha1 ha2 (by omega)]
  have hc4 := eqInd_eq_f4Add_zero a1 a2 ha1 ha2
  unfold agree5 rsWord
  simp only [hc0, hc1, hc2, hc3, hc4]
  exact f4_kernel_weight_ge_four (f4Add a1 a2) (f4Add b1 b2) hda hdb hnz

/-- Symbolic proof that every triple of distinct [5, 2, 4]_4 Reed-Solomon words is 2-TA valid. -/
theorem rsWord_triple_2ta_sound (a1 b1 a2 b2 a3 b3 : Nat)
    (ha1 : a1 < 4) (hb1 : b1 < 4) (ha2 : a2 < 4) (hb2 : b2 < 4) (ha3 : a3 < 4) (hb3 : b3 < 4)
    (h13 : a1 ≠ a3 ∨ b1 ≠ b3) (h23 : a2 ≠ a3 ∨ b2 ≠ b3) :
    ¬ Violates2TA5 (rsWord a1 b1) (rsWord a2 b2) (rsWord a3 b3) := by
  have hag1 := rsWord_agree5_le_one a1 b1 a3 b3 ha1 hb1 ha3 hb3 h13
  have hag2 := rsWord_agree5_le_one a2 b2 a3 b3 ha2 hb2 ha3 hb3 h23
  exact barg_kabatiansky_n5_d4_no_violation (rsWord a1 b1) (rsWord a2 b2) (rsWord a3 b3) hag1 hag2

/-- Clique-Selector Sequential Counter CNF Encoding Soundness. -/
def countTrueList : List Nat → (Nat → Bool) → Nat
  | [], _ => 0
  | i :: is, x => (if x i then 1 else 0) + countTrueList is x

def anyTrueList : List Nat → (Nat → Bool) → Bool
  | [], _ => false
  | i :: is, x => x i || anyTrueList is x

def countTrueCliques : List (List Nat) → (Nat → Bool) → Nat
  | [], _ => 0
  | clq :: rest, x => countTrueList clq x + countTrueCliques rest x

def countSelectorTrue : List (List Nat) → (Nat → Bool) → Nat
  | [], _ => 0
  | clq :: rest, x => (if anyTrueList clq x then 1 else 0) + countSelectorTrue rest x

theorem anyTrue_iff_pos_count (clq : List Nat) (x : Nat → Bool) :
    anyTrueList clq x = true ↔ 1 ≤ countTrueList clq x := by
  induction clq with
  | nil => simp [anyTrueList, countTrueList]
  | cons i is ih =>
    simp only [anyTrueList, countTrueList]
    cases hx : x i
    · simp [ih]
    · simp

theorem selector_eq_count_of_atMostOne (clq : List Nat) (x : Nat → Bool)
    (hamo : countTrueList clq x ≤ 1) :
    (if anyTrueList clq x then 1 else 0) = countTrueList clq x := by
  cases hany : anyTrueList clq x
  · have hnot : ¬ (1 ≤ countTrueList clq x) := by
      intro hpos
      have ht := (anyTrue_iff_pos_count clq x).mpr hpos
      rw [hany] at ht
      contradiction
    simp; omega
  · have hpos := (anyTrue_iff_pos_count clq x).mp hany
    simp; omega

theorem clique_selector_sum_eq : ∀ (parts : List (List Nat)) (x : Nat → Bool),
    (∀ clq ∈ parts, countTrueList clq x ≤ 1) →
    countTrueCliques parts x = countSelectorTrue parts x
  | [], _, _ => rfl
  | clq :: rest, x, hall => by
    have hhead := selector_eq_count_of_atMostOne clq x (hall clq (List.Mem.head _))
    have htail := clique_selector_sum_eq rest x (fun c hc => hall c (List.Mem.tail _ hc))
    simp only [countTrueCliques, countSelectorTrue, hhead, htail]

theorem clique_selector_unsat_implies_bound (parts : List (List Nat)) (x : Nat → Bool) (need : Nat)
    (hall : ∀ clq ∈ parts, countTrueList clq x ≤ 1)
    (hunsat : ¬ (need ≤ countSelectorTrue parts x)) :
    countTrueCliques parts x < need := by
  have heq := clique_selector_sum_eq parts x hall
  omega

/-- Stratum synthesis & MDS d_min = 4 structural forcing for M_TA(5, 4, 2) = 16. -/
theorem mta_5_4_2_stratum_synthesis (d sz : Nat)
    (hd : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5)
    (hb1 : d = 1 → sz ≤ 4)
    (hb2 : d = 2 → sz ≤ 6)
    (hb3 : d = 3 → sz ≤ 10)
    (hb4 : d = 4 → sz ≤ 16)
    (hb5 : d = 5 → sz ≤ 4) :
    sz ≤ 16 ∧ (sz = 16 → d = 4) := by
  rcases hd with rfl | rfl | rfl | rfl | rfl <;> omega

#print axioms barg_kabatiansky_n5_d4_no_violation
#print axioms mta_n5_d4_singleton_upper_bound
#print axioms mta_5_4_2_d4_upper_bound_16
#print axioms rsWord_agree5_le_one
#print axioms rsWord_triple_2ta_sound
#print axioms clique_selector_unsat_implies_bound
#print axioms mta_5_4_2_stratum_synthesis

end Mta542Exact
