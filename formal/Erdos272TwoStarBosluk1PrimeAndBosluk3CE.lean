/-!
# Erdős #272 — İki-Yıldız Rejimi: BOŞLUK 1 (Asal D Kapanışı) ve BOŞLUK 3 (hGap3 Karşı-Örneği)

- **Paket:** `STRAT-5D0D4E39B6` | **Konu:** `KONU-4-ONCU-ARGE-VITRIN` | **Hesap:** `alchengtang7`
- **Derleme Durumu:** `DERLEME_BEKLIYOR_AGY` (`hub_sandbox_lean` oturumda DEADLINE_EXCEEDED dondu; AGY derlemesine devredildi).
- **Kapsam:**
  1. BOŞLUK 1 (Evrensel kanit, decide yok): `not_isAP_of_consec_and_left_hole`, `not_isAP_of_consec_and_right_hole`,
     `two_left_outer_not_ap_inter`, `two_right_outer_not_ap_inter`, `prime_gap_crooked_card_le_two` (`|C*_{a,b}| <= 2`).
  2. BOŞLUK 3 (Sonlu tanik kontrolu, decide ile acikca isaretli): `bosluk3_hgap3_counterexample_n6` ve
     `bosluk3_hgap3_counterexample_n7_ty_empty`.
-/

set_option autoImplicit false

namespace Erdos272.Bosluk1And3Patch

def IsAP (S : Int → Prop) : Prop :=
  ∃ (x0 : Int) (d : Nat), 1 ≤ d ∧ ∃ (k : Nat), ∀ t : Int, S t ↔ ∃ i : Nat, i < k ∧ t = x0 + (i : Int) * (d : Int)

theorem not_isAP_of_consec_and_left_hole {S : Int → Prop} {a z u : Int}
    (ha : S a) (ha1 : S (a + 1)) (hz : S z) (hu : ¬ S u)
    (hzu : z < u) (hua : u < a) : ¬ IsAP S := by
  rintro ⟨x0, d, hd1, k, hiff⟩
  obtain ⟨ia, hia, ha_eq⟩ := (hiff a).mp ha
  obtain ⟨ia1, hia1, ha1_eq⟩ := (hiff (a + 1)).mp ha1
  obtain ⟨iz, hiz, hz_eq⟩ := (hiff z).mp hz
  have hd_eq : d = 1 := by
    have hdiff : ((ia1 : Int) - (ia : Int)) * (d : Int) = 1 := by
      rw [Int.sub_mul]
      omega
    have hpos : 0 < (ia1 : Int) - (ia : Int) := by
      by_contra hle
      have h1 : (ia1 : Int) - (ia : Int) ≤ 0 := by omega
      have h2 : ((ia1 : Int) - (ia : Int)) * (d : Int) ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg h1 (by omega)
      omega
    have hge1 : 1 ≤ (ia1 : Int) - (ia : Int) := by omega
    have hge_d : (d : Int) ≤ ((ia1 : Int) - (ia : Int)) * (d : Int) := by
      have := Int.mul_le_mul_of_nonneg_right hge1 (show (0 : Int) ≤ d by omega)
      simpa using this
    omega
  subst hd_eq
  have hu_in : S u := (hiff u).mpr ⟨(u - x0).toNat, by omega, by omega⟩
  exact hu hu_in

theorem not_isAP_of_consec_and_right_hole {S : Int → Prop} {a z u : Int}
    (ha : S a) (ha1 : S (a + 1)) (hz : S z) (hu : ¬ S u)
    (hau : a + 1 < u) (huz : u < z) : ¬ IsAP S := by
  rintro ⟨x0, d, hd1, k, hiff⟩
  obtain ⟨ia, hia, ha_eq⟩ := (hiff a).mp ha
  obtain ⟨ia1, hia1, ha1_eq⟩ := (hiff (a + 1)).mp ha1
  obtain ⟨iz, hiz, hz_eq⟩ := (hiff z).mp hz
  have hd_eq : d = 1 := by
    have hdiff : ((ia1 : Int) - (ia : Int)) * (d : Int) = 1 := by
      rw [Int.sub_mul]
      omega
    have hpos : 0 < (ia1 : Int) - (ia : Int) := by
      by_contra hle
      have h1 : (ia1 : Int) - (ia : Int) ≤ 0 := by omega
      have h2 : ((ia1 : Int) - (ia : Int)) * (d : Int) ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg h1 (by omega)
      omega
    have hge1 : 1 ≤ (ia1 : Int) - (ia : Int) := by omega
    have hge_d : (d : Int) ≤ ((ia1 : Int) - (ia : Int)) * (d : Int) := by
      have := Int.mul_le_mul_of_nonneg_right hge1 (show (0 : Int) ≤ d by omega)
      simpa using this
    omega
  subst hd_eq
  have hu_in : S u := (hiff u).mpr ⟨(u - x0).toNat, by omega, by omega⟩
  exact hu hu_in

theorem two_left_outer_not_ap_inter {a : Int} {p : Nat} (hp : 2 ≤ p)
    {A B : Int → Prop} {LA LB : Int} {mA mB : Nat}
    (hAa : A a) (hAa1 : A (a + 1)) (hBa : B a) (hBa1 : B (a + 1))
    (hLA : LA ≤ a) (hLB : LB ≤ a)
    (hLA_out : ¬ A (LA - 1)) (hLB_out : ¬ B (LB - 1))
    (hmA_pos : 1 ≤ mA) (hmB_pos : 1 ≤ mB)
    (hA_step : ∀ j : Nat, j ≤ mA → A (a - (j : Int) * (p : Int)))
    (hB_step : ∀ j : Nat, j ≤ mB → B (a - (j : Int) * (p : Int)))
    (hA_outer : a - (mA : Int) * (p : Int) < LA)
    (hB_outer : a - (mB : Int) * (p : Int) < LB) :
    ¬ IsAP (fun t => A t ∧ B t) := by
  by_cases hle : mA ≤ mB
  · have hzA : A (a - (mA : Int) * (p : Int)) := hA_step mA (Nat.le_refl mA)
    have hzB : B (a - (mA : Int) * (p : Int)) := hB_step mA hle
    have hne : a - (mA : Int) * (p : Int) ≠ LA - 1 := fun h => hLA_out (h ▸ hzA)
    exact not_isAP_of_consec_and_left_hole ⟨hAa, hBa⟩ ⟨hAa1, hBa1⟩ ⟨hzA, hzB⟩
      (fun h => hLA_out h.1) (by omega) (by omega)
  · have hlt : mB ≤ mA := by omega
    have hzA : A (a - (mB : Int) * (p : Int)) := hA_step mB hlt
    have hzB : B (a - (mB : Int) * (p : Int)) := hB_step mB (Nat.le_refl mB)
    have hne : a - (mB : Int) * (p : Int) ≠ LB - 1 := fun h => hLB_out (h ▸ hzB)
    exact not_isAP_of_consec_and_left_hole ⟨hAa, hBa⟩ ⟨hAa1, hBa1⟩ ⟨hzA, hzB⟩
      (fun h => hLB_out h.2) (by omega) (by omega)

theorem two_right_outer_not_ap_inter {a b : Int} {p : Nat} (hp : 2 ≤ p) (hb : b = a + (p : Int))
    {A B : Int → Prop} {RA RB : Int} {rA rB : Nat}
    (hAa : A a) (hAa1 : A (a + 1)) (hBa : B a) (hBa1 : B (a + 1))
    (hRA : b ≤ RA) (hRB : b ≤ RB)
    (hRA_out : ¬ A (RA + 1)) (hRB_out : ¬ B (RB + 1))
    (hrA_pos : 1 ≤ rA) (hrB_pos : 1 ≤ rB)
    (hA_step : ∀ j : Nat, j ≤ rA → A (b + (j : Int) * (p : Int)))
    (hB_step : ∀ j : Nat, j ≤ rB → B (b + (j : Int) * (p : Int)))
    (hA_outer : RA < b + (rA : Int) * (p : Int))
    (hB_outer : RB < b + (rB : Int) * (p : Int)) :
    ¬ IsAP (fun t => A t ∧ B t) := by
  by_cases hle : rA ≤ rB
  · have hzA : A (b + (rA : Int) * (p : Int)) := hA_step rA (Nat.le_refl rA)
    have hzB : B (b + (rA : Int) * (p : Int)) := hB_step rA hle
    have hne : b + (rA : Int) * (p : Int) ≠ RA + 1 := fun h => hRA_out (h ▸ hzA)
    exact not_isAP_of_consec_and_right_hole ⟨hAa, hBa⟩ ⟨hAa1, hBa1⟩ ⟨hzA, hzB⟩
      (fun h => hRA_out h.1) (by omega) (by omega)
  · have hlt : rB ≤ rA := by omega
    have hzA : A (b + (rB : Int) * (p : Int)) := hA_step rB hlt
    have hzB : B (b + (rB : Int) * (p : Int)) := hB_step rB (Nat.le_refl rB)
    have hne : b + (rB : Int) * (p : Int) ≠ RB + 1 := fun h => hRB_out (h ▸ hzB)
    exact not_isAP_of_consec_and_right_hole ⟨hAa, hBa⟩ ⟨hAa1, hBa1⟩ ⟨hzA, hzB⟩
      (fun h => hRB_out h.2) (by omega) (by omega)

theorem prime_gap_crooked_card_le_two {α : Type} (C : List α) (hasLeft hasRight : α → Prop)
    (hnodup : C.Nodup)
    (hcover : ∀ A ∈ C, hasLeft A ∨ hasRight A)
    (hleft_uniq : ∀ A ∈ C, ∀ B ∈ C, hasLeft A → hasLeft B → A = B)
    (hright_uniq : ∀ A ∈ C, ∀ B ∈ C, hasRight A → hasRight B → A = B) :
    C.length ≤ 2 := by
  cases C with
  | nil => simp
  | cons c1 r1 =>
    cases r1 with
    | nil => simp
    | cons c2 r2 =>
      cases r2 with
      | nil => simp
      | cons c3 r3 =>
        have h12 : c1 ≠ c2 := fun h => (List.nodup_cons.mp hnodup).1 (h ▸ List.mem_cons_self ..)
        have h13 : c1 ≠ c3 := fun h => (List.nodup_cons.mp hnodup).1 (h ▸ List.mem_cons_of_mem c2 (List.mem_cons_self ..))
        have h23 : c2 ≠ c3 := fun h => (List.nodup_cons.mp (List.nodup_cons.mp hnodup).2).1 (h ▸ List.mem_cons_self ..)
        have hm1 : c1 ∈ c1 :: c2 :: c3 :: r3 := List.mem_cons_self ..
        have hm2 : c2 ∈ c1 :: c2 :: c3 :: r3 := List.mem_cons_of_mem c1 (List.mem_cons_self ..)
        have hm3 : c3 ∈ c1 :: c2 :: c3 :: r3 := List.mem_cons_of_mem c1 (List.mem_cons_of_mem c2 (List.mem_cons_self ..))
        rcases hcover c1 hm1 with h1L | h1R <;>
          rcases hcover c2 hm2 with h2L | h2R <;>
          rcases hcover c3 hm3 with h3L | h3R
        · exact absurd (hleft_uniq c1 hm1 c2 hm2 h1L h2L) h12
        · exact absurd (hleft_uniq c1 hm1 c2 hm2 h1L h2L) h12
        · exact absurd (hleft_uniq c1 hm1 c3 hm3 h1L h3L) h13
        · exact absurd (hright_uniq c2 hm2 c3 hm3 h2R h3R) h23
        · exact absurd (hleft_uniq c2 hm2 c3 hm3 h2L h3L) h23
        · exact absurd (hright_uniq c1 hm1 c3 hm3 h1R h3R) h13
        · exact absurd (hright_uniq c1 hm1 c2 hm2 h1R h2R) h12
        · exact absurd (hright_uniq c1 hm1 c2 hm2 h1R h2R) h12

def isSortedAP : List Nat → Bool
  | [] => true
  | [_] => true
  | [_, _] => true
  | a :: b :: c :: rest =>
    if b > a && c - b == b - a then isSortedAP (b :: c :: rest) else false

def listInter (A B : List Nat) : List Nat :=
  A.filter (fun x => B.contains x)

def pairwiseNonEmptyAP (F : List (List Nat)) : Bool :=
  F.all (fun A => F.all (fun B =>
    let I := listInter A B
    !I.isEmpty && isSortedAP I))

def isNonStarred (N : Nat) (F : List (List Nat)) : Bool :=
  (List.range N).all (fun i => !(F.all (fun A => A.contains (i + 1))))

def ceN6_Fy : List (List Nat) :=
  [[2, 3, 4, 5, 6], [2, 3, 4], [2, 3, 4, 5], [3, 4], [3, 4, 5], [3, 4, 5, 6]]

def ceN6_F : List (List Nat) :=
  [[1, 3], [1, 4], [1, 2, 3, 4, 5, 6]] ++ ceN6_Fy

def ceN7_Fy : List (List Nat) :=
  [[2, 3, 4, 5, 6, 7], [2, 3, 4, 5], [2, 3, 4, 5, 6], [3, 4], [3, 4, 5, 6], [3, 4, 5, 6, 7]]

def ceN7_F : List (List Nat) :=
  [[1, 3], [1, 4], [1, 2, 3, 4, 5, 6, 7]] ++ ceN7_Fy

theorem bosluk3_hgap3_counterexample_n6 :
    pairwiseNonEmptyAP ceN6_F = true ∧
    isNonStarred 6 ceN6_F = true ∧
    ceN6_Fy.length = 6 ∧
    6 > 1 + 3 + 0 := by
  decide

theorem bosluk3_hgap3_counterexample_n7_ty_empty :
    pairwiseNonEmptyAP ceN7_F = true ∧
    isNonStarred 7 ceN7_F = true ∧
    ceN7_Fy.all (fun B => B.length != 3) = true ∧
    ceN7_Fy.length = 6 ∧
    6 > 1 + 4 + 0 := by
  decide

#print axioms not_isAP_of_consec_and_left_hole
#print axioms not_isAP_of_consec_and_right_hole
#print axioms two_left_outer_not_ap_inter
#print axioms two_right_outer_not_ap_inter
#print axioms prime_gap_crooked_card_le_two
#print axioms bosluk3_hgap3_counterexample_n6
#print axioms bosluk3_hgap3_counterexample_n7_ty_empty

end Erdos272.Bosluk1And3Patch
