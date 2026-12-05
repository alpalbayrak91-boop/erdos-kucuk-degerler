namespace Erdos675CarbonVerify

def IsSquarefree (n : Nat) : Prop :=
  n ≠ 0 ∧ ∀ d : Nat, d * d ∣ n → d = 1

def checkSqfFrom (n : Nat) : Nat → Bool
  | 0 => true
  | 1 => true
  | d + 2 =>
    if n % ((d + 2) * (d + 2)) == 0 then false else checkSqfFrom n (d + 1)

theorem checkSqfFrom_sound (n k : Nat) (h : checkSqfFrom n k = true) :
    ∀ d : Nat, 2 ≤ d → d ≤ k → ¬ (d * d ∣ n) := by
  induction k with
  | zero => intro d hd hle; omega
  | succ k ih =>
    cases k with
    | zero => intro d hd hle; omega
    | succ k' =>
      intro d hd hle
      simp only [checkSqfFrom] at h
      by_cases hmod : (n % ((k' + 2) * (k' + 2)) == 0) = true
      · simp [hmod] at h
      · simp [hmod] at h
        by_cases hdeq : d = k' + 2
        · subst hdeq
          intro hdvd
          have h0 : n % ((k' + 2) * (k' + 2)) = 0 := Nat.mod_eq_zero_of_dvd hdvd
          exact hmod (beq_iff_eq.mpr h0)
        · exact ih h d hd (by omega)

def isSqfLe174 (n : Nat) : Bool :=
  (n != 0) && (n ≤ 174) && checkSqfFrom n 13

theorem isSqfLe174_sound (n : Nat) (h : isSqfLe174 n = true) : IsSquarefree n := by
  unfold isSqfLe174 at h
  simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at h
  obtain ⟨⟨hn0, hn174⟩, hchk⟩ := h
  refine ⟨hn0, ?_⟩
  intro d hdvd
  by_cases hd0 : d = 0
  · subst hd0
    simp at hdvd
    exact absurd hdvd hn0
  · by_cases hd1 : d = 1
    · exact hd1
    · exfalso
      have hd2 : 2 ≤ d := by omega
      have hdd : d * d ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hdvd
      have hd13 : d ≤ 13 := by
        by_cases hle13 : d ≤ 13
        · exact hle13
        · exfalso
          have h14 : 14 ≤ d := by omega
          have h196 : 14 * 14 ≤ d * d := Nat.mul_le_mul h14 h14
          omega
      exact checkSqfFrom_sound n 13 hchk d hd2 hd13 hdvd

theorem prime_sq_dvd_of_witnesses (p N t : Nat) (hp : 2 ≤ p)
    (w : Nat → Nat)
    (hw : ∀ c : Nat, 1 ≤ c → c < p * p →
      1 ≤ w c ∧ w c ≤ N ∧ w c % (p * p) = c ∧ IsSquarefree (w c))
    (ht : ∀ a : Nat, 1 ≤ a → a ≤ N → (IsSquarefree a ↔ IsSquarefree (a + t))) :
    p * p ∣ t := by
  have hm_pos : 0 < p * p := Nat.mul_pos (by omega) (by omega)
  by_cases hdiv : p * p ∣ t
  · exact hdiv
  · exfalso
    have hmod_ne : t % (p * p) ≠ 0 := by
      intro h0
      exact hdiv (Nat.dvd_of_mod_eq_zero h0)
    have hmod_lt : t % (p * p) < p * p := Nat.mod_lt t hm_pos
    let c := p * p - t % (p * p)
    have hc1 : 1 ≤ c := by omega
    have hc2 : c < p * p := by omega
    obtain ⟨hw1, hw2, hwmod, hwsqf⟩ := hw c hc1 hc2
    have hsqf_at : IsSquarefree (w c + t) := (ht (w c) hw1 hw2).mp hwsqf
    have hsum_mod : (w c + t) % (p * p) = 0 := by
      rw [Nat.add_mod, hwmod]
      have hcr : c + t % (p * p) = p * p := by omega
      rw [hcr, Nat.mod_self]
    have hdvd_at : p * p ∣ (w c + t) := Nat.dvd_of_mod_eq_zero hsum_mod
    have hp1 : p = 1 := hsqf_at.2 p hdvd_at
    omega

def checkWitnessRange (m N : Nat) (w : Nat → Nat) : Nat → Bool
  | 0 => true
  | c + 1 =>
    let a := w (c + 1)
    (1 ≤ a) && (a ≤ N) && (a % m == c + 1) && isSqfLe174 a && checkWitnessRange m N w c

theorem checkWitnessRange_sound (m N : Nat) (w : Nat → Nat) (k : Nat)
    (h : checkWitnessRange m N w k = true) :
    ∀ c : Nat, 1 ≤ c → c ≤ k →
      1 ≤ w c ∧ w c ≤ N ∧ w c % m = c ∧ IsSquarefree (w c) := by
  induction k with
  | zero => intro c hc1 hc2; omega
  | succ k ih =>
    intro c hc1 hc2
    unfold checkWitnessRange at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, hrest⟩ := h
    by_cases hceq : c = k + 1
    · subst hceq
      exact ⟨h1, h2, h3, isSqfLe174_sound _ h4⟩
    · exact ih hrest c hc1 (by omega)

def w2Arr : Array Nat := #[0, 1, 2, 3]
def w3Arr : Array Nat := #[0, 1, 2, 3, 13, 5, 6, 7, 17]
def w5Arr : Array Nat :=
  #[0, 1, 2, 3, 29, 5, 6, 7, 33, 34, 10, 11, 37, 13, 14, 15, 41, 17, 43, 19, 70, 21, 22, 23, 74]
def w7Arr : Array Nat :=
  #[0, 1, 2, 3, 53, 5, 6, 7, 57, 58, 10, 11, 61, 13, 14, 15, 65, 17, 67, 19, 69, 21, 22, 23, 73,
    74, 26, 174, 77, 29, 30, 31, 130, 33, 34, 35, 85, 37, 38, 39, 89, 41, 42, 43, 93, 94, 46, 47, 97]

def w2 (c : Nat) : Nat := w2Arr.getD c 0
def w3 (c : Nat) : Nat := w3Arr.getD c 0
def w5 (c : Nat) : Nat := w5Arr.getD c 0
def w7 (c : Nat) : Nat := w7Arr.getD c 0

theorem w2_ok : checkWitnessRange 4 3 w2 3 = true := by decide
theorem w3_ok : checkWitnessRange 9 17 w3 8 = true := by decide
theorem w5_ok : checkWitnessRange 25 74 w5 24 = true := by decide
theorem w7_ok : checkWitnessRange 49 174 w7 48 = true := by decide

theorem dvd_4_of_sqf_translation (t : Nat)
    (ht : ∀ a : Nat, 1 ≤ a → a ≤ 3 → (IsSquarefree a ↔ IsSquarefree (a + t))) :
    4 ∣ t :=
  prime_sq_dvd_of_witnesses 2 3 t (by omega) w2
    (fun c hc1 hc2 => checkWitnessRange_sound 4 3 w2 3 w2_ok c hc1 (by omega)) ht

theorem dvd_9_of_sqf_translation (t : Nat)
    (ht : ∀ a : Nat, 1 ≤ a → a ≤ 17 → (IsSquarefree a ↔ IsSquarefree (a + t))) :
    9 ∣ t :=
  prime_sq_dvd_of_witnesses 3 17 t (by omega) w3
    (fun c hc1 hc2 => checkWitnessRange_sound 9 17 w3 8 w3_ok c hc1 (by omega)) ht

theorem dvd_25_of_sqf_translation (t : Nat)
    (ht : ∀ a : Nat, 1 ≤ a → a ≤ 74 → (IsSquarefree a ↔ IsSquarefree (a + t))) :
    25 ∣ t :=
  prime_sq_dvd_of_witnesses 5 74 t (by omega) w5
    (fun c hc1 hc2 => checkWitnessRange_sound 25 74 w5 24 w5_ok c hc1 (by omega)) ht

theorem dvd_49_of_sqf_translation (t : Nat)
    (ht : ∀ a : Nat, 1 ≤ a → a ≤ 174 → (IsSquarefree a ↔ IsSquarefree (a + t))) :
    49 ∣ t :=
  prime_sq_dvd_of_witnesses 7 174 t (by omega) w7
    (fun c hc1 hc2 => checkWitnessRange_sound 49 174 w7 48 w7_ok c hc1 (by omega)) ht

theorem dvd_mul_of_bezout (a b u v t : Nat) (hbez : v * b = u * a + 1)
    (ha : a ∣ t) (hb : b ∣ t) : a * b ∣ t := by
  obtain ⟨k1, rfl⟩ := ha
  obtain ⟨k2, hk2⟩ := hb
  refine ⟨v * k1 - u * k2, ?_⟩
  have h1 : a * k1 + u * a * (b * k2) = v * b * (a * k1) := by
    calc a * k1 + u * a * (b * k2)
        = a * k1 + u * a * (a * k1) := by rw [← hk2]
      _ = (u * a + 1) * (a * k1) := by
            rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      _ = v * b * (a * k1) := by rw [← hbez]
  have h2 : u * a * (b * k2) = a * b * (u * k2) := by
    rw [Nat.mul_comm u a, Nat.mul_assoc a u (b * k2), Nat.mul_left_comm u b k2, ← Nat.mul_assoc a b (u * k2)]
  have h3 : v * b * (a * k1) = a * b * (v * k1) := by
    simp only [Nat.mul_left_comm, Nat.mul_comm]
  rw [h2, h3] at h1
  rw [Nat.mul_sub_left_distrib]
  omega

theorem dvd_44100_of_components (t : Nat)
    (h4 : 4 ∣ t) (h9 : 9 ∣ t) (h25 : 25 ∣ t) (h49 : 49 ∣ t) :
    44100 ∣ t := by
  have h36 : 36 ∣ t := dvd_mul_of_bezout 4 9 2 1 t (by decide) h4 h9
  have h900 : 900 ∣ t := dvd_mul_of_bezout 36 25 9 13 t (by decide) h36 h25
  exact dvd_mul_of_bezout 900 49 19 349 t (by decide) h900 h49

theorem dvd_44100_of_sqf_translation_174 (t : Nat)
    (ht : ∀ a : Nat, 1 ≤ a → a ≤ 174 → (IsSquarefree a ↔ IsSquarefree (a + t))) :
    44100 ∣ t :=
  dvd_44100_of_components t
    (dvd_4_of_sqf_translation t (fun a h1 h2 => ht a h1 (by omega)))
    (dvd_9_of_sqf_translation t (fun a h1 h2 => ht a h1 (by omega)))
    (dvd_25_of_sqf_translation t (fun a h1 h2 => ht a h1 (by omega)))
    (dvd_49_of_sqf_translation t ht)

theorem dvd_44100_of_sqf_translation_242 (t : Nat)
    (ht : ∀ a : Nat, 1 ≤ a → a ≤ 242 → (IsSquarefree a ↔ IsSquarefree (a + t))) :
    44100 ∣ t :=
  dvd_44100_of_sqf_translation_174 t (fun a h1 h2 => ht a h1 (by omega))

#print axioms dvd_44100_of_sqf_translation_174
#print axioms dvd_44100_of_sqf_translation_242

end Erdos675CarbonVerify
