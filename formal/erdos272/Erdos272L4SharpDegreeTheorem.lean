import FormalConjectures.ErdosProblems.«272»

/-!
# Erdős 272 — Hedef L4 (Derece Teoreminin Kesin Hali: `Q ≠ [N] \ {z} → |G| ≤ C(N,2) - 1`)

## Neyi kanıtlar?
`FormalConjectures.ErdosProblems.«272»` içindeki `Erdos272.IsArithInterSet` tanımı
değiştirilmeden tüm `N z : ℕ`, `Q : Finset ℕ`, `G : Finset (Finset ℕ)` için:
- `card_le_choose_two_sub_one_of_avoider_ne_erase`:
  `IsArithInterSet N G`, `∀ S ∈ G, z ∈ S`, `Q ⊆ Finset.Icc 1 N`, `z ∉ Q`,
  `Q ≠ (Finset.Icc 1 N).erase z` ve `∀ S ∈ G, ∃ l > 0, (SetLike.coe (S ∩ Q)).IsAPOfLength l`
  varsayımları altında `G.card ≤ N.choose 2 - 1`.

## Neyi kanıtlamaz ve `decide` sınırı
- Çoklu kaçınıcılı `c ≥ 4 → |G| ≤ C(N,2) - 2` (Hedef L5), `t_ns(N) ≤ C(N,2) + 1` veya
  `t(N) = B(N)` ana sanısını kanıtlamaz.
- `sorry`, `native_decide` ve ek `axiom` kullanılmaz.
- `decide` yalnızca Yang Lemma 3.3 totient alt sınırının sonlu taban aralığında (`M ∈ [2, 120]`,
  `checkPhiSteps_120`) kullanılır; `M ≥ 121` sonsuz kuyruğu tamsayı teleskopik toplamla,
  ana derece teoremi ise tüm `N` için evrensel ve yapısal olarak kanıtlanır.
-/

open Finset

namespace Erdos272Yang33

/-- `1 ≤ a ≤ b` aralığında `gcd(a, b) = 1` olan tamsayı sayısı (`φ(b)`). -/
def countCoprime (b : Nat) : Nat :=
  (List.range b).countP (fun i => Nat.gcd (i + 1) b == 1)

/-- `Φ(n) = ∑_{k=1}^n φ(k)`. -/
def phiSum : Nat → Nat
  | 0 => 0
  | n + 1 => phiSum n + countCoprime (n + 1)

/-- `∑_{k=1}^n f(k)`. -/
def sum1 (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sum1 f n + f (n + 1)

/- ### Bölüm 1: `sum1` ve `List.countP` Temel Yardımcıları -/

private theorem sum1_congr {f g : Nat → Nat} {n : Nat}
    (h : ∀ k, 1 ≤ k → k ≤ n → f k = g k) : sum1 f n = sum1 g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sum1]
    rw [ih (fun k h1 h2 => h k h1 (by omega)), h (n + 1) (by omega) (by omega)]

private theorem sum1_le_sum1 {f g : Nat → Nat} {n : Nat}
    (h : ∀ k, 1 ≤ k → k ≤ n → f k ≤ g k) : sum1 f n ≤ sum1 g n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    simp only [sum1]
    exact Nat.add_le_add (ih (fun k h1 h2 => h k h1 (by omega))) (h (n + 1) (by omega) (by omega))

private theorem sum1_add (f g : Nat → Nat) (n : Nat) :
    sum1 (fun k => f k + g k) n = sum1 f n + sum1 g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sum1, ih]; omega

private theorem sum1_mul_left (c : Nat) (f : Nat → Nat) (n : Nat) :
    c * sum1 f n = sum1 (fun k => c * f k) n := by
  induction n with
  | zero => simp [sum1]
  | succ n ih => simp only [sum1, Nat.mul_add, ih]

private theorem sum1_mul_right (f : Nat → Nat) (c : Nat) (n : Nat) :
    sum1 f n * c = sum1 (fun k => f k * c) n := by
  induction n with
  | zero => simp [sum1]
  | succ n ih => simp only [sum1, Nat.add_mul, ih]

private theorem sum1_const (c n : Nat) : sum1 (fun _ => c) n = n * c := by
  induction n with
  | zero => simp [sum1]
  | succ n ih => simp only [sum1, ih, Nat.succ_mul]

private theorem sum1_split (f : Nat → Nat) (m n : Nat) (hmn : m ≤ n) :
    sum1 f n = sum1 f m + sum1 (fun t => f (m + t)) (n - m) := by
  induction n with
  | zero =>
    have : m = 0 := by omega
    subst this; rfl
  | succ n ih =>
    by_cases heq : m = n + 1
    · subst heq; simp [sum1]
    · have hmn' : m ≤ n := by omega
      have hsub : n + 1 - m = (n - m) + 1 := by omega
      rw [hsub]
      simp only [sum1]
      rw [ih hmn']
      have hidx : m + (n - m + 1) = n + 1 := by omega
      rw [hidx]; omega

private theorem sum1_swap (f : Nat → Nat → Nat) (m n : Nat) :
    sum1 (fun i => sum1 (fun j => f i j) n) m = sum1 (fun j => sum1 (fun i => f i j) m) n := by
  induction m with
  | zero =>
    simp only [sum1]
    induction n with
    | zero => rfl
    | succ n ih => simp only [sum1, ← ih]
  | succ m ih =>
    simp only [sum1, ih, sum1_add]

private theorem countP_range_succ (p : Nat → Bool) (n : Nat) :
    (List.range (n + 1)).countP p = (List.range n).countP p + (if p n then 1 else 0) := by
  rw [List.range_succ, List.countP_append, List.countP_singleton]

private theorem countP_range_le (p : Nat → Bool) (n : Nat) :
    (List.range n).countP p ≤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [countP_range_succ]
    split <;> omega

private theorem countP_range_eq_sum1 (p : Nat → Bool) (n : Nat) :
    (List.range n).countP p = sum1 (fun k => if p (k - 1) then 1 else 0) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [countP_range_succ, ih]
    simp [sum1]

/- ### Bölüm 2: Möbius / EBOB Toplam Kimliği `2 * ∑_{d=1}^M Φ(M / d) = M * (M + 1)` -/

private theorem sum1_indicator_eq_one {n a : Nat} (h1 : 1 ≤ a) (ha : a ≤ n) :
    sum1 (fun d => if a == d then 1 else 0) n = 1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [sum1]
    by_cases heq : a = n + 1
    · subst heq
      have h0 : sum1 (fun d => if n + 1 == d then 1 else 0) n = 0 := by
        have hcongr : sum1 (fun d => if n + 1 == d then 1 else 0) n = sum1 (fun _ => 0) n := by
          refine sum1_congr fun k _ hk => ?_
          have hne : (n + 1 == k) = false := beq_false_of_ne (by omega)
          simp [hne]
        rw [hcongr, sum1_const]; omega
      rw [h0]; simp
    · have hne : (a == n + 1) = false := beq_false_of_ne heq
      rw [ih (by omega)]; simp [hne]

private theorem countP_range_add_zero {p : Nat → Bool} {a r : Nat}
    (h : ∀ j, j < r → p (a + j) = false) :
    (List.range (a + r)).countP p = (List.range a).countP p := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [← Nat.add_assoc, countP_range_succ, h r (by omega), ih (fun j hj => h j (by omega))]
    simp

private theorem countP_gcd_mul_eq (d q m : Nat) (hd : 1 ≤ d) :
    (List.range (d * m)).countP (fun i => Nat.gcd (i + 1) (d * q) == d) =
      (List.range m).countP (fun j => Nat.gcd (j + 1) q == 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep : d * (m + 1) = (d * m + (d - 1)) + 1 := by
      rw [Nat.mul_succ]; omega
    rw [hstep, countP_range_succ, countP_range_succ, ← ih]
    have hzero : (List.range (d * m + (d - 1))).countP (fun i => Nat.gcd (i + 1) (d * q) == d) =
        (List.range (d * m)).countP (fun i => Nat.gcd (i + 1) (d * q) == d) := by
      apply countP_range_add_zero
      intro j hj
      apply beq_false_of_ne
      intro hgcd
      have hdvd : Nat.gcd (d * m + j + 1) (d * q) ∣ (d * m + j + 1) := Nat.gcd_dvd_left _ _
      rw [hgcd] at hdvd
      have hmod : (d * m + j + 1) % d = 0 := Nat.mod_eq_zero_of_dvd hdvd
      have hmod2 : (d * m + (j + 1)) % d = (j + 1) % d := by
        rw [Nat.add_comm (d * m), Nat.add_mul_mod_self_left]
      have hlt : j + 1 < d := by omega
      rw [Nat.add_assoc, hmod2, Nat.mod_eq_of_lt hlt] at hmod
      omega
    rw [hzero]
    have hlast : d * m + (d - 1) + 1 = d * (m + 1) := by rw [Nat.mul_succ]; omega
    rw [hlast, Nat.gcd_mul_left]
    have hiff : (d * Nat.gcd (m + 1) q == d) = (Nat.gcd (m + 1) q == 1) := by
      by_cases h1 : Nat.gcd (m + 1) q = 1
      · simp [h1]
      · have hne : d * Nat.gcd (m + 1) q ≠ d := by
          intro heq
          have : d * Nat.gcd (m + 1) q = d * 1 := by omega
          exact h1 (Nat.eq_of_mul_eq_mul_left (by omega) this)
        simp [beq_false_of_ne hne, beq_false_of_ne h1]
    rw [hiff]

private theorem countP_gcd_eq_countCoprime {n d : Nat} (hd : 1 ≤ d) (hdvd : d ∣ n) :
    (List.range n).countP (fun i => Nat.gcd (i + 1) n == d) = countCoprime (n / d) := by
  rcases hdvd with ⟨q, rfl⟩
  rw [Nat.mul_div_cancel_left q (by omega)]
  exact countP_gcd_mul_eq d q q hd

private theorem countP_gcd_eq_zero_of_not_dvd {n d : Nat} (hndvd : ¬ (d ∣ n)) :
    (List.range n).countP (fun i => Nat.gcd (i + 1) n == d) = 0 := by
  rw [countP_range_eq_sum1]
  have hcongr : sum1 (fun k => if (Nat.gcd (k - 1 + 1) n == d) then 1 else 0) n = sum1 (fun _ => 0) n := by
    refine sum1_congr fun k _ _ => ?_
    have hne : (Nat.gcd (k - 1 + 1) n == d) = false := by
      apply beq_false_of_ne
      intro heq
      exact hndvd (heq ▸ Nat.gcd_dvd_right _ _)
    simp [hne]
  rw [hcongr, sum1_const]; omega

/-- Her `n ≥ 1` için `∑_{d=1, d ∣ n}^n φ(n / d) = n`. -/
theorem sum_divisors_countCoprime (n : Nat) (hn : 1 ≤ n) :
    sum1 (fun d => if d ∣ n then countCoprime (n / d) else 0) n = n := by
  have h1 : sum1 (fun d => if d ∣ n then countCoprime (n / d) else 0) n =
      sum1 (fun d => (List.range n).countP (fun i => Nat.gcd (i + 1) n == d)) n := by
    refine sum1_congr fun d hd1 _ => ?_
    by_cases hdvd : d ∣ n
    · simp [hdvd, countP_gcd_eq_countCoprime hd1 hdvd]
    · simp [hdvd, countP_gcd_eq_zero_of_not_dvd hdvd]
  rw [h1]
  have h2 : sum1 (fun d => (List.range n).countP (fun i => Nat.gcd (i + 1) n == d)) n =
      sum1 (fun d => sum1 (fun k => if (Nat.gcd k n == d) then 1 else 0) n) n := by
    refine sum1_congr fun d _ _ => ?_
    rw [countP_range_eq_sum1]
    refine sum1_congr fun k hk1 _ => ?_
    have : k - 1 + 1 = k := by omega
    rw [this]
  rw [h2, sum1_swap]
  have h3 : sum1 (fun k => sum1 (fun d => if (Nat.gcd k n == d) then 1 else 0) n) n =
      sum1 (fun _ => 1) n := by
    refine sum1_congr fun k hk1 _ => ?_
    have hpos : 1 ≤ Nat.gcd k n := Nat.gcd_pos_of_pos_left n (by omega)
    have hle : Nat.gcd k n ≤ n := Nat.gcd_le_right k (by omega)
    exact sum1_indicator_eq_one hpos hle
  rw [h3, sum1_const]; omega

private theorem succ_div_eq (M d : Nat) (hd : 1 ≤ d) :
    (M + 1) / d = M / d + (if d ∣ (M + 1) then 1 else 0) := by
  by_cases hdvd : d ∣ (M + 1)
  · simp only [hdvd, ↓reduceIte]
    rcases hdvd with ⟨q, hq⟩
    have hqpos : 1 ≤ q := by
      cases q with
      | zero => simp at hq
      | succ _ => omega
    have h1 : (M + 1) / d = q := by rw [hq, Nat.mul_div_cancel_left q (by omega)]
    have hq_step : d * q = d * (q - 1) + d := by
      have hq1 : (q - 1) + 1 = q := by omega
      calc d * q = d * ((q - 1) + 1) := by rw [hq1]
        _ = d * (q - 1) + d := Nat.mul_succ d (q - 1)
    have hM : M = d * (q - 1) + (d - 1) := by omega
    have h2 : M / d = q - 1 := by
      rw [hM, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega)]; omega
    omega
  · simp only [hdvd, ↓reduceIte, Nat.add_zero]
    have hlt : M % d + 1 < d := by
      have hlt' : M % d < d := Nat.mod_lt M (by omega)
      by_cases heq : M % d + 1 = d
      · exfalso
        have hdiv : d ∣ (M + 1) := ⟨M / d + 1, by
          have := Nat.div_add_mod M d
          rw [Nat.mul_succ]; omega⟩
        exact hdvd hdiv
      · omega
    have hdecomp : M + 1 = d * (M / d) + (M % d + 1) := by
      have := Nat.div_add_mod M d; omega
    rw [hdecomp, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hlt]; omega

/-- **Teorem 1 (Möbius/EBOB Kimliği)**: Her `M : Nat` için `2 * ∑_{d=1}^M Φ(M / d) = M * (M + 1)`. -/
theorem sum_phiSum_div_exact (M : Nat) :
    2 * sum1 (fun d => phiSum (M / d)) M = M * (M + 1) := by
  induction M with
  | zero => rfl
  | succ M ih =>
    have hsplit : sum1 (fun d => phiSum ((M + 1) / d)) (M + 1) =
        sum1 (fun d => phiSum (M / d)) M +
        sum1 (fun d => if d ∣ (M + 1) then countCoprime ((M + 1) / d) else 0) (M + 1) := by
      simp only [sum1]
      have hlast : (M + 1) / (M + 1) = 1 := Nat.div_self (by omega)
      have hdvd_self : (M + 1) ∣ (M + 1) := Nat.dvd_refl _
      rw [hlast]
      simp only [hdvd_self, ↓reduceIte, phiSum, Nat.zero_add]
      have hstep : sum1 (fun d => phiSum ((M + 1) / d)) M =
          sum1 (fun d => phiSum (M / d) + (if d ∣ (M + 1) then countCoprime ((M + 1) / d) else 0)) M := by
        refine sum1_congr fun d hd1 _ => ?_
        have hdiv := succ_div_eq M d hd1
        by_cases hdvd : d ∣ (M + 1)
        · simp only [hdvd, ↓reduceIte] at hdiv ⊢
          rw [hdiv, phiSum]
        · simp only [hdvd, ↓reduceIte, Nat.add_zero] at hdiv ⊢
          rw [hdiv]
      rw [hstep, sum1_add]; omega
    rw [hsplit, sum_divisors_countCoprime (M + 1) (by omega), Nat.mul_add, ih]
    have hmul : (M + 1) * (M + 1 + 1) = M * (M + 1) + 2 * (M + 1) := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_add]
      omega
    omega

/- ### Bölüm 3: Mod-6 Üst Sınırı `3 * Φ(n) ≤ n^2 + 2 * n` -/

private theorem countCoprime_le (k : Nat) : countCoprime k ≤ k :=
  countP_range_le _ k

private theorem two_mul_countCoprime_even (m : Nat) :
    2 * countCoprime (2 * m) ≤ 2 * m := by
  unfold countCoprime
  suffices h : ∀ r, 2 * (List.range (2 * r)).countP (fun i => Nat.gcd (i + 1) (2 * m) == 1) ≤ 2 * r by
    exact h m
  intro r
  induction r with
  | zero => simp
  | succ r ih =>
    have h2 : 2 * (r + 1) = 2 * r + 1 + 1 := by omega
    rw [h2, countP_range_succ, countP_range_succ]
    have heven : (Nat.gcd (2 * r + 1 + 1) (2 * m) == 1) = false := by
      apply beq_false_of_ne
      intro heq
      have h2dvd : 2 ∣ Nat.gcd (2 * r + 1 + 1) (2 * m) :=
        Nat.dvd_gcd ⟨r + 1, by omega⟩ ⟨m, rfl⟩
      rw [heq] at h2dvd
      have := Nat.le_of_dvd (by omega) h2dvd
      omega
    rw [heven]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    split <;> omega

private theorem three_mul_countCoprime_dvd3 (m : Nat) :
    3 * countCoprime (3 * m) ≤ 2 * (3 * m) := by
  unfold countCoprime
  suffices h : ∀ r, 3 * (List.range (3 * r)).countP (fun i => Nat.gcd (i + 1) (3 * m) == 1) ≤ 2 * (3 * r) by
    exact h m
  intro r
  induction r with
  | zero => simp
  | succ r ih =>
    have h3 : 3 * (r + 1) = 3 * r + 1 + 1 + 1 := by omega
    rw [h3, countP_range_succ, countP_range_succ, countP_range_succ]
    have h3f : (Nat.gcd (3 * r + 1 + 1 + 1) (3 * m) == 1) = false := by
      apply beq_false_of_ne
      intro heq
      have hdvd : 3 ∣ Nat.gcd (3 * r + 1 + 1 + 1) (3 * m) :=
        Nat.dvd_gcd ⟨r + 1, by omega⟩ ⟨m, rfl⟩
      rw [heq] at hdvd
      have := Nat.le_of_dvd (by omega) hdvd
      omega
    rw [h3f]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    split <;> split <;> omega

private theorem three_mul_countCoprime_dvd6 (m : Nat) :
    3 * countCoprime (6 * m) ≤ 6 * m := by
  unfold countCoprime
  suffices h : ∀ r, 3 * (List.range (6 * r)).countP (fun i => Nat.gcd (i + 1) (6 * m) == 1) ≤ 6 * r by
    exact h m
  intro r
  induction r with
  | zero => simp
  | succ r ih =>
    have h6 : 6 * (r + 1) = 6 * r + 1 + 1 + 1 + 1 + 1 + 1 := by omega
    rw [h6, countP_range_succ, countP_range_succ, countP_range_succ,
        countP_range_succ, countP_range_succ, countP_range_succ]
    have hf2 : (Nat.gcd (6 * r + 1 + 1) (6 * m) == 1) = false := by
      apply beq_false_of_ne; intro heq
      have hd : 2 ∣ Nat.gcd (6 * r + 1 + 1) (6 * m) := Nat.dvd_gcd ⟨3 * r + 1, by omega⟩ ⟨3 * m, by omega⟩
      rw [heq] at hd; have := Nat.le_of_dvd (by omega) hd; omega
    have hf3 : (Nat.gcd (6 * r + 1 + 1 + 1) (6 * m) == 1) = false := by
      apply beq_false_of_ne; intro heq
      have hd : 3 ∣ Nat.gcd (6 * r + 1 + 1 + 1) (6 * m) := Nat.dvd_gcd ⟨2 * r + 1, by omega⟩ ⟨2 * m, by omega⟩
      rw [heq] at hd; have := Nat.le_of_dvd (by omega) hd; omega
    have hf4 : (Nat.gcd (6 * r + 1 + 1 + 1 + 1) (6 * m) == 1) = false := by
      apply beq_false_of_ne; intro heq
      have hd : 2 ∣ Nat.gcd (6 * r + 1 + 1 + 1 + 1) (6 * m) := Nat.dvd_gcd ⟨3 * r + 2, by omega⟩ ⟨3 * m, by omega⟩
      rw [heq] at hd; have := Nat.le_of_dvd (by omega) hd; omega
    have hf6 : (Nat.gcd (6 * r + 1 + 1 + 1 + 1 + 1 + 1) (6 * m) == 1) = false := by
      apply beq_false_of_ne; intro heq
      have hd : 2 ∣ Nat.gcd (6 * r + 1 + 1 + 1 + 1 + 1 + 1) (6 * m) := Nat.dvd_gcd ⟨3 * r + 3, by omega⟩ ⟨3 * m, by omega⟩
      rw [heq] at hd; have := Nat.le_of_dvd (by omega) hd; omega
    rw [hf2, hf3, hf4, hf6]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    split <;> split <;> omega

private theorem phiSum_add_one (n : Nat) : phiSum (n + 1) = phiSum n + countCoprime (n + 1) := rfl

private theorem three_mul_phiSum_six_mul (q : Nat) :
    3 * phiSum (6 * q) ≤ 36 * (q * q) + 3 * q := by
  induction q with
  | zero => simp [phiSum]
  | succ q ih =>
    have h6 : phiSum (6 * (q + 1)) =
        phiSum (6 * q) + countCoprime (6 * q + 1) + countCoprime (6 * q + 2) +
        countCoprime (6 * q + 3) + countCoprime (6 * q + 4) +
        countCoprime (6 * q + 5) + countCoprime (6 * q + 6) := by
      have e6 : 6 * (q + 1) = (6 * q + 5) + 1 := by omega
      have e5 : 6 * q + 5 = (6 * q + 4) + 1 := by omega
      have e4 : 6 * q + 4 = (6 * q + 3) + 1 := by omega
      have e3 : 6 * q + 3 = (6 * q + 2) + 1 := by omega
      have e2 : 6 * q + 2 = (6 * q + 1) + 1 := by omega
      rw [e6, phiSum_add_one, ← e6, show 6 * (q + 1) = 6 * q + 6 by omega]
      rw [e5, phiSum_add_one, ← e5]
      rw [e4, phiSum_add_one, ← e4]
      rw [e3, phiSum_add_one, ← e3]
      rw [e2, phiSum_add_one, ← e2]
      rw [phiSum_add_one]
    rw [h6]
    have h1 := countCoprime_le (6 * q + 1)
    have h2 : 2 * countCoprime (6 * q + 2) ≤ 6 * q + 2 := by
      have : 6 * q + 2 = 2 * (3 * q + 1) := by omega
      rw [this]; exact two_mul_countCoprime_even (3 * q + 1)
    have h3 : 3 * countCoprime (6 * q + 3) ≤ 2 * (6 * q + 3) := by
      have : 6 * q + 3 = 3 * (2 * q + 1) := by omega
      rw [this]; exact three_mul_countCoprime_dvd3 (2 * q + 1)
    have h4 : 2 * countCoprime (6 * q + 4) ≤ 6 * q + 4 := by
      have : 6 * q + 4 = 2 * (3 * q + 2) := by omega
      rw [this]; exact two_mul_countCoprime_even (3 * q + 2)
    have h5 := countCoprime_le (6 * q + 5)
    have h6c : 3 * countCoprime (6 * q + 6) ≤ 6 * (q + 1) := by
      have : 6 * q + 6 = 6 * (q + 1) := by omega
      rw [this]; exact three_mul_countCoprime_dvd6 (q + 1)
    have hsq : (q + 1) * (q + 1) = q * q + 2 * q + 1 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
    rw [hsq]
    omega

/-- **Teorem 2 (Mod-6 Üst Sınırı)**: Her `n : Nat` için `3 * Φ(n) ≤ n * n + 2 * n`. -/
theorem three_mul_phiSum_le (n : Nat) : 3 * phiSum n ≤ n * n + 2 * n := by
  let q := n / 6
  let r := n % 6
  have hqr : n = 6 * q + r := (Nat.div_add_mod n 6).symm
  have hr : r < 6 := Nat.mod_lt n (by omega)
  have hbase := three_mul_phiSum_six_mul q
  have hsq : ∀ k, (6 * q + k) * (6 * q + k) = 36 * (q * q) + 12 * (k * q) + k * k := by
    intro k
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
    have h1 : 6 * q * (6 * q) = 36 * (q * q) := by
      rw [Nat.mul_assoc, ← Nat.mul_assoc q 6 q, Nat.mul_comm q 6, Nat.mul_assoc 6 q q, ← Nat.mul_assoc]
    have h2 : 6 * q * k = 6 * (k * q) := by
      rw [Nat.mul_assoc, Nat.mul_comm q k]
    have h3 : k * (6 * q) = 6 * (k * q) := by
      rw [← Nat.mul_assoc, Nat.mul_comm k 6, Nat.mul_assoc]
    rw [h1, h2, h3]; omega
  rw [hqr, hsq r]
  have h1 := countCoprime_le (6 * q + 1)
  have h2 : 2 * countCoprime (6 * q + 2) ≤ 6 * q + 2 := by
    have : 6 * q + 2 = 2 * (3 * q + 1) := by omega
    rw [this]; exact two_mul_countCoprime_even (3 * q + 1)
  have h3 : 3 * countCoprime (6 * q + 3) ≤ 2 * (6 * q + 3) := by
    have : 6 * q + 3 = 3 * (2 * q + 1) := by omega
    rw [this]; exact three_mul_countCoprime_dvd3 (2 * q + 1)
  have h4 : 2 * countCoprime (6 * q + 4) ≤ 6 * q + 4 := by
    have : 6 * q + 4 = 2 * (3 * q + 2) := by omega
    rw [this]; exact two_mul_countCoprime_even (3 * q + 2)
  have h5 := countCoprime_le (6 * q + 5)
  have e2 : phiSum (6 * q + 2) = phiSum (6 * q) + countCoprime (6 * q + 1) + countCoprime (6 * q + 2) := by
    have h : 6 * q + 2 = (6 * q + 1) + 1 := by omega
    rw [h, phiSum_add_one, ← h, phiSum_add_one]
  have e3 : phiSum (6 * q + 3) = phiSum (6 * q + 2) + countCoprime (6 * q + 3) := by
    have h : 6 * q + 3 = (6 * q + 2) + 1 := by omega
    rw [h, phiSum_add_one, ← h]
  have e4 : phiSum (6 * q + 4) = phiSum (6 * q + 3) + countCoprime (6 * q + 4) := by
    have h : 6 * q + 4 = (6 * q + 3) + 1 := by omega
    rw [h, phiSum_add_one, ← h]
  have e5 : phiSum (6 * q + 5) = phiSum (6 * q + 4) + countCoprime (6 * q + 5) := by
    have h : 6 * q + 5 = (6 * q + 4) + 1 := by omega
    rw [h, phiSum_add_one, ← h]
  match r, hr with
  | 0, _ => simp only [Nat.add_zero, Nat.zero_mul]; omega
  | 1, _ => rw [phiSum_add_one]; omega
  | 2, _ => rw [e2]; omega
  | 3, _ => rw [e3, e2]; omega
  | 4, _ => rw [e4, e3, e2]; omega
  | 5, _ => rw [e5, e4, e3, e2]; omega

/- ### Bölüm 4: Saf Tamsayı Teleskopik Toplamı ve Kuyruk Sınırı (`M ≥ 121`) -/

/-- **Teorem 3 (Saf Tamsayı Teleskopik Sınır)**: Her `1 ≤ a ≤ b` ve `X : Nat` için
    `a * b * ∑_{t=1}^{b-a} (X / ((a+t)*(a+t-1))) ≤ X * (b - a)`. -/
theorem telescoping_div_bound (a b X : Nat) (ha : 1 ≤ a) (hab : a ≤ b) :
    a * b * sum1 (fun t => X / ((a + t) * (a + t - 1))) (b - a) ≤ X * (b - a) := by
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases heq : a = b + 1
    · subst heq; simp [sum1]
    · have hab' : a ≤ b := by omega
      have hbpos : 1 ≤ b := by omega
      have hsub : b + 1 - a = (b - a) + 1 := by omega
      rw [hsub]
      simp only [sum1]
      have hih := ih hab'
      have h1 : a * b * (b + 1) * sum1 (fun t => X / ((a + t) * (a + t - 1))) (b - a) ≤
          X * (b - a) * (b + 1) := by
        have := Nat.mul_le_mul_right (b + 1) hih
        have hcomm : a * b * sum1 (fun t => X / ((a + t) * (a + t - 1))) (b - a) * (b + 1) =
            a * b * (b + 1) * sum1 (fun t => X / ((a + t) * (a + t - 1))) (b - a) := by
          rw [Nat.mul_assoc (a * b), Nat.mul_comm _ (b + 1), ← Nat.mul_assoc]
        omega
      have hidx1 : a + (b - a + 1) = b + 1 := by omega
      have hidx2 : b + 1 - 1 = b := by omega
      rw [hidx1, hidx2]
      have hterm : (b + 1) * b * (X / ((b + 1) * b)) ≤ X := Nat.mul_div_le X ((b + 1) * b)
      have h2 : a * b * (b + 1) * (X / ((b + 1) * b)) ≤ a * X := by
        have := Nat.mul_le_mul_left a hterm
        have hcomm : a * ((b + 1) * b * (X / ((b + 1) * b))) =
            a * b * (b + 1) * (X / ((b + 1) * b)) := by
          rw [Nat.mul_comm (b + 1) b, ← Nat.mul_assoc, ← Nat.mul_assoc]
        omega
      have hsum : b * (a * (b + 1) * (sum1 (fun t => X / ((a + t) * (a + t - 1))) (b - a) +
          X / ((b + 1) * b))) ≤ b * (X * (b - a + 1)) := by
        have hlhs : b * (a * (b + 1) * (sum1 (fun t => X / ((a + t) * (a + t - 1))) (b - a) +
            X / ((b + 1) * b))) =
            a * b * (b + 1) * sum1 (fun t => X / ((a + t) * (a + t - 1))) (b - a) +
            a * b * (b + 1) * (X / ((b + 1) * b)) := by
          have hba : b * (a * (b + 1)) = a * b * (b + 1) := by
            rw [← Nat.mul_assoc, Nat.mul_comm b a]
          rw [Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc b (a * (b + 1)), ← Nat.mul_assoc b (a * (b + 1)), hba]
        have hrhs : X * (b - a) * (b + 1) + a * X = b * (X * (b - a + 1)) := by
          have hba1 : (b - a) * (b + 1) + a = b * (b - a + 1) := by
            rw [Nat.mul_succ, Nat.mul_succ, Nat.mul_comm (b - a) b]
            have : b * (b - a) + (b - a) + a = b * (b - a) + b := by omega
            omega
          calc X * (b - a) * (b + 1) + a * X
              = X * ((b - a) * (b + 1)) + X * a := by rw [Nat.mul_assoc, Nat.mul_comm a X]
            _ = X * ((b - a) * (b + 1) + a) := (Nat.mul_add X _ a).symm
            _ = X * (b * (b - a + 1)) := by rw [hba1]
            _ = b * (X * (b - a + 1)) := by rw [← Nat.mul_assoc, Nat.mul_comm X b, Nat.mul_assoc]
        omega
      exact Nat.le_of_mul_le_mul_left hsum (by omega)

private theorem sq_div_le_div_mul_pred (M d : Nat) (hd : 2 ≤ d) :
    (M / d) * (M / d) ≤ (M * M) / (d * (d - 1)) := by
  apply Nat.le_div_iff_mul_le (Nat.mul_pos (by omega) (by omega)) |>.mpr
  have h1 : (M / d) * d ≤ M := Nat.div_mul_le_self M d
  have h2 : (M / d) * (M / d) * (d * d) ≤ M * M := by
    have hmul := Nat.mul_le_mul h1 h1
    have hcomm : (M / d) * d * ((M / d) * d) = (M / d) * (M / d) * (d * d) := by
      rw [Nat.mul_assoc (M / d), ← Nat.mul_assoc d (M / d) d, Nat.mul_comm d (M / d),
          Nat.mul_assoc (M / d) d d, ← Nat.mul_assoc]
    omega
  have h3 : d * (d - 1) ≤ d * d := Nat.mul_le_mul_left d (by omega)
  exact Nat.le_trans (Nat.mul_le_mul_left _ h3) h2

private theorem tail_sq_bound (M : Nat) (hM : 41 ≤ M) :
    40 * sum1 (fun t => (M / (40 + t)) * (M / (40 + t))) (M - 40) ≤ M * M := by
  have h1 : sum1 (fun t => (M / (40 + t)) * (M / (40 + t))) (M - 40) ≤
      sum1 (fun t => (M * M) / ((40 + t) * (40 + t - 1))) (M - 40) := by
    refine sum1_le_sum1 fun t ht1 _ => sq_div_le_div_mul_pred M (40 + t) (by omega)
  have htele := telescoping_div_bound 40 M (M * M) (by omega) (by omega)
  have h2 : M * (40 * sum1 (fun t => (M / (40 + t)) * (M / (40 + t))) (M - 40)) ≤ M * (M * M) := by
    have hle1 : 40 * M * sum1 (fun t => (M / (40 + t)) * (M / (40 + t))) (M - 40) ≤
        (M * M) * (M - 40) := Nat.le_trans (Nat.mul_le_mul_left (40 * M) h1) htele
    have hle2 : (M * M) * (M - 40) ≤ (M * M) * M := Nat.mul_le_mul_left (M * M) (by omega)
    have hcomm1 : M * (40 * sum1 (fun t => (M / (40 + t)) * (M / (40 + t))) (M - 40)) =
        40 * M * sum1 (fun t => (M / (40 + t)) * (M / (40 + t))) (M - 40) := by
      rw [← Nat.mul_assoc, Nat.mul_comm M 40]
    have hcomm2 : (M * M) * M = M * (M * M) := by rw [Nat.mul_comm]
    omega
  exact Nat.le_of_mul_le_mul_left h2 (by omega)

private theorem tail_lin_bound (M : Nat) (hM : 41 ≤ M) :
    41 * sum1 (fun t => M / (40 + t)) (M - 40) ≤ M * M := by
  rw [sum1_mul_left]
  have h1 : sum1 (fun t => 41 * (M / (40 + t))) (M - 40) ≤ sum1 (fun _ => M) (M - 40) := by
    refine sum1_le_sum1 fun t ht1 _ => ?_
    have hle : 41 * (M / (40 + t)) ≤ (40 + t) * (M / (40 + t)) :=
      Nat.mul_le_mul_right _ (by omega)
    exact Nat.le_trans hle (Nat.mul_div_le M (40 + t))
  rw [sum1_const] at h1
  exact Nat.le_trans h1 (Nat.mul_le_mul_right M (by omega))

private def c2 (d : Nat) : Nat := (10000 + d * d - 1) / (d * d)
private def c1 (d : Nat) : Nat := (10000 + d - 1) / d

private theorem head_c2_sum : sum1 (fun t => c2 (1 + t)) 39 = 6219 := by rfl
private theorem head_c1_sum : sum1 (fun t => c1 (1 + t)) 39 = 32803 := by rfl

private theorem ten_thousand_le_c2_mul (d : Nat) (hd : 1 ≤ d) : 10000 ≤ c2 d * (d * d) := by
  unfold c2
  have hpos : 0 < d * d := Nat.mul_pos (by omega) (by omega)
  have h := Nat.div_add_mod (10000 + d * d - 1) (d * d)
  have hmod : (10000 + d * d - 1) % (d * d) < d * d := Nat.mod_lt _ hpos
  rw [Nat.mul_comm] at h
  omega

private theorem ten_thousand_le_c1_mul (d : Nat) (hd : 1 ≤ d) : 10000 ≤ c1 d * d := by
  unfold c1
  have h := Nat.div_add_mod (10000 + d - 1) d
  have hmod : (10000 + d - 1) % d < d := Nat.mod_lt _ (by omega)
  rw [Nat.mul_comm] at h
  omega

private theorem head_sq_bound (M : Nat) :
    10000 * sum1 (fun t => (M / (1 + t)) * (M / (1 + t))) 39 ≤ 6219 * (M * M) := by
  rw [sum1_mul_left]
  have h1 : sum1 (fun t => 10000 * ((M / (1 + t)) * (M / (1 + t)))) 39 ≤
      sum1 (fun t => c2 (1 + t) * (M * M)) 39 := by
    refine sum1_le_sum1 fun t ht1 _ => ?_
    have hc := ten_thousand_le_c2_mul (1 + t) (by omega)
    have hmul1 : 10000 * ((M / (1 + t)) * (M / (1 + t))) ≤
        c2 (1 + t) * ((1 + t) * (1 + t)) * ((M / (1 + t)) * (M / (1 + t))) :=
      Nat.mul_le_mul_right _ hc
    have hdiv : (1 + t) * (M / (1 + t)) ≤ M := Nat.mul_div_le M (1 + t)
    have hdiv2 : ((1 + t) * (1 + t)) * ((M / (1 + t)) * (M / (1 + t))) ≤ M * M := by
      have h := Nat.mul_le_mul hdiv hdiv
      have hcomm : (1 + t) * (M / (1 + t)) * ((1 + t) * (M / (1 + t))) =
          (1 + t) * (1 + t) * ((M / (1 + t)) * (M / (1 + t))) := by
        rw [Nat.mul_assoc (1 + t), ← Nat.mul_assoc (M / (1 + t)),
            Nat.mul_comm (M / (1 + t)) (1 + t), Nat.mul_assoc (1 + t), ← Nat.mul_assoc]
      omega
    have hmul2 : c2 (1 + t) * (((1 + t) * (1 + t)) * ((M / (1 + t)) * (M / (1 + t)))) ≤
        c2 (1 + t) * (M * M) := Nat.mul_le_mul_left _ hdiv2
    rw [Nat.mul_assoc] at hmul1
    exact Nat.le_trans hmul1 hmul2
  rw [← sum1_mul_right, head_c2_sum] at h1
  exact h1

private theorem head_lin_bound (M : Nat) :
    10000 * sum1 (fun t => M / (1 + t)) 39 ≤ 32803 * M := by
  rw [sum1_mul_left]
  have h1 : sum1 (fun t => 10000 * (M / (1 + t))) 39 ≤ sum1 (fun t => c1 (1 + t) * M) 39 := by
    refine sum1_le_sum1 fun t ht1 _ => ?_
    have hc := ten_thousand_le_c1_mul (1 + t) (by omega)
    have hmul1 : 10000 * (M / (1 + t)) ≤ c1 (1 + t) * (1 + t) * (M / (1 + t)) :=
      Nat.mul_le_mul_right _ hc
    have hmul2 : c1 (1 + t) * ((1 + t) * (M / (1 + t))) ≤ c1 (1 + t) * M :=
      Nat.mul_le_mul_left _ (Nat.mul_div_le M (1 + t))
    rw [Nat.mul_assoc] at hmul1
    exact Nat.le_trans hmul1 hmul2
  rw [← sum1_mul_right, head_c1_sum] at h1
  exact h1

/- ### Bölüm 5: Yapısal Özyinelemeli `gcdFuel` ile Hızlı Taban Aralığı (`2 ≤ M ≤ 120`) ve Evrensel Birleştirme -/

private def gcdFuel : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | fuel + 1, a, b => if a = 0 then b else gcdFuel fuel (b % a) a

private theorem gcdFuel_eq_gcd (fuel a b : Nat) (hf : a < fuel) : gcdFuel fuel a b = Nat.gcd a b := by
  induction fuel generalizing a b with
  | zero => omega
  | succ fuel ih =>
    simp only [gcdFuel]
    by_cases ha : a = 0
    · subst ha; simp
    · simp only [ha, ↓reduceIte]
      have hlt : b % a < a := Nat.mod_lt b (by omega)
      rw [ih (b % a) a (by omega), ← Nat.gcd_rec a b]

private def countCoprimeFast (b : Nat) : Nat :=
  (List.range b).countP (fun i => gcdFuel (i + 2) (i + 1) b == 1)

private theorem countCoprimeFast_eq (b : Nat) : countCoprimeFast b = countCoprime b := by
  unfold countCoprimeFast countCoprime
  rw [countP_range_eq_sum1, countP_range_eq_sum1]
  refine sum1_congr fun k hk _ => ?_
  have h1 : k - 1 + 1 = k := by omega
  have h2 : k - 1 + 2 = k + 1 := by omega
  rw [h1, h2, gcdFuel_eq_gcd (k + 1) k b (by omega)]

private def checkPhiSteps (k acc : Nat) : Nat → Bool
  | 0 => true
  | steps + 1 =>
    let acc' := acc + countCoprimeFast k
    decide (k < 2 ∨ k * k + 2 * k ≤ 4 * acc') && checkPhiSteps (k + 1) acc' steps

private theorem checkPhiSteps_sound (steps k acc : Nat)
    (hk : 1 ≤ k) (hacc : acc = phiSum (k - 1))
    (hcheck : checkPhiSteps k acc steps = true) :
    ∀ M, k ≤ M → M < k + steps → 2 ≤ M → M * M + 2 * M ≤ 4 * phiSum M := by
  induction steps generalizing k acc with
  | zero => intro M h1 h2; omega
  | succ steps ih =>
    simp only [checkPhiSteps, Bool.and_eq_true, decide_eq_true_eq] at hcheck
    have hacc' : acc + countCoprimeFast k = phiSum k := by
      rw [hacc, countCoprimeFast_eq]
      have hk1 : (k - 1) + 1 = k := by omega
      calc phiSum (k - 1) + countCoprime k
          = phiSum (k - 1) + countCoprime ((k - 1) + 1) := by rw [hk1]
        _ = phiSum ((k - 1) + 1) := rfl
        _ = phiSum k := by rw [hk1]
    intro M h1 h2 hM2
    by_cases hMk : M = k
    · subst hMk
      rw [← hacc']
      rcases hcheck.1 with hlt2 | hok
      · omega
      · exact hok
    · exact ih (k + 1) (acc + countCoprimeFast k) (by omega)
        (by simpa [Nat.add_sub_cancel] using hacc') hcheck.2 M (by omega) (by omega) hM2

set_option maxRecDepth 200000 in
private theorem checkPhiSteps_120 : checkPhiSteps 1 0 120 = true := by decide

/-- **Teorem 4 (Ana Totient Alt Sınırı — Evrensel)**: Her `M ≥ 2` için `M * M + 2 * M ≤ 4 * Φ(M)`. -/
theorem phiSum_lower_bound_all (M : Nat) (hM : 2 ≤ M) : M * M + 2 * M ≤ 4 * phiSum M := by
  by_cases hsmall : M ≤ 120
  · exact checkPhiSteps_sound 120 1 0 (by omega) rfl checkPhiSteps_120 M (by omega) (by omega) hM
  · have hM121 : 121 ≤ M := by omega
    have hid := sum_phiSum_div_exact M
    have hsp1 := sum1_split (fun d => phiSum (M / d)) 1 M (by omega)
    have hsp2 := sum1_split (fun t => phiSum (M / (1 + t))) 39 (M - 1) (by omega)
    have h1_val : sum1 (fun d => phiSum (M / d)) 1 = phiSum M := by
      simp [sum1, Nat.div_one]
    have htail_congr : sum1 (fun t => phiSum (M / (1 + (39 + t)))) (M - 1 - 39) =
        sum1 (fun t => phiSum (M / (40 + t))) (M - 40) := by
      have hsub : M - 1 - 39 = M - 40 := by omega
      rw [hsub]
      refine sum1_congr fun t _ _ => ?_
      have : 1 + (39 + t) = 40 + t := by omega
      rw [this]
    rw [h1_val, hsp2, htail_congr] at hsp1
    let S_head := sum1 (fun t => phiSum (M / (1 + t))) 39
    let S_tail := sum1 (fun t => phiSum (M / (40 + t))) (M - 40)
    have hhead_le : 30000 * S_head ≤ 6219 * (M * M) + 65606 * M := by
      have h3 : 3 * S_head ≤ sum1 (fun t => (M / (1 + t)) * (M / (1 + t))) 39 +
          2 * sum1 (fun t => M / (1 + t)) 39 := by
        change 3 * sum1 (fun t => phiSum (M / (1 + t))) 39 ≤ _
        rw [sum1_mul_left, sum1_mul_left, ← sum1_add]
        exact sum1_le_sum1 fun t _ _ => three_mul_phiSum_le (M / (1 + t))
      have h3k := Nat.mul_le_mul_left 10000 h3
      have hsq := head_sq_bound M
      have hlin := head_lin_bound M
      have h2lin : 10000 * (2 * sum1 (fun t => M / (1 + t)) 39) ≤ 65606 * M := by
        have := Nat.mul_le_mul_left 2 hlin
        have : 10000 * (2 * sum1 (fun t => M / (1 + t)) 39) =
            2 * (10000 * sum1 (fun t => M / (1 + t)) 39) := by
          rw [← Nat.mul_assoc, Nat.mul_comm 10000 2, Nat.mul_assoc]
        omega
      rw [Nat.mul_add] at h3k
      have : 30000 * S_head = 10000 * (3 * S_head) := by rw [← Nat.mul_assoc]
      omega
    have htail_le : 30000 * S_tail ≤ 738 * (M * M) := by
      have h3 : 3 * S_tail ≤ sum1 (fun t => (M / (40 + t)) * (M / (40 + t))) (M - 40) +
          2 * sum1 (fun t => M / (40 + t)) (M - 40) := by
        change 3 * sum1 (fun t => phiSum (M / (40 + t))) (M - 40) ≤ _
        rw [sum1_mul_left, sum1_mul_left, ← sum1_add]
        exact sum1_le_sum1 fun t _ _ => three_mul_phiSum_le (M / (40 + t))
      have hsq := tail_sq_bound M (by omega)
      have hlin := tail_lin_bound M (by omega)
      have hsq_k : 10000 * sum1 (fun t => (M / (40 + t)) * (M / (40 + t))) (M - 40) ≤
          250 * (M * M) := by
        have := Nat.mul_le_mul_left 250 hsq
        have : 10000 * sum1 (fun t => (M / (40 + t)) * (M / (40 + t))) (M - 40) =
            250 * (40 * sum1 (fun t => (M / (40 + t)) * (M / (40 + t))) (M - 40)) := by
          rw [← Nat.mul_assoc]
        omega
      have hlin_k : 10000 * (2 * sum1 (fun t => M / (40 + t)) (M - 40)) ≤ 488 * (M * M) := by
        have hmul1 : 20000 * sum1 (fun t => M / (40 + t)) (M - 40) ≤
            488 * (41 * sum1 (fun t => M / (40 + t)) (M - 40)) := by
          rw [← Nat.mul_assoc]
          exact Nat.mul_le_mul_right _ (by decide : 20000 ≤ 488 * 41)
        have hmul2 := Nat.mul_le_mul_left 488 hlin
        have : 10000 * (2 * sum1 (fun t => M / (40 + t)) (M - 40)) =
            20000 * sum1 (fun t => M / (40 + t)) (M - 40) := by rw [← Nat.mul_assoc]
        omega
      have h3k := Nat.mul_le_mul_left 10000 h3
      rw [Nat.mul_add] at h3k
      have : 30000 * S_tail = 10000 * (3 * S_tail) := by rw [← Nat.mul_assoc]
      omega
    have hM2 : M * (M + 1) = M * M + M := by rw [Nat.mul_succ]
    have htot : 2 * (phiSum M + S_head + S_tail) = M * M + M := by
      change 2 * (phiSum M + sum1 (fun t => phiSum (M / (1 + t))) 39 +
        sum1 (fun t => phiSum (M / (40 + t))) (M - 40)) = M * M + M
      rw [hsp1] at hid; omega
    have hdom : 262424 * M ≤ 2172 * (M * M) := by
      calc 262424 * M ≤ (2172 * 121) * M := Nat.mul_le_mul_right M (by decide)
        _ ≤ (2172 * M) * M := Nat.mul_le_mul_right M (Nat.mul_le_mul_left 2172 hM121)
        _ = 2172 * (M * M) := Nat.mul_assoc 2172 M M
    omega

/-- **Teorem 5 (Yang Lemma 3.3 Çift Sayım Eşiği — Evrensel)**:
    Her `M ≥ 2` için, `C = Φ(M) - M` ve `2 * (C + NC) = (M - 1) * (M - 2)` iken
    `2 * NC + (M - 2) ≤ 2 * C`. -/
theorem yang33_noncoprime_le_coprime_all (M C NC : Nat) (hM : 2 ≤ M)
    (hC : C = phiSum M - M) (hTot : 2 * (C + NC) = (M - 1) * (M - 2)) :
    2 * NC + (M - 2) ≤ 2 * C := by
  have hlb := phiSum_lower_bound_all M hM
  have hphi_ge_M : M ≤ phiSum M := by
    have h2M : 4 * M ≤ M * M + 2 * M := by
      have : 2 * M ≤ M * M := Nat.mul_le_mul_right M hM
      omega
    omega
  have hprod : (M - 1) * (M - 2) + 3 * M = M * M + 2 := by
    let k := M - 2
    have h1 : M = k + 2 := by omega
    have h2 : M - 1 = k + 1 := by omega
    have hsq : (k + 2) * (k + 2) = k * k + 4 * k + 4 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
    have hlk : (k + 1) * k = k * k + k := by rw [Nat.add_mul, Nat.one_mul]
    change (M - 1) * k + 3 * M = M * M + 2
    rw [h2, h1, hsq, hlk]; omega
  omega


end Erdos272Yang33

namespace Erdos272

/-- Bir aile yıldızlıdır: bütün üyelerde ortak bir öğe var. -/
def IsStarred (A : Finset (Finset ℕ)) : Prop := ∃ x, ∀ S ∈ A, x ∈ S

section L3Helpers

private def phiSum (n : ℕ) : ℕ :=
  (Finset.Icc 1 n).sum Nat.totient

private lemma card_filter_coprime_Icc {b : ℕ} (hb : 1 ≤ b) :
    ((Finset.Icc 1 b).filter (fun a ↦ Nat.Coprime a b)).card = Nat.totient b := by
  rcases eq_or_lt_of_le hb with rfl | hb2
  · decide
  · rw [Nat.totient]
    congr 1
    ext a
    simp only [mem_filter, mem_Icc, mem_range]
    constructor
    · rintro ⟨⟨ha1, hab⟩, hcop⟩
      refine ⟨?_, hcop.symm⟩
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exfalso
        have := hcop.gcd_eq_one
        rw [Nat.gcd_self] at this
        omega
      · exact hlt
    · rintro ⟨hab, hcop⟩
      refine ⟨⟨?_, le_of_lt hab⟩, hcop.symm⟩
      by_contra h0
      have ha0 : a = 0 := by omega
      subst ha0
      have := hcop.gcd_eq_one
      rw [Nat.gcd_zero_right] at this
      omega

private lemma countCoprime_eq_totient {b : ℕ} (hb : 1 ≤ b) :
    Erdos272Yang33.countCoprime b = Nat.totient b := by
  rw [← card_filter_coprime_Icc hb, Erdos272Yang33.countCoprime]
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  have hbij : ((Finset.Icc 1 b).filter (fun a ↦ Nat.Coprime a b)) =
      ((List.range b).filter (fun i ↦ Nat.gcd (i + 1) b == 1)).toFinset.image (fun i ↦ i + 1) := by
    ext a
    simp only [mem_filter, mem_Icc, mem_image, List.mem_toFinset, List.mem_filter, List.mem_range,
      beq_iff_eq, Nat.Coprime]
    constructor
    · rintro ⟨⟨ha1, hab⟩, hcop⟩
      exact ⟨a - 1, ⟨by omega, by rwa [Nat.sub_add_cancel ha1]⟩, Nat.sub_add_cancel ha1⟩
    · rintro ⟨i, ⟨hi, hcop⟩, rfl⟩
      exact ⟨⟨by omega, by omega⟩, hcop⟩
  rw [hbij, card_image_of_injective _ (fun x y h ↦ by omega)]

private lemma phiSum_eq_yang33 (n : ℕ) : phiSum n = Erdos272Yang33.phiSum n := by
  induction n with
  | zero => simp [phiSum, Erdos272Yang33.phiSum]
  | succ n ih =>
    simp only [phiSum, Erdos272Yang33.phiSum]
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    rw [hIcc, sum_insert (by simp only [mem_Icc]; omega), add_comm, ← countCoprime_eq_totient (by omega)]
    exact congrArg (· + Erdos272Yang33.countCoprime (n + 1)) ih

private lemma phiSum_lower_bound {M : ℕ} (hM : 2 ≤ M) : M ^ 2 + 2 * M ≤ 4 * phiSum M := by
  rw [phiSum_eq_yang33, sq]
  exact Erdos272Yang33.phiSum_lower_bound_all M hM
private def IsZAP (A : Finset ℤ) : Prop :=
  ∃ (a : ℤ) (d : ℕ), 0 < d ∧ A = (Finset.range A.card).image (fun (k : ℕ) ↦ a + (k : ℤ) * (d : ℤ))

private def shiftZ (z : ℕ) (S : Finset ℕ) : Finset ℤ :=
  S.image (fun (x : ℕ) ↦ (x : ℤ) - (z : ℤ))

private lemma shiftZ_inj (z : ℕ) : Function.Injective (shiftZ z) := by
  intro S T h
  ext x
  have hmem : (x : ℤ) - (z : ℤ) ∈ shiftZ z S ↔ (x : ℤ) - (z : ℤ) ∈ shiftZ z T := by rw [h]
  simp only [shiftZ, mem_image] at hmem
  constructor
  · intro hx
    obtain ⟨y, hyT, hyx⟩ := hmem.mp ⟨x, hx, rfl⟩
    have : y = x := by omega
    rwa [← this]
  · intro hx
    obtain ⟨y, hyS, hyx⟩ := hmem.mpr ⟨x, hx, rfl⟩
    have : y = x := by omega
    rwa [← this]

private lemma shiftZ_card (z : ℕ) (S : Finset ℕ) : (shiftZ z S).card = S.card := by
  apply card_image_of_injective
  intro x y h; dsimp at h; omega

private lemma shiftZ_inter (z : ℕ) (S T : Finset ℕ) :
    shiftZ z (S ∩ T) = shiftZ z S ∩ shiftZ z T := by
  ext w
  simp only [shiftZ, mem_image, mem_inter]
  constructor
  · rintro ⟨x, ⟨hxS, hxT⟩, rfl⟩
    exact ⟨⟨x, hxS, rfl⟩, ⟨x, hxT, rfl⟩⟩
  · rintro ⟨⟨x, hxS, rfl⟩, ⟨y, hyT, hyx⟩⟩
    have hyx_eq : y = x := by omega
    exact ⟨x, ⟨hxS, hyx_eq ▸ hyT⟩, rfl⟩

private lemma isZAP_shiftZ_of_isAPOfLength {z : ℕ} {S : Finset ℕ}
    (h : ∃ l > 0, (SetLike.coe S).IsAPOfLength l) : IsZAP (shiftZ z S) := by
  obtain ⟨l, hlpos, a, d, hcard, hset⟩ := h
  have hl_eq : l = (S.card : ℕ∞) := by
    rw [← hcard, ENat.card_coe_set_eq, Set.encard_coe_eq_coe_finsetCard]
  have hScard_pos : 0 < S.card := by
    rw [hl_eq] at hlpos
    exact_mod_cast hlpos
  by_cases h1 : S.card = 1
  · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1
    refine ⟨(x : ℤ) - (z : ℤ), 1, zero_lt_one, ?_⟩
    simp [shiftZ]
  · have hdpos : 0 < d := by
      by_contra hd0
      have hd_eq : d = 0 := by omega
      subst hd_eq
      have hsub : S ⊆ {a} := by
        intro x hx
        have hx' : x ∈ (SetLike.coe S : Set ℕ) := hx
        rw [hset] at hx'
        obtain ⟨n, _, rfl⟩ := hx'
        simp
      have := card_le_card hsub
      simp at this
      omega
    refine ⟨(a : ℤ) - (z : ℤ), d, hdpos, ?_⟩
    rw [shiftZ_card]
    ext w
    simp only [shiftZ, mem_image, mem_range]
    constructor
    · rintro ⟨x, hxS, rfl⟩
      have hx' : x ∈ (SetLike.coe S : Set ℕ) := hxS
      rw [hset] at hx'
      obtain ⟨n, hn, rfl⟩ := hx'
      rw [hl_eq] at hn
      have hn' : n < S.card := by exact_mod_cast hn
      refine ⟨n, hn', ?_⟩
      simp only [smul_eq_mul]; push_cast; ring
    · rintro ⟨n, hn, rfl⟩
      refine ⟨a + n * d, ?_, ?_⟩
      · change a + n * d ∈ (SetLike.coe S : Set ℕ)
        rw [hset]
        exact ⟨n, by rw [hl_eq]; exact_mod_cast hn, by simp [smul_eq_mul]⟩
      · push_cast; ring

private def IsBadPair (u v : ℤ) : Prop :=
  u ≠ 0 ∧ v ≠ 0 ∧ u ≠ v ∧ v ≠ -u ∧ v ≠ 2 * u ∧ u ≠ 2 * v

private lemma isBadPair_mul_pos {u v : ℤ} {d : ℕ} (hd : 0 < d) (h : IsBadPair u v) :
    IsBadPair (u * (d : ℤ)) (v * (d : ℤ)) := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6⟩
  have hd0 : (d : ℤ) ≠ 0 := by omega
  have hcancel : ∀ c : ℤ, c * (d : ℤ) = 0 → c = 0 := fun c hc ↦
    (mul_eq_zero.mp hc).resolve_right hd0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro heq; exact h1 (hcancel u heq)
  · intro heq; exact h2 (hcancel v heq)
  · intro heq; exact h3 (by have := hcancel (u - v) (by linarith); omega)
  · intro heq; exact h4 (by have := hcancel (v + u) (by linarith); omega)
  · intro heq; exact h5 (by have := hcancel (v - 2 * u) (by linarith); omega)
  · intro heq; exact h6 (by have := hcancel (u - 2 * v) (by linarith); omega)

private lemma not_isZAP_triple_of_isBadPair {u v : ℤ} (h : IsBadPair u v) :
    ¬ IsZAP ({0, u, v} : Finset ℤ) := by
  rcases h with ⟨hu0, hv0, huv, hneg, h2u, h2v⟩
  rintro ⟨a, d, hdpos, heq⟩
  have hcard : ({0, u, v} : Finset ℤ).card = 3 := by
    rw [card_insert_of_notMem (by simp [hu0.symm, hv0.symm]),
      card_insert_of_notMem (by simp [huv]), card_singleton]
  rw [hcard] at heq
  have hmem : ∀ x ∈ ({0, u, v} : Finset ℤ), x = a ∨ x = a + d ∨ x = a + 2 * d := by
    intro x hx
    rw [heq] at hx
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hx
    rw [mem_range] at hk
    interval_cases k
    · left; simp
    · right; left; simp
    · right; right; simp
  have h0 := hmem 0 (by simp)
  have hu := hmem u (by simp)
  have hv := hmem v (by simp)
  rcases h0 with h0 | h0 | h0 <;> rcases hu with hu | hu | hu <;> rcases hv with hv | hv | hv <;> omega

private lemma exists_badPair_of_card_ge_four {A : Finset ℤ} (h0 : (0 : ℤ) ∈ A) (hcard : 4 ≤ A.card) :
    ∃ u ∈ A, ∃ v ∈ A, IsBadPair u v := by
  have hcard' : 3 ≤ (A.erase 0).card := by
    rw [card_erase_of_mem h0]; omega
  obtain ⟨T, hTsub, hTcard⟩ := exists_subset_card_eq hcard'
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hTcard
  have ha : a ∈ A ∧ a ≠ 0 := by
    have := hTsub (by simp : a ∈ ({a, b, c} : Finset ℤ))
    exact ⟨mem_of_mem_erase this, ne_of_mem_erase this⟩
  have hb : b ∈ A ∧ b ≠ 0 := by
    have := hTsub (by simp : b ∈ ({a, b, c} : Finset ℤ))
    exact ⟨mem_of_mem_erase this, ne_of_mem_erase this⟩
  have hc : c ∈ A ∧ c ≠ 0 := by
    have := hTsub (by simp : c ∈ ({a, b, c} : Finset ℤ))
    exact ⟨mem_of_mem_erase this, ne_of_mem_erase this⟩
  by_contra hnone
  push Not at hnone
  have h1 := hnone a ha.1 b hb.1
  have h2 := hnone b hb.1 c hc.1
  have h3 := hnone a ha.1 c hc.1
  -- Üçlü ilişki üçgensizdir: her biri {-x, 2x, x/2} olamaz
  have hab_r : b = -a ∨ b = 2 * a ∨ a = 2 * b := by
    by_contra h; push Not at h; exact h1 ⟨ha.2, hb.2, hab, h.1, h.2.1, h.2.2⟩
  have hbc_r : c = -b ∨ c = 2 * b ∨ b = 2 * c := by
    by_contra h; push Not at h; exact h2 ⟨hb.2, hc.2, hbc, h.1, h.2.1, h.2.2⟩
  have hac_r : c = -a ∨ c = 2 * a ∨ a = 2 * c := by
    by_contra h; push Not at h; exact h3 ⟨ha.2, hc.2, hac, h.1, h.2.1, h.2.2⟩
  rcases hab_r with rfl | rfl | rfl
  · rcases hbc_r with rfl | rfl | hbc'
    · exact hac (by omega)
    · rcases hac_r with h' | h' | h' <;> omega
    · rcases hac_r with h' | h' | h' <;> omega
  · rcases hbc_r with rfl | rfl | hbc'
    · rcases hac_r with h' | h' | h' <;> omega
    · rcases hac_r with h' | h' | h' <;> omega
    · rcases hac_r with h' | h' | h' <;> omega
  · rcases hbc_r with rfl | rfl | hbc'
    · rcases hac_r with h' | h' | h' <;> omega
    · rcases hac_r with h' | h' | h' <;> omega
    · rcases hac_r with h' | h' | h' <;> omega

/- ### Bölüm 3: Yang Lemma 5.1 ve Teorem 5.2 (Özel Kötü Çift Teoremi) -/

private def SpannedAt (A : Finset ℤ) (u v : ℤ) (δ : ℕ) : Prop :=
  0 < δ ∧ (δ : ℤ) ∣ u ∧ (δ : ℤ) ∣ v ∧
    ∀ k : ℤ, min 0 (min u v) ≤ k * (δ : ℤ) → k * (δ : ℤ) ≤ max 0 (max u v) → k * (δ : ℤ) ∈ A

private lemma spannedAt_of_inter_isZAP {A B : Finset ℤ} {u v : ℤ}
    (h0A : (0 : ℤ) ∈ A) (h0B : (0 : ℤ) ∈ B) (hAP : IsZAP (A ∩ B))
    (huA : u ∈ A) (huB : u ∈ B) (hvA : v ∈ A) (hvB : v ∈ B) :
    ∃ δ, SpannedAt A u v δ := by
  obtain ⟨a, d, hdpos, heq⟩ := hAP
  have h0in : (0 : ℤ) ∈ A ∩ B := mem_inter.mpr ⟨h0A, h0B⟩
  have huin : u ∈ A ∩ B := mem_inter.mpr ⟨huA, huB⟩
  have hvin : v ∈ A ∩ B := mem_inter.mpr ⟨hvA, hvB⟩
  rw [heq] at h0in huin hvin
  obtain ⟨k0, hk0, h0eq⟩ := mem_image.mp h0in
  obtain ⟨ku, hku, hueq⟩ := mem_image.mp huin
  obtain ⟨kv, hkv, hveq⟩ := mem_image.mp hvin
  rw [mem_range] at hk0 hku hkv
  refine ⟨d, hdpos, ?_, ?_, ?_⟩
  · refine ⟨(ku : ℤ) - (k0 : ℤ), ?_⟩; linarith
  · refine ⟨(kv : ℤ) - (k0 : ℤ), ?_⟩; linarith
  · intro k hlo hhi
    have hdZ : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hdpos
    have hlo' : min (k0 : ℤ) (min (ku : ℤ) (kv : ℤ)) ≤ k + (k0 : ℤ) := by
      by_contra hlt
      push Not at hlt
      have h1 : k + (k0 : ℤ) < (k0 : ℤ) := lt_of_lt_of_le hlt (min_le_left _ _)
      have h2 : k + (k0 : ℤ) < (ku : ℤ) := lt_of_lt_of_le hlt (le_trans (min_le_right _ _) (min_le_left _ _))
      have h3 : k + (k0 : ℤ) < (kv : ℤ) := lt_of_lt_of_le hlt (le_trans (min_le_right _ _) (min_le_right _ _))
      have h1' : k * (d : ℤ) < 0 := by nlinarith
      have h2' : k * (d : ℤ) < u := by nlinarith
      have h3' : k * (d : ℤ) < v := by nlinarith
      have : k * (d : ℤ) < min 0 (min u v) := lt_min h1' (lt_min h2' h3')
      omega
    have h0_le : (0 : ℤ) ≤ k + (k0 : ℤ) := by
      have : (0 : ℤ) ≤ min (k0 : ℤ) (min (ku : ℤ) (kv : ℤ)) := by omega
      omega
    have hlt_card : k + (k0 : ℤ) < ((A ∩ B).card : ℤ) := by
      have hmax_le : max (k0 : ℤ) (max (ku : ℤ) (kv : ℤ)) < ((A ∩ B).card : ℤ) := by omega
      have hkd : k * (d : ℤ) ≤ max 0 (max u v) := hhi
      have hk0d : a + (k0 : ℤ) * d = 0 := h0eq
      have hkud : a + (ku : ℤ) * d = u := hueq
      have hkvd : a + (kv : ℤ) * d = v := hveq
      have hle_max : k + (k0 : ℤ) ≤ max (k0 : ℤ) (max (ku : ℤ) (kv : ℤ)) := by
        by_contra hgt
        push Not at hgt
        have h1 : (k0 : ℤ) < k + k0 := lt_of_le_of_lt (le_max_left _ _) hgt
        have h2 : (ku : ℤ) < k + k0 := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hgt
        have h3 : (kv : ℤ) < k + k0 := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hgt
        have h1' : 0 < k * (d : ℤ) := by nlinarith
        have h2' : u < k * (d : ℤ) := by nlinarith
        have h3' : v < k * (d : ℤ) := by nlinarith
        have : max 0 (max u v) < k * (d : ℤ) := by omega
        omega
      omega
    set idx : ℕ := (k + (k0 : ℤ)).toNat
    have hidx_eq : (idx : ℤ) = k + (k0 : ℤ) := Int.toNat_of_nonneg h0_le
    have hidx_lt : idx < (A ∩ B).card := by omega
    have hmemAB : a + (idx : ℤ) * (d : ℤ) ∈ A ∩ B := by
      rw [heq]
      exact mem_image.mpr ⟨idx, mem_range.mpr hidx_lt, rfl⟩
    have hval : a + (idx : ℤ) * (d : ℤ) = k * (d : ℤ) := by rw [hidx_eq]; linarith
    rw [hval] at hmemAB
    exact (mem_inter.mp hmemAB).1

private lemma isZAP_of_all_badPair_spanned {A : Finset ℤ} (h0 : (0 : ℤ) ∈ A) (hcard : 4 ≤ A.card)
    (hspan : ∀ u ∈ A, ∀ v ∈ A, IsBadPair u v → ∃ δ, SpannedAt A u v δ) : IsZAP A := by
  classical
  obtain ⟨u₀, hu₀, v₀, hv₀, hbad₀⟩ := exists_badPair_of_card_ge_four h0 hcard
  obtain ⟨δ_init, hδ_init⟩ := hspan u₀ hu₀ v₀ hv₀ hbad₀
  have hex : ∃ δ : ℕ, ∃ u ∈ A, ∃ v ∈ A, IsBadPair u v ∧ SpannedAt A u v δ :=
    ⟨δ_init, u₀, hu₀, v₀, hv₀, hbad₀, hδ_init⟩
  let δ₀ := Nat.find hex
  have hδ₀_spec := Nat.find_spec hex
  have hδ₀_min : ∀ δ < δ₀, ¬ ∃ u ∈ A, ∃ v ∈ A, IsBadPair u v ∧ SpannedAt A u v δ :=
    fun δ hlt ↦ Nat.find_min hex hlt
  obtain ⟨u₁, hu₁, v₁, hv₁, hbad₁, hδ₀_pos, hdu₁, hdv₁, hfill₁⟩ := hδ₀_spec
  obtain ⟨a₁, ha₁⟩ := hdu₁
  obtain ⟨b₁, hb₁⟩ := hdv₁
  have hδ₀Z : (0 : ℤ) < (δ₀ : ℤ) := by exact_mod_cast hδ₀_pos
  -- a₁ ve b₁'den en az birinin mutlak değeri ≥ 2
  have hge2 : 2 ≤ a₁ ∨ a₁ ≤ -2 ∨ 2 ≤ b₁ ∨ b₁ ≤ -2 := by
    by_contra hlt
    push Not at hlt
    rcases hbad₁ with ⟨hu10, hv10, huv1, hneg1, _, _⟩
    have ha_ne : a₁ ≠ 0 := by intro h; subst h; simp at ha₁; exact hu10 ha₁
    have hb_ne : b₁ ≠ 0 := by intro h; subst h; simp at hb₁; exact hv10 hb₁
    have ha_pm : a₁ = 1 ∨ a₁ = -1 := by omega
    have hb_pm : b₁ = 1 ∨ b₁ = -1 := by omega
    rcases ha_pm with rfl | rfl <;> rcases hb_pm with rfl | rfl <;> simp_all
  -- İşaret s ∈ {1, -1} öyle ki s * δ₀ ∈ A ve 2 * s * δ₀ ∈ A
  have hs_ex : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ s * (δ₀ : ℤ) ∈ A ∧ 2 * s * (δ₀ : ℤ) ∈ A := by
    rcases hge2 with h | h | h | h
    · refine ⟨1, Or.inl rfl, ?_, ?_⟩
      · exact hfill₁ 1 (by nlinarith [min_le_left (0 : ℤ) (min u₁ v₁)])
          (by nlinarith [le_max_left u₁ v₁, le_max_right (0 : ℤ) (max u₁ v₁)])
      · simpa using hfill₁ 2 (by nlinarith [min_le_left (0 : ℤ) (min u₁ v₁)])
          (by nlinarith [le_max_left u₁ v₁, le_max_right (0 : ℤ) (max u₁ v₁)])
    · refine ⟨-1, Or.inr rfl, ?_, ?_⟩
      · exact hfill₁ (-1) (by nlinarith [min_le_left u₁ v₁, min_le_right (0 : ℤ) (min u₁ v₁)])
          (by nlinarith [le_max_left (0 : ℤ) (max u₁ v₁)])
      · simpa using hfill₁ (-2) (by nlinarith [min_le_left u₁ v₁, min_le_right (0 : ℤ) (min u₁ v₁)])
          (by nlinarith [le_max_left (0 : ℤ) (max u₁ v₁)])
    · refine ⟨1, Or.inl rfl, ?_, ?_⟩
      · exact hfill₁ 1 (by nlinarith [min_le_left (0 : ℤ) (min u₁ v₁)])
          (by nlinarith [le_max_right u₁ v₁, le_max_right (0 : ℤ) (max u₁ v₁)])
      · simpa using hfill₁ 2 (by nlinarith [min_le_left (0 : ℤ) (min u₁ v₁)])
          (by nlinarith [le_max_right u₁ v₁, le_max_right (0 : ℤ) (max u₁ v₁)])
    · refine ⟨-1, Or.inr rfl, ?_, ?_⟩
      · exact hfill₁ (-1) (by nlinarith [min_le_right u₁ v₁, min_le_right (0 : ℤ) (min u₁ v₁)])
          (by nlinarith [le_max_left (0 : ℤ) (max u₁ v₁)])
      · simpa using hfill₁ (-2) (by nlinarith [min_le_right u₁ v₁, min_le_right (0 : ℤ) (min u₁ v₁)])
          (by nlinarith [le_max_left (0 : ℤ) (max u₁ v₁)])
  obtain ⟨s, hs_pm, hs_mem, h2s_mem⟩ := hs_ex
  -- Adım 1: ∀ w ∈ A, (δ₀ : ℤ) ∣ w
  have hdvd_all : ∀ w ∈ A, (δ₀ : ℤ) ∣ w := by
    intro w hw
    by_contra hndvd
    have hw0 : w ≠ 0 := by intro h; subst h; exact hndvd (dvd_zero _)
    by_cases hhalf : 2 * w = s * (δ₀ : ℤ)
    · -- Çift {w, 2*s*δ₀} = {w, 4*w} kötüdür ve δ ∣ w => δ ≤ |w| < δ₀
      have hbadw : IsBadPair w (2 * s * (δ₀ : ℤ)) := by
        refine ⟨hw0, ?_, ?_, ?_, ?_, ?_⟩ <;> rcases hs_pm with rfl | rfl <;> omega
      obtain ⟨δ, hδ_sp⟩ := hspan w hw (2 * s * (δ₀ : ℤ)) h2s_mem hbadw
      have hδ_lt : δ < δ₀ := by
        have hdvdw : (δ : ℤ) ∣ w := hδ_sp.2.1
        rcases lt_or_gt_of_ne hw0 with hwneg | hwpos
        · have hle : (δ : ℤ) ≤ -w := Int.le_of_dvd (by omega) (dvd_neg.mpr hdvdw)
          rcases hs_pm with rfl | rfl <;> omega
        · have hle : (δ : ℤ) ≤ w := Int.le_of_dvd hwpos hdvdw
          rcases hs_pm with rfl | rfl <;> omega
      exact hδ₀_min δ hδ_lt ⟨w, hw, 2 * s * (δ₀ : ℤ), h2s_mem, hbadw, hδ_sp⟩
    · -- Çift {s*δ₀, w} kötüdür ve δ ∣ s*δ₀, δ ∣ w => δ < δ₀
      have hbadw : IsBadPair (s * (δ₀ : ℤ)) w := by
        refine ⟨?_, hw0, ?_, ?_, ?_, ?_⟩
        · rcases hs_pm with rfl | rfl <;> omega
        · intro h; exact hndvd (h ▸ ⟨s, by ring⟩)
        · intro h; exact hndvd (h ▸ ⟨-s, by ring⟩)
        · intro h; exact hndvd (h ▸ ⟨2 * s, by ring⟩)
        · exact fun h ↦ hhalf h.symm
      obtain ⟨δ, hδ_sp⟩ := hspan (s * (δ₀ : ℤ)) hs_mem w hw hbadw
      have hδ_dvd_δ₀ : (δ : ℤ) ∣ (δ₀ : ℤ) := by
        have := hδ_sp.2.1
        rcases hs_pm with rfl | rfl
        · simpa using this
        · simpa using this
      have hδ_ne : δ ≠ δ₀ := by
        intro h; subst h; exact hndvd hδ_sp.2.2.1
      have hδ_le : (δ : ℤ) ≤ (δ₀ : ℤ) := Int.le_of_dvd hδ₀Z hδ_dvd_δ₀
      have hδ_lt : δ < δ₀ := by omega
      exact hδ₀_min δ hδ_lt ⟨s * (δ₀ : ℤ), hs_mem, w, hw, hbadw, hδ_sp⟩
  -- Adım 2: A'daki her w için 0 ile w arasındaki tüm δ₀ katları A'dadır
  have hinterval : ∀ w ∈ A, ∀ k : ℤ, min 0 w ≤ k * (δ₀ : ℤ) → k * (δ₀ : ℤ) ≤ max 0 w →
      k * (δ₀ : ℤ) ∈ A := by
    intro w hw k hlo hhi
    obtain ⟨m, hm⟩ := hdvd_all w hw
    -- w = δ₀ * m = m * δ₀
    have hwm : w = m * (δ₀ : ℤ) := by linarith
    by_cases hsmall_m : m = 0 ∨ m = s ∨ m = 2 * s ∨ m = -s
    · rcases hsmall_m with rfl | rfl | rfl | rfl
      · have hk0 : k = 0 := by
          have h1 : 0 ≤ k * (δ₀ : ℤ) := by simpa [hwm] using hlo
          have h2 : k * (δ₀ : ℤ) ≤ 0 := by simpa [hwm] using hhi
          nlinarith
        subst hk0; simpa using h0
      · rcases hs_pm with rfl | rfl
        · have h1 : 0 ≤ k * (δ₀ : ℤ) := by simpa [hwm, min_eq_left (le_of_lt hδ₀Z)] using hlo
          have h2 : k * (δ₀ : ℤ) ≤ (δ₀ : ℤ) := by simpa [hwm, max_eq_right (le_of_lt hδ₀Z)] using hhi
          have hklo : 0 ≤ k := by nlinarith
          have hkhi : k ≤ 1 := by nlinarith
          have : k = 0 ∨ k = 1 := by omega
          rcases this with rfl | rfl
          · simpa using h0
          · simpa using hs_mem
        · have h1 : -(δ₀ : ℤ) ≤ k * (δ₀ : ℤ) := by simpa [hwm, min_eq_right (by omega : -(δ₀ : ℤ) ≤ 0)] using hlo
          have h2 : k * (δ₀ : ℤ) ≤ 0 := by simpa [hwm, max_eq_left (by omega : -(δ₀ : ℤ) ≤ 0)] using hhi
          have hklo : -1 ≤ k := by nlinarith
          have hkhi : k ≤ 0 := by nlinarith
          have : k = 0 ∨ k = -1 := by omega
          rcases this with rfl | rfl
          · simpa using h0
          · simpa using hs_mem
      · rcases hs_pm with rfl | rfl
        · have h1 : 0 ≤ k * (δ₀ : ℤ) := by simpa [hwm, min_eq_left (by omega : (0 : ℤ) ≤ 2 * (δ₀ : ℤ))] using hlo
          have h2 : k * (δ₀ : ℤ) ≤ 2 * (δ₀ : ℤ) := by simpa [hwm, max_eq_right (by omega : (0 : ℤ) ≤ 2 * (δ₀ : ℤ))] using hhi
          have hklo : 0 ≤ k := by nlinarith
          have hkhi : k ≤ 2 := by nlinarith
          have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
          rcases this with rfl | rfl | rfl
          · simpa using h0
          · simpa using hs_mem
          · simpa using h2s_mem
        · have h1 : -2 * (δ₀ : ℤ) ≤ k * (δ₀ : ℤ) := by simpa [hwm, min_eq_right (by omega : -(2 * (δ₀ : ℤ)) ≤ 0)] using hlo
          have h2 : k * (δ₀ : ℤ) ≤ 0 := by simpa [hwm, max_eq_left (by omega : -(2 * (δ₀ : ℤ)) ≤ 0)] using hhi
          have hklo : -2 ≤ k := by nlinarith
          have hkhi : k ≤ 0 := by nlinarith
          have : k = 0 ∨ k = -1 ∨ k = -2 := by omega
          rcases this with rfl | rfl | rfl
          · simpa using h0
          · simpa using hs_mem
          · simpa using h2s_mem
      · rcases hs_pm with rfl | rfl
        · have h1 : -(δ₀ : ℤ) ≤ k * (δ₀ : ℤ) := by simpa [hwm, min_eq_right (by omega : -(δ₀ : ℤ) ≤ 0)] using hlo
          have h2 : k * (δ₀ : ℤ) ≤ 0 := by simpa [hwm, max_eq_left (by omega : -(δ₀ : ℤ) ≤ 0)] using hhi
          have hklo : -1 ≤ k := by nlinarith
          have hkhi : k ≤ 0 := by nlinarith
          have : k = 0 ∨ k = -1 := by omega
          rcases this with rfl | rfl
          · simpa using h0
          · simpa [hwm] using hw
        · have h1 : 0 ≤ k * (δ₀ : ℤ) := by simpa [hwm, min_eq_left (le_of_lt hδ₀Z)] using hlo
          have h2 : k * (δ₀ : ℤ) ≤ (δ₀ : ℤ) := by simpa [hwm, max_eq_right (le_of_lt hδ₀Z)] using hhi
          have hklo : 0 ≤ k := by nlinarith
          have hkhi : k ≤ 1 := by nlinarith
          have : k = 0 ∨ k = 1 := by omega
          rcases this with rfl | rfl
          · simpa using h0
          · simpa [hwm] using hw
    · -- {s*δ₀, w} kötü çifttir; δ ∣ s*δ₀ ve minimallik => δ = δ₀
      have hbadw : IsBadPair (s * (δ₀ : ℤ)) w := by
        push Not at hsmall_m
        rcases hsmall_m with ⟨hm0, hms, hm2s, hmns⟩
        have hcancel : ∀ c : ℤ, c * (δ₀ : ℤ) = 0 → c = 0 := fun c hc ↦ by
          rcases mul_eq_zero.mp hc with h | h
          · exact h
          · omega
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro h; have := hcancel s h; rcases hs_pm with rfl | rfl <;> omega
        · intro h; exact hm0 (hcancel m (by linarith))
        · intro h; exact hms (by have := hcancel (m - s) (by linarith); omega)
        · intro h; exact hmns (by have := hcancel (m + s) (by linarith); omega)
        · intro h; exact hm2s (by have := hcancel (m - 2 * s) (by linarith); omega)
        · intro h; have := hcancel (2 * m - s) (by linarith); rcases hs_pm with rfl | rfl <;> omega
      obtain ⟨δ, hδ_pos, hδ_s, hδ_w, hδ_fill⟩ := hspan (s * (δ₀ : ℤ)) hs_mem w hw hbadw
      have hδ_dvd_δ₀ : (δ : ℤ) ∣ (δ₀ : ℤ) := by
        rcases hs_pm with rfl | rfl <;> simpa using hδ_s
      have hδ_le : δ ≤ δ₀ := by
        have := Int.le_of_dvd hδ₀Z hδ_dvd_δ₀; omega
      have hδ_ge : δ₀ ≤ δ := by
        by_contra hlt
        exact hδ₀_min δ (by omega) ⟨s * (δ₀ : ℤ), hs_mem, w, hw, hbadw,
          ⟨hδ_pos, hδ_s, hδ_w, hδ_fill⟩⟩
      have hδ_eq : δ = δ₀ := by omega
      subst hδ_eq
      exact hδ_fill k (le_trans (by omega) hlo) (le_trans hhi (by omega))
  -- Artık A, [min A, max A] içindeki tüm δ₀ katlarıdır
  have hAne : A.Nonempty := ⟨0, h0⟩
  let lo := A.min' hAne
  let hi := A.max' hAne
  have hlo_mem : lo ∈ A := min'_mem A hAne
  have hhi_mem : hi ∈ A := max'_mem A hAne
  obtain ⟨mlo, hmlo⟩ := hdvd_all lo hlo_mem
  obtain ⟨mhi, hmhi⟩ := hdvd_all hi hhi_mem
  have hlo_le0 : lo ≤ 0 := min'_le A 0 h0
  have h0_lehi : 0 ≤ hi := le_max' A 0 h0
  have hmlo_le : mlo ≤ 0 := by nlinarith
  have hmhi_ge : 0 ≤ mhi := by nlinarith
  have hAeq : A = (Finset.range (mhi - mlo + 1).toNat).image (fun (k : ℕ) ↦ lo + (k : ℤ) * (δ₀ : ℤ)) := by
    ext x
    simp only [mem_image, mem_range]
    constructor
    · intro hx
      obtain ⟨mx, hmx⟩ := hdvd_all x hx
      have hx_lo : lo ≤ x := min'_le A x hx
      have hx_hi : x ≤ hi := le_max' A x hx
      have hmx_lo : mlo ≤ mx := by nlinarith
      have hmx_hi : mx ≤ mhi := by nlinarith
      refine ⟨(mx - mlo).toNat, by omega, ?_⟩
      have : ((mx - mlo).toNat : ℤ) = mx - mlo := Int.toNat_of_nonneg (by omega)
      rw [this]; linarith
    · rintro ⟨k, hk, rfl⟩
      have hk_le : (k : ℤ) ≤ mhi - mlo := by omega
      have hval : lo + (k : ℤ) * (δ₀ : ℤ) = (mlo + (k : ℤ)) * (δ₀ : ℤ) := by linarith
      rw [hval]
      by_cases hneg : mlo + (k : ℤ) ≤ 0
      · refine hinterval lo hlo_mem (mlo + k) ?_ ?_
        · have h1 : lo ≤ (mlo + (k : ℤ)) * (δ₀ : ℤ) := by
            rw [hmlo, mul_comm (δ₀ : ℤ) mlo]; exact mul_le_mul_of_nonneg_right (by omega : mlo ≤ mlo + (k : ℤ)) (le_of_lt hδ₀Z)
          exact le_trans (min_le_right (0 : ℤ) lo) h1
        · have h2 : (mlo + (k : ℤ)) * (δ₀ : ℤ) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg hneg (le_of_lt hδ₀Z)
          exact le_trans h2 (le_max_left (0 : ℤ) lo)
      · refine hinterval hi hhi_mem (mlo + k) ?_ ?_
        · have h1 : 0 ≤ (mlo + (k : ℤ)) * (δ₀ : ℤ) :=
            mul_nonneg (by omega) (le_of_lt hδ₀Z)
          exact le_trans (min_le_left (0 : ℤ) hi) h1
        · have h2 : (mlo + (k : ℤ)) * (δ₀ : ℤ) ≤ hi := by
            rw [hmhi, mul_comm (δ₀ : ℤ) mhi]; exact mul_le_mul_of_nonneg_right (by omega : mlo + (k : ℤ) ≤ mhi) (le_of_lt hδ₀Z)
          exact le_trans h2 (le_max_right (0 : ℤ) hi)
  have hcard_eq : A.card = (mhi - mlo + 1).toNat := by
    rw [hAeq, card_image_of_injective _ (fun k₁ k₂ h ↦ by
      have : ((k₁ : ℤ) - (k₂ : ℤ)) * (δ₀ : ℤ) = 0 := by linarith
      rcases mul_eq_zero.mp this with h1 | h2
      · omega
      · omega), card_range]
  exact ⟨lo, δ₀, hδ₀_pos, by rwa [hcard_eq]⟩

/- ### Bölüm 4: Yang Lemma 3.3 ve Tek-Yönlü Lemma 4.1 -/

private def IsPrimBad (u v : ℤ) : Prop :=
  u < v ∧ IsBadPair u v ∧ Nat.Coprime u.natAbs v.natAbs

private lemma card_interval_family_onesided (S : Finset (ℕ × ℕ)) (P : Finset (ℤ × ℤ))
    (hS3 : ∀ p ∈ S, 3 ≤ p.1 + p.2)
    (h1 : ∀ p ∈ S, p.1 ≤ 1 ∨ p.2 ≤ 1)
    (hcov : ∀ p ∈ S, ∀ u v : ℤ, IsPrimBad u v → -(p.1 : ℤ) ≤ u → v ≤ (p.2 : ℤ) → (u, v) ∈ P) :
    S.card ≤ P.card := by
  let f : ℕ × ℕ → ℤ × ℤ := fun p ↦
    if p.2 = 0 then (-(p.1 : ℤ), -1)
    else if p.2 = 1 then (-(p.1 : ℤ), 1)
    else if p.1 = 0 then (1, (p.2 : ℤ))
    else (-1, (p.2 : ℤ))
  have hf_mem : ∀ p ∈ S, f p ∈ P := by
    intro ⟨l, r⟩ hp
    have h3 := hS3 (l, r) hp
    have hmin := h1 (l, r) hp
    dsimp only [f]
    split_ifs with hr0 hr1 hl0
    · subst hr0
      refine hcov (l, 0) hp (-(l : ℤ)) (-1) ?_ (by omega) (by omega)
      refine ⟨by omega, ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩, ?_⟩
      simp
    · subst hr1
      refine hcov (l, 1) hp (-(l : ℤ)) 1 ?_ (by omega) (by omega)
      refine ⟨by omega, ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩, ?_⟩
      simp
    · subst hl0
      refine hcov (0, r) hp 1 (r : ℤ) ?_ (by omega) (by omega)
      refine ⟨by omega, ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩, ?_⟩
      simp
    · have hl1 : l = 1 := by omega
      subst hl1
      refine hcov (1, r) hp (-1) (r : ℤ) ?_ (by omega) (by omega)
      refine ⟨by omega, ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩, ?_⟩
      simp
  have hf_inj : Set.InjOn f (S : Set (ℕ × ℕ)) := by
    intro ⟨l₁, r₁⟩ hp₁ ⟨l₂, r₂⟩ hp₂ heq
    have h3₁ := hS3 (l₁, r₁) hp₁
    have h3₂ := hS3 (l₂, r₂) hp₂
    have hm₁ := h1 (l₁, r₁) hp₁
    have hm₂ := h1 (l₂, r₂) hp₂
    dsimp only [f] at heq
    split_ifs at heq <;> simp only [Prod.mk.injEq] at heq <;> ext <;> omega
  calc S.card = (S.image f).card := (card_image_of_injOn hf_inj).symm
    _ ≤ P.card := card_le_card (image_subset_iff.mpr hf_mem)

private lemma card_coprime_pairs_two (M : ℕ) (hM : 2 ≤ M) :
    (((Finset.Icc 2 M) ×ˢ (Finset.Icc 2 M)).filter (fun q ↦ q.1 < q.2 ∧ Nat.Coprime q.1 q.2)).card =
      phiSum M - M := by
  classical
  let C := ((Finset.Icc 2 M) ×ˢ (Finset.Icc 2 M)).filter (fun q ↦ q.1 < q.2 ∧ Nat.Coprime q.1 q.2)
  have hfib := Finset.card_eq_sum_card_fiberwise (s := C) (t := Finset.Icc 2 M)
    (f := Prod.snd) (fun q hq ↦ (mem_product.mp (mem_filter.mp hq).1).2)
  rw [hfib]
  have hsum : (Finset.Icc 2 M).sum (fun b ↦ (C.filter (fun q ↦ q.2 = b)).card) =
      (Finset.Icc 2 M).sum (fun b ↦ Nat.totient b - 1) := by
    refine sum_congr rfl fun b hb ↦ ?_
    have hb2 : 2 ≤ b := (mem_Icc.mp hb).1
    have hbM : b ≤ M := (mem_Icc.mp hb).2
    have heq : C.filter (fun q ↦ q.2 = b) =
        (((Finset.Icc 1 b).filter (fun a ↦ Nat.Coprime a b)).erase 1).image (fun a ↦ (a, b)) := by
      ext ⟨a, b'⟩
      simp only [C, mem_filter, mem_product, mem_Icc, mem_image, mem_erase, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨⟨⟨ha2, _⟩, _⟩, hab, hcop⟩, rfl⟩
        exact ⟨a, ⟨by omega, ⟨by omega, by omega⟩, hcop⟩, rfl, rfl⟩
      · rintro ⟨a', ⟨ha1, ⟨ha1', hab⟩, hcop⟩, rfl, rfl⟩
        have hlt : a' < b := by
          rcases eq_or_lt_of_le hab with rfl | hlt
          · exfalso; have := hcop.gcd_eq_one; rw [Nat.gcd_self] at this; omega
          · exact hlt
        exact ⟨⟨⟨⟨by omega, by omega⟩, ⟨hb2, hbM⟩⟩, hlt, hcop⟩, rfl⟩
    rw [heq, card_image_of_injective _ (fun x y h ↦ (Prod.mk.inj h).1)]
    have h1in : 1 ∈ (Finset.Icc 1 b).filter (fun a ↦ Nat.Coprime a b) := by
      simp only [mem_filter, mem_Icc]; exact ⟨⟨le_rfl, by omega⟩, Nat.coprime_one_left b⟩
    rw [card_erase_of_mem h1in, card_filter_coprime_Icc (by omega)]
  rw [hsum]
  have hphi_ge : ∀ b ∈ Finset.Icc 2 M, 1 ≤ Nat.totient b := fun b hb ↦
    Nat.totient_pos.mpr (by have := (mem_Icc.mp hb).1; omega)
  have hadd : (Finset.Icc 2 M).sum (fun b ↦ Nat.totient b - 1) + (M - 1) =
      (Finset.Icc 2 M).sum Nat.totient := by
    have h1 : (Finset.Icc 2 M).sum (fun b ↦ (Nat.totient b - 1) + 1) =
        (Finset.Icc 2 M).sum Nat.totient := sum_congr rfl fun b hb ↦ Nat.sub_add_cancel (hphi_ge b hb)
    rw [sum_add_distrib, sum_const, Nat.card_Icc] at h1
    simpa [smul_eq_mul] using h1
  have hphi_split : phiSum M = 1 + (Finset.Icc 2 M).sum Nat.totient := by
    simp only [phiSum]
    have hIcc : Finset.Icc 1 M = insert 1 (Finset.Icc 2 M) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    rw [hIcc, sum_insert (by simp only [mem_Icc]; omega), Nat.totient_one]
  omega

private lemma card_noncoprime_le_coprime (M : ℕ) (hM : 2 ≤ M) :
    2 * (((Finset.Icc 2 M) ×ˢ (Finset.Icc 2 M)).filter
      (fun q ↦ q.1 < q.2 ∧ ¬ Nat.Coprime q.1 q.2)).card + (M - 2) ≤
    2 * (((Finset.Icc 2 M) ×ˢ (Finset.Icc 2 M)).filter
      (fun q ↦ q.1 < q.2 ∧ Nat.Coprime q.1 q.2)).card := by
  classical
  let All := ((Finset.Icc 2 M) ×ˢ (Finset.Icc 2 M)).filter (fun q ↦ q.1 < q.2)
  let C := All.filter (fun q ↦ Nat.Coprime q.1 q.2)
  let NC := All.filter (fun q ↦ ¬ Nat.Coprime q.1 q.2)
  have hCeq : C = ((Finset.Icc 2 M) ×ˢ (Finset.Icc 2 M)).filter
      (fun q ↦ q.1 < q.2 ∧ Nat.Coprime q.1 q.2) := by
    ext q; simp [C, All, and_assoc]
  have hNCeq : NC = ((Finset.Icc 2 M) ×ˢ (Finset.Icc 2 M)).filter
      (fun q ↦ q.1 < q.2 ∧ ¬ Nat.Coprime q.1 q.2) := by
    ext q; simp [NC, All, and_assoc]
  rw [← hCeq, ← hNCeq]
  have hsplit : C.card + NC.card = All.card := card_filter_add_card_filter_not _
  have hAll : 2 * All.card = (M - 1) * (M - 2) := by
    have hfib := Finset.card_eq_sum_card_fiberwise (s := All) (t := Finset.Icc 2 M)
      (f := Prod.snd) (fun q hq ↦ (mem_product.mp (mem_filter.mp hq).1).2)
    rw [hfib]
    have hsum : (Finset.Icc 2 M).sum (fun b ↦ (All.filter (fun q ↦ q.2 = b)).card) =
        (Finset.Icc 2 M).sum (fun b ↦ b - 2) := by
      refine sum_congr rfl fun b hb ↦ ?_
      have hb2 : 2 ≤ b := (mem_Icc.mp hb).1
      have hbM : b ≤ M := (mem_Icc.mp hb).2
      have heq : All.filter (fun q ↦ q.2 = b) = (Finset.Icc 2 (b - 1)).image (fun a ↦ (a, b)) := by
        ext ⟨a, b'⟩
        simp only [All, mem_filter, mem_product, mem_Icc, mem_image, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨⟨⟨ha2, _⟩, _⟩, hab⟩, rfl⟩; exact ⟨a, ⟨ha2, by omega⟩, rfl, rfl⟩
        · rintro ⟨a', ⟨ha2, hab⟩, rfl, rfl⟩; exact ⟨⟨⟨⟨ha2, by omega⟩, ⟨hb2, hbM⟩⟩, by omega⟩, rfl⟩
      rw [heq, card_image_of_injective _ (fun x y h ↦ (Prod.mk.inj h).1), Nat.card_Icc]
      omega
    rw [hsum]
    have hshift : (Finset.Icc 2 M).sum (fun b ↦ b - 2) = (Finset.range (M - 1)).sum (fun i ↦ i) := by
      refine Finset.sum_bij (fun b _ ↦ b - 2) ?_ ?_ ?_ ?_
      · intro b hb; simp only [mem_Icc, mem_range] at hb ⊢; omega
      · intro a ha b hb h; simp only [mem_Icc] at ha hb; omega
      · intro k hk; simp only [mem_range] at hk; exact ⟨k + 2, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro b _; rfl
    rw [hshift, mul_comm, Finset.sum_range_id_mul_two]
    have : M - 1 - 1 = M - 2 := by omega
    rw [this]
  have hCcard : C.card = phiSum M - M := by rw [hCeq, card_coprime_pairs_two M hM]
  have hlb := phiSum_lower_bound hM
  have hphi_ge_M : M ≤ phiSum M := by nlinarith
  have hM1 : 1 ≤ M := by omega
  zify [hM, hM1, hphi_ge_M] at hlb hCcard hsplit hAll ⊢
  nlinarith

private lemma card_interval_family_general (S : Finset (ℕ × ℕ)) (P : Finset (ℤ × ℤ))
    (hS3 : ∀ p ∈ S, 3 ≤ p.1 + p.2)
    (hcov : ∀ p ∈ S, ∀ u v : ℤ, IsPrimBad u v → -(p.1 : ℤ) ≤ u → v ≤ (p.2 : ℤ) → (u, v) ∈ P) :
    S.card ≤ P.card + 1 := by
  classical
  by_cases h1 : ∀ p ∈ S, p.1 ≤ 1 ∨ p.2 ≤ 1
  · exact le_trans (card_interval_family_onesided S P hS3 h1 hcov) (Nat.le_succ _)
  · push Not at h1
    obtain ⟨⟨l_w, r_w⟩, hwS, hlw2, hrw2⟩ := h1
    have hSne : S.Nonempty := ⟨(l_w, r_w), hwS⟩
    let Λ : ℕ := S.sup Prod.fst
    let R : ℕ := S.sup Prod.snd
    have hΛ2 : 2 ≤ Λ := le_trans (by omega : 2 ≤ l_w) (Finset.le_sup (f := Prod.fst) hwS)
    have hR2 : 2 ≤ R := le_trans (by omega : 2 ≤ r_w) (Finset.le_sup (f := Prod.snd) hwS)
    obtain ⟨pΛ, hpΛS, hpΛeq⟩ := Finset.exists_mem_eq_sup S hSne Prod.fst
    obtain ⟨pR, hpRS, hpReq⟩ := Finset.exists_mem_eq_sup S hSne Prod.snd
    -- S'yi 4 ayrık parçaya böl
    let S_L := S.filter (fun p ↦ p.2 = 0)
    let S_R := S.filter (fun p ↦ p.1 = 0)
    let S_cop := S.filter (fun p ↦ 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ Nat.Coprime p.1 p.2)
    let S_bad := S.filter (fun p ↦ 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ ¬ Nat.Coprime p.1 p.2)
    have hS_sub : S ⊆ S_L ∪ S_R ∪ S_cop ∪ S_bad := by
      intro ⟨l, r⟩ hp
      have h3 := hS3 (l, r) hp
      simp only [S_L, S_R, S_cop, S_bad, mem_union, mem_filter]
      by_cases hr0 : r = 0
      · left; left; left; exact ⟨hp, hr0⟩
      · by_cases hl0 : l = 0
        · left; left; right; exact ⟨hp, hl0⟩
        · by_cases hcop : Nat.Coprime l r
          · left; right; exact ⟨hp, by omega, by omega, hcop⟩
          · right; exact ⟨hp, by omega, by omega, hcop⟩
    have hS_le : S.card ≤ S_L.card + S_R.card + S_cop.card + S_bad.card := by
      calc S.card ≤ (S_L ∪ S_R ∪ S_cop ∪ S_bad).card := card_le_card hS_sub
        _ ≤ (S_L ∪ S_R ∪ S_cop).card + S_bad.card := card_union_le _ _
        _ ≤ (S_L ∪ S_R).card + S_cop.card + S_bad.card := by linarith [card_union_le (S_L ∪ S_R) S_cop]
        _ ≤ S_L.card + S_R.card + S_cop.card + S_bad.card := by linarith [card_union_le S_L S_R]
    -- P içinde 5 ayrık çift kümesi tanımla
    let P_L1 := (Finset.Icc 3 Λ).image (fun (a : ℕ) ↦ (-(a : ℤ), (-1 : ℤ)))
    let P_L2 := (((Finset.Icc 2 Λ) ×ˢ (Finset.Icc 2 Λ)).filter
      (fun q ↦ q.1 < q.2 ∧ Nat.Coprime q.1 q.2)).image (fun q ↦ (-(q.2 : ℤ), -(q.1 : ℤ)))
    let P_R1 := (Finset.Icc 3 R).image (fun (b : ℕ) ↦ ((1 : ℤ), (b : ℤ)))
    let P_R2 := (((Finset.Icc 2 R) ×ˢ (Finset.Icc 2 R)).filter
      (fun q ↦ q.1 < q.2 ∧ Nat.Coprime q.1 q.2)).image (fun q ↦ ((q.1 : ℤ), (q.2 : ℤ)))
    let P_mix := S_cop.image (fun p ↦ (-(p.1 : ℤ), (p.2 : ℤ)))
    have hPL1_sub : P_L1 ⊆ P := by
      intro x hx; obtain ⟨a, ha, rfl⟩ := mem_image.mp hx; simp only [mem_Icc] at ha
      refine hcov pΛ hpΛS (-(a : ℤ)) (-1) ?_ (by omega) (by omega)
      refine ⟨by omega, ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩, by simp⟩
    have hPL2_sub : P_L2 ⊆ P := by
      intro x hx; obtain ⟨⟨a', a⟩, hq, rfl⟩ := mem_image.mp hx
      simp only [mem_filter, mem_product, mem_Icc] at hq
      refine hcov pΛ hpΛS (-(a : ℤ)) (-(a' : ℤ)) ?_ (by omega) (by omega)
      refine ⟨by omega, ⟨by omega, by omega, by omega, by omega, ?_, ?_⟩, ?_⟩
      · omega
      · intro h2
        have ha2 : a = 2 * a' := by omega
        rw [ha2] at hq
        have : a' ∣ Nat.gcd a' (2 * a') := Nat.dvd_gcd dvd_rfl (dvd_mul_left a' 2)
        rw [hq.2.2.gcd_eq_one] at this; have := Nat.le_of_dvd one_pos this; omega
      · simpa [Int.natAbs_neg] using hq.2.2.symm
    have hPR1_sub : P_R1 ⊆ P := by
      intro x hx; obtain ⟨b, hb, rfl⟩ := mem_image.mp hx; simp only [mem_Icc] at hb
      refine hcov pR hpRS 1 (b : ℤ) ?_ (by omega) (by omega)
      refine ⟨by omega, ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩, by simp⟩
    have hPR2_sub : P_R2 ⊆ P := by
      intro x hx; obtain ⟨⟨b', b⟩, hq, rfl⟩ := mem_image.mp hx
      simp only [mem_filter, mem_product, mem_Icc] at hq
      refine hcov pR hpRS (b' : ℤ) (b : ℤ) ?_ (by omega) (by omega)
      refine ⟨by omega, ⟨by omega, by omega, by omega, by omega, ?_, ?_⟩, ?_⟩
      · intro h2
        have hb2 : b = 2 * b' := by omega
        rw [hb2] at hq
        have : b' ∣ Nat.gcd b' (2 * b') := Nat.dvd_gcd dvd_rfl (dvd_mul_left b' 2)
        rw [hq.2.2.gcd_eq_one] at this; have := Nat.le_of_dvd one_pos this; omega
      · omega
      · simpa using hq.2.2
    have hPmix_sub : P_mix ⊆ P := by
      intro x hx; obtain ⟨⟨l, r⟩, hp, rfl⟩ := mem_image.mp hx
      simp only [S_cop, mem_filter] at hp
      have h3 := hS3 (l, r) hp.1
      refine hcov (l, r) hp.1 (-(l : ℤ)) (r : ℤ) ?_ (by omega) (by omega)
      refine ⟨by omega, ⟨by omega, by omega, by omega, ?_, by omega, by omega⟩, ?_⟩
      · intro hneg
        have hlr : l = r := by omega
        subst hlr
        have := hp.2.2.2.gcd_eq_one; rw [Nat.gcd_self] at this
        omega
      · simpa [Int.natAbs_neg] using hp.2.2.2
    -- 5 kümenin ikili ayrıklığı
    have hdisj_L : Disjoint P_L1 P_L2 := by
      rw [disjoint_left]; intro x hx1 hx2
      obtain ⟨_, _, rfl⟩ := mem_image.mp hx1
      obtain ⟨⟨a', _⟩, hq, heq⟩ := mem_image.mp hx2
      simp only [mem_filter, mem_product, mem_Icc] at hq
      simp only [Prod.mk.injEq] at heq; omega
    have hdisj_R : Disjoint P_R1 P_R2 := by
      rw [disjoint_left]; intro x hx1 hx2
      obtain ⟨_, _, rfl⟩ := mem_image.mp hx1
      obtain ⟨⟨b', _⟩, hq, heq⟩ := mem_image.mp hx2
      simp only [mem_filter, mem_product, mem_Icc] at hq
      simp only [Prod.mk.injEq] at heq; omega
    have hdisj_LR : Disjoint (P_L1 ∪ P_L2) (P_R1 ∪ P_R2) := by
      rw [disjoint_left]; intro x hx1 hx2
      have hneg : x.2 < 0 := by
        rcases mem_union.mp hx1 with h | h
        · obtain ⟨_, _, rfl⟩ := mem_image.mp h; omega
        · obtain ⟨⟨a', _⟩, hq, rfl⟩ := mem_image.mp h
          simp only [mem_filter, mem_product, mem_Icc] at hq; omega
      have hpos : 0 < x.2 := by
        rcases mem_union.mp hx2 with h | h
        · obtain ⟨b, hb, rfl⟩ := mem_image.mp h; simp only [mem_Icc] at hb; omega
        · obtain ⟨⟨_, b⟩, hq, rfl⟩ := mem_image.mp h
          simp only [mem_filter, mem_product, mem_Icc] at hq; omega
      omega
    have hdisj_mix : Disjoint ((P_L1 ∪ P_L2) ∪ (P_R1 ∪ P_R2)) P_mix := by
      rw [disjoint_left]; intro x hx1 hx2
      obtain ⟨⟨l, r⟩, hp, rfl⟩ := mem_image.mp hx2
      simp only [S_cop, mem_filter] at hp
      rcases mem_union.mp hx1 with hL | hR
      · rcases mem_union.mp hL with h | h
        · obtain ⟨_, _, heq⟩ := mem_image.mp h; simp only [Prod.mk.injEq] at heq; omega
        · obtain ⟨⟨a', _⟩, hq, heq⟩ := mem_image.mp h
          simp only [mem_filter, mem_product, mem_Icc] at hq
          simp only [Prod.mk.injEq] at heq; omega
      · rcases mem_union.mp hR with h | h
        · obtain ⟨_, _, heq⟩ := mem_image.mp h; simp only [Prod.mk.injEq] at heq; omega
        · obtain ⟨⟨b', _⟩, hq, heq⟩ := mem_image.mp h
          simp only [mem_filter, mem_product, mem_Icc] at hq
          simp only [Prod.mk.injEq] at heq; omega
    have hP_ge : P_L1.card + P_L2.card + P_R1.card + P_R2.card + P_mix.card ≤ P.card := by
      have hsub : ((P_L1 ∪ P_L2) ∪ (P_R1 ∪ P_R2)) ∪ P_mix ⊆ P :=
        union_subset (union_subset (union_subset hPL1_sub hPL2_sub) (union_subset hPR1_sub hPR2_sub)) hPmix_sub
      calc P_L1.card + P_L2.card + P_R1.card + P_R2.card + P_mix.card
          = (((P_L1 ∪ P_L2) ∪ (P_R1 ∪ P_R2)) ∪ P_mix).card := by
            rw [card_union_of_disjoint hdisj_mix, card_union_of_disjoint hdisj_LR,
              card_union_of_disjoint hdisj_L, card_union_of_disjoint hdisj_R]; ring
        _ ≤ P.card := card_le_card hsub
    -- S_L, S_R, S_cop sayımları
    have hSL_le : S_L.card ≤ P_L1.card := by
      have hsub : S_L.image Prod.fst ⊆ Finset.Icc 3 Λ := by
        intro l hl; obtain ⟨p, hp, rfl⟩ := mem_image.mp hl
        simp only [S_L, mem_filter] at hp
        have h3 := hS3 p hp.1
        exact mem_Icc.mpr ⟨by omega, Finset.le_sup (f := Prod.fst) hp.1⟩
      have hinj : Set.InjOn Prod.fst (S_L : Set (ℕ × ℕ)) := by
        intro p₁ hp₁ p₂ hp₂ h
        simp only [mem_coe, S_L, mem_filter] at hp₁ hp₂
        exact Prod.ext h (hp₁.2.trans hp₂.2.symm)
      rw [← card_image_of_injOn hinj]
      calc (S_L.image Prod.fst).card ≤ (Finset.Icc 3 Λ).card := card_le_card hsub
        _ = P_L1.card := (card_image_of_injective _ (fun a b h ↦ by simp at h; omega)).symm
    have hSR_le : S_R.card ≤ P_R1.card := by
      have hsub : S_R.image Prod.snd ⊆ Finset.Icc 3 R := by
        intro r hr; obtain ⟨p, hp, rfl⟩ := mem_image.mp hr
        simp only [S_R, mem_filter] at hp
        have h3 := hS3 p hp.1
        exact mem_Icc.mpr ⟨by omega, Finset.le_sup (f := Prod.snd) hp.1⟩
      have hinj : Set.InjOn Prod.snd (S_R : Set (ℕ × ℕ)) := by
        intro p₁ hp₁ p₂ hp₂ h
        simp only [mem_coe, S_R, mem_filter] at hp₁ hp₂
        exact Prod.ext (hp₁.2.trans hp₂.2.symm) h
      rw [← card_image_of_injOn hinj]
      calc (S_R.image Prod.snd).card ≤ (Finset.Icc 3 R).card := card_le_card hsub
        _ = P_R1.card := (card_image_of_injective _ (fun a b h ↦ by simp at h; omega)).symm
    have hScop_eq : S_cop.card = P_mix.card :=
      (card_image_of_injective _ (fun p₁ p₂ h ↦ by simp only [Prod.mk.injEq] at h; ext <;> omega)).symm
    -- S_bad sayımı: NC(Λ) + NC(R) + (min Λ R - 1)
    let NC_L := ((Finset.Icc 2 Λ) ×ˢ (Finset.Icc 2 Λ)).filter (fun q ↦ q.1 < q.2 ∧ ¬ Nat.Coprime q.1 q.2)
    let NC_R := ((Finset.Icc 2 R) ×ˢ (Finset.Icc 2 R)).filter (fun q ↦ q.1 < q.2 ∧ ¬ Nat.Coprime q.1 q.2)
    let Diag := Finset.Icc 2 (min Λ R)
    have hSbad_le : S_bad.card ≤ NC_L.card + NC_R.card + Diag.card := by
      let B_lt := S_bad.filter (fun p ↦ p.1 < p.2)
      let B_gt := S_bad.filter (fun p ↦ p.2 < p.1)
      let B_eq := S_bad.filter (fun p ↦ p.1 = p.2)
      have hsub : S_bad ⊆ B_lt ∪ B_gt ∪ B_eq := by
        intro p hp; simp only [B_lt, B_gt, B_eq, mem_union, mem_filter]
        rcases lt_trichotomy p.1 p.2 with h | h | h
        · left; left; exact ⟨hp, h⟩
        · right; exact ⟨hp, h⟩
        · left; right; exact ⟨hp, h⟩
      have h2ge : ∀ p ∈ S_bad, 2 ≤ p.1 ∧ 2 ≤ p.2 ∧ p.1 ≤ Λ ∧ p.2 ≤ R := by
        intro ⟨l, r⟩ hp
        simp only [S_bad, mem_filter] at hp
        have hl2 : 2 ≤ l := by
          by_contra h
          have hl1 : l = 1 := by omega
          rw [hl1] at hp
          exact hp.2.2.2 (Nat.coprime_one_left r)
        have hr2 : 2 ≤ r := by
          by_contra h
          have hr1 : r = 1 := by omega
          rw [hr1] at hp
          exact hp.2.2.2 (Nat.coprime_one_right l)
        exact ⟨hl2, hr2, Finset.le_sup (f := Prod.fst) hp.1, Finset.le_sup (f := Prod.snd) hp.1⟩
      have hlt_le : B_lt.card ≤ NC_R.card := by
        refine card_le_card fun p hp ↦ ?_
        simp only [B_lt, NC_R, mem_filter, mem_product, mem_Icc] at hp ⊢
        have hg := h2ge p hp.1
        have hnc := (mem_filter.mp hp.1).2.2.2
        exact ⟨⟨⟨hg.1, by omega⟩, ⟨hg.2.1, hg.2.2.2⟩⟩, hp.2, hnc⟩
      have hgt_le : B_gt.card ≤ NC_L.card := by
        have hsub' : B_gt.image Prod.swap ⊆ NC_L := by
          intro q hq; obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
          simp only [B_gt, NC_L, mem_filter, mem_product, mem_Icc, Prod.swap] at hp ⊢
          have hg := h2ge p hp.1
          have hnc := (mem_filter.mp hp.1).2.2.2
          exact ⟨⟨⟨hg.2.1, by omega⟩, ⟨hg.1, hg.2.2.1⟩⟩, hp.2, fun hc ↦ hnc hc.symm⟩
        rw [← card_image_of_injective B_gt Prod.swap_injective]
        exact card_le_card hsub'
      have heq_le : B_eq.card ≤ Diag.card := by
        have hsub' : B_eq.image Prod.fst ⊆ Diag := by
          intro k hk; obtain ⟨p, hp, rfl⟩ := mem_image.mp hk
          simp only [B_eq, Diag, mem_filter, mem_Icc] at hp ⊢
          have hg := h2ge p hp.1
          exact ⟨hg.1, le_min hg.2.2.1 (by omega)⟩
        have hinj : Set.InjOn Prod.fst (B_eq : Set (ℕ × ℕ)) := by
          intro p₁ hp₁ p₂ hp₂ h
          simp only [mem_coe, B_eq, mem_filter] at hp₁ hp₂
          exact Prod.ext h (by rw [← hp₁.2, ← hp₂.2, h])
        rw [← card_image_of_injOn hinj]
        exact card_le_card hsub'
      calc S_bad.card ≤ (B_lt ∪ B_gt ∪ B_eq).card := card_le_card hsub
        _ ≤ B_lt.card + B_gt.card + B_eq.card := by
            linarith [card_union_le (B_lt ∪ B_gt) B_eq, card_union_le B_lt B_gt]
        _ ≤ NC_L.card + NC_R.card + Diag.card := by omega
    have hPL2_card : P_L2.card = (((Finset.Icc 2 Λ) ×ˢ (Finset.Icc 2 Λ)).filter
        (fun q ↦ q.1 < q.2 ∧ Nat.Coprime q.1 q.2)).card :=
      card_image_of_injective _ (fun q₁ q₂ h ↦ by simp only [Prod.mk.injEq] at h; ext <;> omega)
    have hPR2_card : P_R2.card = (((Finset.Icc 2 R) ×ˢ (Finset.Icc 2 R)).filter
        (fun q ↦ q.1 < q.2 ∧ Nat.Coprime q.1 q.2)).card :=
      card_image_of_injective _ (fun q₁ q₂ h ↦ by simp only [Prod.mk.injEq] at h; ext <;> omega)
    have hDiag_card : Diag.card = min Λ R - 1 := by
      simp only [Diag, Nat.card_Icc]; omega
    have hncL := card_noncoprime_le_coprime Λ hΛ2
    have hncR := card_noncoprime_le_coprime R hR2
    change 2 * NC_L.card + (Λ - 2) ≤ 2 * _ at hncL
    change 2 * NC_R.card + (R - 2) ≤ 2 * _ at hncR
    rw [← hPL2_card] at hncL
    rw [← hPR2_card] at hncR
    omega

/- ### Bölüm 5: Adım 4 (Çift-Yönlü Geniş AP Sayısı g ≤ c) -/

private lemma card_inter_Wd_le_two {R : Finset ℤ} {d : ℕ} (hd : 0 < d)
    (hAP : IsZAP R) (h0notR : (0 : ℤ) ∉ R) (hdvd : ∀ x ∈ R, (d : ℤ) ∣ x) :
    (R ∩ ({-2 * (d : ℤ), -(d : ℤ), (d : ℤ), 2 * (d : ℤ)} : Finset ℤ)).card ≤ 2 := by
  classical
  by_contra hgt
  have h3 : 3 ≤ (R ∩ ({-2 * (d : ℤ), -(d : ℤ), (d : ℤ), 2 * (d : ℤ)} : Finset ℤ)).card := by omega
  obtain ⟨T, hTsub, hTcard⟩ := exists_subset_card_eq h3
  obtain ⟨x₁, x₂, x₃, h12, h13, h23, rfl⟩ := Finset.card_eq_three.mp hTcard
  have hx₁ : x₁ ∈ R ∧ x₁ ∈ ({-2 * (d : ℤ), -(d : ℤ), (d : ℤ), 2 * (d : ℤ)} : Finset ℤ) :=
    mem_inter.mp (hTsub (by simp))
  have hx₂ : x₂ ∈ R ∧ x₂ ∈ ({-2 * (d : ℤ), -(d : ℤ), (d : ℤ), 2 * (d : ℤ)} : Finset ℤ) :=
    mem_inter.mp (hTsub (by simp))
  have hx₃ : x₃ ∈ R ∧ x₃ ∈ ({-2 * (d : ℤ), -(d : ℤ), (d : ℤ), 2 * (d : ℤ)} : Finset ℤ) :=
    mem_inter.mp (hTsub (by simp))
  obtain ⟨a, δ, hδpos, hReq⟩ := hAP
  have hRcard : 3 ≤ R.card := by
    have := card_le_card (subset_trans hTsub inter_subset_left)
    rw [hTcard] at this; exact this
  -- δ, d'nin katıdır (R'de ardışık iki öğe d'nin katıdır)
  have h0inR : a ∈ R := by
    rw [hReq]; exact mem_image.mpr ⟨0, mem_range.mpr (by omega), by simp⟩
  have h1inR : a + (δ : ℤ) ∈ R := by
    rw [hReq]; exact mem_image.mpr ⟨1, mem_range.mpr (by omega), by simp⟩
  have hd_dvd_δ : (d : ℤ) ∣ (δ : ℤ) := by
    have hsub := dvd_sub (hdvd _ h1inR) (hdvd _ h0inR)
    simpa using hsub
  obtain ⟨k, hk⟩ := hd_dvd_δ
  have hkpos : 0 < k := by nlinarith
  -- R'deki herhangi iki öğenin farkı k*d'nin katıdır, ve zıt işaretli iki öğe varsa k onların katsayılarını bölmez
  have hdiff : ∀ u ∈ R, ∀ v ∈ R, (δ : ℤ) ∣ (v - u) := by
    intro u hu v hv
    rw [hReq] at hu hv
    obtain ⟨iu, _, rfl⟩ := mem_image.mp hu
    obtain ⟨iv, _, rfl⟩ := mem_image.mp hv
    exact ⟨(iv : ℤ) - (iu : ℤ), by ring⟩
  have hno0 : ∀ u ∈ R, ∀ v ∈ R, u < 0 → 0 < v → ¬ ((δ : ℤ) ∣ u) := by
    intro u hu v hv hu0 hv0 hdvd_u
    rw [hReq] at hu hv
    obtain ⟨iu, hiu, rfl⟩ := mem_image.mp hu
    obtain ⟨iv, hiv, rfl⟩ := mem_image.mp hv
    rw [mem_range] at hiu hiv
    obtain ⟨t, ht⟩ := hdvd_u
    have ht_neg : t < 0 := by nlinarith
    have hidx_lt : (iu : ℤ) - t < (iv : ℤ) := by nlinarith
    have h0mem : a + (((iu : ℤ) - t).toNat : ℤ) * (δ : ℤ) ∈ R := by
      rw [hReq]
      refine mem_image.mpr ⟨((iu : ℤ) - t).toNat, mem_range.mpr (by omega), rfl⟩
    have hval : a + (((iu : ℤ) - t).toNat : ℤ) * (δ : ℤ) = 0 := by
      have : (((iu : ℤ) - t).toNat : ℤ) = (iu : ℤ) - t := Int.toNat_of_nonneg (by omega)
      rw [this]; linarith
    rw [hval] at h0mem
    exact h0notR h0mem
  -- x₁, x₂, x₃'ün W_d'deki 4 elemandan 3'ü olması durumunda k için çelişki
  have hmem_W : ∀ x ∈ ({-2 * (d : ℤ), -(d : ℤ), (d : ℤ), 2 * (d : ℤ)} : Finset ℤ),
      ∃ c : ℤ, (c = -2 ∨ c = -1 ∨ c = 1 ∨ c = 2) ∧ x = c * (d : ℤ) := by
    intro x hx; simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨-2, Or.inl rfl, by ring⟩
    · exact ⟨-1, Or.inr (Or.inl rfl), by ring⟩
    · exact ⟨1, Or.inr (Or.inr (Or.inl rfl)), by ring⟩
    · exact ⟨2, Or.inr (Or.inr (Or.inr rfl)), by ring⟩
  obtain ⟨c₁, hc₁, rfl⟩ := hmem_W x₁ hx₁.2
  obtain ⟨c₂, hc₂, rfl⟩ := hmem_W x₂ hx₂.2
  obtain ⟨c₃, hc₃, rfl⟩ := hmem_W x₃ hx₃.2
  have hdZ : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hd
  have hk_dvd : ∀ ci cj : ℤ, ci * (d : ℤ) ∈ R → cj * (d : ℤ) ∈ R → k ∣ (cj - ci) := by
    intro ci cj hci hcj
    obtain ⟨q, hq⟩ := hdiff _ hci _ hcj
    refine ⟨q, ?_⟩
    have h0 : (cj - ci - k * q) * (d : ℤ) = 0 := by
      calc (cj - ci - k * q) * (d : ℤ) = cj * (d : ℤ) - ci * (d : ℤ) - ((d : ℤ) * k) * q := by ring
        _ = cj * (d : ℤ) - ci * (d : ℤ) - (δ : ℤ) * q := by rw [← hk]
        _ = 0 := by linarith
    rcases mul_eq_zero.mp h0 with h | h <;> linarith
  have hk_ndvd : ∀ ci cj : ℤ, ci * (d : ℤ) ∈ R → cj * (d : ℤ) ∈ R → ci < 0 → 0 < cj → ¬ (k ∣ ci) := by
    intro ci cj hci hcj hneg hpos hdvd_c
    apply hno0 (ci * d) hci (cj * d) hcj (mul_neg_of_neg_of_pos hneg hdZ) (mul_pos hpos hdZ)
    obtain ⟨q, hq⟩ := hdvd_c
    refine ⟨q, ?_⟩
    calc ci * (d : ℤ) = (k * q) * (d : ℤ) := by rw [hq]
      _ = ((d : ℤ) * k) * q := by ring
      _ = (δ : ℤ) * q := by rw [← hk]
  have h12' : c₁ ≠ c₂ := fun h ↦ h12 (by rw [h])
  have h13' : c₁ ≠ c₃ := fun h ↦ h13 (by rw [h])
  have h23' : c₂ ≠ c₃ := fun h ↦ h23 (by rw [h])
  have hC_card : ({c₁, c₂, c₃} : Finset ℤ).card = 3 := by
    rw [card_insert_of_notMem (by simp [h12', h13']), card_insert_of_notMem (by simp [h23']), card_singleton]
  have hC_sub : ({c₁, c₂, c₃} : Finset ℤ) ⊆ {-2, -1, 1, 2} := by
    intro v hv; simp only [mem_insert, mem_singleton] at hv ⊢
    rcases hv with rfl | rfl | rfl <;> assumption
  have hC_R : ∀ v ∈ ({c₁, c₂, c₃} : Finset ℤ), v * (d : ℤ) ∈ R := by
    intro v hv; simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact hx₁.1
    · exact hx₂.1
    · exact hx₃.1
  have hk1_of_dvd1 : k ∣ 1 → k = 1 := fun hd1 ↦
    le_antisymm (Int.le_of_dvd one_pos hd1) (by omega)
  by_cases hm2 : (-2 : ℤ) ∈ ({c₁, c₂, c₃} : Finset ℤ)
  · by_cases hm1 : (-1 : ℤ) ∈ ({c₁, c₂, c₃} : Finset ℤ)
    · have hk1 : k = 1 := hk1_of_dvd1 (by simpa using hk_dvd (-2) (-1) (hC_R _ hm2) (hC_R _ hm1))
      by_cases hp1 : (1 : ℤ) ∈ ({c₁, c₂, c₃} : Finset ℤ)
      · exact hk_ndvd (-1) 1 (hC_R _ hm1) (hC_R _ hp1) (by omega) (by omega) (by rw [hk1]; exact one_dvd _)
      · by_cases hp2 : (2 : ℤ) ∈ ({c₁, c₂, c₃} : Finset ℤ)
        · exact hk_ndvd (-1) 2 (hC_R _ hm1) (hC_R _ hp2) (by omega) (by omega) (by rw [hk1]; exact one_dvd _)
        · have hle : ({c₁, c₂, c₃} : Finset ℤ) ⊆ {-2, -1} := by
            intro v hv; have := hC_sub hv; simp only [mem_insert, mem_singleton] at this ⊢
            rcases this with rfl | rfl | rfl | rfl
            · left; rfl
            · right; rfl
            · exact (hp1 hv).elim
            · exact (hp2 hv).elim
          have hle' := card_le_card hle
          have h2c : ({-2, -1} : Finset ℤ).card ≤ 2 := card_le_two
          omega
    · have hle : ({c₁, c₂, c₃} : Finset ℤ) ⊆ {-2, 1, 2} := by
        intro v hv; have := hC_sub hv; simp only [mem_insert, mem_singleton] at this ⊢
        rcases this with rfl | rfl | rfl | rfl
        · left; rfl
        · exact (hm1 hv).elim
        · right; left; rfl
        · right; right; rfl
      have h3c : ({-2, 1, 2} : Finset ℤ).card = 3 := by decide
      have heq : ({c₁, c₂, c₃} : Finset ℤ) = {-2, 1, 2} := eq_of_subset_of_card_le hle (by omega)
      have hp1 : (1 : ℤ) ∈ ({c₁, c₂, c₃} : Finset ℤ) := by rw [heq]; simp
      have hp2 : (2 : ℤ) ∈ ({c₁, c₂, c₃} : Finset ℤ) := by rw [heq]; simp
      have hk1 : k = 1 := hk1_of_dvd1 (by simpa using hk_dvd 1 2 (hC_R _ hp1) (hC_R _ hp2))
      exact hk_ndvd (-2) 1 (hC_R _ hm2) (hC_R _ hp1) (by omega) (by omega) (by rw [hk1]; exact one_dvd _)
  · have hle : ({c₁, c₂, c₃} : Finset ℤ) ⊆ {-1, 1, 2} := by
      intro v hv; have := hC_sub hv; simp only [mem_insert, mem_singleton] at this ⊢
      rcases this with rfl | rfl | rfl | rfl
      · exact (hm2 hv).elim
      · left; rfl
      · right; left; rfl
      · right; right; rfl
    have h3c : ({-1, 1, 2} : Finset ℤ).card = 3 := by decide
    have heq : ({c₁, c₂, c₃} : Finset ℤ) = {-1, 1, 2} := eq_of_subset_of_card_le hle (by omega)
    have hm1 : (-1 : ℤ) ∈ ({c₁, c₂, c₃} : Finset ℤ) := by rw [heq]; simp
    have hp1 : (1 : ℤ) ∈ ({c₁, c₂, c₃} : Finset ℤ) := by rw [heq]; simp
    have hp2 : (2 : ℤ) ∈ ({c₁, c₂, c₃} : Finset ℤ) := by rw [heq]; simp
    have hk1 : k = 1 := hk1_of_dvd1 (by simpa using hk_dvd 1 2 (hC_R _ hp1) (hC_R _ hp2))
    exact hk_ndvd (-1) 1 (hC_R _ hm1) (hC_R _ hp1) (by omega) (by omega) (by rw [hk1]; exact one_dvd _)

/- ### Bölüm 6: Ana Derece Teoreminin Birleştirilmesi (Adım 1-5) -/

private lemma isZAP_step_unique {A : Finset ℤ} {a₁ a₂ : ℤ} {d₁ d₂ : ℕ}
    (hcard : 2 ≤ A.card) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (heq₁ : A = (Finset.range A.card).image (fun (k : ℕ) ↦ a₁ + (k : ℤ) * (d₁ : ℤ)))
    (heq₂ : A = (Finset.range A.card).image (fun (k : ℕ) ↦ a₂ + (k : ℤ) * (d₂ : ℤ))) :
    a₁ = a₂ ∧ d₁ = d₂ := by
  have hmin1 : ∀ x ∈ A, a₁ ≤ x := by
    intro x hx; rw [heq₁] at hx; obtain ⟨k, _, rfl⟩ := mem_image.mp hx; nlinarith
  have hmin2 : ∀ x ∈ A, a₂ ≤ x := by
    intro x hx; rw [heq₂] at hx; obtain ⟨k, _, rfl⟩ := mem_image.mp hx; nlinarith
  have ha1_mem : a₁ ∈ A := by rw [heq₁]; exact mem_image.mpr ⟨0, mem_range.mpr (by omega), by simp⟩
  have ha2_mem : a₂ ∈ A := by rw [heq₂]; exact mem_image.mpr ⟨0, mem_range.mpr (by omega), by simp⟩
  have ha_eq : a₁ = a₂ := le_antisymm (hmin1 a₂ ha2_mem) (hmin2 a₁ ha1_mem)
  subst ha_eq
  have h1_mem1 : a₁ + (d₁ : ℤ) ∈ A := by
    rw [heq₁]; exact mem_image.mpr ⟨1, mem_range.mpr (by omega), by simp⟩
  have h1_mem2 : a₁ + (d₂ : ℤ) ∈ A := by
    rw [heq₂]; exact mem_image.mpr ⟨1, mem_range.mpr (by omega), by simp⟩
  rw [heq₂] at h1_mem1
  obtain ⟨k₂, _, hk₂⟩ := mem_image.mp h1_mem1
  rw [heq₁] at h1_mem2
  obtain ⟨k₁, _, hk₁⟩ := mem_image.mp h1_mem2
  have hk₂_pos : 1 ≤ k₂ := by
    by_contra h
    have hk0 : k₂ = 0 := by omega
    rw [hk0, Nat.cast_zero, zero_mul, add_zero] at hk₂
    omega
  have hk₁_pos : 1 ≤ k₁ := by
    by_contra h
    have hk0 : k₁ = 0 := by omega
    rw [hk0, Nat.cast_zero, zero_mul, add_zero] at hk₁
    omega
  have hd_le1 : (d₂ : ℤ) ≤ (d₁ : ℤ) := by nlinarith
  have hd_le2 : (d₁ : ℤ) ≤ (d₂ : ℤ) := by nlinarith
  exact ⟨rfl, by omega⟩

end L3Helpers

set_option maxHeartbeats 800000 in
/-- HEDEF L3 (orta-zor; kanıt taslağı `projects/e272/teslim/A_claude_*.md`). Derece teoremi:
z'yi içeren üyelerden oluşan AP-kesişimli bir aile, z'yi içermeyen bir Q kümesini boş olmayan AP'lerde kesiyorsa
en çok C(N,2) üyelidir. (Yang'ın Lemma 3.3 ve Teorem 5.2'sine dayanır; bunların Lean karşılığı
github.com/lixiang90/Erdos272 deposunda, `Erdos272/Resources/StarBound30.lean` ve komşu modüllerde, farklı tanımlarla.) -/
theorem card_le_choose_two_sub_one_of_avoider_ne_erase (N z : ℕ) (Q : Finset ℕ) (G : Finset (Finset ℕ))
    (hG : IsArithInterSet N G) (hz : ∀ S ∈ G, z ∈ S)
    (hQ : Q ⊆ Finset.Icc 1 N) (hzQ : z ∉ Q)
    (hQne_erase : Q ≠ (Finset.Icc 1 N).erase z)
    (hmeet : ∀ S ∈ G, ∃ l > 0, (SetLike.coe (S ∩ Q)).IsAPOfLength l) :
    G.card ≤ N.choose 2 - 1 := by
  classical
  by_cases hGempty : G = ∅
  · rw [hGempty, card_empty]; exact Nat.zero_le _
  obtain ⟨S₀, hS₀⟩ := Finset.nonempty_iff_ne_empty.mpr hGempty
  have hz_mem_Icc : z ∈ Finset.Icc 1 N := (mem_powerset.mp (hG.1 hS₀)) (hz S₀ hS₀)
  have hQne : Q.Nonempty := by
    obtain ⟨l, hlpos, a, d, hcard, hset⟩ := hmeet S₀ hS₀
    have hne : (S₀ ∩ Q).Nonempty := by
      by_contra hempty
      rw [not_nonempty_iff_eq_empty] at hempty
      rw [hempty, coe_empty] at hcard; simp at hcard
      rw [← hcard] at hlpos; exact lt_irrefl 0 hlpos
    obtain ⟨x, hx⟩ := hne
    exact ⟨x, (mem_inter.mp hx).2⟩
  have hN2 : 2 ≤ N := by
    obtain ⟨q₀, hq₀⟩ := hQne
    have hq_Icc := mem_Icc.mp (hQ hq₀)
    have hz_Icc := mem_Icc.mp hz_mem_Icc
    have hne : q₀ ≠ z := fun h ↦ hzQ (h ▸ hq₀)
    omega
  -- Öteleme: I = shiftZ z (Icc 1 N \ {z}), QZ = shiftZ z Q, CZ = I \ QZ, GZ = G.image (shiftZ z)
  let Ω : Finset ℕ := Finset.Icc 1 N
  let I : Finset ℤ := shiftZ z (Ω.erase z)
  let QZ : Finset ℤ := shiftZ z Q
  let CZ : Finset ℤ := I \ QZ
  let GZ : Finset (Finset ℤ) := G.image (shiftZ z)
  have hGZ_card : GZ.card = G.card := card_image_of_injective G (shiftZ_inj z)
  have hI_card : I.card = N - 1 := by
    rw [shiftZ_card, card_erase_of_mem hz_mem_Icc, Nat.card_Icc]; omega
  have hQZ_sub_I : QZ ⊆ I := by
    intro w hw
    obtain ⟨x, hxQ, rfl⟩ := mem_image.mp hw
    exact mem_image.mpr ⟨x, mem_erase.mpr ⟨fun h ↦ hzQ (h ▸ hxQ), hQ hxQ⟩, rfl⟩
  have h0_not_I : (0 : ℤ) ∉ I := by
    intro h0; obtain ⟨x, hx, hxeq⟩ := mem_image.mp h0
    have := (mem_erase.mp hx).1; omega
  have h0_not_QZ : (0 : ℤ) ∉ QZ := fun h ↦ h0_not_I (hQZ_sub_I h)
  have h0_not_CZ : (0 : ℤ) ∉ CZ := fun h ↦ h0_not_I (sdiff_subset h)
  have hqc : QZ.card + CZ.card = N - 1 := by
    have hsd : CZ.card + QZ.card = I.card := card_sdiff_add_card_eq_card hQZ_sub_I
    omega
  -- GZ özellikleri
  have hGZ_sub : ∀ A ∈ GZ, A ⊆ insert 0 I ∧ (0 : ℤ) ∈ A := by
    intro A hA
    obtain ⟨S, hSG, rfl⟩ := mem_image.mp hA
    refine ⟨?_, mem_image.mpr ⟨z, hz S hSG, by omega⟩⟩
    intro w hw
    obtain ⟨x, hxS, rfl⟩ := mem_image.mp hw
    by_cases hxz : x = z
    · subst hxz; exact mem_insert.mpr (Or.inl (by omega))
    · exact mem_insert.mpr (Or.inr (mem_image.mpr ⟨x, mem_erase.mpr ⟨hxz, (mem_powerset.mp (hG.1 hSG)) hxS⟩, rfl⟩))
  have hGZ_inter : ∀ A ∈ GZ, ∀ B ∈ GZ, A ≠ B → IsZAP (A ∩ B) := by
    intro A hA B hB hne
    obtain ⟨S, hSG, rfl⟩ := mem_image.mp hA
    obtain ⟨T, hTG, rfl⟩ := mem_image.mp hB
    have hST : S ≠ T := fun h ↦ hne (h ▸ rfl)
    rw [← shiftZ_inter]
    exact isZAP_shiftZ_of_isAPOfLength (hG.2 hSG hTG hST)
  have hGZ_meet : ∀ A ∈ GZ, IsZAP (A ∩ QZ) ∧ (A ∩ QZ).Nonempty := by
    intro A hA
    obtain ⟨S, hSG, rfl⟩ := mem_image.mp hA
    rw [← shiftZ_inter]
    have hm := hmeet S hSG
    refine ⟨isZAP_shiftZ_of_isAPOfLength hm, ?_⟩
    obtain ⟨l, hlpos, a, d, hcard, _⟩ := hm
    have hne : (S ∩ Q).Nonempty := by
      by_contra hempty; rw [not_nonempty_iff_eq_empty] at hempty
      rw [hempty, coe_empty] at hcard; simp at hcard
      rw [← hcard] at hlpos; exact lt_irrefl 0 hlpos
    obtain ⟨x, hx⟩ := hne
    exact ⟨(x : ℤ) - (z : ℤ), mem_image.mpr ⟨x, hx, rfl⟩⟩
  -- GZ = X ∪ Y ∪ Z
  let X := GZ.filter (fun A ↦ A.card ≤ 2)
  let Y := GZ.filter (fun A ↦ A.card = 3)
  let Z := GZ.filter (fun A ↦ 4 ≤ A.card)
  have hGZ_split : GZ.card = X.card + Y.card + Z.card := by
    have hXY : Disjoint X Y := by
      rw [disjoint_left]; intro A h1 h2; simp only [X, Y, mem_filter] at h1 h2; omega
    have hXYZ : Disjoint (X ∪ Y) Z := by
      rw [disjoint_left]; intro A h1 h2; simp only [X, Y, Z, mem_union, mem_filter] at h1 h2; omega
    have hunion : GZ = (X ∪ Y) ∪ Z := by
      ext A; simp only [X, Y, Z, mem_union, mem_filter]; constructor
      · intro hA; by_cases h2 : A.card ≤ 2; · left; left; exact ⟨hA, h2⟩
        · by_cases h3 : A.card = 3; · left; right; exact ⟨hA, h3⟩
          · right; exact ⟨hA, by omega⟩
      · rintro ((⟨hA, _⟩ | ⟨hA, _⟩) | ⟨hA, _⟩) <;> exact hA
    rw [hunion, card_union_of_disjoint hXYZ, card_union_of_disjoint hXY]
  -- K = Z'deki bir üyede bulunan kötü çiftler (2 elemanlı altkümeler olarak: I.powersetCard 2)
  let K : Finset (Finset ℤ) := (I.powersetCard 2).filter (fun P ↦
    ∃ u v : ℤ, P = {u, v} ∧ IsBadPair u v ∧ ∃ A ∈ Z, P ⊆ A)
  let K_C := K.filter (fun P ↦ P ⊆ CZ)
  let K_Q := K.filter (fun P ↦ ¬ P ⊆ CZ)
  have hK_split : K_C.card + K_Q.card = K.card := card_filter_add_card_filter_not _
  have hKC_le : K_C.card ≤ CZ.card.choose 2 := by
    have hsub : K_C ⊆ CZ.powersetCard 2 := by
      intro P hP; simp only [K_C, K, mem_filter, mem_powersetCard] at hP ⊢
      exact ⟨hP.2, hP.1.1.2⟩
    calc K_C.card ≤ (CZ.powersetCard 2).card := card_le_card hsub
      _ = CZ.card.choose 2 := card_powersetCard 2 CZ
  -- Adım 1: X.card ≤ QZ.card
  have hStep1 : X.card ≤ QZ.card := by
    have hX_map : ∀ A ∈ X, ∃ u ∈ QZ, A = {0, u} := by
      intro A hA
      have hAGZ := (mem_filter.mp hA).1
      have hle2 := (mem_filter.mp hA).2
      have h0A := (hGZ_sub A hAGZ).2
      obtain ⟨u, hu⟩ := (hGZ_meet A hAGZ).2
      have huA := (mem_inter.mp hu).1
      have huQ := (mem_inter.mp hu).2
      have hu0 : u ≠ 0 := fun h ↦ h0_not_QZ (h ▸ huQ)
      have hsub : ({0, u} : Finset ℤ) ⊆ A := by
        intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl; exact h0A; exact huA
      have hcard2 : ({0, u} : Finset ℤ).card = 2 := by
        rw [card_insert_of_notMem (by simp [hu0.symm]), card_singleton]
      exact ⟨u, huQ, (eq_of_subset_of_card_le hsub (by omega)).symm⟩
    have hsub : X ⊆ QZ.image (fun u ↦ ({0, u} : Finset ℤ)) := by
      intro A hA; obtain ⟨u, huQ, rfl⟩ := hX_map A hA
      exact mem_image.mpr ⟨u, huQ, rfl⟩
    exact le_trans (card_le_card hsub) card_image_le
  -- Adım 2: Y.card + K_Q.card + CZ.card.choose 2 ≤ (N - 1).choose 2
  have hStep2 : Y.card + K_Q.card + CZ.card.choose 2 ≤ (N - 1).choose 2 := by
    let YP : Finset (Finset ℤ) := Y.image (fun A ↦ A.erase 0)
    have hYP_card : YP.card = Y.card := by
      apply card_image_of_injOn
      intro A hA B hB hAB
      have h0A := (hGZ_sub A (mem_filter.mp hA).1).2
      have h0B := (hGZ_sub B (mem_filter.mp hB).1).2
      calc A = insert 0 (A.erase 0) := (insert_erase h0A).symm
        _ = insert 0 (B.erase 0) := by dsimp at hAB; rw [hAB]
        _ = B := insert_erase h0B
    have hYP_sub : YP ⊆ I.powersetCard 2 := by
      intro P hP; obtain ⟨A, hAY, rfl⟩ := mem_image.mp hP
      have hAGZ := (mem_filter.mp hAY).1
      have hc3 := (mem_filter.mp hAY).2
      have hsubI := (hGZ_sub A hAGZ).1
      have h0A := (hGZ_sub A hAGZ).2
      rw [mem_powersetCard]
      refine ⟨?_, by rw [card_erase_of_mem h0A, hc3]⟩
      intro x hx
      have hxA := mem_of_mem_erase hx
      have hx0 := ne_of_mem_erase hx
      rcases mem_insert.mp (hsubI hxA) with rfl | hxI
      · exact (hx0 rfl).elim
      · exact hxI
    have hYP_disj_CZ : Disjoint YP (CZ.powersetCard 2) := by
      rw [disjoint_left]; intro P hPY hPC
      obtain ⟨A, hAY, rfl⟩ := mem_image.mp hPY
      have hAGZ := (mem_filter.mp hAY).1
      obtain ⟨u, hu⟩ := (hGZ_meet A hAGZ).2
      have huA := (mem_inter.mp hu).1
      have huQ := (mem_inter.mp hu).2
      have hu0 : u ≠ 0 := fun h ↦ h0_not_QZ (h ▸ huQ)
      have huC : u ∈ CZ := (mem_powersetCard.mp hPC).1 (mem_erase.mpr ⟨hu0, huA⟩)
      exact (mem_sdiff.mp huC).2 huQ
    have hYP_disj_KQ : Disjoint YP K_Q := by
      rw [disjoint_left]; intro P hPY hPK
      obtain ⟨A, hAY, rfl⟩ := mem_image.mp hPY
      have hAGZ := (mem_filter.mp hAY).1
      have h0A := (hGZ_sub A hAGZ).2
      simp only [K_Q, K, mem_filter] at hPK
      obtain ⟨u, v, hPuv, hbad, B, hBZ, hPB⟩ := hPK.1.2
      have hBGZ := (mem_filter.mp hBZ).1
      have hB4 := (mem_filter.mp hBZ).2
      have h0B := (hGZ_sub B hBGZ).2
      have hAB_ne : A ≠ B := by
        intro h; subst h; have := (mem_filter.mp hAY).2; omega
      have hA_sub_B : A ⊆ B := by
        intro x hx
        by_cases hx0 : x = 0
        · subst hx0; exact h0B
        · exact hPB (mem_erase.mpr ⟨hx0, hx⟩)
      have hinter_eq : A ∩ B = A := inter_eq_left.mpr hA_sub_B
      have hAP_A : IsZAP A := by rw [← hinter_eq]; exact hGZ_inter A hAGZ B hBGZ hAB_ne
      have hA_eq : A = {0, u, v} := by
        calc A = insert 0 (A.erase 0) := (insert_erase h0A).symm
          _ = insert 0 {u, v} := by rw [hPuv]
          _ = {0, u, v} := rfl
      rw [hA_eq] at hAP_A
      exact not_isZAP_triple_of_isBadPair hbad hAP_A
    have hKQ_disj_CZ : Disjoint K_Q (CZ.powersetCard 2) := by
      rw [disjoint_left]; intro P hPK hPC
      exact (mem_filter.mp hPK).2 (mem_powersetCard.mp hPC).1
    have hsub_all : (YP ∪ K_Q) ∪ CZ.powersetCard 2 ⊆ I.powersetCard 2 := by
      refine union_subset (union_subset hYP_sub ?_) ?_
      · intro P hP; exact (mem_filter.mp (mem_filter.mp hP).1).1
      · intro P hP; rw [mem_powersetCard] at hP ⊢; exact ⟨subset_trans hP.1 sdiff_subset, hP.2⟩
    calc Y.card + K_Q.card + CZ.card.choose 2
        = YP.card + K_Q.card + (CZ.powersetCard 2).card := by rw [hYP_card, card_powersetCard]
      _ = ((YP ∪ K_Q) ∪ CZ.powersetCard 2).card := by
          rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hYP_disj_CZ, hKQ_disj_CZ⟩),
            card_union_of_disjoint hYP_disj_KQ]
      _ ≤ (I.powersetCard 2).card := card_le_card hsub_all
      _ = (N - 1).choose 2 := by rw [card_powersetCard, hI_card]
  -- Adım 3 & 4: Z'yi AP olanlar (Z_AP) ve eğri olanlar (Z_cr) olarak ayır
  let Z_AP := Z.filter IsZAP
  let Z_cr := Z.filter (fun A ↦ ¬ IsZAP A)
  have hZ_split : Z_AP.card + Z_cr.card = Z.card := card_filter_add_card_filter_not _
  -- K_cr: Z_cr'deki her eğri A için özel bir kötü çift seç (Theorem 5.2 + Lemma 5.1)
  have hcr_priv : ∀ A ∈ Z_cr, ∃ P ∈ K, P ⊆ A ∧ ∀ B ∈ Z, B ≠ A → ¬ P ⊆ B := by
    intro A hA
    have hAZ := (mem_filter.mp hA).1
    have hnotAP := (mem_filter.mp hA).2
    have hAGZ := (mem_filter.mp hAZ).1
    have hA4 := (mem_filter.mp hAZ).2
    have h0A := (hGZ_sub A hAGZ).2
    have hex : ∃ u ∈ A, ∃ v ∈ A, IsBadPair u v ∧ ¬ ∃ δ, SpannedAt A u v δ := by
      by_contra hall
      push Not at hall
      exact hnotAP (isZAP_of_all_badPair_spanned h0A hA4 hall)
    obtain ⟨u, huA, v, hvA, hbad, hnspan⟩ := hex
    have hsubI := (hGZ_sub A hAGZ).1
    have huI : u ∈ I := by
      rcases mem_insert.mp (hsubI huA) with h0 | hi
      · exact (hbad.1 h0).elim
      · exact hi
    have hvI : v ∈ I := by
      rcases mem_insert.mp (hsubI hvA) with h0 | hi
      · exact (hbad.2.1 h0).elim
      · exact hi
    refine ⟨{u, v}, ?_, ?_, ?_⟩
    · simp only [K, mem_filter, mem_powersetCard]
      refine ⟨⟨by intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl; exact huI; exact hvI,
        by rw [card_insert_of_notMem (by simp [hbad.2.2.1]), card_singleton]⟩,
        u, v, rfl, hbad, A, hAZ, by intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl; exact huA; exact hvA⟩
    · intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl; exact huA; exact hvA
    · intro B hBZ hBA hPB
      have hBGZ := (mem_filter.mp hBZ).1
      have h0B := (hGZ_sub B hBGZ).2
      have hAP_AB := hGZ_inter A hAGZ B hBGZ hBA.symm
      exact hnspan (spannedAt_of_inter_isZAP h0A h0B hAP_AB huA (hPB (by simp)) hvA (hPB (by simp)))
  -- Eğri üyelerden K'ya enjeksiyon, görüntüsü Z_AP tarafından kapsanan çiftlerden ayrık!
  let K_AP : Finset (Finset ℤ) := K.filter (fun P ↦ ∃ A ∈ Z_AP, P ⊆ A)
  let K_only_cr : Finset (Finset ℤ) := K.filter (fun P ↦ ¬ ∃ A ∈ Z_AP, P ⊆ A)
  have hK_ap_split : K_AP.card + K_only_cr.card = K.card := card_filter_add_card_filter_not _
  have hZcr_le : Z_cr.card ≤ K_only_cr.card := by
    choose fP hfP using hcr_priv
    let g : Finset ℤ → Finset ℤ := fun A ↦ if h : A ∈ Z_cr then fP A h else ∅
    have hg_mem : ∀ A ∈ Z_cr, g A ∈ K_only_cr := by
      intro A hA
      dsimp only [g]; rw [dif_pos hA]
      obtain ⟨hPK, _, hpriv⟩ := hfP A hA
      refine mem_filter.mpr ⟨hPK, ?_⟩
      rintro ⟨B, hBAP, hPB⟩
      have hBZ := (mem_filter.mp hBAP).1
      have hBA : B ≠ A := by
        intro h; subst h; exact (mem_filter.mp hA).2 (mem_filter.mp hBAP).2
      exact hpriv B hBZ hBA hPB
    have hg_inj : Set.InjOn g (Z_cr : Set (Finset ℤ)) := by
      intro A hA B hB heq
      rw [mem_coe] at hA hB
      dsimp only [g] at heq
      rw [dif_pos hA, dif_pos hB] at heq
      by_contra hne
      have hPB : fP A hA ⊆ B := heq ▸ (hfP B hB).2.1
      exact (hfP A hA).2.2 B (mem_filter.mp hB).1 (Ne.symm hne) hPB
    calc Z_cr.card = (Z_cr.image g).card := (card_image_of_injOn hg_inj).symm
      _ ≤ K_only_cr.card := card_le_card (image_subset_iff.mpr hg_mem)
  -- Şimdi Z_AP'yi adım d ∈ Finset.Icc 1 N'ye göre grupla
  have hZAP_param : ∀ A ∈ Z_AP, ∃ d ∈ Finset.Icc 1 N, ∃ l r : ℕ,
      3 ≤ l + r ∧ A = (Finset.range (l + r + 1)).image (fun (k : ℕ) ↦ (-(l : ℤ) + (k : ℤ)) * (d : ℤ)) := by
    intro A hA
    have hAZ := (mem_filter.mp hA).1
    have hAP := (mem_filter.mp hA).2
    have hAGZ := (mem_filter.mp hAZ).1
    have hA4 := (mem_filter.mp hAZ).2
    have h0A := (hGZ_sub A hAGZ).2
    obtain ⟨a, d, hdpos, hAeq⟩ := hAP
    have h0in : (0 : ℤ) ∈ (Finset.range A.card).image (fun (k : ℕ) ↦ a + (k : ℤ) * (d : ℤ)) := hAeq ▸ h0A
    obtain ⟨l, hl, hleq⟩ := mem_image.mp h0in
    rw [mem_range] at hl
    let r : ℕ := A.card - 1 - l
    have hlr : l + r + 1 = A.card := by omega
    have hdN : d ≤ N := by
      -- A'da a ve a + d var; her ikisi insert 0 I içinde, yani -(N-1) .. N-1 aralığında, aslında farkları ≤ N-1
      have ha_mem : a ∈ A := by rw [hAeq]; exact mem_image.mpr ⟨0, mem_range.mpr (by omega), by simp⟩
      have ha1_mem : a + (d : ℤ) ∈ A := by rw [hAeq]; exact mem_image.mpr ⟨1, mem_range.mpr (by omega), by simp⟩
      have hbd : ∀ w ∈ A, 1 - (z : ℤ) ≤ w ∧ w ≤ (N : ℤ) - (z : ℤ) := by
        intro w hw
        rcases mem_insert.mp ((hGZ_sub A hAGZ).1 hw) with rfl | hwI
        · have := mem_Icc.mp hz_mem_Icc; omega
        · obtain ⟨x, hx, rfl⟩ := mem_image.mp hwI
          have := mem_Icc.mp (mem_erase.mp hx).2; omega
      have h1 := hbd a ha_mem
      have h2 := hbd (a + (d : ℤ)) ha1_mem
      omega
    refine ⟨d, mem_Icc.mpr ⟨hdpos, hdN⟩, l, r, by omega, ?_⟩
    rw [hlr]; conv_lhs => rw [hAeq]
    ext w; simp only [mem_image, mem_range]; constructor <;> rintro ⟨k, hk, rfl⟩ <;> exact ⟨k, hk, by linarith⟩
  -- Her d ∈ Icc 1 N için Z_d ve S_d tanımla
  let Z_d (d : ℕ) : Finset (Finset ℤ) := Z_AP.filter (fun A ↦
    ∃ l r : ℕ, 3 ≤ l + r ∧ A = (Finset.range (l + r + 1)).image (fun (k : ℕ) ↦ (-(l : ℤ) + (k : ℤ)) * (d : ℤ)))
  have hZAP_disj : ∀ d₁ ∈ Finset.Icc 1 N, ∀ d₂ ∈ Finset.Icc 1 N, d₁ ≠ d₂ → Disjoint (Z_d d₁) (Z_d d₂) := by
    intro d₁ hd₁ d₂ hd₂ hne
    rw [disjoint_left]; intro A h1 h2
    simp only [Z_d, mem_filter] at h1 h2
    obtain ⟨l₁, r₁, h3₁, heq₁⟩ := h1.2
    obtain ⟨l₂, r₂, h3₂, heq₂⟩ := h2.2
    have hA4 := (mem_filter.mp (mem_filter.mp h1.1).1).2
    have hd1pos : 0 < d₁ := (mem_Icc.mp hd₁).1
    have hd2pos : 0 < d₂ := (mem_Icc.mp hd₂).1
    have hc1 : A.card = l₁ + r₁ + 1 := by
      have hinj1 : Function.Injective (fun (k : ℕ) ↦ (-(l₁ : ℤ) + (k : ℤ)) * (d₁ : ℤ)) := fun x y h ↦ by
        have hmul : ((x : ℤ) - (y : ℤ)) * (d₁ : ℤ) = 0 := by linarith
        rcases mul_eq_zero.mp hmul with h0 | h0
        · omega
        · omega
      rw [heq₁, card_image_of_injective _ hinj1, card_range]
    have hc2 : A.card = l₂ + r₂ + 1 := by
      have hinj2 : Function.Injective (fun (k : ℕ) ↦ (-(l₂ : ℤ) + (k : ℤ)) * (d₂ : ℤ)) := fun x y h ↦ by
        have hmul : ((x : ℤ) - (y : ℤ)) * (d₂ : ℤ) = 0 := by linarith
        rcases mul_eq_zero.mp hmul with h0 | h0
        · omega
        · omega
      rw [heq₂, card_image_of_injective _ hinj2, card_range]
    have hrew1 : A = (Finset.range A.card).image (fun (k : ℕ) ↦ -(l₁ : ℤ) * (d₁ : ℤ) + (k : ℤ) * (d₁ : ℤ)) := by
      rw [hc1, heq₁]; ext w; simp only [mem_image, mem_range]; constructor <;> rintro ⟨k, hk, rfl⟩ <;> exact ⟨k, hk, by ring⟩
    have hrew2 : A = (Finset.range A.card).image (fun (k : ℕ) ↦ -(l₂ : ℤ) * (d₂ : ℤ) + (k : ℤ) * (d₂ : ℤ)) := by
      rw [hc2, heq₂]; ext w; simp only [mem_image, mem_range]; constructor <;> rintro ⟨k, hk, rfl⟩ <;> exact ⟨k, hk, by ring⟩
    exact hne (isZAP_step_unique (by omega) hd1pos hd2pos hrew1 hrew2).2
  have hZAP_card : Z_AP.card = (Finset.Icc 1 N).sum (fun d ↦ (Z_d d).card) := by
    have hunion : Z_AP = (Finset.Icc 1 N).biUnion Z_d := by
      ext A; simp only [mem_biUnion, Z_d, mem_filter]; constructor
      · intro hA; obtain ⟨d, hd, l, r, h3, heq⟩ := hZAP_param A hA
        exact ⟨d, hd, hA, l, r, h3, heq⟩
      · rintro ⟨_, _, hA, _⟩; exact hA
    rw [hunion, card_biUnion (fun d₁ hd₁ d₂ hd₂ hne ↦ hZAP_disj d₁ hd₁ d₂ hd₂ hne)]
  -- K_AP içinde gcd = d olan kötü çiftler P_d
  let K_d (d : ℕ) : Finset (Finset ℤ) := K_AP.filter (fun P ↦
    ∃ u v : ℤ, P = {u, v} ∧ Nat.gcd u.natAbs v.natAbs = d)
  have hKd_disj : ∀ d₁ ∈ Finset.Icc 1 N, ∀ d₂ ∈ Finset.Icc 1 N, d₁ ≠ d₂ → Disjoint (K_d d₁) (K_d d₂) := by
    intro d₁ _ d₂ _ hne
    rw [disjoint_left]; intro P h1 h2
    simp only [K_d, mem_filter] at h1 h2
    obtain ⟨u₁, v₁, hP1, hg1⟩ := h1.2
    obtain ⟨u₂, v₂, hP2, hg2⟩ := h2.2
    have heq : ({u₁, v₁} : Finset ℤ) = {u₂, v₂} := hP1.symm.trans hP2
    have hmem1 : u₁ ∈ ({u₂, v₂} : Finset ℤ) := by rw [← heq]; simp
    have hmem2 : v₁ ∈ ({u₂, v₂} : Finset ℤ) := by rw [← heq]; simp
    have hmem3 : u₂ ∈ ({u₁, v₁} : Finset ℤ) := by rw [heq]; simp
    have hmem4 : v₂ ∈ ({u₁, v₁} : Finset ℤ) := by rw [heq]; simp
    simp only [mem_insert, mem_singleton] at hmem1 hmem2 hmem3 hmem4
    rcases hmem1 with rfl | rfl <;> rcases hmem2 with rfl | rfl
    · rcases hmem4 with rfl | rfl
      · exact hne (hg1.symm.trans hg2)
      · exact hne (hg1.symm.trans hg2)
    · exact hne (hg1.symm.trans hg2)
    · exact hne (hg1.symm.trans ((Nat.gcd_comm _ _).trans hg2))
    · rcases hmem3 with rfl | rfl
      · exact hne (hg1.symm.trans hg2)
      · exact hne (hg1.symm.trans hg2)
  have hKAP_ge : (Finset.Icc 1 N).sum (fun d ↦ (K_d d).card) ≤ K_AP.card := by
    rw [← card_biUnion (fun d₁ hd₁ d₂ hd₂ hne ↦ hKd_disj d₁ hd₁ d₂ hd₂ hne)]
    exact card_le_card (biUnion_subset.mpr fun d _ ↦ filter_subset _ _)
  -- D_wide: çift-yönlü geniş AP içeren d'ler
  let D_wide : Finset ℕ := (Finset.Icc 1 N).filter (fun d ↦
    ∃ A ∈ Z_d d, {-2 * (d : ℤ), -(d : ℤ), (d : ℤ), 2 * (d : ℤ)} ⊆ A)
  -- Her d ∈ Icc 1 N için: (Z_d d).card ≤ (K_d d).card + (if d ∈ D_wide then 1 else 0)
  have hZd_le : ∀ d ∈ Finset.Icc 1 N,
      (Z_d d).card ≤ (K_d d).card + (if d ∈ D_wide then 1 else 0) := by
    intro d hd
    have hdpos : 0 < d := (mem_Icc.mp hd).1
    -- Z_d d'den (l, r) çiftlerine enjeksiyon
    have hlr_ex : ∀ A ∈ Z_d d, ∃ p : ℕ × ℕ, 3 ≤ p.1 + p.2 ∧
        A = (Finset.range (p.1 + p.2 + 1)).image (fun (k : ℕ) ↦ (-(p.1 : ℤ) + (k : ℤ)) * (d : ℤ)) := by
      intro A hA; obtain ⟨l, r, h3, heq⟩ := (mem_filter.mp hA).2; exact ⟨(l, r), h3, heq⟩
    choose fp hfp using hlr_ex
    let gS : Finset ℤ → ℕ × ℕ := fun A ↦ if h : A ∈ Z_d d then fp A h else (0, 0)
    let S_d : Finset (ℕ × ℕ) := (Z_d d).image gS
    have hgS_inj : Set.InjOn gS (Z_d d : Set (Finset ℤ)) := by
      intro A hA B hB heq
      rw [mem_coe] at hA hB
      dsimp only [gS] at heq; rw [dif_pos hA, dif_pos hB] at heq
      rw [(hfp A hA).2, (hfp B hB).2, heq]
    have hSd_card : S_d.card = (Z_d d).card := card_image_of_injOn hgS_inj
    have hSd3 : ∀ p ∈ S_d, 3 ≤ p.1 + p.2 := by
      intro p hp; obtain ⟨A, hA, rfl⟩ := mem_image.mp hp
      dsimp only [gS]; rw [dif_pos hA]; exact (hfp A hA).1
    -- K_d d'den ilkel çiftlere (u, v) (u < v) geçiş
    let P_d : Finset (ℤ × ℤ) := (K_d d).biUnion (fun P ↦
      (P ×ˢ P).filter (fun q ↦ q.1 < q.2) |>.image (fun q ↦ (q.1 / (d : ℤ), q.2 / (d : ℤ))))
    have hPd_le : P_d.card ≤ (K_d d).card := by
      have hcard_each : ∀ P ∈ K_d d,
          (((P ×ˢ P).filter (fun q ↦ q.1 < q.2)).image (fun q ↦ (q.1 / (d : ℤ), q.2 / (d : ℤ)))).card ≤ 1 := by
        intro P hP
        have hP2 : P.card = 2 := (mem_powersetCard.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp hP).1).1).1).2
        obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hP2
        have hfilt_le : (({a, b} ×ˢ {a, b} : Finset (ℤ × ℤ)).filter (fun q ↦ q.1 < q.2)).card ≤ 1 := by
          rcases lt_or_gt_of_ne hab with hlt | hgt
          · have : (({a, b} ×ˢ {a, b} : Finset (ℤ × ℤ)).filter (fun q ↦ q.1 < q.2)) = {(a, b)} := by
              ext ⟨x, y⟩; simp only [mem_filter, mem_product, mem_insert, mem_singleton, Prod.mk.injEq]
              constructor
              · rintro ⟨⟨rfl | rfl, rfl | rfl⟩, hxy⟩ <;> omega
              · rintro ⟨rfl, rfl⟩; exact ⟨⟨Or.inl rfl, Or.inr rfl⟩, hlt⟩
            rw [this, card_singleton]
          · have : (({a, b} ×ˢ {a, b} : Finset (ℤ × ℤ)).filter (fun q ↦ q.1 < q.2)) = {(b, a)} := by
              ext ⟨x, y⟩; simp only [mem_filter, mem_product, mem_insert, mem_singleton, Prod.mk.injEq]
              constructor
              · rintro ⟨⟨rfl | rfl, rfl | rfl⟩, hxy⟩ <;> omega
              · rintro ⟨rfl, rfl⟩; exact ⟨⟨Or.inr rfl, Or.inl rfl⟩, hgt⟩
            rw [this, card_singleton]
        exact le_trans card_image_le hfilt_le
      calc P_d.card ≤ (K_d d).sum (fun P ↦
            (((P ×ˢ P).filter (fun q ↦ q.1 < q.2)).image (fun q ↦ (q.1 / (d : ℤ), q.2 / (d : ℤ)))).card) :=
            card_biUnion_le
        _ ≤ (K_d d).sum (fun _ ↦ 1) := sum_le_sum hcard_each
        _ = (K_d d).card := by simp
    have hcov : ∀ p ∈ S_d, ∀ u v : ℤ, IsPrimBad u v → -(p.1 : ℤ) ≤ u → v ≤ (p.2 : ℤ) → (u, v) ∈ P_d := by
      intro p hp u v ⟨huv_lt, hbad_uv, hcop_uv⟩ hlo hhi
      obtain ⟨A, hAZd, rfl⟩ := mem_image.mp hp
      dsimp only [gS] at hlo hhi; rw [dif_pos hAZd] at hlo hhi
      have hAeq := (hfp A hAZd).2
      have hAZAP := (mem_filter.mp hAZd).1
      have hAZ := (mem_filter.mp hAZAP).1
      have hAGZ := (mem_filter.mp hAZ).1
      have hud_mem : u * (d : ℤ) ∈ A := by
        rw [hAeq]
        refine mem_image.mpr ⟨(u + ((fp A hAZd).1 : ℤ)).toNat, mem_range.mpr (by omega), ?_⟩
        have : ((u + ((fp A hAZd).1 : ℤ)).toNat : ℤ) = u + ((fp A hAZd).1 : ℤ) :=
          Int.toNat_of_nonneg (by omega)
        rw [this]; ring
      have hvd_mem : v * (d : ℤ) ∈ A := by
        rw [hAeq]
        refine mem_image.mpr ⟨(v + ((fp A hAZd).1 : ℤ)).toNat, mem_range.mpr (by omega), ?_⟩
        have : ((v + ((fp A hAZd).1 : ℤ)).toNat : ℤ) = v + ((fp A hAZd).1 : ℤ) :=
          Int.toNat_of_nonneg (by omega)
        rw [this]; ring
      have hdZ : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hdpos
      have hbad_d : IsBadPair (u * (d : ℤ)) (v * (d : ℤ)) :=
        isBadPair_mul_pos hdpos hbad_uv
      have hsubI := (hGZ_sub A hAGZ).1
      have hudI : u * (d : ℤ) ∈ I := by
        rcases mem_insert.mp (hsubI hud_mem) with h0 | hi
        · exact (hbad_d.1 h0).elim
        · exact hi
      have hvdI : v * (d : ℤ) ∈ I := by
        rcases mem_insert.mp (hsubI hvd_mem) with h0 | hi
        · exact (hbad_d.2.1 h0).elim
        · exact hi
      have hPKd : ({u * (d : ℤ), v * (d : ℤ)} : Finset ℤ) ∈ K_d d := by
        simp only [K_d, K_AP, K, mem_filter, mem_powersetCard]
        refine ⟨⟨⟨⟨by intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl; exact hudI; exact hvdI,
          by rw [card_insert_of_notMem (by simp [hbad_d.2.2.1]), card_singleton]⟩,
          u * d, v * d, rfl, hbad_d, A, hAZ,
          by intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl; exact hud_mem; exact hvd_mem⟩,
          A, hAZAP, by intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl; exact hud_mem; exact hvd_mem⟩,
          u * d, v * d, rfl, ?_⟩
        rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Nat.gcd_mul_right, hcop_uv.gcd_eq_one, one_mul]
      refine mem_biUnion.mpr ⟨{u * (d : ℤ), v * (d : ℤ)}, hPKd, ?_⟩
      refine mem_image.mpr ⟨(u * d, v * d), mem_filter.mpr ⟨mem_product.mpr ⟨by simp, by simp⟩, mul_lt_mul_of_pos_right huv_lt hdZ⟩, ?_⟩
      simp [Int.mul_ediv_cancel _ (by omega : (d : ℤ) ≠ 0)]
    by_cases hwide : d ∈ D_wide
    · rw [if_pos hwide, ← hSd_card]
      exact le_trans (card_interval_family_general S_d P_d hSd3 hcov) (Nat.add_le_add_right hPd_le 1)
    · rw [if_neg hwide, add_zero, ← hSd_card]
      have h1 : ∀ p ∈ S_d, p.1 ≤ 1 ∨ p.2 ≤ 1 := by
        intro p hp; by_contra h2; push Not at h2
        obtain ⟨A, hAZd, rfl⟩ := mem_image.mp hp
        dsimp only [gS] at h2; rw [dif_pos hAZd] at h2
        have hAeq := (hfp A hAZd).2
        apply hwide
        refine mem_filter.mpr ⟨hd, A, hAZd, ?_⟩
        intro x hx; simp only [mem_insert, mem_singleton] at hx
        rw [hAeq]
        rcases hx with rfl | rfl | rfl | rfl
        · refine mem_image.mpr ⟨(fp A hAZd).1 - 2, mem_range.mpr (by omega), ?_⟩; push_cast [show 2 ≤ (fp A hAZd).1 by omega]; ring
        · refine mem_image.mpr ⟨(fp A hAZd).1 - 1, mem_range.mpr (by omega), ?_⟩; push_cast [show 1 ≤ (fp A hAZd).1 by omega]; ring
        · refine mem_image.mpr ⟨(fp A hAZd).1 + 1, mem_range.mpr (by omega), ?_⟩; push_cast; ring
        · refine mem_image.mpr ⟨(fp A hAZd).1 + 2, mem_range.mpr (by omega), ?_⟩; push_cast; ring
      exact le_trans (card_interval_family_onesided S_d P_d hSd3 h1 hcov) hPd_le
  -- Adım 3 toplamı: Z_AP.card ≤ K_AP.card + D_wide.card
  have hZAP_le : Z_AP.card ≤ K_AP.card + D_wide.card := by
    have hsum := sum_le_sum hZd_le
    rw [← hZAP_card, sum_add_distrib, sum_boole] at hsum
    have hfilt : (Finset.Icc 1 N).filter (fun d ↦ d ∈ D_wide) = D_wide := by
      ext d; simp only [mem_filter, D_wide]; tauto
    rw [hfilt, Nat.cast_id] at hsum
    omega
  -- Adım 4: D_wide.card ≤ CZ.card
  have hStep4_sharp : D_wide.card + K_C.card + 1 ≤ CZ.card + CZ.card.choose 2 := by
    let pairs : Finset (ℤ × ℕ) :=
      (CZ ×ˢ D_wide).filter (fun q ↦ q.1 ∈ ({-2 * (q.2 : ℤ), -(q.2 : ℤ), (q.2 : ℤ), 2 * (q.2 : ℤ)} : Finset ℤ))
    have hlo : 2 * D_wide.card ≤ pairs.card := by
      have hfib := Finset.card_eq_sum_card_fiberwise (s := pairs) (t := D_wide)
        (f := Prod.snd) (fun q hq ↦ (mem_product.mp (mem_filter.mp hq).1).2)
      rw [hfib]
      have hge2 : ∀ d ∈ D_wide, 2 ≤ (pairs.filter (fun q ↦ q.2 = d)).card := by
        intro d hd
        have hdIcc := (mem_filter.mp hd).1
        have hdpos : 0 < d := (mem_Icc.mp hdIcc).1
        obtain ⟨A, hAZd, hWdA⟩ := (mem_filter.mp hd).2
        have hAZAP := (mem_filter.mp hAZd).1
        have hAZ := (mem_filter.mp hAZAP).1
        have hAGZ := (mem_filter.mp hAZ).1
        obtain ⟨l, r, _, hAeq⟩ := (mem_filter.mp hAZd).2
        have hAdvd : ∀ x ∈ A, (d : ℤ) ∣ x := by
          intro x hx; rw [hAeq] at hx; obtain ⟨k, _, rfl⟩ := mem_image.mp hx
          exact ⟨-(l : ℤ) + (k : ℤ), by ring⟩
        let Wd : Finset ℤ := {-2 * (d : ℤ), -(d : ℤ), (d : ℤ), 2 * (d : ℤ)}
        have hWd_card : Wd.card = 4 := by
          rw [card_insert_of_notMem (by simp; omega),
            card_insert_of_notMem (by simp; omega),
            card_insert_of_notMem (by simp; omega), card_singleton]
        have hR_le2 : ((A ∩ QZ) ∩ Wd).card ≤ 2 :=
          card_inter_Wd_le_two hdpos (hGZ_meet A hAGZ).1
            (fun h ↦ h0_not_QZ (mem_inter.mp h).2) (fun x hx ↦ hAdvd x (mem_inter.mp hx).1)
        have hWd_sub_I : Wd ⊆ I := by
          intro x hx
          rcases mem_insert.mp ((hGZ_sub A hAGZ).1 (hWdA hx)) with h0 | hi
          · simp only [Wd, mem_insert, mem_singleton] at hx; omega
          · exact hi
        have hWd_split : (Wd ∩ QZ).card + (Wd ∩ CZ).card = Wd.card := by
          have hdisj : Disjoint (Wd ∩ QZ) (Wd ∩ CZ) := by
            rw [disjoint_left]; intro x h1 h2
            exact (mem_sdiff.mp (mem_inter.mp h2).2).2 (mem_inter.mp h1).2
          have hunion : (Wd ∩ QZ) ∪ (Wd ∩ CZ) = Wd := by
            ext x; simp only [CZ, mem_union, mem_inter, mem_sdiff]
            constructor
            · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
            · intro hx
              by_cases hq : x ∈ QZ
              · left; exact ⟨hx, hq⟩
              · right; exact ⟨hx, hWd_sub_I hx, hq⟩
          rw [← card_union_of_disjoint hdisj, hunion]
        have hWdQZ_eq : Wd ∩ QZ = (A ∩ QZ) ∩ Wd := by
          ext x; simp only [mem_inter]; constructor
          · rintro ⟨hxW, hxQ⟩; exact ⟨⟨hWdA hxW, hxQ⟩, hxW⟩
          · rintro ⟨⟨_, hxQ⟩, hxW⟩; exact ⟨hxW, hxQ⟩
        have hWdCZ_ge2 : 2 ≤ (Wd ∩ CZ).card := by rw [hWdQZ_eq] at hWd_split; omega
        have hmap : (Wd ∩ CZ).image (fun x ↦ (x, d)) ⊆ pairs.filter (fun q ↦ q.2 = d) := by
          intro q hq; obtain ⟨x, hx, rfl⟩ := mem_image.mp hq
          simp only [pairs, Wd, mem_filter, mem_product, mem_inter] at hx ⊢
          exact ⟨⟨⟨hx.2, hd⟩, hx.1⟩, trivial⟩
        calc 2 ≤ (Wd ∩ CZ).card := hWdCZ_ge2
          _ = ((Wd ∩ CZ).image (fun x ↦ (x, d))).card :=
              (card_image_of_injective _ (fun x y h ↦ (Prod.mk.inj h).1)).symm
          _ ≤ (pairs.filter (fun q ↦ q.2 = d)).card := card_le_card hmap
      calc 2 * D_wide.card = D_wide.sum (fun _ ↦ 2) := by simp [mul_comm]
        _ ≤ D_wide.sum (fun d ↦ (pairs.filter (fun q ↦ q.2 = d)).card) := sum_le_sum hge2
    have hhi : pairs.card ≤ 2 * CZ.card := by
      have hfib := Finset.card_eq_sum_card_fiberwise (s := pairs) (t := CZ)
        (f := Prod.fst) (fun q hq ↦ (mem_product.mp (mem_filter.mp hq).1).1)
      rw [hfib]
      have hle2 : ∀ x ∈ CZ, (pairs.filter (fun q ↦ q.1 = x)).card ≤ 2 := by
        intro x hx
        have hsub : (pairs.filter (fun q ↦ q.1 = x)).image Prod.snd ⊆ {x.natAbs, x.natAbs / 2} := by
          intro d hd; obtain ⟨⟨x', d'⟩, hq, rfl⟩ := mem_image.mp hd
          simp only [pairs, mem_filter, mem_product, mem_insert, mem_singleton] at hq ⊢
          rcases hq with ⟨⟨⟨_, _⟩, hxW⟩, rfl⟩
          rcases hxW with h | h | h | h
          · right
            have : x'.natAbs = 2 * d' := by omega
            omega
          · left; omega
          · left; omega
          · right
            have : x'.natAbs = 2 * d' := by omega
            omega
        have hinj : Set.InjOn Prod.snd ((pairs.filter (fun q ↦ q.1 = x)) : Set (ℤ × ℕ)) := by
          intro q₁ hq₁ q₂ hq₂ h
          have h1 := (mem_filter.mp hq₁).2
          have h2 := (mem_filter.mp hq₂).2
          exact Prod.ext (h1.trans h2.symm) h
        calc (pairs.filter (fun q ↦ q.1 = x)).card
            = ((pairs.filter (fun q ↦ q.1 = x)).image Prod.snd).card := (card_image_of_injOn hinj).symm
          _ ≤ ({x.natAbs, x.natAbs / 2} : Finset ℕ).card := card_le_card hsub
          _ ≤ 2 := card_le_two
      calc CZ.sum (fun x ↦ (pairs.filter (fun q ↦ q.1 = x)).card)
          ≤ CZ.sum (fun _ ↦ 2) := sum_le_sum hle2
        _ = 2 * CZ.card := by simp [mul_comm]
    have hCZ_ne : CZ.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      apply hQne_erase
      ext x
      constructor
      · intro hx; exact mem_erase.mpr ⟨fun h ↦ hzQ (h ▸ hx), hQ hx⟩
      · intro hx
        have hmemI : (x : ℤ) - (z : ℤ) ∈ I := mem_image.mpr ⟨x, hx, rfl⟩
        have hmemQZ : (x : ℤ) - (z : ℤ) ∈ QZ := by
          by_contra hnot
          have hmemC : (x : ℤ) - (z : ℤ) ∈ CZ := mem_sdiff.mpr ⟨hmemI, hnot⟩
          simp [hempty] at hmemC
        obtain ⟨y, hyQ, hyx⟩ := mem_image.mp hmemQZ
        have hxy : y = x := by omega
        exact hxy ▸ hyQ
    by_cases hlt : D_wide.card < CZ.card
    · omega
    · have heq : D_wide.card = CZ.card := by omega
      have hD_ne : D_wide.Nonempty := card_pos.mp (by rw [heq]; exact hCZ_ne.card_pos)
      let dmax := D_wide.max' hD_ne
      have hdmax_mem : dmax ∈ D_wide := max'_mem D_wide hD_ne
      have hdmax_pos : 0 < dmax := (mem_Icc.mp (mem_filter.mp hdmax_mem).1).1
      have hfib_CZ := Finset.card_eq_sum_card_fiberwise (s := pairs) (t := CZ)
        (f := Prod.fst) (fun q hq ↦ (mem_product.mp (mem_filter.mp hq).1).1)
      have hle2_CZ : ∀ x ∈ CZ, (pairs.filter (fun q ↦ q.1 = x)).card ≤ 2 := by
        intro x hx
        have hsub : (pairs.filter (fun q ↦ q.1 = x)).image Prod.snd ⊆ {x.natAbs, x.natAbs / 2} := by
          intro d hd; obtain ⟨⟨x', d'⟩, hq, rfl⟩ := mem_image.mp hd
          simp only [pairs, mem_filter, mem_product, mem_insert, mem_singleton] at hq ⊢
          rcases hq with ⟨⟨⟨_, _⟩, hxW⟩, rfl⟩
          rcases hxW with h | h | h | h
          · right; have hna : x'.natAbs = 2 * d' := by omega
            omega
          · left; omega
          · left; omega
          · right; have hna : x'.natAbs = 2 * d' := by omega
            omega
        have hinj : Set.InjOn Prod.snd ((pairs.filter (fun q ↦ q.1 = x)) : Set (ℤ × ℕ)) := by
          intro q₁ hq₁ q₂ hq₂ h
          exact Prod.ext ((mem_filter.mp hq₁).2.trans (mem_filter.mp hq₂).2.symm) h
        calc (pairs.filter (fun q ↦ q.1 = x)).card
            = ((pairs.filter (fun q ↦ q.1 = x)).image Prod.snd).card := (card_image_of_injOn hinj).symm
          _ ≤ ({x.natAbs, x.natAbs / 2} : Finset ℕ).card := card_le_card hsub
          _ ≤ 2 := card_le_two
      have hsum_eq : CZ.sum (fun x ↦ (pairs.filter (fun q ↦ q.1 = x)).card) = CZ.sum (fun _ ↦ 2) := by
        have h2sum : CZ.sum (fun _ ↦ 2) = 2 * CZ.card := by simp [mul_comm]
        omega
      have hdeg2 : ∀ x ∈ CZ, (pairs.filter (fun q ↦ q.1 = x)).card = 2 :=
        (Finset.sum_eq_sum_iff_of_le hle2_CZ).mp hsum_eq
      have hnot_2d : ∀ x ∈ CZ, x.natAbs ≠ 2 * dmax := by
        intro x hx hxa
        have hdx : (pairs.filter (fun q ↦ q.1 = x)).card = 2 := hdeg2 x hx
        have hsub : (pairs.filter (fun q ↦ q.1 = x)).image Prod.snd ⊆ {x.natAbs, x.natAbs / 2} := by
          intro d hd; obtain ⟨⟨x', d'⟩, hq, rfl⟩ := mem_image.mp hd
          simp only [pairs, mem_filter, mem_product, mem_insert, mem_singleton] at hq ⊢
          rcases hq with ⟨⟨⟨_, _⟩, hxW⟩, rfl⟩
          rcases hxW with h | h | h | h
          · right; have hna : x'.natAbs = 2 * d' := by omega
            omega
          · left; omega
          · left; omega
          · right; have hna : x'.natAbs = 2 * d' := by omega
            omega
        have hinj : Set.InjOn Prod.snd ((pairs.filter (fun q ↦ q.1 = x)) : Set (ℤ × ℕ)) := by
          intro q₁ hq₁ q₂ hq₂ h
          exact Prod.ext ((mem_filter.mp hq₁).2.trans (mem_filter.mp hq₂).2.symm) h
        have himg_card : ((pairs.filter (fun q ↦ q.1 = x)).image Prod.snd).card = 2 := by
          rw [card_image_of_injOn hinj, hdx]
        have himg_eq : (pairs.filter (fun q ↦ q.1 = x)).image Prod.snd = {x.natAbs, x.natAbs / 2} :=
          eq_of_subset_of_card_le hsub (by rw [himg_card]; exact card_le_two)
        have hmem_img : x.natAbs ∈ (pairs.filter (fun q ↦ q.1 = x)).image Prod.snd := by
          rw [himg_eq]; simp
        obtain ⟨q, hq, hq2⟩ := mem_image.mp hmem_img
        have hqD : q.2 ∈ D_wide := (mem_product.mp (mem_filter.mp (mem_filter.mp hq).1).1).2
        have h2dD : 2 * dmax ∈ D_wide := by rw [← hxa, ← hq2]; exact hqD
        have hle_max : 2 * dmax ≤ dmax := le_max' D_wide (2 * dmax) h2dD
        omega
      have hfib_d : 2 ≤ (pairs.filter (fun q ↦ q.2 = dmax)).card := by
        have hdIcc := (mem_filter.mp hdmax_mem).1
        obtain ⟨A, hAZd, hWdA⟩ := (mem_filter.mp hdmax_mem).2
        have hAZAP := (mem_filter.mp hAZd).1
        have hAZ := (mem_filter.mp hAZAP).1
        have hAGZ := (mem_filter.mp hAZ).1
        obtain ⟨l, r, _, hAeq⟩ := (mem_filter.mp hAZd).2
        have hAdvd : ∀ x ∈ A, (dmax : ℤ) ∣ x := by
          intro x hx; rw [hAeq] at hx; obtain ⟨k, _, rfl⟩ := mem_image.mp hx
          exact ⟨-(l : ℤ) + (k : ℤ), by ring⟩
        let Wd : Finset ℤ := {-2 * (dmax : ℤ), -(dmax : ℤ), (dmax : ℤ), 2 * (dmax : ℤ)}
        have hWd_card : Wd.card = 4 := by
          rw [card_insert_of_notMem (by simp; omega),
            card_insert_of_notMem (by simp; omega),
            card_insert_of_notMem (by simp; omega), card_singleton]
        have hR_le2 : ((A ∩ QZ) ∩ Wd).card ≤ 2 :=
          card_inter_Wd_le_two hdmax_pos (hGZ_meet A hAGZ).1
            (fun h ↦ h0_not_QZ (mem_inter.mp h).2) (fun x hx ↦ hAdvd x (mem_inter.mp hx).1)
        have hWd_sub_I : Wd ⊆ I := by
          intro x hx
          rcases mem_insert.mp ((hGZ_sub A hAGZ).1 (hWdA hx)) with h0 | hi
          · simp only [Wd, mem_insert, mem_singleton] at hx; omega
          · exact hi
        have hWd_split : (Wd ∩ QZ).card + (Wd ∩ CZ).card = Wd.card := by
          have hdisj : Disjoint (Wd ∩ QZ) (Wd ∩ CZ) := by
            rw [disjoint_left]; intro x h1 h2
            exact (mem_sdiff.mp (mem_inter.mp h2).2).2 (mem_inter.mp h1).2
          have hunion : (Wd ∩ QZ) ∪ (Wd ∩ CZ) = Wd := by
            ext x; simp only [CZ, mem_union, mem_inter, mem_sdiff]
            constructor
            · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
            · intro hx
              by_cases hq : x ∈ QZ
              · left; exact ⟨hx, hq⟩
              · right; exact ⟨hx, hWd_sub_I hx, hq⟩
          rw [← card_union_of_disjoint hdisj, hunion]
        have hWdQZ_eq : Wd ∩ QZ = (A ∩ QZ) ∩ Wd := by
          ext x; simp only [mem_inter]; constructor
          · rintro ⟨hxW, hxQ⟩; exact ⟨⟨hWdA hxW, hxQ⟩, hxW⟩
          · rintro ⟨⟨_, hxQ⟩, hxW⟩; exact ⟨hxW, hxQ⟩
        have hWdCZ_ge2 : 2 ≤ (Wd ∩ CZ).card := by rw [hWdQZ_eq] at hWd_split; omega
        have hmap : (Wd ∩ CZ).image (fun x ↦ (x, dmax)) ⊆ pairs.filter (fun q ↦ q.2 = dmax) := by
          intro q hq; obtain ⟨x, hx, rfl⟩ := mem_image.mp hq
          simp only [pairs, Wd, mem_filter, mem_product, mem_inter] at hx ⊢
          exact ⟨⟨⟨hx.2, hdmax_mem⟩, hx.1⟩, trivial⟩
        calc 2 ≤ (Wd ∩ CZ).card := hWdCZ_ge2
          _ = ((Wd ∩ CZ).image (fun x ↦ (x, dmax))).card :=
              (card_image_of_injective _ (fun x y h ↦ (Prod.mk.inj h).1)).symm
          _ ≤ (pairs.filter (fun q ↦ q.2 = dmax)).card := card_le_card hmap
      have hsub_pm : (pairs.filter (fun q ↦ q.2 = dmax)).image Prod.fst ⊆ {-(dmax : ℤ), (dmax : ℤ)} := by
        intro x hx; obtain ⟨⟨x', d'⟩, hq, rfl⟩ := mem_image.mp hx
        simp only [pairs, mem_filter, mem_product, mem_insert, mem_singleton] at hq ⊢
        rcases hq with ⟨⟨⟨hxC, _⟩, hxW⟩, rfl⟩
        rcases hxW with h | h | h | h
        · exfalso; exact hnot_2d x' hxC (by omega)
        · left; exact h
        · right; exact h
        · exfalso; exact hnot_2d x' hxC (by omega)
      have hinj_fst : Set.InjOn Prod.fst ((pairs.filter (fun q ↦ q.2 = dmax)) : Set (ℤ × ℕ)) := by
        intro q₁ hq₁ q₂ hq₂ h
        exact Prod.ext h ((mem_filter.mp hq₁).2.trans (mem_filter.mp hq₂).2.symm)
      have himg_pm_eq : (pairs.filter (fun q ↦ q.2 = dmax)).image Prod.fst = {-(dmax : ℤ), (dmax : ℤ)} :=
        eq_of_subset_of_card_le hsub_pm (by rw [card_image_of_injOn hinj_fst]; exact le_trans card_le_two hfib_d)
      have hneg_mem : -(dmax : ℤ) ∈ CZ := by
        have : -(dmax : ℤ) ∈ (pairs.filter (fun q ↦ q.2 = dmax)).image Prod.fst := by rw [himg_pm_eq]; simp
        obtain ⟨q, hq, hq1⟩ := mem_image.mp this
        exact hq1 ▸ (mem_product.mp (mem_filter.mp (mem_filter.mp hq).1).1).1
      have hpos_mem : (dmax : ℤ) ∈ CZ := by
        have : (dmax : ℤ) ∈ (pairs.filter (fun q ↦ q.2 = dmax)).image Prod.fst := by rw [himg_pm_eq]; simp
        obtain ⟨q, hq, hq1⟩ := mem_image.mp this
        exact hq1 ▸ (mem_product.mp (mem_filter.mp (mem_filter.mp hq).1).1).1
      let P0 : Finset ℤ := {-(dmax : ℤ), (dmax : ℤ)}
      have hP0_mem : P0 ∈ CZ.powersetCard 2 := by
        rw [mem_powersetCard]
        refine ⟨?_, by rw [card_insert_of_notMem (by simp; omega), card_singleton]⟩
        intro x hx; simp only [P0, mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl; exact hneg_mem; exact hpos_mem
      have hP0_not_KC : P0 ∉ K_C := by
        intro hP0
        simp only [K_C, K, mem_filter] at hP0
        obtain ⟨u, v, hPuv, hbad, _, _, _⟩ := hP0.1.2
        have huP : u ∈ P0 := by rw [hPuv]; simp
        have hvP : v ∈ P0 := by rw [hPuv]; simp
        simp only [P0, mem_insert, mem_singleton] at huP hvP
        rcases hbad with ⟨_, _, huv_ne, hne_neg, _, _⟩
        rcases huP with rfl | rfl <;> rcases hvP with rfl | rfl
        · exact huv_ne rfl
        · exact hne_neg (by omega)
        · exact hne_neg (by omega)
        · exact huv_ne rfl
      have hKC_ssub : K_C ⊂ CZ.powersetCard 2 := by
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨P0, hP0_mem, hP0_not_KC⟩
        · intro P hP; simp only [K_C, K, mem_filter, mem_powersetCard] at hP ⊢
          exact ⟨hP.2, hP.1.1.2⟩
      have hKC_lt : K_C.card < CZ.card.choose 2 := by
        rw [← card_powersetCard 2 CZ]
        exact card_lt_card hKC_ssub
      omega
  -- Adım 5: Hepsini topla
  have hN_choose : N.choose 2 = (N - 1).choose 2 + (N - 1) := by
    have hN1 : (N - 1) + 1 = N := by omega
    conv_lhs => rw [← hN1, Nat.choose_succ_succ', Nat.choose_one_right]
    simp only [Nat.reduceAdd]
    omega
  omega

#print axioms Erdos272.card_le_choose_two_sub_one_of_avoider_ne_erase

end Erdos272
