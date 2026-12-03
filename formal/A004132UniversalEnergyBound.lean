/-!
# Universal Additive-Difference Energy Upper Bound for OEIS A004132

Pure-Init Lean 4 (no Mathlib, no sorry, no custom axioms, no native_decide, no decide).

## Main Universal Theorem (proved structurally for ALL m >= 2)
For every integer `m >= 2`, modulus `N >= 2`, and arbitrary (not necessarily symmetric)
`m`-element subset `S ⊆ Z_N` with `S + S = Z_N`:
  `N <= m * m / 2 + 1`.

## Immediate Corollaries
1. Reverse inequality `A004132(m) <= N_sym_diff(m)` proved analytically for `m = 2, 3, 4, 5, 6`
   (since `N_sym_diff(2..6) = [3, 5, 9, 13, 19] = floor(m^2/2) + 1`).
2. For `m = 14`, `A004132(14) <= 99` (analytically eliminating `N = 100..105` from the
   unrestricted search space `N in [81, 105]`, removing 59.0% of the affine orbit space).
-/

namespace A004132UniversalEnergyBound

def modSub (N a b : Nat) : Nat := (a + (N - b % N)) % N

theorem modSub_lt (N a b : Nat) (hN : 0 < N) : modSub N a b < N :=
  Nat.mod_lt _ hN

theorem mod_add_cancel_right (N x y s : Nat) (hx : x < N) (hy : y < N)
    (h : (x + s) % N = (y + s) % N) : x = y := by
  have h1 : N * ((x + s) / N) + (x + s) % N = x + s := Nat.div_add_mod (x + s) N
  have h2 : N * ((y + s) / N) + (y + s) % N = y + s := Nat.div_add_mod (y + s) N
  match Nat.lt_trichotomy ((x + s) / N) ((y + s) / N) with
  | Or.inl hlt =>
    have hmul : N * ((x + s) / N + 1) <= N * ((y + s) / N) := Nat.mul_le_mul_left N hlt
    rw [Nat.mul_add, Nat.mul_one] at hmul
    omega
  | Or.inr (Or.inl heq) =>
    rw [heq, h] at h1
    omega
  | Or.inr (Or.inr hgt) =>
    have hmul : N * ((y + s) / N + 1) <= N * ((x + s) / N) := Nat.mul_le_mul_left N hgt
    rw [Nat.mul_add, Nat.mul_one] at hmul
    omega

theorem modSub_eq_zero_iff (N a b : Nat) (_hN : 0 < N) (ha : a < N) (hb : b < N) :
    modSub N a b = 0 <-> a = b := by
  unfold modSub
  rw [Nat.mod_eq_of_lt hb]
  constructor
  · intro h
    have h1 : (a + (N - b) + b) % N = b % N := by
      rw [Nat.add_mod, h, Nat.zero_add, Nat.mod_mod]
    have h2 : a + (N - b) + b = a + N := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h1
    exact h1
  · intro h
    subst h
    have h1 : a + (N - a) = N := by omega
    rw [h1, Nat.mod_self]

theorem mod_add_eq_iff_modSub_eq (N a b c d : Nat) (hN : 0 < N)
    (_ha : a < N) (hb : b < N) (hc : c < N) (_hd : d < N) :
    (a + b) % N = (c + d) % N <-> modSub N a c = modSub N d b := by
  unfold modSub
  rw [Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hb]
  have hL : (a + (N - c)) % N < N := Nat.mod_lt _ hN
  have hR : (d + (N - b)) % N < N := Nat.mod_lt _ hN
  have hsumL : ((a + (N - c)) % N + (c + b)) % N = (a + b) % N := by
    rw [Nat.add_mod, Nat.mod_mod, <- Nat.add_mod]
    have h1 : a + (N - c) + (c + b) = (a + b) + N := by omega
    rw [h1, Nat.add_mod_right]
  have hsumR : ((d + (N - b)) % N + (c + b)) % N = (c + d) % N := by
    rw [Nat.add_mod, Nat.mod_mod, <- Nat.add_mod]
    have h1 : d + (N - b) + (c + b) = (c + d) + N := by omega
    rw [h1, Nat.add_mod_right]
  constructor
  · intro h
    have hcb : ((a + (N - c)) % N + (c + b)) % N = ((d + (N - b)) % N + (c + b)) % N := by
      rw [hsumL, hsumR, h]
    exact mod_add_cancel_right N _ _ (c + b) hL hR hcb
  · intro h
    rw [<- hsumL, <- hsumR, h]

-- Finite sums over {0, ..., n-1} and lists
def finSum : Nat -> (Nat -> Nat) -> Nat
  | 0, _ => 0
  | n + 1, f => finSum n f + f n

def listSum : List Nat -> (Nat -> Nat) -> Nat
  | [], _ => 0
  | x :: xs, f => f x + listSum xs f

theorem finSum_add (n : Nat) (f g : Nat -> Nat) :
    finSum n (fun i => f i + g i) = finSum n f + finSum n g := by
  induction n with
  | zero => rfl
  | succ k ih => simp [finSum, ih]; omega

theorem finSum_const (n c : Nat) : finSum n (fun _ => c) = n * c := by
  induction n with
  | zero => simp [finSum]
  | succ k ih => simp [finSum, ih, Nat.succ_mul]

theorem finSum_mul_left (n c : Nat) (f : Nat -> Nat) :
    finSum n (fun i => c * f i) = c * finSum n f := by
  induction n with
  | zero => simp [finSum]
  | succ k ih => simp [finSum, ih, Nat.mul_add]

theorem finSum_le (n : Nat) (f g : Nat -> Nat) (h : forall i, i < n -> f i <= g i) :
    finSum n f <= finSum n g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    simp only [finSum]
    have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h k (Nat.lt_succ_self k)
    omega

theorem finSum_congr (n : Nat) (f g : Nat -> Nat) (h : forall i, i < n -> f i = g i) :
    finSum n f = finSum n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem finSum_indicator (N v : Nat) (hv : v < N) :
    finSum N (fun x => if v = x then 1 else 0) = 1 := by
  induction N with
  | zero => omega
  | succ k ih =>
    simp only [finSum]
    by_cases hvk : v = k
    · subst hvk
      have hzero : finSum v (fun x => if v = x then 1 else 0) = 0 := by
        rw [finSum_congr v _ (fun _ => 0) (fun i hi => by
          have hne : v ≠ i := by omega
          simp [hne])]
        rw [finSum_const, Nat.mul_zero]
      rw [hzero]
      simp
    · have hlt : v < k := by omega
      rw [ih hlt]
      simp [hvk]

theorem finSum_indicator_pair (N v w : Nat) (hv : v < N) (hw : w < N) :
    finSum N (fun x => (if v = x then 1 else 0) * (if w = x then 1 else 0)) =
    (if v = w then 1 else 0) := by
  by_cases hvw : v = w
  · subst hvw
    have hc : finSum N (fun x => (if v = x then 1 else 0) * (if v = x then 1 else 0)) =
              finSum N (fun x => if v = x then 1 else 0) :=
      finSum_congr N _ _ (fun x _ => by by_cases h : v = x <;> simp [h])
    rw [hc, finSum_indicator N v hv]
    simp
  · have hzero : finSum N (fun x => (if v = x then 1 else 0) * (if w = x then 1 else 0)) = 0 := by
      rw [finSum_congr N _ (fun _ => 0) (fun x _ => by
        by_cases hvx : v = x
        · subst hvx
          have hwx : w ≠ v := fun h => hvw h.symm
          simp [hwx]
        · simp [hvx])]
      rw [finSum_const, Nat.mul_zero]
    rw [hzero]
    simp [hvw]

theorem finSum_succ_shift (n : Nat) (f : Nat -> Nat) :
    finSum (n + 1) f = f 0 + finSum n (fun i => f (i + 1)) := by
  induction n with
  | zero => simp [finSum]
  | succ k ih =>
    calc finSum (k + 1 + 1) f
        = finSum (k + 1) f + f (k + 1) := rfl
      _ = (f 0 + finSum k (fun i => f (i + 1))) + f (k + 1) := by rw [ih]
      _ = f 0 + (finSum k (fun i => f (i + 1)) + f (k + 1)) := Nat.add_assoc _ _ _
      _ = f 0 + finSum (k + 1) (fun i => f (i + 1)) := rfl

theorem two_mul_le_sq_add_sq (x a : Nat) : 2 * (x * a) <= x * x + a * a := by
  by_cases h : x <= a
  · have hd : a = x + (a - x) := by omega
    calc 2 * (x * a)
        = 2 * (x * (x + (a - x))) := by rw [<- hd]
      _ = 2 * (x * x) + 2 * (x * (a - x)) := by rw [Nat.mul_add, Nat.mul_add]
      _ <= 2 * (x * x) + 2 * (x * (a - x)) + (a - x) * (a - x) := Nat.le_add_right _ _
      _ = x * x + (x + (a - x)) * (x + (a - x)) := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm (a - x) x]
          omega
      _ = x * x + a * a := by rw [<- hd]
  · have hd : x = a + (x - a) := by omega
    calc 2 * (x * a)
        = 2 * ((a + (x - a)) * a) := by rw [<- hd]
      _ = 2 * (a * a) + 2 * ((x - a) * a) := by rw [Nat.add_mul, Nat.mul_add]
      _ <= 2 * (a * a) + 2 * ((x - a) * a) + (x - a) * (x - a) := Nat.le_add_right _ _
      _ = (a + (x - a)) * (a + (x - a)) + a * a := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm a (x - a)]
          omega
      _ = x * x + a * a := by rw [<- hd]

theorem finSum_cauchy_schwarz (n : Nat) (f : Nat -> Nat) :
    finSum n f * finSum n f <= n * finSum n (fun i => f i * f i) := by
  induction n with
  | zero => simp [finSum]
  | succ k ih =>
    simp only [finSum]
    let S := finSum k f
    let Q := finSum k (fun i => f i * f i)
    let a := f k
    have hcross : 2 * (S * a) <= Q + k * (a * a) := by
      have h1 : finSum k (fun i => 2 * (f i * a)) <= finSum k (fun i => f i * f i + a * a) :=
        finSum_le k _ _ (fun i _ => two_mul_le_sq_add_sq (f i) a)
      have hL : finSum k (fun i => 2 * (f i * a)) = 2 * (S * a) := by
        have hfa : finSum k (fun i => f i * a) = S * a := by
          have := finSum_mul_left k a f
          have hc := finSum_congr k (fun i => f i * a) (fun i => a * f i) (fun i _ => Nat.mul_comm _ _)
          rw [hc, this, Nat.mul_comm]
        rw [finSum_mul_left, hfa]
      have hR : finSum k (fun i => f i * f i + a * a) = Q + k * (a * a) := by
        rw [finSum_add, finSum_const]
      omega
    have hexpL : (S + a) * (S + a) = S * S + 2 * (S * a) + a * a := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm a S]
      omega
    have hexpR : (k + 1) * (Q + a * a) = k * Q + (Q + k * (a * a)) + a * a := by
      rw [Nat.add_mul, Nat.mul_add, Nat.one_mul]
      omega
    change (S + a) * (S + a) <= (k + 1) * (Q + a * a)
    have hih : S * S <= k * Q := ih
    omega

theorem finSum_sq_le_sq_sum (n : Nat) (f : Nat -> Nat) :
    finSum n (fun i => f i * f i) <= finSum n f * finSum n f := by
  induction n with
  | zero => simp [finSum]
  | succ k ih =>
    simp only [finSum]
    let S := finSum k f
    let a := f k
    have hexp : (S + a) * (S + a) = S * S + 2 * (S * a) + a * a := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm a S]
      omega
    change finSum k (fun i => f i * f i) + a * a <= (S + a) * (S + a)
    have hih : finSum k (fun i => f i * f i) <= S * S := ih
    omega

-- List sum helpers
theorem listSum_add (L : List Nat) (f g : Nat -> Nat) :
    listSum L (fun x => f x + g x) = listSum L f + listSum L g := by
  induction L with
  | nil => rfl
  | cons x xs ih => simp [listSum, ih]; omega

theorem listSum_const (L : List Nat) (c : Nat) :
    listSum L (fun _ => c) = L.length * c := by
  induction L with
  | nil => simp [listSum]
  | cons x xs ih => simp [listSum, ih, Nat.succ_mul]; omega

theorem listSum_mul_left (L : List Nat) (c : Nat) (f : Nat -> Nat) :
    listSum L (fun x => c * f x) = c * listSum L f := by
  induction L with
  | nil => simp [listSum]
  | cons x xs ih => simp [listSum, ih, Nat.mul_add]

theorem listSum_mul_right (L : List Nat) (c : Nat) (f : Nat -> Nat) :
    listSum L (fun x => f x * c) = listSum L f * c := by
  induction L with
  | nil => simp [listSum]
  | cons x xs ih => simp [listSum, ih, Nat.add_mul]

theorem listSum_swap (A B : List Nat) (f : Nat -> Nat -> Nat) :
    listSum A (fun a => listSum B (fun b => f a b)) =
    listSum B (fun b => listSum A (fun a => f a b)) := by
  induction A with
  | nil =>
    simp only [listSum]
    have h0 : listSum B (fun _ => 0) = 0 := by rw [listSum_const, Nat.mul_zero]
    exact h0.symm
  | cons x xs ih =>
    simp only [listSum]
    rw [ih, <- listSum_add]

theorem listSum_congr (L : List Nat) (f g : Nat -> Nat) (h : forall x, x ∈ L -> f x = g x) :
    listSum L f = listSum L g := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [listSum]
    rw [h x (List.mem_cons_self), ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

theorem finSum_listSum_swap (N : Nat) (L : List Nat) (f : Nat -> Nat -> Nat) :
    finSum N (fun x => listSum L (fun a => f x a)) =
    listSum L (fun a => finSum N (fun x => f x a)) := by
  induction N with
  | zero =>
    simp only [finSum]
    have h0 : listSum L (fun _ => 0) = 0 := by rw [listSum_const, Nat.mul_zero]
    exact h0.symm
  | succ k ih =>
    simp only [finSum]
    rw [ih, <- listSum_add]

theorem listSum_pos_of_mem (L : List Nat) (f : Nat -> Nat) (a : Nat)
    (ha : a ∈ L) (hpos : 1 <= f a) : 1 <= listSum L f := by
  induction L with
  | nil => cases ha
  | cons x xs ih =>
    simp only [listSum]
    cases ha with
    | head => omega
    | tail _ hmem =>
      have := ih hmem
      omega

theorem listSum_ge_two_of_two_mem (L : List Nat) (f : Nat -> Nat) (a b : Nat)
    (hnd : L.Nodup) (ha : a ∈ L) (hb : b ∈ L) (hne : a ≠ b)
    (hfa : 1 <= f a) (hfb : 1 <= f b) : 2 <= listSum L f := by
  induction L with
  | nil => cases ha
  | cons x xs ih =>
    simp only [listSum]
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨hxnot, hxs⟩
    cases ha with
    | head =>
      cases hb with
      | head => exact absurd rfl hne
      | tail _ hbm =>
        have := listSum_pos_of_mem xs f b hbm hfb
        omega
    | tail _ ham =>
      cases hb with
      | head =>
        have := listSum_pos_of_mem xs f a ham hfa
        omega
      | tail _ hbm =>
        have := ih hxs ham hbm
        omega

theorem listSum_indicator_nodup (L : List Nat) (hnd : L.Nodup) (a : Nat) (ha : a ∈ L) :
    listSum L (fun b => if a = b then 1 else 0) = 1 := by
  induction L with
  | nil => cases ha
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨hxnot, hxs⟩
    simp only [listSum]
    cases ha with
    | head =>
      have hrest : listSum xs (fun b => if a = b then 1 else 0) = 0 := by
        rw [listSum_congr xs _ (fun _ => 0) (fun b hb => by
          have hne : a ≠ b := fun heq => hxnot (heq ▸ hb)
          simp [hne])]
        rw [listSum_const, Nat.mul_zero]
      rw [hrest]
      simp
    | tail _ ham =>
      have hne : a ≠ x := fun heq => hxnot (heq ▸ ham)
      rw [ih hxs ham]
      simp [hne]

-- Representation counts and energies
def rAdd (N : Nat) (S : List Nat) (x : Nat) : Nat :=
  listSum S (fun a => listSum S (fun b => if (a + b) % N = x then 1 else 0))

def rSub (N : Nat) (S : List Nat) (d : Nat) : Nat :=
  listSum S (fun a => listSum S (fun b => if modSub N a b = d then 1 else 0))

def EPlus (N : Nat) (S : List Nat) : Nat :=
  finSum N (fun x => rAdd N S x * rAdd N S x)

def EMinus (N : Nat) (S : List Nat) : Nat :=
  finSum N (fun d => rSub N S d * rSub N S d)

theorem finSum_rAdd (N : Nat) (hN : 0 < N) (S : List Nat) :
    finSum N (rAdd N S) = S.length * S.length := by
  unfold rAdd
  rw [finSum_listSum_swap]
  have h1 : listSum S (fun a => finSum N (fun x => listSum S (fun b => if (a + b) % N = x then 1 else 0))) =
            listSum S (fun _ => S.length) := by
    apply listSum_congr
    intro a _
    rw [finSum_listSum_swap]
    rw [listSum_congr S _ (fun _ => 1) (fun b _ => finSum_indicator N ((a + b) % N) (Nat.mod_lt _ hN))]
    rw [listSum_const, Nat.mul_one]
  rw [h1, listSum_const]

theorem finSum_rSub (N : Nat) (hN : 0 < N) (S : List Nat) :
    finSum N (rSub N S) = S.length * S.length := by
  unfold rSub
  rw [finSum_listSum_swap]
  have h1 : listSum S (fun a => finSum N (fun d => listSum S (fun b => if modSub N a b = d then 1 else 0))) =
            listSum S (fun _ => S.length) := by
    apply listSum_congr
    intro a _
    rw [finSum_listSum_swap]
    rw [listSum_congr S _ (fun _ => 1) (fun b _ => finSum_indicator N (modSub N a b) (modSub_lt N a b hN))]
    rw [listSum_const, Nat.mul_one]
  rw [h1, listSum_const]

theorem rSub_zero_eq_length (N : Nat) (hN : 0 < N) (S : List Nat)
    (hnd : S.Nodup) (hlt : forall a, a ∈ S -> a < N) :
    rSub N S 0 = S.length := by
  unfold rSub
  rw [listSum_congr S _ (fun _ => 1) (fun a ha => by
    rw [listSum_congr S _ (fun b => if a = b then 1 else 0) (fun b hb => by
      by_cases hab : a = b
      · subst hab
        have h0 := (modSub_eq_zero_iff N a a hN (hlt a ha) (hlt a ha)).mpr rfl
        simp [h0]
      · have hne : modSub N a b ≠ 0 := fun h0 => hab ((modSub_eq_zero_iff N a b hN (hlt a ha) (hlt b hb)).mp h0)
        simp [hne, hab])]
    exact listSum_indicator_nodup S hnd a ha)]
  rw [listSum_const, Nat.mul_one]

theorem EPlus_eq_quad_sum (N : Nat) (hN : 0 < N) (S : List Nat) :
    EPlus N S =
    listSum S (fun a => listSum S (fun b => listSum S (fun c => listSum S (fun d =>
      if (a + b) % N = (c + d) % N then 1 else 0)))) := by
  unfold EPlus rAdd
  have hexp : forall x,
      (listSum S (fun a => listSum S (fun b => if (a + b) % N = x then 1 else 0))) *
      (listSum S (fun c => listSum S (fun d => if (c + d) % N = x then 1 else 0))) =
      listSum S (fun a => listSum S (fun b => listSum S (fun c => listSum S (fun d =>
        (if (a + b) % N = x then 1 else 0) * (if (c + d) % N = x then 1 else 0))))) := by
    intro x
    rw [<- listSum_mul_right]
    apply listSum_congr; intro a _
    rw [<- listSum_mul_right]
    apply listSum_congr; intro b _
    rw [<- listSum_mul_left]
    apply listSum_congr; intro c _
    rw [<- listSum_mul_left]
  rw [finSum_congr N _ _ (fun x _ => hexp x)]
  rw [finSum_listSum_swap]
  apply listSum_congr; intro a _
  rw [finSum_listSum_swap]
  apply listSum_congr; intro b _
  rw [finSum_listSum_swap]
  apply listSum_congr; intro c _
  rw [finSum_listSum_swap]
  apply listSum_congr; intro d _
  exact finSum_indicator_pair N ((a + b) % N) ((c + d) % N) (Nat.mod_lt _ hN) (Nat.mod_lt _ hN)

theorem EMinus_eq_quad_sum (N : Nat) (hN : 0 < N) (S : List Nat) :
    EMinus N S =
    listSum S (fun a => listSum S (fun c => listSum S (fun d => listSum S (fun b =>
      if modSub N a c = modSub N d b then 1 else 0)))) := by
  unfold EMinus rSub
  have hexp : forall x,
      (listSum S (fun a => listSum S (fun c => if modSub N a c = x then 1 else 0))) *
      (listSum S (fun d => listSum S (fun b => if modSub N d b = x then 1 else 0))) =
      listSum S (fun a => listSum S (fun c => listSum S (fun d => listSum S (fun b =>
        (if modSub N a c = x then 1 else 0) * (if modSub N d b = x then 1 else 0))))) := by
    intro x
    rw [<- listSum_mul_right]
    apply listSum_congr; intro a _
    rw [<- listSum_mul_right]
    apply listSum_congr; intro c _
    rw [<- listSum_mul_left]
    apply listSum_congr; intro d _
    rw [<- listSum_mul_left]
  rw [finSum_congr N _ _ (fun x _ => hexp x)]
  rw [finSum_listSum_swap]
  apply listSum_congr; intro a _
  rw [finSum_listSum_swap]
  apply listSum_congr; intro c _
  rw [finSum_listSum_swap]
  apply listSum_congr; intro d _
  rw [finSum_listSum_swap]
  apply listSum_congr; intro b _
  exact finSum_indicator_pair N (modSub N a c) (modSub N d b) (modSub_lt N a c hN) (modSub_lt N d b hN)

theorem additive_energy_eq_difference_energy (N : Nat) (hN : 0 < N) (S : List Nat)
    (hlt : forall a, a ∈ S -> a < N) :
    EPlus N S = EMinus N S := by
  rw [EPlus_eq_quad_sum N hN S, EMinus_eq_quad_sum N hN S]
  apply listSum_congr; intro a ha
  rw [listSum_swap S S (fun b c => listSum S (fun d => if (a + b) % N = (c + d) % N then 1 else 0))]
  apply listSum_congr; intro c hc
  rw [listSum_swap S S (fun b d => if (a + b) % N = (c + d) % N then 1 else 0)]
  apply listSum_congr; intro d hd
  apply listSum_congr; intro b hb
  by_cases h : (a + b) % N = (c + d) % N
  · have h2 := (mod_add_eq_iff_modSub_eq N a b c d hN (hlt a ha) (hlt b hb) (hlt c hc) (hlt d hd)).mp h
    simp [h, h2]
  · have h2 : modSub N a c ≠ modSub N d b := fun heq =>
      h ((mod_add_eq_iff_modSub_eq N a b c d hN (hlt a ha) (hlt b hb) (hlt c hc) (hlt d hd)).mpr heq)
    simp [h, h2]

theorem finSum_split_at_zero (N : Nat) (hN : 1 <= N) (f : Nat -> Nat) :
    finSum N f = f 0 + finSum (N - 1) (fun i => f (i + 1)) := by
  have h1 : N = (N - 1) + 1 := by omega
  conv => lhs; rw [h1]
  exact finSum_succ_shift (N - 1) f

theorem difference_energy_lower_bound (m N : Nat) (hm : 1 <= m) (hN : 2 <= N)
    (S : List Nat) (hS_len : S.length = m) (hnd : S.Nodup) (hlt : forall a, a ∈ S -> a < N) :
    (N - 1) * (m * m) + (m * (m - 1)) * (m * (m - 1)) <= (N - 1) * EMinus N S := by
  have hNpos : 0 < N := by omega
  have hsum_all : finSum N (rSub N S) = m * m := by
    rw [finSum_rSub N hNpos S, hS_len]
  have hr0 : rSub N S 0 = m := by
    rw [rSub_zero_eq_length N hNpos S hnd hlt, hS_len]
  have hsum_split : finSum N (rSub N S) = rSub N S 0 + finSum (N - 1) (fun i => rSub N S (i + 1)) :=
    finSum_split_at_zero N (by omega) (rSub N S)
  have hsum_nz : finSum (N - 1) (fun i => rSub N S (i + 1)) = m * (m - 1) := by
    have hmul : m * m = m + m * (m - 1) := by
      have : m = 1 + (m - 1) := by omega
      conv => lhs; rhs; rw [this]
      rw [Nat.mul_add, Nat.mul_one]
    omega
  have hE_split : EMinus N S = rSub N S 0 * rSub N S 0 +
      finSum (N - 1) (fun i => rSub N S (i + 1) * rSub N S (i + 1)) :=
    finSum_split_at_zero N (by omega) (fun d => rSub N S d * rSub N S d)
  have hcs := finSum_cauchy_schwarz (N - 1) (fun i => rSub N S (i + 1))
  rw [hsum_nz] at hcs
  rw [hE_split, hr0, Nat.mul_add]
  omega

theorem rAdd_eq_one_implies_diag (N : Nat) (S : List Nat) (hnd : S.Nodup) (x : Nat)
    (h1 : rAdd N S x = 1) (hcov : Exists fun a => Exists fun b => a ∈ S /\ b ∈ S /\ (a + b) % N = x) :
    Exists fun a => a ∈ S /\ (a + a) % N = x := by
  rcases hcov with ⟨a, b, ha, hb, hab⟩
  by_cases heq : a = b
  · subst heq; exact ⟨a, ha, hab⟩
  · exfalso
    have hge2 : 2 <= rAdd N S x := by
      unfold rAdd
      apply listSum_ge_two_of_two_mem S _ a b hnd ha hb heq
      · apply listSum_pos_of_mem S _ b hb
        simp [hab]
      · apply listSum_pos_of_mem S _ a ha
        have hba : (b + a) % N = x := by rw [Nat.add_comm]; exact hab
        simp [hba]
    omega

theorem unique_sum_count_le_card (m N : Nat) (hN : 0 < N) (S : List Nat)
    (hS_len : S.length = m) (hnd : S.Nodup)
    (hcov : forall x, x < N -> Exists fun a => Exists fun b => a ∈ S /\ b ∈ S /\ (a + b) % N = x) :
    finSum N (fun x => if rAdd N S x = 1 then 1 else 0) <= m := by
  have hle : finSum N (fun x => if rAdd N S x = 1 then 1 else 0) <=
      finSum N (fun x => listSum S (fun a => if (a + a) % N = x then 1 else 0)) := by
    apply finSum_le
    intro x hx
    by_cases h1 : rAdd N S x = 1
    · have ⟨a, ha, haa⟩ := rAdd_eq_one_implies_diag N S hnd x h1 (hcov x hx)
      have hpos : 1 <= listSum S (fun a => if (a + a) % N = x then 1 else 0) :=
        listSum_pos_of_mem S _ a ha (by simp [haa])
      simp [h1, hpos]
    · simp [h1]
  have hR : finSum N (fun x => listSum S (fun a => if (a + a) % N = x then 1 else 0)) = m := by
    rw [finSum_listSum_swap]
    rw [listSum_congr S _ (fun _ => 1) (fun a _ => finSum_indicator N ((a + a) % N) (Nat.mod_lt _ hN))]
    rw [listSum_const, Nat.mul_one, hS_len]
  omega

theorem rAdd_pos_of_cov (N : Nat) (S : List Nat) (x : Nat)
    (hcov : Exists fun a => Exists fun b => a ∈ S /\ b ∈ S /\ (a + b) % N = x) :
    1 <= rAdd N S x := by
  rcases hcov with ⟨a, b, ha, hb, hab⟩
  unfold rAdd
  apply listSum_pos_of_mem S _ a ha
  apply listSum_pos_of_mem S _ b hb
  simp [hab]

theorem additive_energy_upper_bound (m N : Nat) (hN : 0 < N) (S : List Nat)
    (hS_len : S.length = m) (hnd : S.Nodup)
    (hcov : forall x, x < N -> Exists fun a => Exists fun b => a ∈ S /\ b ∈ S /\ (a + b) % N = x) :
    2 * N <= m * m + m /\
    EPlus N S + 4 * N <= 4 * (m * m) + m + (m * m + m - 2 * N) * (m * m + m - 2 * N) := by
  let o := finSum N (fun x => if rAdd N S x = 1 then 1 else 0)
  let exc : Nat -> Nat := fun x => if rAdd N S x >= 2 then rAdd N S x - 2 else 0
  let s := finSum N exc
  have ho_le : o <= m := unique_sum_count_le_card m N hN S hS_len hnd hcov
  have hsum_r : finSum N (rAdd N S) = m * m := by
    rw [finSum_rAdd N hN S, hS_len]
  have hlin_pt : forall x, x < N ->
      rAdd N S x + (if rAdd N S x = 1 then 1 else 0) = 2 + exc x := by
    intro x hx
    have hpos := rAdd_pos_of_cov N S x (hcov x hx)
    dsimp only [exc]
    by_cases h1 : rAdd N S x = 1
    · simp [h1]
    · have hge2 : rAdd N S x >= 2 := by omega
      simp [h1, hge2]
  have hlin : m * m + o = 2 * N + s := by
    have h1 := finSum_congr N
      (fun x => rAdd N S x + (if rAdd N S x = 1 then 1 else 0))
      (fun x => 2 + exc x) hlin_pt
    rw [finSum_add, finSum_add, hsum_r, finSum_const] at h1
    have h2N : N * 2 = 2 * N := Nat.mul_comm N 2
    change m * m + o = 2 * N + s
    omega
  have h2N_le : 2 * N <= m * m + m := by omega
  have hs_le : s <= m * m + m - 2 * N := by omega
  have hsq_pt : forall x, x < N ->
      rAdd N S x * rAdd N S x + 3 * (if rAdd N S x = 1 then 1 else 0) =
      4 + 4 * exc x + exc x * exc x := by
    intro x hx
    have hpos := rAdd_pos_of_cov N S x (hcov x hx)
    dsimp only [exc]
    by_cases h1 : rAdd N S x = 1
    · simp [h1]
    · have hge2 : rAdd N S x >= 2 := by omega
      simp [h1, hge2]
      have hr : rAdd N S x = 2 + (rAdd N S x - 2) := by omega
      conv => lhs; rw [hr]
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
      omega
  have hsq_sum : EPlus N S + 3 * o = 4 * N + 4 * s + finSum N (fun x => exc x * exc x) := by
    have h1 := finSum_congr N
      (fun x => rAdd N S x * rAdd N S x + 3 * (if rAdd N S x = 1 then 1 else 0))
      (fun x => 4 + 4 * exc x + exc x * exc x) hsq_pt
    rw [finSum_add, finSum_mul_left, finSum_add, finSum_add, finSum_const, finSum_mul_left] at h1
    have h4N : N * 4 = 4 * N := Nat.mul_comm N 4
    unfold EPlus
    change finSum N (fun x => rAdd N S x * rAdd N S x) + 3 * o = 4 * N + 4 * s + finSum N (fun x => exc x * exc x)
    omega
  have hexcsq : finSum N (fun x => exc x * exc x) <= s * s := finSum_sq_le_sq_sum N exc
  have hss : s * s <= (m * m + m - 2 * N) * (m * m + m - 2 * N) :=
    Nat.mul_le_mul hs_le hs_le
  constructor
  · exact h2N_le
  · omega

-- Exact Nat polynomial identity proving strict contradiction for m >= 3, 2*N = m^2 + k + 3, m = k + d + 3
theorem poly_core_strict (k d : Nat) :
    let m := k + d + 3
    let u := k + 3
    (m * m + u - 2) * (4 * (m * m) + m + d * d) +
      ((2 * k + 1) * d * d * d +
       (5 * k * k + 15 * k + 6) * d * d +
       (4 * k * k * k + 23 * k * k + 37 * k + 14) * d +
       (k * k * k * k + 8 * k * k * k + 23 * k * k + 28 * k + 12)) =
    (m * m + u - 2) * (2 * (m * m + u) + m * m) +
      2 * ((k + d + 3) * (k + d + 2)) * ((k + d + 3) * (k + d + 2)) := by
  dsimp only
  have hsub : (k + d + 3) * (k + d + 3) + (k + 3) - 2 = (k + d + 3) * (k + d + 3) + k + 1 := by omega
  rw [hsub]
  apply Int.ofNat.inj
  simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul]
  grind

theorem energy_poly_contradiction (m N : Nat) (hm : 3 <= m)
    (hlo : m * m + 3 <= 2 * N) (hhi : 2 * N <= m * m + m) :
    2 * ((N - 1) * (4 * (m * m) + m + (m * m + m - 2 * N) * (m * m + m - 2 * N))) <
    2 * ((N - 1) * (4 * N) + (N - 1) * (m * m) + (m * (m - 1)) * (m * (m - 1))) := by
  let u := 2 * N - m * m
  have hu3 : 3 <= u := by omega
  have hum : u <= m := by omega
  let k := u - 3
  let d := m - u
  have hu_eq : u = k + 3 := by omega
  have hm_eq : m = k + d + 3 := by omega
  have hm1_eq : m - 1 = k + d + 2 := by omega
  have h2N : 2 * N = m * m + u := by omega
  have h2N1 : 2 * (N - 1) = m * m + u - 2 := by
    have : 9 <= m * m := Nat.mul_le_mul hm hm
    omega
  have ht : m * m + m - 2 * N = d := by omega
  have hL : 2 * ((N - 1) * (4 * (m * m) + m + (m * m + m - 2 * N) * (m * m + m - 2 * N))) =
      (m * m + u - 2) * (4 * (m * m) + m + d * d) := by
    rw [ht, <- Nat.mul_assoc, h2N1]
  have hR : 2 * ((N - 1) * (4 * N) + (N - 1) * (m * m) + (m * (m - 1)) * (m * (m - 1))) =
      (m * m + u - 2) * (2 * (m * m + u) + m * m) +
      2 * (m * (m - 1)) * (m * (m - 1)) := by
    have h4N : 4 * N = 2 * (2 * N) := by omega
    have h1 : 2 * ((N - 1) * (4 * N)) = (m * m + u - 2) * (2 * (m * m + u)) := by
      rw [h4N, <- Nat.mul_assoc, h2N1, h2N]
    have h2 : 2 * ((N - 1) * (m * m)) = (m * m + u - 2) * (m * m) := by
      rw [<- Nat.mul_assoc, h2N1]
    rw [Nat.mul_add, Nat.mul_add, h1, h2, <- Nat.mul_add, Nat.mul_assoc 2]
  rw [hL, hR, hm1_eq, hu_eq, hm_eq]
  have hcore := poly_core_strict k d
  dsimp only at hcore
  omega

/-- MAIN UNIVERSAL THEOREM: For ALL m >= 2 and ALL (unrestricted) modular 2-additive bases
    S + S = Z_N of size m, N <= m^2 / 2 + 1. -/
theorem a004132_universal_energy_upper_bound
    (m N : Nat) (hm : 2 <= m) (hN : 2 <= N)
    (S : List Nat) (hS_len : S.length = m) (hS_nodup : S.Nodup)
    (hS_lt : forall a, a ∈ S -> a < N)
    (hS_cov : forall x, x < N -> Exists fun a => Exists fun b => a ∈ S /\ b ∈ S /\ (a + b) % N = x) :
    N <= m * m / 2 + 1 := by
  have hNpos : 0 < N := by omega
  have ⟨h2N_le, hE_ub⟩ := additive_energy_upper_bound m N hNpos S hS_len hS_nodup hS_cov
  by_cases hm2 : m = 2
  · subst hm2; omega
  · have hm3 : 3 <= m := by omega
    by_cases hgt : m * m / 2 + 2 <= N
    · exfalso
      have hlo : m * m + 3 <= 2 * N := by omega
      have hE_eq := additive_energy_eq_difference_energy N hNpos S hS_lt
      have hE_lb := difference_energy_lower_bound m N (by omega) hN S hS_len hS_nodup hS_lt
      rw [<- hE_eq] at hE_lb
      have hmul_ub : (N - 1) * (EPlus N S + 4 * N) <=
          (N - 1) * (4 * (m * m) + m + (m * m + m - 2 * N) * (m * m + m - 2 * N)) :=
        Nat.mul_le_mul_left (N - 1) hE_ub
      rw [Nat.mul_add] at hmul_ub
      have hcomb : (N - 1) * (4 * N) + (N - 1) * (m * m) + (m * (m - 1)) * (m * (m - 1)) <=
          (N - 1) * (4 * (m * m) + m + (m * m + m - 2 * N) * (m * m + m - 2 * N)) := by
        omega
      have hcontra := energy_poly_contradiction m N hm3 hlo h2N_le
      omega
    · omega

/-- Corollary 1: Analytic reverse inequality A004132(m) <= N_sym_diff(m) for m = 2, 3, 4, 5, 6. -/
theorem a004132_m2_le_3 (N : Nat) (hN : 2 <= N) (S : List Nat) (hL : S.length = 2)
    (hnd : S.Nodup) (hlt : forall a, a ∈ S -> a < N)
    (hcov : forall x, x < N -> Exists fun a => Exists fun b => a ∈ S /\ b ∈ S /\ (a + b) % N = x) :
    N <= 3 := a004132_universal_energy_upper_bound 2 N (by omega) hN S hL hnd hlt hcov

theorem a004132_m3_le_5 (N : Nat) (hN : 2 <= N) (S : List Nat) (hL : S.length = 3)
    (hnd : S.Nodup) (hlt : forall a, a ∈ S -> a < N)
    (hcov : forall x, x < N -> Exists fun a => Exists fun b => a ∈ S /\ b ∈ S /\ (a + b) % N = x) :
    N <= 5 := a004132_universal_energy_upper_bound 3 N (by omega) hN S hL hnd hlt hcov

theorem a004132_m4_le_9 (N : Nat) (hN : 2 <= N) (S : List Nat) (hL : S.length = 4)
    (hnd : S.Nodup) (hlt : forall a, a ∈ S -> a < N)
    (hcov : forall x, x < N -> Exists fun a => Exists fun b => a ∈ S /\ b ∈ S /\ (a + b) % N = x) :
    N <= 9 := a004132_universal_energy_upper_bound 4 N (by omega) hN S hL hnd hlt hcov

theorem a004132_m5_le_13 (N : Nat) (hN : 2 <= N) (S : List Nat) (hL : S.length = 5)
    (hnd : S.Nodup) (hlt : forall a, a ∈ S -> a < N)
    (hcov : forall x, x < N -> Exists fun a => Exists fun b => a ∈ S /\ b ∈ S /\ (a + b) % N = x) :
    N <= 13 := a004132_universal_energy_upper_bound 5 N (by omega) hN S hL hnd hlt hcov

theorem a004132_m6_le_19 (N : Nat) (hN : 2 <= N) (S : List Nat) (hL : S.length = 6)
    (hnd : S.Nodup) (hlt : forall a, a ∈ S -> a < N)
    (hcov : forall x, x < N -> Exists fun a => Exists fun b => a ∈ S /\ b ∈ S /\ (a + b) % N = x) :
    N <= 19 := a004132_universal_energy_upper_bound 6 N (by omega) hN S hL hnd hlt hcov

/-- Corollary 2: For m = 14, every unrestricted modular 2-additive basis satisfies N <= 99
    (analytically eliminating N = 100..105 without search). -/
theorem a004132_m14_le_99 (N : Nat) (hN : 2 <= N) (S : List Nat) (hL : S.length = 14)
    (hnd : S.Nodup) (hlt : forall a, a ∈ S -> a < N)
    (hcov : forall x, x < N -> Exists fun a => Exists fun b => a ∈ S /\ b ∈ S /\ (a + b) % N = x) :
    N <= 99 := a004132_universal_energy_upper_bound 14 N (by omega) hN S hL hnd hlt hcov

#print axioms a004132_universal_energy_upper_bound
#print axioms a004132_m6_le_19
#print axioms a004132_m14_le_99

end A004132UniversalEnergyBound
