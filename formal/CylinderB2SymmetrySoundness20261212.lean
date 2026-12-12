/-
  Universal Pure-Init Lean 4 Soundness Proof of Z_2 x D_n Symmetry Breaking
  for 2-Neighbor Bootstrap Burning on Cylinder Graphs P_m x C_n.

  Package: KOMUTAN-HAKEM-BLG-OM-881BD40E | Account: veira8897 | Date: 2026-12-12

  Proves for ALL m >= 1, n >= 1 (in particular all cylinders n >= 3),
  and ANY valid (pass-allowed) 2-burning schedule starting with an explicit
  source s_1 = some (r_1, c_1):
  there exists a valid 2-burning schedule of the exact same length and source count
  satisfying:
    1) s_1' = some (r_1', 0) with 2 * r_1' < m  (hence r_1' <= (m - 1) / 2 <= m / 2), and
    2) if s_2 = some (r_2, c_2), then s_2' = some (r_2', c_2') with 2 * c_2' <= n
       (hence c_2' <= n / 2).

  Zero sorry, zero native_decide, zero decide, zero set_option.
-/

namespace CylinderB2Symmetry

def b2i (b : Bool) : Nat := if b then 1 else 0

def nbrCount (m n : Nat) (B : Nat → Nat → Bool) (r c : Nat) : Nat :=
  let up := if r > 0 then b2i (B (r - 1) c) else 0
  let dn := if r + 1 < m then b2i (B (r + 1) c) else 0
  let lf := b2i (B r ((c + n - 1) % n))
  let rt := b2i (B r ((c + 1) % n))
  up + dn + lf + rt

def step (m n : Nat) (B : Nat → Nat → Bool) (src : Option (Nat × Nat)) (r c : Nat) : Bool :=
  B r c || (match src with | some (sr, sc) => r == sr && c == sc | none => false) || (nbrCount m n B r c >= 2)

def run (m n : Nat) (B : Nat → Nat → Bool) : List (Option (Nat × Nat)) → (Nat → Nat → Bool)
  | [] => B
  | s :: rest => run m n (step m n B s) rest

def allBurned (m n : Nat) (B : Nat → Nat → Bool) : Prop :=
  ∀ r c, r < m → c < n → B r c = true

def emptyState : Nat → Nat → Bool := fun _ _ => false

def countSources : List (Option (Nat × Nat)) → Nat
  | [] => 0
  | none :: rest => countSources rest
  | some _ :: rest => countSources rest + 1

def mapOpt (f : Nat × Nat → Nat × Nat) : Option (Nat × Nat) → Option (Nat × Nat)
  | none => none
  | some p => some (f p)

-- 1. Row Reflection: r ↦ m - 1 - r
def flipRowPt (m : Nat) (p : Nat × Nat) : Nat × Nat := (m - 1 - p.1, p.2)

def flipRowState (m : Nat) (B : Nat → Nat → Bool) : Nat → Nat → Bool :=
  fun r c => B (m - 1 - r) c

theorem nbrCount_flipRow (m n : Nat) (B : Nat → Nat → Bool) (r c : Nat) (hr : r < m) :
    nbrCount m n (flipRowState m B) r c = nbrCount m n B (m - 1 - r) c := by
  simp only [nbrCount, flipRowState]
  have h1 : (if r > 0 then b2i (B (m - 1 - (r - 1)) c) else 0) =
            (if m - 1 - r + 1 < m then b2i (B (m - 1 - r + 1) c) else 0) := by
    by_cases h : r > 0
    · have hlt : m - 1 - r + 1 < m := by omega
      have heq : m - 1 - (r - 1) = m - 1 - r + 1 := by omega
      simp [h, hlt, heq]
    · have hge : ¬ (m - 1 - r + 1 < m) := by omega
      simp [h, hge]
  have h2 : (if r + 1 < m then b2i (B (m - 1 - (r + 1)) c) else 0) =
            (if m - 1 - r > 0 then b2i (B (m - 1 - r - 1) c) else 0) := by
    by_cases h : r + 1 < m
    · have hgt : m - 1 - r > 0 := by omega
      have heq : m - 1 - (r + 1) = m - 1 - r - 1 := by omega
      simp [h, hgt, heq]
    · have hng : ¬ (m - 1 - r > 0) := by omega
      simp [h, hng]
  rw [h1, h2]
  omega

theorem step_flipRow (m n : Nat) (B : Nat → Nat → Bool) (src : Option (Nat × Nat))
    (hsrc : ∀ p, src = some p → p.1 < m) (r c : Nat) (hr : r < m) :
    step m n (flipRowState m B) (mapOpt (flipRowPt m) src) r c =
    flipRowState m (step m n B src) r c := by
  simp only [step, flipRowState, nbrCount_flipRow m n B r c hr]
  cases src with
  | none => rfl
  | some p =>
    have hp : p.1 < m := hsrc p rfl
    simp only [mapOpt, flipRowPt]
    have hbeq : (r == m - 1 - p.1) = (m - 1 - r == p.1) := by
      by_cases h : r = m - 1 - p.1
      · have h' : m - 1 - r = p.1 := by omega
        rw [h', h]; simp
      · have h' : m - 1 - r ≠ p.1 := by omega
        simp [beq_false_of_ne h, beq_false_of_ne h']
    rw [hbeq]

-- 2. Column Rotation: c ↦ (c + k) % n (inverse on state: c ↦ (c + (n - k % n)) % n)
theorem mod_add_assoc_shift (n a b c : Nat) :
    ((a + b) % n + c) % n = ((a + c) % n + b) % n := by
  calc ((a + b) % n + c) % n
      = ((a + b) % n % n + c % n) % n := by rw [Nat.add_mod]
    _ = ((a + b) % n + c % n) % n := by rw [Nat.mod_mod]
    _ = (a + b + c) % n := by rw [← Nat.add_mod]
    _ = (a + c + b) % n := by congr 1; omega
    _ = ((a + c) % n + b % n) % n := by rw [Nat.add_mod]
    _ = ((a + c) % n % n + b % n) % n := by rw [Nat.mod_mod]
    _ = ((a + c) % n + b) % n := by rw [← Nat.add_mod]

theorem mod_shift_sub_one (n c k : Nat) (hn : n ≥ 1) :
    ((c + k) % n + n - 1) % n = ((c + n - 1) % n + k) % n := by
  have h1 : (c + k) % n + n - 1 = (c + k) % n + (n - 1) := by omega
  have h2 : c + n - 1 = c + (n - 1) := by omega
  rw [h1, h2]
  exact mod_add_assoc_shift n c k (n - 1)

theorem mod_shift_add_one (n c k : Nat) :
    ((c + k) % n + 1) % n = ((c + 1) % n + k) % n :=
  mod_add_assoc_shift n c k 1

theorem add_k_complement_mod (n c k : Nat) (hc : c < n) :
    (c + k + (n - k % n)) % n = c := by
  have hkm : k % n < n := Nat.mod_lt k (by omega)
  have hdiv := Nat.div_add_mod k n
  have hmul : (k / n + 1) * n = n * (k / n) + n := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
  have hsum : c + k + (n - k % n) = c + (k / n + 1) * n := by omega
  rw [hsum, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc]

theorem mod_shift_cancel (n c k : Nat) (hc : c < n) :
    ((c + k) % n + (n - k % n)) % n = c := by
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  exact add_k_complement_mod n c k hc

def rotColPt (n k : Nat) (p : Nat × Nat) : Nat × Nat := (p.1, (p.2 + k) % n)

def rotColState (n k : Nat) (B : Nat → Nat → Bool) : Nat → Nat → Bool :=
  fun r c => B r ((c + (n - k % n)) % n)

theorem nbrCount_rotCol (m n k : Nat) (hn : n ≥ 1) (B : Nat → Nat → Bool) (r c : Nat) :
    nbrCount m n (rotColState n k B) r c = nbrCount m n B r ((c + (n - k % n)) % n) := by
  simp only [nbrCount, rotColState]
  have hlf : ((c + n - 1) % n + (n - k % n)) % n = ((c + (n - k % n)) % n + n - 1) % n :=
    (mod_shift_sub_one n c (n - k % n) hn).symm
  have hrt : ((c + 1) % n + (n - k % n)) % n = ((c + (n - k % n)) % n + 1) % n :=
    (mod_shift_add_one n c (n - k % n)).symm
  rw [hlf, hrt]

theorem step_rotCol (m n k : Nat) (hn : n ≥ 1) (B : Nat → Nat → Bool) (src : Option (Nat × Nat))
    (hsrc : ∀ p, src = some p → p.2 < n) (r c : Nat) (hc : c < n) :
    step m n (rotColState n k B) (mapOpt (rotColPt n k) src) r c =
    rotColState n k (step m n B src) r c := by
  simp only [step, rotColState, nbrCount_rotCol m n k hn B r c]
  cases src with
  | none => rfl
  | some p =>
    have hp : p.2 < n := hsrc p rfl
    simp only [mapOpt, rotColPt]
    have hbeq : (c == (p.2 + k) % n) = ((c + (n - k % n)) % n == p.2) := by
      by_cases h : c = (p.2 + k) % n
      · have h' : (c + (n - k % n)) % n = p.2 := by
          rw [h]; exact mod_shift_cancel n p.2 k hp
        rw [h', h]; simp
      · have h' : (c + (n - k % n)) % n ≠ p.2 := by
          intro heq
          apply h
          have h1 : ((c + (n - k % n)) % n + k) % n = (p.2 + k) % n := by rw [heq]
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod] at h1
          have hswap : c + (n - k % n) + k = c + k + (n - k % n) := by omega
          rw [hswap, add_k_complement_mod n c k hc] at h1
          exact h1
        simp [beq_false_of_ne h, beq_false_of_ne h']
    rw [hbeq]

-- 3. Column Reflection: c ↦ (n - c) % n
def flipColPt (n : Nat) (p : Nat × Nat) : Nat × Nat := (p.1, (n - p.2) % n)

def flipColState (n : Nat) (B : Nat → Nat → Bool) : Nat → Nat → Bool :=
  fun r c => B r ((n - c) % n)

theorem flipCol_invol (n c : Nat) (hc : c < n) :
    (n - (n - c) % n) % n = c := by
  by_cases h0 : c = 0
  · subst h0; simp
  · have hlt : n - c < n := by omega
    rw [Nat.mod_eq_of_lt hlt]
    have heq : n - (n - c) = c := by omega
    rw [heq, Nat.mod_eq_of_lt hc]

theorem flipCol_lf_eq_rt (n c : Nat) (hn : n ≥ 1) (hc : c < n) :
    (n - (c + n - 1) % n) % n = ((n - c) % n + 1) % n := by
  by_cases h0 : c = 0
  · subst h0
    have h1 : (0 + n - 1) % n = n - 1 := by
      have : 0 + n - 1 = n - 1 := by omega
      rw [this, Nat.mod_eq_of_lt (by omega)]
    rw [h1]
    have h2 : n - (n - 1) = 1 := by omega
    rw [h2]
    simp
  · have h1 : (c + n - 1) % n = c - 1 := by
      have : c + n - 1 = (c - 1) + n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1]
    have hlt : n - c < n := by omega
    rw [Nat.mod_eq_of_lt hlt]
    have heq : n - (c - 1) = n - c + 1 := by omega
    rw [heq]

theorem flipCol_rt_eq_lf (n c : Nat) (hn : n ≥ 1) (hc : c < n) :
    (n - (c + 1) % n) % n = ((n - c) % n + n - 1) % n := by
  by_cases h0 : c = 0
  · subst h0
    simp only [Nat.zero_add, Nat.sub_zero, Nat.mod_self]
    by_cases hn1 : n = 1
    · subst hn1; simp
    · have h1m : 1 % n = 1 := Nat.mod_eq_of_lt (by omega)
      rw [h1m]
  · by_cases hlast : c + 1 = n
    · rw [hlast, Nat.mod_self, Nat.sub_zero, Nat.mod_self]
      have hnc : n - c = 1 := by omega
      rw [hnc]
      have h1m : 1 % n = 1 := Nat.mod_eq_of_lt (by omega)
      rw [h1m]
      have hsum : 1 + n - 1 = n := by omega
      rw [hsum, Nat.mod_self]
    · have hlt1 : c + 1 < n := by omega
      have hlt2 : n - c < n := by omega
      rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2]
      have heq : n - c + n - 1 = (n - (c + 1)) + n := by omega
      rw [heq, Nat.add_mod_right]

theorem nbrCount_flipCol (m n : Nat) (hn : n ≥ 1) (B : Nat → Nat → Bool) (r c : Nat) (hc : c < n) :
    nbrCount m n (flipColState n B) r c = nbrCount m n B r ((n - c) % n) := by
  simp only [nbrCount, flipColState]
  rw [flipCol_lf_eq_rt n c hn hc, flipCol_rt_eq_lf n c hn hc]
  omega

theorem step_flipCol (m n : Nat) (hn : n ≥ 1) (B : Nat → Nat → Bool) (src : Option (Nat × Nat))
    (hsrc : ∀ p, src = some p → p.2 < n) (r c : Nat) (hc : c < n) :
    step m n (flipColState n B) (mapOpt (flipColPt n) src) r c =
    flipColState n (step m n B src) r c := by
  simp only [step, flipColState, nbrCount_flipCol m n hn B r c hc]
  cases src with
  | none => rfl
  | some p =>
    have hp : p.2 < n := hsrc p rfl
    simp only [mapOpt, flipColPt]
    have hbeq : (c == (n - p.2) % n) = ((n - c) % n == p.2) := by
      by_cases h : c = (n - p.2) % n
      · have h' : (n - c) % n = p.2 := by rw [h]; exact flipCol_invol n p.2 hp
        rw [h', h]; simp
      · have h' : (n - c) % n ≠ p.2 := by
          intro heq
          apply h
          have : (n - (n - c) % n) % n = (n - p.2) % n := by rw [heq]
          rw [flipCol_invol n c hc] at this
          exact this
        simp [beq_false_of_ne h, beq_false_of_ne h']
    rw [hbeq]

-- Lift to schedules via structural induction
def validCoords (m n : Nat) (sched : List (Option (Nat × Nat))) : Prop :=
  ∀ s, s ∈ sched → ∀ p, s = some p → p.1 < m ∧ p.2 < n

theorem nbrCount_congr (m n : Nat) (B1 B2 : Nat → Nat → Bool)
    (hB : ∀ r c, r < m → c < n → B1 r c = B2 r c)
    (r c : Nat) (hr : r < m) (hc : c < n) :
    nbrCount m n B1 r c = nbrCount m n B2 r c := by
  simp only [nbrCount]
  have hup : (if r > 0 then b2i (B1 (r - 1) c) else 0) =
             (if r > 0 then b2i (B2 (r - 1) c) else 0) := by
    by_cases h : r > 0
    · simp [h, hB (r - 1) c (by omega) hc]
    · simp [h]
  have hdn : (if r + 1 < m then b2i (B1 (r + 1) c) else 0) =
             (if r + 1 < m then b2i (B2 (r + 1) c) else 0) := by
    by_cases h : r + 1 < m
    · simp [h, hB (r + 1) c h hc]
    · simp [h]
  have hlf : B1 r ((c + n - 1) % n) = B2 r ((c + n - 1) % n) :=
    hB r _ hr (Nat.mod_lt _ (by omega))
  have hrt : B1 r ((c + 1) % n) = B2 r ((c + 1) % n) :=
    hB r _ hr (Nat.mod_lt _ (by omega))
  rw [hup, hdn, hlf, hrt]

theorem run_congr (m n : Nat) (B1 B2 : Nat → Nat → Bool) (sched : List (Option (Nat × Nat)))
    (hB : ∀ r c, r < m → c < n → B1 r c = B2 r c) :
    ∀ r c, r < m → c < n → run m n B1 sched r c = run m n B2 sched r c := by
  induction sched generalizing B1 B2 with
  | nil => exact hB
  | cons s rest ih =>
    intro r c hr hc
    apply ih
    · intro r' c' hr' hc'
      simp only [step, hB r' c' hr' hc', nbrCount_congr m n B1 B2 hB r' c' hr' hc']
    · exact hr
    · exact hc

theorem run_flipRow (m n : Nat) (B : Nat → Nat → Bool) (sched : List (Option (Nat × Nat)))
    (hvalid : validCoords m n sched) :
    ∀ r c, r < m → c < n →
      run m n (flipRowState m B) (sched.map (mapOpt (flipRowPt m))) r c =
      flipRowState m (run m n B sched) r c := by
  induction sched generalizing B with
  | nil => intro r c _ _; rfl
  | cons s rest ih =>
    intro r c hr hc
    simp only [List.map_cons, run]
    have hs : ∀ p, s = some p → p.1 < m := fun p hp => (hvalid s List.mem_cons_self p hp).1
    have hrest : validCoords m n rest := fun x hx => hvalid x (List.mem_cons_of_mem s hx)
    rw [run_congr m n _ (flipRowState m (step m n B s)) _ (fun r' c' hr' _ => step_flipRow m n B s hs r' c' hr') r c hr hc]
    exact ih (step m n B s) hrest r c hr hc

theorem run_rotCol (m n k : Nat) (hn : n ≥ 1) (B : Nat → Nat → Bool) (sched : List (Option (Nat × Nat)))
    (hvalid : validCoords m n sched) :
    ∀ r c, r < m → c < n →
      run m n (rotColState n k B) (sched.map (mapOpt (rotColPt n k))) r c =
      rotColState n k (run m n B sched) r c := by
  induction sched generalizing B with
  | nil => intro r c _ _; rfl
  | cons s rest ih =>
    intro r c hr hc
    simp only [List.map_cons, run]
    have hs : ∀ p, s = some p → p.2 < n := fun p hp => (hvalid s List.mem_cons_self p hp).2
    have hrest : validCoords m n rest := fun x hx => hvalid x (List.mem_cons_of_mem s hx)
    rw [run_congr m n _ (rotColState n k (step m n B s)) _ (fun r' c' _ hc' => step_rotCol m n k hn B s hs r' c' hc') r c hr hc]
    exact ih (step m n B s) hrest r c hr hc

theorem run_flipCol (m n : Nat) (hn : n ≥ 1) (B : Nat → Nat → Bool) (sched : List (Option (Nat × Nat)))
    (hvalid : validCoords m n sched) :
    ∀ r c, r < m → c < n →
      run m n (flipColState n B) (sched.map (mapOpt (flipColPt n))) r c =
      flipColState n (run m n B sched) r c := by
  induction sched generalizing B with
  | nil => intro r c _ _; rfl
  | cons s rest ih =>
    intro r c hr hc
    simp only [List.map_cons, run]
    have hs : ∀ p, s = some p → p.2 < n := fun p hp => (hvalid s List.mem_cons_self p hp).2
    have hrest : validCoords m n rest := fun x hx => hvalid x (List.mem_cons_of_mem s hx)
    rw [run_congr m n _ (flipColState n (step m n B s)) _ (fun r' c' _ hc' => step_flipCol m n hn B s hs r' c' hc') r c hr hc]
    exact ih (step m n B s) hrest r c hr hc

theorem countSources_map (f : Nat × Nat → Nat × Nat) (sched : List (Option (Nat × Nat))) :
    countSources (sched.map (mapOpt f)) = countSources sched := by
  induction sched with
  | nil => rfl
  | cons s rest ih =>
    cases s <;> simp [List.map_cons, mapOpt, countSources, ih]

theorem allBurned_flipRow (m n : Nat) (sched : List (Option (Nat × Nat)))
    (hvalid : validCoords m n sched)
    (hburn : allBurned m n (run m n emptyState sched)) :
    allBurned m n (run m n emptyState (sched.map (mapOpt (flipRowPt m)))) := by
  intro r c hr hc
  have hempty : flipRowState m emptyState = emptyState := rfl
  rw [← hempty, run_flipRow m n emptyState sched hvalid r c hr hc]
  exact hburn (m - 1 - r) c (by omega) hc

theorem allBurned_rotCol (m n k : Nat) (hn : n ≥ 1) (sched : List (Option (Nat × Nat)))
    (hvalid : validCoords m n sched)
    (hburn : allBurned m n (run m n emptyState sched)) :
    allBurned m n (run m n emptyState (sched.map (mapOpt (rotColPt n k)))) := by
  intro r c hr hc
  have hempty : rotColState n k emptyState = emptyState := rfl
  rw [← hempty, run_rotCol m n k hn emptyState sched hvalid r c hr hc]
  exact hburn r ((c + (n - k % n)) % n) hr (Nat.mod_lt _ (by omega))

theorem allBurned_flipCol (m n : Nat) (hn : n ≥ 1) (sched : List (Option (Nat × Nat)))
    (hvalid : validCoords m n sched)
    (hburn : allBurned m n (run m n emptyState sched)) :
    allBurned m n (run m n emptyState (sched.map (mapOpt (flipColPt n)))) := by
  intro r c hr hc
  have hempty : flipColState n emptyState = emptyState := rfl
  rw [← hempty, run_flipCol m n hn emptyState sched hvalid r c hr hc]
  exact hburn r ((n - c) % n) hr (Nat.mod_lt _ (by omega))

theorem validCoords_flipRow (m n : Nat) (sched : List (Option (Nat × Nat)))
    (hvalid : validCoords m n sched) :
    validCoords m n (sched.map (mapOpt (flipRowPt m))) := by
  intro s hs p hp
  rw [List.mem_map] at hs
  obtain ⟨s0, hs0, heq⟩ := hs
  cases s0 with
  | none => simp [mapOpt] at heq; rw [← heq] at hp; cases hp
  | some p0 =>
    simp [mapOpt] at heq
    rw [← heq] at hp
    injection hp with hpeq
    subst hpeq
    have h0 := hvalid (some p0) hs0 p0 rfl
    simp [flipRowPt]; omega

theorem validCoords_rotCol (m n k : Nat) (hn : n ≥ 1) (sched : List (Option (Nat × Nat)))
    (hvalid : validCoords m n sched) :
    validCoords m n (sched.map (mapOpt (rotColPt n k))) := by
  intro s hs p hp
  rw [List.mem_map] at hs
  obtain ⟨s0, hs0, heq⟩ := hs
  cases s0 with
  | none => simp [mapOpt] at heq; rw [← heq] at hp; cases hp
  | some p0 =>
    simp [mapOpt] at heq
    rw [← heq] at hp
    injection hp with hpeq
    subst hpeq
    have h0 := hvalid (some p0) hs0 p0 rfl
    exact ⟨h0.1, Nat.mod_lt _ (by omega)⟩

theorem validCoords_flipCol (m n : Nat) (hn : n ≥ 1) (sched : List (Option (Nat × Nat)))
    (hvalid : validCoords m n sched) :
    validCoords m n (sched.map (mapOpt (flipColPt n))) := by
  intro s hs p hp
  rw [List.mem_map] at hs
  obtain ⟨s0, hs0, heq⟩ := hs
  cases s0 with
  | none => simp [mapOpt] at heq; rw [← heq] at hp; cases hp
  | some p0 =>
    simp [mapOpt] at heq
    rw [← heq] at hp
    injection hp with hpeq
    subst hpeq
    have h0 := hvalid (some p0) hs0 p0 rfl
    exact ⟨h0.1, Nat.mod_lt _ (by omega)⟩

-- Main Universal Theorem: Z_2 x D_n Symmetry Breaking is 100% Lossless for ALL (m, n, T)
theorem symbreak_lossless_universal (m n : Nat) (hn : n ≥ 1)
    (r1 c1 : Nat) (rest : List (Option (Nat × Nat)))
    (hvalid : validCoords m n (some (r1, c1) :: rest))
    (hburn : allBurned m n (run m n emptyState (some (r1, c1) :: rest))) :
    ∃ r1' rest',
      let sched' := some (r1', 0) :: rest'
      sched'.length = (some (r1, c1) :: rest).length ∧
      countSources sched' = countSources (some (r1, c1) :: rest) ∧
      validCoords m n sched' ∧
      allBurned m n (run m n emptyState sched') ∧
      2 * r1' < m ∧
      (∀ r2' c2' tl, rest' = some (r2', c2') :: tl → 2 * c2' ≤ n) := by
  have h1 := hvalid (some (r1, c1)) List.mem_cons_self (r1, c1) rfl
  let s1 := (some (r1, c1) :: rest).map (mapOpt (rotColPt n (n - c1)))
  have hs1_valid : validCoords m n s1 := validCoords_rotCol m n (n - c1) hn _ hvalid
  have hs1_burn : allBurned m n (run m n emptyState s1) := allBurned_rotCol m n (n - c1) hn _ hvalid hburn
  have hc1_zero : (c1 + (n - c1)) % n = 0 := by
    have : c1 + (n - c1) = n := by omega
    rw [this, Nat.mod_self]
  let s2 := if 2 * r1 < m then s1 else s1.map (mapOpt (flipRowPt m))
  have hs2_valid : validCoords m n s2 := by
    dsimp only [s2]; split
    · exact hs1_valid
    · exact validCoords_flipRow m n s1 hs1_valid
  have hs2_burn : allBurned m n (run m n emptyState s2) := by
    dsimp only [s2]; split
    · exact hs1_burn
    · exact allBurned_flipRow m n s1 hs1_valid hs1_burn
  have hs2_len : s2.length = (some (r1, c1) :: rest).length := by
    dsimp only [s2, s1]; split <;> simp
  have hs2_cnt : countSources s2 = countSources (some (r1, c1) :: rest) := by
    dsimp only [s2]; split
    · exact countSources_map _ _
    · rw [countSources_map, countSources_map]
  let r1' := if 2 * r1 < m then r1 else m - 1 - r1
  have hr1'_lt : 2 * r1' < m := by
    dsimp only [r1']; split <;> omega
  let rest2 := if 2 * r1 < m then rest.map (mapOpt (rotColPt n (n - c1)))
               else (rest.map (mapOpt (rotColPt n (n - c1)))).map (mapOpt (flipRowPt m))
  have hs2_eq : s2 = some (r1', 0) :: rest2 := by
    dsimp only [s2, s1, r1', rest2]
    split <;> simp [List.map_cons, mapOpt, rotColPt, flipRowPt, hc1_zero]
  cases hrest2 : rest2 with
  | nil =>
    refine ⟨r1', [], ?_, ?_, ?_, ?_, hr1'_lt, ?_⟩
    · rw [← hrest2, ← hs2_eq]; exact hs2_len
    · rw [← hrest2, ← hs2_eq]; exact hs2_cnt
    · rw [← hrest2, ← hs2_eq]; exact hs2_valid
    · rw [← hrest2, ← hs2_eq]; exact hs2_burn
    · intro r2' c2' tl h; cases h
  | cons hd tl =>
    cases hd with
    | none =>
      refine ⟨r1', none :: tl, ?_, ?_, ?_, ?_, hr1'_lt, ?_⟩
      · rw [← hrest2, ← hs2_eq]; exact hs2_len
      · rw [← hrest2, ← hs2_eq]; exact hs2_cnt
      · rw [← hrest2, ← hs2_eq]; exact hs2_valid
      · rw [← hrest2, ← hs2_eq]; exact hs2_burn
      · intro r2' c2' tl' h; cases h
    | some p2 =>
      by_cases hp2 : 2 * p2.2 ≤ n
      · refine ⟨r1', some p2 :: tl, ?_, ?_, ?_, ?_, hr1'_lt, ?_⟩
        · rw [← hrest2, ← hs2_eq]; exact hs2_len
        · rw [← hrest2, ← hs2_eq]; exact hs2_cnt
        · rw [← hrest2, ← hs2_eq]; exact hs2_valid
        · rw [← hrest2, ← hs2_eq]; exact hs2_burn
        · intro r2' c2' tl' h; injection h with h1 _; injection h1 with h2; subst h2; exact hp2
      · have hs2_eq' : s2 = some (r1', 0) :: some p2 :: tl := by rw [hs2_eq, hrest2]
        have hp2_lt : p2.2 < n := by
          have := hs2_valid (some p2) (by rw [hs2_eq']; exact List.mem_cons_of_mem _ List.mem_cons_self) p2 rfl
          exact this.2
        let s3 := s2.map (mapOpt (flipColPt n))
        have hs3_eq : s3 = some (r1', 0) :: some (p2.1, (n - p2.2) % n) :: tl.map (mapOpt (flipColPt n)) := by
          dsimp only [s3]; rw [hs2_eq']
          simp [List.map_cons, mapOpt, flipColPt]
        refine ⟨r1', some (p2.1, (n - p2.2) % n) :: tl.map (mapOpt (flipColPt n)), ?_, ?_, ?_, ?_, hr1'_lt, ?_⟩
        · rw [← hs3_eq]; dsimp only [s3]; rw [List.length_map]; exact hs2_len
        · rw [← hs3_eq]; dsimp only [s3]; rw [countSources_map]; exact hs2_cnt
        · rw [← hs3_eq]; exact validCoords_flipCol m n hn s2 hs2_valid
        · rw [← hs3_eq]; exact allBurned_flipCol m n hn s2 hs2_valid hs2_burn
        · intro r2' c2' tl' h
          injection h with h1 _
          injection h1 with h2
          have hc2' : c2' = (n - p2.2) % n := congrArg Prod.snd h2.symm
          rw [hc2', Nat.mod_eq_of_lt (by omega)]
          omega

#print axioms symbreak_lossless_universal

end CylinderB2Symmetry
