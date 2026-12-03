-- IS-BLG-2F8D57D2: Independent Referee Audit & Extension of Erdos Problem 709 Exact Small Values
-- Package: SAAT-hortazork-202612031105 | Topic: KONU-10-DISIPLINLERARASI-BILIM
-- Toolchain: Lean 4.36.0 Pure-Init (--trust=0 -DautoImplicit=false -DwarningAsError=true)
-- Currency / KURAL-3: 0.0000 USD, zero byte-36 characters.

set_option autoImplicit false
set_option warningAsError true

namespace AlpLab.Erdos709HakemAudit

-- 1. Constructive pairwise-distinct predicate and finite list pigeonhole

inductive AllDistinct {α : Type} : List α → Prop where
  | nil : AllDistinct []
  | cons {x : α} {xs : List α} :
      (∀ y ∈ xs, y ≠ x) → AllDistinct xs → AllDistinct (x :: xs)

def eraseOne {α : Type} [DecidableEq α] (v : α) : List α → List α
  | [] => []
  | y :: ys => if v = y then ys else y :: eraseOne v ys

theorem eraseOne_length_succ {α : Type} [DecidableEq α] (v : α) :
    ∀ (ys : List α), v ∈ ys → (eraseOne v ys).length + 1 = ys.length
  | [], h => nomatch h
  | y :: ys, h =>
    if hvy : v = y then by
      simp [eraseOne, hvy]
    else
      match List.mem_cons.mp h with
      | Or.inl hvy' => False.elim (hvy hvy')
      | Or.inr hmem => by
        simp [eraseOne, hvy]
        have ih := eraseOne_length_succ v ys hmem
        omega

theorem mem_eraseOne_of_ne {α : Type} [DecidableEq α] {u v : α} (hne : u ≠ v) :
    ∀ (ys : List α), u ∈ ys → u ∈ eraseOne v ys
  | [], h => nomatch h
  | y :: ys, h =>
    if hvy : v = y then
      match List.mem_cons.mp h with
      | Or.inl huy => False.elim (hne (huy.trans hvy.symm))
      | Or.inr hmem => by simp [eraseOne, hvy, hmem]
    else
      match List.mem_cons.mp h with
      | Or.inl huy => by
        simp [eraseOne, hvy]
        exact Or.inl huy
      | Or.inr hmem => by
        simp [eraseOne, hvy]
        exact Or.inr (mem_eraseOne_of_ne hne ys hmem)

theorem allDistinct_subset_length_le {α : Type} [DecidableEq α] :
    ∀ (xs ys : List α), AllDistinct xs → (∀ x ∈ xs, x ∈ ys) → xs.length ≤ ys.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, ys, AllDistinct.cons hnot hdist, hsub => by
    have hx : x ∈ ys := hsub x (List.mem_cons.mpr (Or.inl rfl))
    have hsub' : ∀ z ∈ xs, z ∈ eraseOne x ys := fun z hz =>
      mem_eraseOne_of_ne (hnot z hz) ys (hsub z (List.mem_cons.mpr (Or.inr hz)))
    have ih := allDistinct_subset_length_le xs (eraseOne x ys) hdist hsub'
    have hlen := eraseOne_length_succ x ys hx
    simp
    omega

theorem allDistinct_map_of_injOn {α β : Type} (f : α → β) :
    ∀ (xs : List α),
      AllDistinct xs →
      (∀ u ∈ xs, ∀ v ∈ xs, f u = f v → u = v) →
      AllDistinct (xs.map f)
  | [], AllDistinct.nil, _ => AllDistinct.nil
  | x :: xs, AllDistinct.cons hnot hdist, hinj =>
    AllDistinct.cons
      (fun y hy hfy => by
        rcases List.mem_map.mp hy with ⟨z, hz, rfl⟩
        have hzx : z = x := hinj z (List.mem_cons.mpr (Or.inr hz)) x (List.mem_cons.mpr (Or.inl rfl)) hfy
        exact hnot z hz hzx)
      (allDistinct_map_of_injOn f xs hdist (fun u hu v hv huv =>
        hinj u (List.mem_cons.mpr (Or.inr hu)) v (List.mem_cons.mpr (Or.inr hv)) huv))

-- 2. Cartesian product list for the Midpoint-Straddling Bipartite Injection

def prodList {α β : Type} : List α → List β → List (α × β)
  | [], _ => []
  | x :: xs, ys => (ys.map (fun y => (x, y))) ++ prodList xs ys

theorem prodList_length {α β : Type} :
    ∀ (xs : List α) (ys : List β), (prodList xs ys).length = xs.length * ys.length
  | [], _ => by simp [prodList]
  | x :: xs, ys => by
    simp [prodList, prodList_length xs ys, Nat.succ_mul]
    omega

theorem mem_prodList {α β : Type} {a : α} {b : β} :
    ∀ (xs : List α) (ys : List β), a ∈ xs → b ∈ ys → (a, b) ∈ prodList xs ys
  | [], _, ha, _ => nomatch ha
  | x :: xs, ys, ha, hb =>
    match List.mem_cons.mp ha with
    | Or.inl hax => by
      subst hax
      simp [prodList]
      exact Or.inl hb
    | Or.inr haxs => by
      simp [prodList]
      exact Or.inr (mem_prodList xs ys haxs hb)

-- 3. Elementary quadratic AM-GM bound in Nat: 4 * (a * b) <= (a + b)^2

theorem four_mul_le_sq_step (u : Nat) :
    ∀ (d : Nat), 4 * (u * (u + d)) ≤ (2 * u + d) * (2 * u + d)
  | 0 => by
    have h2 : (2 * u) * (2 * u) = 4 * (u * u) := by
      calc
        (2 * u) * (2 * u) = 2 * (u * (2 * u)) := by rw [Nat.mul_assoc]
        _ = 2 * (2 * (u * u)) := by rw [Nat.mul_left_comm u 2 u]
        _ = 4 * (u * u) := by rw [← Nat.mul_assoc]
    simp [h2]
  | d + 1 => by
    have ih := four_mul_le_sq_step u d
    have h_assoc : u + (d + 1) = (u + d) + 1 := by omega
    have h_lhs : 4 * (u * (u + (d + 1))) = 4 * (u * (u + d)) + 4 * u := by
      rw [h_assoc, Nat.mul_add u (u + d) 1, Nat.mul_one, Nat.mul_add 4 (u * (u + d)) u]
    have h_sum : 2 * u + (d + 1) = (2 * u + d) + 1 := by omega
    have h_rhs : (2 * u + (d + 1)) * (2 * u + (d + 1)) =
        (2 * u + d) * (2 * u + d) + (2 * u + d) + (2 * u + d) + 1 := by
      calc
        (2 * u + (d + 1)) * (2 * u + (d + 1))
            = ((2 * u + d) + 1) * ((2 * u + d) + 1) := by rw [h_sum]
        _ = ((2 * u + d) + 1) * (2 * u + d) + ((2 * u + d) + 1) := by
              rw [Nat.mul_add, Nat.mul_one]
        _ = (2 * u + d) * (2 * u + d) + (2 * u + d) + (2 * u + d) + 1 := by
              rw [Nat.add_mul, Nat.one_mul]
              omega
    rw [h_lhs, h_rhs]
    omega

theorem four_mul_le_sq_add (a b : Nat) : 4 * (a * b) ≤ (a + b) * (a + b) := by
  if hab : a ≤ b then
    have h := four_mul_le_sq_step a (b - a)
    have heq1 : a + (b - a) = b := by omega
    have heq2 : 2 * a + (b - a) = a + b := by omega
    rw [heq1, heq2] at h
    exact h
  else
    have h := four_mul_le_sq_step b (a - b)
    have heq1 : b + (a - b) = a := by omega
    have heq2 : 2 * b + (a - b) = a + b := by omega
    rw [heq1, heq2, Nat.mul_comm b a] at h
    exact h

-- 4. Midpoint-Straddling Injection Lemma for Erdos Problem 709

def straddleU (start mMax b : Nat) : Nat := ((start + mMax) / b) * b
def straddleV (start mMax b : Nat) : Nat := straddleU start mMax b + b

theorem straddle_properties (start mMax b : Nat) (hb1 : 1 ≤ b) (hbM : b ≤ mMax) :
    (start + 1 ≤ straddleU start mMax b) ∧
    (straddleU start mMax b ≤ start + mMax) ∧
    (start + mMax + 1 ≤ straddleV start mMax b) ∧
    (straddleV start mMax b ≤ start + 2 * mMax) ∧
    (b ∣ straddleU start mMax b) ∧
    (b ∣ straddleV start mMax b) := by
  have hbpos : 0 < b := by omega
  have hdiv : b * ((start + mMax) / b) + (start + mMax) % b = start + mMax :=
    Nat.div_add_mod (start + mMax) b
  have hmod : (start + mMax) % b < b := Nat.mod_lt (start + mMax) hbpos
  have hcomm : b * ((start + mMax) / b) = straddleU start mMax b := by
    unfold straddleU
    exact Nat.mul_comm b ((start + mMax) / b)
  rw [hcomm] at hdiv
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · omega
  · omega
  · unfold straddleV; omega
  · unfold straddleV; omega
  · exact ⟨(start + mMax) / b, by unfold straddleU; exact Nat.mul_comm _ _⟩
  · refine ⟨(start + mMax) / b + 1, ?_⟩
    unfold straddleV straddleU
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm b _]

theorem straddle_injective (start mMax b1 b2 : Nat)
    (hu : straddleU start mMax b1 = straddleU start mMax b2)
    (hv : straddleV start mMax b1 = straddleV start mMax b2) : b1 = b2 := by
  unfold straddleV at hv
  omega

-- 5. Partition filters and unconditional Hall bounds for k = 2 (n <= 5) and k = 3 (n <= 9)

def filterLe (cut : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => if x ≤ cut then x :: filterLe cut xs else filterLe cut xs

def filterGt (cut : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => if x ≤ cut then filterGt cut xs else x :: filterGt cut xs

theorem filterLe_gt_length (cut : Nat) :
    ∀ (xs : List Nat), (filterLe cut xs).length + (filterGt cut xs).length = xs.length
  | [] => rfl
  | x :: xs => by
    have ih := filterLe_gt_length cut xs
    if hx : x ≤ cut then
      simp [filterLe, filterGt, hx]
      omega
    else
      simp [filterLe, filterGt, hx]
      omega

theorem mem_filterLe (cut x : Nat) (hle : x ≤ cut) :
    ∀ (xs : List Nat), x ∈ xs → x ∈ filterLe cut xs
  | [], h => nomatch h
  | y :: ys, h =>
    match List.mem_cons.mp h with
    | Or.inl hxy => by
      subst hxy
      simp [filterLe, hle]
    | Or.inr hmem =>
      if hy : y ≤ cut then by
        simp [filterLe, hy]
        exact Or.inr (mem_filterLe cut x hle ys hmem)
      else by
        simp [filterLe, hy]
        exact mem_filterLe cut x hle ys hmem

theorem mem_filterGt (cut x : Nat) (hgt : ¬ (x ≤ cut)) :
    ∀ (xs : List Nat), x ∈ xs → x ∈ filterGt cut xs
  | [], h => nomatch h
  | y :: ys, h =>
    match List.mem_cons.mp h with
    | Or.inl hxy => by
      subst hxy
      simp [filterGt, hgt]
    | Or.inr hmem =>
      if hy : y ≤ cut then by
        simp [filterGt, hy]
        exact mem_filterGt cut x hgt ys hmem
      else by
        simp [filterGt, hy]
        exact Or.inr (mem_filterGt cut x hgt ys hmem)

theorem straddle_bipartite_bound (start mMax : Nat) (B L R : List Nat)
    (hB : AllDistinct B)
    (huL : ∀ b ∈ B, straddleU start mMax b ∈ L)
    (hvR : ∀ b ∈ B, straddleV start mMax b ∈ R) :
    B.length ≤ L.length * R.length := by
  let phi : Nat → Nat × Nat := fun b => (straddleU start mMax b, straddleV start mMax b)
  have hdist : AllDistinct (B.map phi) := allDistinct_map_of_injOn phi B hB (fun b1 _ b2 _ heq => by
    injection heq with hu hv
    exact straddle_injective start mMax b1 b2 hu hv)
  have hsub : ∀ p ∈ B.map phi, p ∈ prodList L R := by
    intro p hp
    rcases List.mem_map.mp hp with ⟨b, hb, rfl⟩
    exact mem_prodList L R (huL b hb) (hvR b hb)
  have hle := allDistinct_subset_length_le (B.map phi) (prodList L R) hdist hsub
  rw [List.length_map, prodList_length] at hle
  exact hle

theorem erdos709_k2_hall_holds_le_5 (start mMax : Nat) (B V : List Nat)
    (hB : AllDistinct B)
    (hB_bounds : ∀ b ∈ B, 1 ≤ b ∧ b ≤ mMax)
    (hB_len : B.length ≤ 5)
    (hV_covers : ∀ b ∈ B, ∀ x : Nat,
      start + 1 ≤ x → x ≤ start + 2 * mMax → b ∣ x → x ∈ V) :
    B.length ≤ V.length := by
  let L := filterLe (start + mMax) V
  let R := filterGt (start + mMax) V
  have hLR_sum : L.length + R.length = V.length := filterLe_gt_length (start + mMax) V
  have huL : ∀ b ∈ B, straddleU start mMax b ∈ L := by
    intro b hb
    have ⟨hb1, hbM⟩ := hB_bounds b hb
    have ⟨hlo, hhi, _, _, hdvd, _⟩ := straddle_properties start mMax b hb1 hbM
    have hv_in : straddleU start mMax b ∈ V := hV_covers b hb _ hlo (by omega) hdvd
    exact mem_filterLe (start + mMax) _ hhi V hv_in
  have hvR : ∀ b ∈ B, straddleV start mMax b ∈ R := by
    intro b hb
    have ⟨hb1, hbM⟩ := hB_bounds b hb
    have ⟨_, _, hlo, hhi, _, hdvd⟩ := straddle_properties start mMax b hb1 hbM
    have hv_in : straddleV start mMax b ∈ V := hV_covers b hb _ (by omega) hhi hdvd
    exact mem_filterGt (start + mMax) _ (by omega) V hv_in
  have hprod : B.length ≤ L.length * R.length := straddle_bipartite_bound start mMax B L R hB huL hvR
  have hquad : 4 * B.length ≤ V.length * V.length := by
    have h4 := four_mul_le_sq_add L.length R.length
    rw [hLR_sum] at h4
    omega
  if hlt : V.length < B.length then
    have hV4 : V.length ≤ 4 := by omega
    have hmul : V.length * V.length ≤ 4 * V.length := Nat.mul_le_mul_right V.length hV4
    omega
  else
    omega

theorem erdos709_k3_hall_holds_le_9 (start mMax : Nat) (B V : List Nat)
    (hB : AllDistinct B)
    (hB_bounds : ∀ b ∈ B, 1 ≤ b ∧ b ≤ mMax)
    (hB_len : B.length ≤ 9)
    (hV_covers : ∀ b ∈ B, ∀ x : Nat,
      start + 1 ≤ x → x ≤ start + 3 * mMax → b ∣ x → x ∈ V) :
    B.length ≤ V.length := by
  let V1 := filterLe (start + mMax) V
  let Vrest := filterGt (start + mMax) V
  let V2 := filterLe (start + 2 * mMax) Vrest
  let V3 := filterGt (start + 2 * mMax) Vrest
  have hsum1 : V1.length + Vrest.length = V.length := filterLe_gt_length (start + mMax) V
  have hsum2 : V2.length + V3.length = Vrest.length := filterLe_gt_length (start + 2 * mMax) Vrest
  have h12 : B.length ≤ V1.length * V2.length := by
    refine straddle_bipartite_bound start mMax B V1 V2 hB ?_ ?_
    · intro b hb
      have ⟨hb1, hbM⟩ := hB_bounds b hb
      have ⟨hlo, hhi, _, _, hdvd, _⟩ := straddle_properties start mMax b hb1 hbM
      exact mem_filterLe (start + mMax) _ hhi V (hV_covers b hb _ hlo (by omega) hdvd)
    · intro b hb
      have ⟨hb1, hbM⟩ := hB_bounds b hb
      have ⟨_, _, hlo, hhi, _, hdvd⟩ := straddle_properties start mMax b hb1 hbM
      have h_in_rest : straddleV start mMax b ∈ Vrest :=
        mem_filterGt (start + mMax) _ (by omega) V (hV_covers b hb _ (by omega) (by omega) hdvd)
      exact mem_filterLe (start + 2 * mMax) _ hhi Vrest h_in_rest
  have h23 : B.length ≤ V2.length * V3.length := by
    refine straddle_bipartite_bound (start + mMax) mMax B V2 V3 hB ?_ ?_
    · intro b hb
      have ⟨hb1, hbM⟩ := hB_bounds b hb
      have ⟨hlo, hhi, _, _, hdvd, _⟩ := straddle_properties (start + mMax) mMax b hb1 hbM
      have h_in_rest : straddleU (start + mMax) mMax b ∈ Vrest :=
        mem_filterGt (start + mMax) _ (by omega) V (hV_covers b hb _ (by omega) (by omega) hdvd)
      exact mem_filterLe (start + 2 * mMax) _ (by omega) Vrest h_in_rest
    · intro b hb
      have ⟨hb1, hbM⟩ := hB_bounds b hb
      have ⟨_, _, hlo, hhi, _, hdvd⟩ := straddle_properties (start + mMax) mMax b hb1 hbM
      have h_in_rest : straddleV (start + mMax) mMax b ∈ Vrest :=
        mem_filterGt (start + mMax) _ (by omega) V (hV_covers b hb _ (by omega) (by omega) hdvd)
      exact mem_filterGt (start + 2 * mMax) _ (by omega) Vrest h_in_rest
  have h8 : 8 * B.length ≤ V.length * V.length := by
    have hcomb : V1.length * V2.length + V2.length * V3.length = V2.length * (V1.length + V3.length) := by
      rw [Nat.mul_comm V1.length V2.length, ← Nat.mul_add]
    have h4 := four_mul_le_sq_add V2.length (V1.length + V3.length)
    have htot : V2.length + (V1.length + V3.length) = V.length := by omega
    rw [htot] at h4
    omega
  if hlt : V.length < B.length then
    have hV8 : V.length ≤ 8 := by omega
    have hmul : V.length * V.length ≤ 8 * V.length := Nat.mul_le_mul_right V.length hV8
    omega
  else
    omega

-- 6. Universal Two-Multiple Confinement Lemma, Family I (M % 3 != 0, M % 5 != 1), and Mirror Family II (M % 3 != 0, M % 5 != 0)

theorem dvd_two_multiples_in_span (b m x : Nat)
    (hm : b ∣ m) (hx : b ∣ x)
    (hlo : m < x + b) (hhi : x < m + 2 * b) :
    x = m ∨ x = m + b := by
  rcases hm with ⟨q, hmq⟩
  rcases hx with ⟨r, hxr⟩
  have h1 : b * q < b * (r + 1) := by
    rw [Nat.mul_add, Nat.mul_one, ← hmq, ← hxr]
    exact hlo
  have hq : q < r + 1 := Nat.lt_of_mul_lt_mul_left h1
  have h2 : b * r < b * (q + 2) := by
    rw [Nat.mul_add, ← hmq, ← hxr, Nat.mul_comm b 2]
    exact hhi
  have hr : r < q + 2 := Nat.lt_of_mul_lt_mul_left h2
  if hreq : r = q then
    left
    rw [hxr, hmq, hreq]
  else
    have hr1 : r = q + 1 := by omega
    right
    rw [hxr, hmq, hr1, Nat.mul_add, Nat.mul_one]

def familyA6 (mMax : Nat) : List Nat :=
  [mMax - 6, mMax - 4, mMax - 3, mMax - 2, mMax - 1, mMax]

def familyC5 (x0 mMax : Nat) : List Nat :=
  [x0, x0 + 1, x0 + 4, x0 + mMax - 2, x0 + mMax]

theorem familyA6_allDistinct (mMax : Nat) (hM : 19 ≤ mMax) :
    AllDistinct (familyA6 mMax) := by
  unfold familyA6
  refine AllDistinct.cons ?_ (AllDistinct.cons ?_ (AllDistinct.cons ?_ (AllDistinct.cons ?_ (AllDistinct.cons ?_ (AllDistinct.cons ?_ AllDistinct.nil)))))
  · intro y hy; simp at hy; omega
  · intro y hy; simp at hy; omega
  · intro y hy; simp at hy; omega
  · intro y hy; simp at hy; omega
  · intro y hy; simp at hy; omega
  · intro y hy; nomatch hy

theorem family_multiples_confined_in_3M_minus_19 (mMax x0 : Nat)
    (hM : 19 ≤ mMax) (hx0 : mMax ≤ x0)
    (hd0 : mMax ∣ x0) (hd2 : (mMax - 2) ∣ x0)
    (hd1 : (mMax - 1) ∣ (x0 + 1)) (hd3 : (mMax - 3) ∣ (x0 + 1))
    (hd4 : (mMax - 4) ∣ (x0 + 4)) (hd6 : (mMax - 6) ∣ (x0 + 4))
    (b x : Nat) (hb : b ∈ familyA6 mMax)
    (hlo : x0 - mMax + 11 ≤ x) (hhi : x ≤ x0 + 2 * mMax - 9)
    (hdvd : b ∣ x) :
    x ∈ familyC5 x0 mMax := by
  unfold familyA6 at hb
  unfold familyC5
  simp at hb ⊢
  rcases hb with hb6 | hb4 | hb3 | hb2 | hb1 | hb0
  · rw [hb6] at hdvd
    rcases dvd_two_multiples_in_span (mMax - 6) (x0 + 4) x hd6 hdvd (by omega) (by omega) with rfl | h2
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
  · rw [hb4] at hdvd
    rcases dvd_two_multiples_in_span (mMax - 4) (x0 + 4) x hd4 hdvd (by omega) (by omega) with rfl | h2
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (by omega))))
  · rw [hb3] at hdvd
    rcases dvd_two_multiples_in_span (mMax - 3) (x0 + 1) x hd3 hdvd (by omega) (by omega) with rfl | h2
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
  · rw [hb2] at hdvd
    rcases dvd_two_multiples_in_span (mMax - 2) x0 x hd2 hdvd (by omega) (by omega) with rfl | h2
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
  · rw [hb1] at hdvd
    rcases dvd_two_multiples_in_span (mMax - 1) (x0 + 1) x hd1 hdvd (by omega) (by omega) with rfl | h2
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (by omega))))
  · rw [hb0] at hdvd
    rcases dvd_two_multiples_in_span mMax x0 x hd0 hdvd (by omega) (by omega) with rfl | h2
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inr h2)))

theorem erdos709_parametric_3M_minus_19_no_matching (mMax x0 : Nat)
    (hM : 19 ≤ mMax) (hx0 : mMax ≤ x0)
    (hd0 : mMax ∣ x0) (hd2 : (mMax - 2) ∣ x0)
    (hd1 : (mMax - 1) ∣ (x0 + 1)) (hd3 : (mMax - 3) ∣ (x0 + 1))
    (hd4 : (mMax - 4) ∣ (x0 + 4)) (hd6 : (mMax - 6) ∣ (x0 + 4))
    (choice : Nat → Nat)
    (hinj : ∀ u ∈ familyA6 mMax, ∀ v ∈ familyA6 mMax, choice u = choice v → u = v)
    (hvalid : ∀ b ∈ familyA6 mMax,
      (x0 - mMax + 10) + 1 ≤ choice b ∧
      choice b ≤ (x0 - mMax + 10) + (3 * mMax - 19) ∧
      b ∣ choice b) :
    False := by
  have hdistA : AllDistinct (familyA6 mMax) := familyA6_allDistinct mMax hM
  have hdistImg : AllDistinct ((familyA6 mMax).map choice) :=
    allDistinct_map_of_injOn choice (familyA6 mMax) hdistA hinj
  have hsub : ∀ y ∈ (familyA6 mMax).map choice, y ∈ familyC5 x0 mMax := by
    intro y hy
    rcases List.mem_map.mp hy with ⟨b, hb, rfl⟩
    have ⟨hw1, hw2, hdvd⟩ := hvalid b hb
    exact family_multiples_confined_in_3M_minus_19 mMax x0 hM hx0 hd0 hd2 hd1 hd3 hd4 hd6 b (choice b) hb (by omega) (by omega) hdvd
  have hlen := allDistinct_subset_length_le ((familyA6 mMax).map choice) (familyC5 x0 mMax) hdistImg hsub
  simp [familyA6, familyC5] at hlen

-- Mirror Family II: A'_M = [M-6, M-5, M-4, M-3, M-2, M] (CRT-admissible iff M >= 19, M % 3 != 0, M % 5 != 0)

def familyA6Mirror (mMax : Nat) : List Nat :=
  [mMax - 6, mMax - 5, mMax - 4, mMax - 3, mMax - 2, mMax]

def familyC5Mirror (x0 mMax : Nat) : List Nat :=
  [x0, x0 + 2, x0 + mMax - 4, x0 + mMax - 3, x0 + mMax]

theorem familyA6Mirror_allDistinct (mMax : Nat) (hM : 19 ≤ mMax) :
    AllDistinct (familyA6Mirror mMax) := by
  unfold familyA6Mirror
  refine AllDistinct.cons ?_ (AllDistinct.cons ?_ (AllDistinct.cons ?_ (AllDistinct.cons ?_ (AllDistinct.cons ?_ (AllDistinct.cons ?_ AllDistinct.nil)))))
  · intro y hy; simp at hy; omega
  · intro y hy; simp at hy; omega
  · intro y hy; simp at hy; omega
  · intro y hy; simp at hy; omega
  · intro y hy; simp at hy; omega
  · intro y hy; nomatch hy

theorem familyMirror_multiples_confined_in_3M_minus_19 (mMax x0 : Nat)
    (hM : 19 ≤ mMax) (hx0 : mMax ≤ x0)
    (hd0 : mMax ∣ x0) (hd3 : (mMax - 3) ∣ x0) (hd4 : (mMax - 4) ∣ x0)
    (hd2 : (mMax - 2) ∣ (x0 + 2)) (hd5 : (mMax - 5) ∣ (x0 + 2)) (hd6 : (mMax - 6) ∣ (x0 + 2))
    (b x : Nat) (hb : b ∈ familyA6Mirror mMax)
    (hlo : x0 - mMax + 9 ≤ x) (hhi : x ≤ x0 + 2 * mMax - 11)
    (hdvd : b ∣ x) :
    x ∈ familyC5Mirror x0 mMax := by
  unfold familyA6Mirror at hb
  unfold familyC5Mirror
  simp at hb ⊢
  rcases hb with hb6 | hb5 | hb4 | hb3 | hb2 | hb0
  · rw [hb6] at hdvd
    rcases dvd_two_multiples_in_span (mMax - 6) (x0 + 2) x hd6 hdvd (by omega) (by omega) with h1 | h2
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl (by omega)))
  · rw [hb5] at hdvd
    rcases dvd_two_multiples_in_span (mMax - 5) (x0 + 2) x hd5 hdvd (by omega) (by omega) with h1 | h2
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
  · rw [hb4] at hdvd
    rcases dvd_two_multiples_in_span (mMax - 4) x0 x hd4 hdvd (by omega) (by omega) with rfl | h2
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inl (by omega)))
  · rw [hb3] at hdvd
    rcases dvd_two_multiples_in_span (mMax - 3) x0 x hd3 hdvd (by omega) (by omega) with rfl | h2
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
  · rw [hb2] at hdvd
    rcases dvd_two_multiples_in_span (mMax - 2) (x0 + 2) x hd2 hdvd (by omega) (by omega) with h1 | h2
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (by omega))))
  · rw [hb0] at hdvd
    rcases dvd_two_multiples_in_span mMax x0 x hd0 hdvd (by omega) (by omega) with rfl | h2
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inr h2)))

theorem erdos709_mirror_parametric_3M_minus_19_no_matching (mMax x0 : Nat)
    (hM : 19 ≤ mMax) (hx0 : mMax ≤ x0)
    (hd0 : mMax ∣ x0) (hd3 : (mMax - 3) ∣ x0) (hd4 : (mMax - 4) ∣ x0)
    (hd2 : (mMax - 2) ∣ (x0 + 2)) (hd5 : (mMax - 5) ∣ (x0 + 2)) (hd6 : (mMax - 6) ∣ (x0 + 2))
    (choice : Nat → Nat)
    (hinj : ∀ u ∈ familyA6Mirror mMax, ∀ v ∈ familyA6Mirror mMax, choice u = choice v → u = v)
    (hvalid : ∀ b ∈ familyA6Mirror mMax,
      (x0 - mMax + 8) + 1 ≤ choice b ∧
      choice b ≤ (x0 - mMax + 8) + (3 * mMax - 19) ∧
      b ∣ choice b) :
    False := by
  have hdistA : AllDistinct (familyA6Mirror mMax) := familyA6Mirror_allDistinct mMax hM
  have hdistImg : AllDistinct ((familyA6Mirror mMax).map choice) :=
    allDistinct_map_of_injOn choice (familyA6Mirror mMax) hdistA hinj
  have hsub : ∀ y ∈ (familyA6Mirror mMax).map choice, y ∈ familyC5Mirror x0 mMax := by
    intro y hy
    rcases List.mem_map.mp hy with ⟨b, hb, rfl⟩
    have ⟨hw1, hw2, hdvd⟩ := hvalid b hb
    exact familyMirror_multiples_confined_in_3M_minus_19 mMax x0 hM hx0 hd0 hd3 hd4 hd2 hd5 hd6 b (choice b) hb (by omega) (by omega) hdvd
  have hlen := allDistinct_subset_length_le ((familyA6Mirror mMax).map choice) (familyC5Mirror x0 mMax) hdistImg hsub
  simp [familyA6Mirror, familyC5Mirror] at hlen

-- Mod-3 CRT Obstruction Theorem explaining why W_6(21) = 0 and both families require 3 not dividing M

theorem erdos709_mod3_crt_obstruction (k x0 : Nat)
    (hd0 : (3 * k) ∣ x0) (hd3 : (3 * k - 3) ∣ (x0 + 1)) :
    False := by
  rcases hd0 with ⟨q, hq⟩
  rcases hd3 with ⟨r, hr⟩
  have h1 : x0 = 3 * (k * q) := by
    rw [hq, Nat.mul_assoc]
  have h2 : x0 + 1 = 3 * ((k - 1) * r) := by
    have hsub : 3 * k - 3 = 3 * (k - 1) := by omega
    rw [hr, hsub, Nat.mul_assoc]
  omega

-- 7. Concrete Certified Witnesses: M=19 (Witness #1 and Mirror Witness #3), M=20 (ratio 41/20), M=190, M=1900

def minA6 : List Nat := [13, 15, 16, 17, 18, 19]
def minC5 : List Nat := [1407311, 1407312, 1407315, 1407328, 1407330]

theorem minA6_m19_mirror_witness_no_matching
    (choice : Nat → Nat)
    (hinj : ∀ u ∈ minA6, ∀ v ∈ minA6, choice u = choice v → u = v)
    (hvalid : ∀ b ∈ minA6, 1407303 ≤ choice b ∧ choice b ≤ 1407340 ∧ b ∣ choice b) :
    False :=
  erdos709_parametric_3M_minus_19_no_matching 19 1407311
    (by decide) (by decide)
    ⟨74069, rfl⟩ ⟨82783, rfl⟩
    ⟨78184, rfl⟩ ⟨87957, rfl⟩
    ⟨93821, rfl⟩ ⟨108255, rfl⟩
    choice hinj hvalid

def minA7 : List Nat := [2, 13, 15, 16, 17, 18, 19]
def minA8 : List Nat := [2, 3, 13, 15, 16, 17, 18, 19]

theorem erdos709_not_works_n7_k2
    (choice : Nat → Nat)
    (hinj : ∀ u ∈ minA7, ∀ v ∈ minA7, choice u = choice v → u = v)
    (hvalid : ∀ b ∈ minA7, 1407303 ≤ choice b ∧ choice b ≤ 1407340 ∧ b ∣ choice b) :
    False :=
  minA6_m19_mirror_witness_no_matching choice
    (fun u hu v hv => hinj u (List.mem_cons.mpr (Or.inr hu)) v (List.mem_cons.mpr (Or.inr hv)))
    (fun b hb => hvalid b (List.mem_cons.mpr (Or.inr hb)))

theorem erdos709_not_works_n8_k2
    (choice : Nat → Nat)
    (hinj : ∀ u ∈ minA8, ∀ v ∈ minA8, choice u = choice v → u = v)
    (hvalid : ∀ b ∈ minA8, 1407303 ≤ choice b ∧ choice b ≤ 1407340 ∧ b ∣ choice b) :
    False :=
  erdos709_not_works_n7_k2 choice
    (fun u hu v hv => by
      have hu8 : u ∈ minA8 := by unfold minA7 at hu; unfold minA8; simp at hu ⊢; omega
      have hv8 : v ∈ minA8 := by unfold minA7 at hv; unfold minA8; simp at hv ⊢; omega
      exact hinj u hu8 v hv8)
    (fun b hb => by
      have hb8 : b ∈ minA8 := by unfold minA7 at hb; unfold minA8; simp at hb ⊢; omega
      exact hvalid b hb8)

theorem erdos709_m19_mirror_witness3_no_matching
    (choice : Nat → Nat)
    (hinj : ∀ u ∈ familyA6Mirror 19, ∀ v ∈ familyA6Mirror 19, choice u = choice v → u = v)
    (hvalid : ∀ b ∈ familyA6Mirror 19,
      1741910 ≤ choice b ∧ choice b ≤ 1741947 ∧ b ∣ choice b) :
    False :=
  erdos709_mirror_parametric_3M_minus_19_no_matching 19 1741920
    (by decide) (by decide)
    ⟨91680, rfl⟩ ⟨108870, rfl⟩ ⟨116128, rfl⟩
    ⟨102466, rfl⟩ ⟨124423, rfl⟩ ⟨133994, rfl⟩
    choice hinj hvalid

theorem erdos709_m20_witness_ratio_41_div_20
    (choice : Nat → Nat)
    (hinj : ∀ u ∈ familyA6 20, ∀ v ∈ familyA6 20, choice u = choice v → u = v)
    (hvalid : ∀ b ∈ familyA6 20,
      790371 ≤ choice b ∧ choice b ≤ 790411 ∧ b ∣ choice b) :
    False :=
  erdos709_parametric_3M_minus_19_no_matching 20 790380
    (by decide) (by decide)
    ⟨39519, rfl⟩ ⟨43910, rfl⟩
    ⟨41599, rfl⟩ ⟨46493, rfl⟩
    ⟨49399, rfl⟩ ⟨56456, rfl⟩
    choice hinj hvalid

theorem erdos709_rung_m190_ratio_29_div_10
    (choice : Nat → Nat)
    (hinj : ∀ u ∈ familyA6 190, ∀ v ∈ familyA6 190, choice u = choice v → u = v)
    (hvalid : ∀ b ∈ familyA6 190,
      117613975761 ≤ choice b ∧ choice b ≤ 117613976311 ∧ b ∣ choice b) :
    False :=
  erdos709_parametric_3M_minus_19_no_matching 190 117613975940
    (by decide) (by decide)
    ⟨619020926, rfl⟩ ⟨625606255, rfl⟩
    ⟨622296169, rfl⟩ ⟨628951743, rfl⟩
    ⟨632333204, rfl⟩ ⟨639206391, rfl⟩
    choice hinj hvalid

theorem erdos709_rung_m1900_ratio_299_div_100
    (choice : Nat → Nat)
    (hinj : ∀ u ∈ familyA6 1900, ∀ v ∈ familyA6 1900, choice u = choice v → u = v)
    (hvalid : ∀ b ∈ familyA6 1900,
      129314432246302611 ≤ choice b ∧ choice b ≤ 129314432246308291 ∧ b ∣ choice b) :
    False :=
  erdos709_parametric_3M_minus_19_no_matching 1900 129314432246304500
    (by decide) (by decide)
    ⟨68060227498055, rfl⟩ ⟨68131945335250, rfl⟩
    ⟨68096067533599, rfl⟩ ⟨68167860962733, rfl⟩
    ⟨68203814475899, rfl⟩ ⟨68275835399316, rfl⟩
    choice hinj hvalid

#print axioms straddle_properties
#print axioms straddle_injective
#print axioms erdos709_k2_hall_holds_le_5
#print axioms erdos709_k3_hall_holds_le_9
#print axioms dvd_two_multiples_in_span
#print axioms erdos709_parametric_3M_minus_19_no_matching
#print axioms erdos709_mirror_parametric_3M_minus_19_no_matching
#print axioms erdos709_mod3_crt_obstruction
#print axioms minA6_m19_mirror_witness_no_matching
#print axioms erdos709_not_works_n7_k2
#print axioms erdos709_not_works_n8_k2
#print axioms erdos709_m19_mirror_witness3_no_matching
#print axioms erdos709_m20_witness_ratio_41_div_20
#print axioms erdos709_rung_m190_ratio_29_div_10
#print axioms erdos709_rung_m1900_ratio_299_div_100

end AlpLab.Erdos709HakemAudit
