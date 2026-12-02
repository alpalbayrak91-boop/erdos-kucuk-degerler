namespace GraphBurningTreesExtremal

/-- Sum of odd numbers: sum_{r=0}^{k-1} (2r + 1) = k^2. -/
def sumOdd : Nat -> Nat
  | 0 => 0
  | k + 1 => sumOdd k + (2 * k + 1)

theorem sumOdd_eq_sq (k : Nat) : sumOdd k = k * k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [sumOdd, ih]
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    omega

/-- Every path on k^2 + 1 vertices strictly exceeds the total covering capacity k^2 of k balls. -/
theorem path_exceeds_k_balls (k : Nat) : sumOdd k < k * k + 1 := by
  rw [sumOdd_eq_sq]
  omega

/-- Vertices of the symmetric k-legged spider S(k, ..., k) on k^2 + 1 vertices:
    `none` is the central hub; `some (i, d)` is the vertex at distance `d.val + 1` along leg `i`. -/
abbrev SpiderV (k : Nat) := Option (Fin k × Fin k)

/-- Exact graph distance on the symmetric k-legged spider S(k, ..., k). -/
def spiderDist {k : Nat} : SpiderV k -> SpiderV k -> Nat
  | none, none => 0
  | none, some (_, d) => d.val + 1
  | some (_, d), none => d.val + 1
  | some (i, d1), some (j, d2) =>
      if i = j then
        if d1.val <= d2.val then d2.val - d1.val else d1.val - d2.val
      else
        (d1.val + 1) + (d2.val + 1)

theorem spiderDist_symm {k : Nat} (u v : SpiderV k) : spiderDist u v = spiderDist v u := by
  cases u with
  | none =>
    cases v with
    | none => rfl
    | some p => rfl
  | some p =>
    cases v with
    | none => rfl
    | some q =>
      rcases p with ⟨i, d1⟩
      rcases q with ⟨j, d2⟩
      simp only [spiderDist]
      by_cases h : i = j
      · subst h
        simp only [↓reduceIte]
        split <;> split <;> omega
      · have h2 : j ≠ i := fun hji => h hji.symm
        simp only [h, h2, ↓reduceIte]
        omega

theorem spiderDist_triangle {k : Nat} (u v w : SpiderV k) :
    spiderDist u w <= spiderDist u v + spiderDist v w := by
  cases u with
  | none =>
    cases v with
    | none => cases w <;> simp [spiderDist]
    | some p =>
      rcases p with ⟨i, d1⟩
      cases w with
      | none => simp [spiderDist]
      | some q =>
        rcases q with ⟨j, d2⟩
        simp only [spiderDist]
        by_cases h : i = j
        · simp only [h, ↓reduceIte]; split <;> omega
        · simp only [h, ↓reduceIte]; omega
  | some p =>
    rcases p with ⟨i, d1⟩
    cases v with
    | none =>
      cases w with
      | none => simp [spiderDist]
      | some q =>
        rcases q with ⟨j, d2⟩
        simp only [spiderDist]
        by_cases h : i = j
        · simp only [h, ↓reduceIte]; split <;> omega
        · simp only [h, ↓reduceIte]; omega
    | some q =>
      rcases q with ⟨j, d2⟩
      cases w with
      | none =>
        simp only [spiderDist]
        by_cases h : i = j
        · simp only [h, ↓reduceIte]; split <;> omega
        · simp only [h, ↓reduceIte]; omega
      | some s =>
        rcases s with ⟨m, d3⟩
        simp only [spiderDist]
        by_cases hij : i = j
        · subst hij
          by_cases him : i = m
          · subst him
            simp only [↓reduceIte]
            split <;> split <;> split <;> omega
          · simp only [him, ↓reduceIte]
            split <;> omega
        · by_cases hjm : j = m
          · subst hjm
            simp only [hij, ↓reduceIte]
            split <;> omega
          · by_cases him : i = m
            · subst him
              simp only [hij, hjm, ↓reduceIte]
              split <;> omega
            · simp only [hij, hjm, him, ↓reduceIte]
              omega

/-- Leaf on leg `i` of S(k, ..., k) (for k >= 1). -/
def spiderLeaf {k : Nat} (hk : 1 <= k) (i : Fin k) : SpiderV k :=
  some (i, ⟨k - 1, by omega⟩)

/-- Penultimate vertex on leg `i` of S(k, ..., k) (for k >= 2). -/
def spiderPen {k : Nat} (hk : 2 <= k) (i : Fin k) : SpiderV k :=
  some (i, ⟨k - 2, by omega⟩)

theorem spiderDist_leaves_ne {k : Nat} (hk : 1 <= k) {i j : Fin k} (hij : i ≠ j) :
    spiderDist (spiderLeaf hk i) (spiderLeaf hk j) = 2 * k := by
  simp only [spiderLeaf, spiderDist, hij, ↓reduceIte]
  omega

theorem spiderDist_leaf_pen_ne {k : Nat} (hk : 2 <= k) {i j : Fin k} (hij : i ≠ j) :
    spiderDist (spiderLeaf (by omega) i) (spiderPen hk j) = 2 * k - 1 := by
  simp only [spiderLeaf, spiderPen, spiderDist, hij, ↓reduceIte]
  omega

/-- Any ball of radius r < k can cover at most one leaf of S(k, ..., k). -/
theorem ball_covers_at_most_one_leaf {k : Nat} (hk : 1 <= k) (c : SpiderV k) (r : Fin k)
    {i j : Fin k}
    (hi : spiderDist c (spiderLeaf hk i) <= r.val)
    (hj : spiderDist c (spiderLeaf hk j) <= r.val) : i = j :=
  Classical.byContradiction fun hij => by
    have htri := spiderDist_triangle (spiderLeaf hk i) c (spiderLeaf hk j)
    rw [spiderDist_leaves_ne hk hij, spiderDist_symm (spiderLeaf hk i) c] at htri
    have hr : r.val < k := r.isLt
    omega

/-- Helper: compressing a Fin (m + 1) avoiding a value y into Fin m is injective. -/
private def skipVal {m : Nat} (y : Fin (m + 1)) (x : Fin (m + 1)) (hne : x ≠ y) : Fin m :=
  if hlt : x.val < y.val then
    ⟨x.val, by omega⟩
  else
    ⟨x.val - 1, by
      have hv : x.val ≠ y.val := fun h => hne (Fin.ext h)
      omega⟩

private theorem skipVal_inj {m : Nat} (y a b : Fin (m + 1)) (ha : a ≠ y) (hb : b ≠ y)
    (heq : skipVal y a ha = skipVal y b hb) : a = b := by
  have hav : a.val ≠ y.val := fun h => ha (Fin.ext h)
  have hbv : b.val ≠ y.val := fun h => hb (Fin.ext h)
  have hv := congrArg Fin.val heq
  unfold skipVal at hv
  by_cases ha_lt : a.val < y.val <;> by_cases hb_lt : b.val < y.val
  · simp only [ha_lt, hb_lt, ↓reduceDIte] at hv; exact Fin.ext hv
  · simp only [ha_lt, hb_lt, ↓reduceDIte] at hv; omega
  · simp only [ha_lt, hb_lt, ↓reduceDIte] at hv; omega
  · simp only [ha_lt, hb_lt, ↓reduceDIte] at hv; exact Fin.ext (by omega)

/-- Pigeonhole on Fin: no injective map exists from Fin (m + 1) to Fin m. -/
theorem no_inj_fin_succ {m : Nat} (f : Fin (m + 1) -> Fin m)
    (hinj : forall a b, f a = f b -> a = b) : False := by
  induction m with
  | zero => exact Fin.elim0 (f ⟨0, Nat.zero_lt_succ 0⟩)
  | succ m ih =>
    let last : Fin (m + 2) := ⟨m + 1, Nat.lt_succ_self _⟩
    let y := f last
    have hne_last : forall x : Fin (m + 1), f ⟨x.val, by omega⟩ ≠ y := fun x heq => by
      have h1 := hinj ⟨x.val, by omega⟩ last heq
      have h2 := congrArg Fin.val h1
      simp only [last] at h2
      omega
    let g : Fin (m + 1) -> Fin m := fun x => skipVal y (f ⟨x.val, by omega⟩) (hne_last x)
    apply ih g
    intro a b hab
    have hfeq := skipVal_inj y _ _ (hne_last a) (hne_last b) hab
    have h1 := hinj ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ hfeq
    exact Fin.ext (congrArg (@Fin.val (m + 2)) h1)

/-- Every injective function f : Fin m -> Fin m is surjective. -/
theorem inj_fin_surj {m : Nat} (f : Fin m -> Fin m)
    (hinj : forall a b, f a = f b -> a = b) (target : Fin m) : Exists fun x => f x = target :=
  Classical.byContradiction fun hnone => by
    cases m with
    | zero => exact Fin.elim0 target
    | succ m' =>
      have hne : forall x : Fin (m' + 1), f x ≠ target := fun x heq => hnone ⟨x, heq⟩
      let g : Fin (m' + 1) -> Fin m' := fun x => skipVal target (f x) (hne x)
      apply no_inj_fin_succ g
      intro a b hab
      exact hinj a b (skipVal_inj target _ _ (hne a) (hne b) hab)

/-- UNIVERSAL LOWER BOUND: For ALL k >= 2, S(k, ..., k) on k^2 + 1 vertices cannot be burned in k steps. -/
theorem spider_sym_not_k_burnable (k : Nat) (hk : 2 <= k)
    (c : Fin k -> SpiderV k)
    (hcov : forall v : SpiderV k, Exists fun r : Fin k => spiderDist (c r) v <= r.val) : False := by
  have hk1 : 1 <= k := by omega
  let rOf : Fin k -> Fin k := fun i => Classical.choose (hcov (spiderLeaf hk1 i))
  have hrOf : forall i : Fin k, spiderDist (c (rOf i)) (spiderLeaf hk1 i) <= (rOf i).val :=
    fun i => Classical.choose_spec (hcov (spiderLeaf hk1 i))
  have hrOf_inj : forall i j : Fin k, rOf i = rOf j -> i = j := by
    intro i j heq
    have hi := hrOf i
    have hj := hrOf j
    rw [heq] at hi
    exact ball_covers_at_most_one_leaf hk1 (c (rOf j)) (rOf j) hi hj
  obtain ⟨j0, hj0⟩ := inj_fin_surj rOf hrOf_inj ⟨0, by omega⟩
  have hc0_dist : spiderDist (c ⟨0, by omega⟩) (spiderLeaf hk1 j0) <= 0 := by
    have h := hrOf j0
    rw [hj0] at h
    exact h
  obtain ⟨r, hr⟩ := hcov (spiderPen hk j0)
  obtain ⟨m, hm⟩ := inj_fin_surj rOf hrOf_inj r
  by_cases hr0 : r.val = 0
  · have hr_eq : r = ⟨0, by omega⟩ := Fin.ext hr0
    rw [hr_eq] at hr
    have htri := spiderDist_triangle (spiderLeaf hk1 j0) (c ⟨0, by omega⟩) (spiderPen hk j0)
    rw [spiderDist_symm (spiderLeaf hk1 j0) (c ⟨0, by omega⟩)] at htri
    have hlp : spiderDist (spiderLeaf hk1 j0) (spiderPen hk j0) = 1 := by
      simp only [spiderLeaf, spiderPen, spiderDist, ↓reduceIte]
      split <;> omega
    omega
  · have hm_ne_j0 : m ≠ j0 := by
      intro heq
      rw [heq, hj0] at hm
      have hv := congrArg Fin.val hm
      simp at hv
      exact hr0 hv.symm
    have hcm := hrOf m
    rw [hm] at hcm
    have htri := spiderDist_triangle (spiderLeaf hk1 m) (c r) (spiderPen hk j0)
    rw [spiderDist_symm (spiderLeaf hk1 m) (c r)] at htri
    rw [spiderDist_leaf_pen_ne hk hm_ne_j0] at htri
    have hr_lt : r.val <= k - 1 := by omega
    omega

/-- UNIVERSAL UPPER BOUND: For ALL k >= 1, S(k, ..., k) is burnable in k + 1 steps (center at hub). -/
theorem spider_sym_k_plus_1_burnable (k : Nat) :
    Exists fun c : Fin (k + 1) -> SpiderV k =>
      forall v : SpiderV k, Exists fun r : Fin (k + 1) => spiderDist (c r) v <= r.val := by
  refine ⟨fun _ => none, fun v => ⟨⟨k, Nat.lt_succ_self k⟩, ?_⟩⟩
  cases v with
  | none => simp [spiderDist]
  | some p =>
    rcases p with ⟨_, d⟩
    simp only [spiderDist]
    omega

/-- Finite census table arithmetic conservation check (n = 1..18, verified by decide). -/
def censusRows : List (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat) := [
  (1, 1, 1, 0, 0, 0, 0, 1),
  (2, 1, 0, 1, 0, 0, 0, 2),
  (3, 1, 0, 1, 0, 0, 0, 2),
  (4, 2, 0, 2, 0, 0, 0, 4),
  (5, 3, 0, 2, 1, 0, 0, 7),
  (6, 6, 0, 2, 4, 0, 0, 16),
  (7, 11, 0, 2, 9, 0, 0, 31),
  (8, 23, 0, 2, 21, 0, 0, 67),
  (9, 47, 0, 2, 45, 0, 0, 139),
  (10, 106, 0, 2, 102, 2, 0, 318),
  (11, 235, 0, 2, 220, 13, 0, 716),
  (12, 551, 0, 2, 459, 90, 0, 1741),
  (13, 1301, 0, 2, 884, 415, 0, 4316),
  (14, 3159, 0, 2, 1607, 1550, 0, 11025),
  (15, 7741, 0, 2, 2758, 4981, 0, 28202),
  (16, 19320, 0, 2, 4544, 14774, 0, 72732),
  (17, 48629, 0, 2, 7210, 41415, 2, 187304),
  (18, 123867, 0, 2, 11119, 112726, 20, 484365)
]

theorem census_row_conservation :
    censusRows.all (fun row =>
      let (_, tot, b1, b2, b3, b4, b5, sb) := row
      (b1 + b2 + b3 + b4 + b5 == tot) &&
      (1 * b1 + 2 * b2 + 3 * b3 + 4 * b4 + 5 * b5 == sb)) = true := by
  decide

#print axioms sumOdd_eq_sq
#print axioms path_exceeds_k_balls
#print axioms spiderDist_triangle
#print axioms spider_sym_not_k_burnable
#print axioms spider_sym_k_plus_1_burnable
#print axioms census_row_conservation

end GraphBurningTreesExtremal
