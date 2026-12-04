/-!
# Erdos Problem #43: Disjoint-Difference Sidon Pairs & Completeness Bridge for f(10) = 4, f(11) = 4

Reference: https://www.erdosproblems.com/43
Upstream: https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/43.lean

Scope of this file (explicit):
- PROVED UNIVERSALLY (all N, all strictly sorted lists A, B in {1..N}):
  1. `posDiffs_length`: `(posDiffs xs).length = xs.length * (xs.length - 1) / 2`.
  2. `posDiffs_bounds`: if `isStrictlySorted xs = true` and `inRange1 N xs = true`, then every `d ∈ posDiffs xs` satisfies `1 ≤ d ∧ d ≤ N - 1`.
  3. `sidon_pair_bound`: for any `N` and any `A, B` with `isSidonSorted A = true`, `isSidonSorted B = true`, `inRange1 N A = true`, `inRange1 N B = true`, and `disjoint (posDiffs A) (posDiffs B) = true`, `C(|A|, 2) + C(|B|, 2) ≤ N - 1` (bounds on `posDiffs` are derived from `inRange1`, NOT assumed as extra hypotheses).
  4. `hasSidonAux_complete`: universal completeness bridge proving that if there exists a strictly sorted Sidon list of length `rem` in `{1..N}`, then `hasSidonAux N rem 1 [] [] = true`.
  5. `sidon_card_le_of_hasSidonAux_false`: universal upper-bound bridge from `hasSidonAux N (k+1) 1 [] [] = false` to `∀ A, isSidonSorted A = true → inRange1 N A = true → A.length ≤ k`.
- PROVED BY FINITE `decide` + UNIVERSAL COMPLETENESS BRIDGE:
  6. `no_sidon_5_in_10` / `no_sidon_5_in_11`: finite exhaustive search (`decide`) showing `hasSidonAux 10 5 1 [] [] = false` and `hasSidonAux 11 5 1 [] [] = false`.
  7. `sidon_card_le_4_for_10` / `sidon_card_le_4_for_11`: EVERY strictly sorted Sidon list in `{1..10}` (resp. `{1..11}`) has length `≤ 4`.
  8. `n10_exceeds_max_single_sidon_by_3`: for EVERY strictly sorted Sidon list `S` in `{1..10}`, `C(|S|, 2) + 3 ≤ C(|witnessA10|, 2) + C(|witnessB10|, 2) = 9`.
  9. `n10_witness_valid`, `n12_witness_valid`, `n13_witness_valid`, `n14_equal_size_witness_valid`: finite witnesses (`decide`).
- NOT PROVED HERE:
  Asymptotic disproofs of `erdos_43.parts.i` / `erdos_43.parts.ii` (as `N → ∞`) and Mathlib `Finset`/`Filter.atTop` equivalence.

Pure-Init Lean 4.36.0 (no sorry, no native_decide, no custom axioms).
-/

namespace Erdos43Audit

def posDiffs : List Nat -> List Nat
  | [] => []
  | a :: rest => rest.map (fun b => b - a) ++ posDiffs rest

def isStrictlySorted : List Nat -> Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && isStrictlySorted (b :: rest)

def noDup : List Nat -> Bool
  | [] => true
  | x :: xs => !(xs.elem x) && noDup xs

def isSidonSorted (xs : List Nat) : Bool :=
  isStrictlySorted xs && noDup (posDiffs xs)

def inRange1 (N : Nat) (xs : List Nat) : Bool :=
  xs.all (fun x => decide (1 <= x && x <= N))

def disjoint (xs ys : List Nat) : Bool :=
  xs.all (fun x => !(ys.elem x))

private theorem choose2_step (k : Nat) : (k + 1) * k / 2 = k + k * (k - 1) / 2 := by
  cases k with
  | zero => simp
  | succ m =>
    have h : (m + 2) * (m + 1) = 2 * (m + 1) + (m + 1) * m := by
      calc (m + 2) * (m + 1)
          = m * (m + 1) + 2 * (m + 1) := by rw [Nat.add_mul]
        _ = 2 * (m + 1) + (m + 1) * m := by rw [Nat.add_comm, Nat.mul_comm m (m + 1)]
    rw [Nat.add_sub_cancel, h, Nat.add_comm (2 * (m + 1)) ((m + 1) * m)]
    rw [Nat.add_mul_div_left ((m + 1) * m) (m + 1) (by omega)]
    omega

theorem posDiffs_length (xs : List Nat) :
    (posDiffs xs).length = xs.length * (xs.length - 1) / 2 := by
  induction xs with
  | nil => simp [posDiffs]
  | cons a rest ih =>
    simp only [posDiffs, List.length_append, List.length_map, List.length_cons, Nat.add_sub_cancel]
    rw [ih, ← choose2_step rest.length]

private theorem elem_eq_true_iff_mem {x : Nat} {xs : List Nat} :
    xs.elem x = true <-> x ∈ xs := by
  induction xs with
  | nil => simp [List.elem]
  | cons y ys ih =>
    simp only [List.elem, List.mem_cons]
    cases hxy : (x == y) with
    | true =>
      have heq : x = y := beq_iff_eq.mp hxy
      simp [heq]
    | false =>
      have hne : x ≠ y := fun h => by subst h; simp at hxy
      simp [hne]

private theorem noDup_iff_nodup (xs : List Nat) :
    noDup xs = true <-> xs.Nodup := by
  induction xs with
  | nil => simp [noDup]
  | cons x xs ih =>
    simp only [noDup, Bool.and_eq_true, Bool.not_eq_true', List.nodup_cons]
    constructor
    · intro ⟨h1, h2⟩
      refine ⟨?_, ih.mp h2⟩
      intro hmem
      have he : xs.elem x = true := elem_eq_true_iff_mem.mpr hmem
      rw [h1] at he
      cases he
    · intro ⟨h1, h2⟩
      refine ⟨?_, ih.mpr h2⟩
      cases he : xs.elem x with
      | false => rfl
      | true => exact False.elim (h1 (elem_eq_true_iff_mem.mp he))

private theorem disjoint_iff (xs ys : List Nat) :
    disjoint xs ys = true <-> ∀ x, x ∈ xs -> x ∉ ys := by
  simp only [disjoint, List.all_eq_true, Bool.not_eq_true']
  constructor
  · intro h x hx hy
    have h1 := h x hx
    have h2 : ys.elem x = true := elem_eq_true_iff_mem.mpr hy
    rw [h1] at h2
    cases h2
  · intro h x hx
    cases he : ys.elem x with
    | false => rfl
    | true => exact False.elim (h x hx (elem_eq_true_iff_mem.mp he))

theorem noDup_append {xs ys : List Nat}
    (h1 : noDup xs = true) (h2 : noDup ys = true) (hd : disjoint xs ys = true) :
    noDup (xs ++ ys) = true := by
  rw [noDup_iff_nodup]
  have nd1 := (noDup_iff_nodup xs).mp h1
  have nd2 := (noDup_iff_nodup ys).mp h2
  have hdj := (disjoint_iff xs ys).mp hd
  exact List.nodup_append.mpr ⟨nd1, nd2, fun x hx y hy hxy => by subst hxy; exact hdj x hx hy⟩

private theorem isStrictlySorted_tail {a : Nat} {rest : List Nat}
    (h : isStrictlySorted (a :: rest) = true) :
    isStrictlySorted rest = true := by
  cases rest with
  | nil => rfl
  | cons b rest' =>
    simp only [isStrictlySorted, Bool.and_eq_true] at h
    exact h.2

private theorem isStrictlySorted_head_lt : ∀ (a : Nat) (rest : List Nat),
    isStrictlySorted (a :: rest) = true -> ∀ b ∈ rest, a < b
  | _, [], _, _, hb => nomatch hb
  | a, c :: rest', h, b, hb => by
    simp only [isStrictlySorted, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp hb with rfl | hb'
    · exact h.1
    · have hcb : c < b := isStrictlySorted_head_lt c rest' h.2 b hb'
      omega

theorem posDiffs_bounds (N : Nat) : ∀ (xs : List Nat),
    isStrictlySorted xs = true ->
    inRange1 N xs = true ->
    ∀ d ∈ posDiffs xs, 1 <= d ∧ d <= N - 1
  | [], _, _, _, hd => nomatch hd
  | a :: rest, hsort, hrange, d, hd => by
    have haRange : 1 <= a ∧ a <= N := by
      have h := List.all_eq_true.mp hrange a (by simp)
      simp only [decide_eq_true_eq, Bool.and_eq_true] at h
      exact h
    have hrestRange : inRange1 N rest = true := by
      rw [inRange1, List.all_eq_true]
      intro x hx
      exact List.all_eq_true.mp hrange x (List.mem_cons_of_mem a hx)
    rw [posDiffs, List.mem_append] at hd
    cases hd with
    | inl hmap =>
      rcases List.mem_map.mp hmap with ⟨b, hb, rfl⟩
      have hab : a < b := isStrictlySorted_head_lt a rest hsort b hb
      have hbRange : 1 <= b ∧ b <= N := by
        have h := List.all_eq_true.mp hrestRange b hb
        simp only [decide_eq_true_eq, Bool.and_eq_true] at h
        exact h
      omega
    | inr htail =>
      exact posDiffs_bounds N rest (isStrictlySorted_tail hsort) hrestRange d htail

private theorem nodup_length_le_bound : ∀ (M : Nat) (zs : List Nat),
    zs.Nodup -> (∀ x ∈ zs, 1 <= x ∧ x <= M) -> zs.length <= M
  | 0, zs, _, hbound => by
    cases zs with
    | nil => simp
    | cons z zs =>
      have ⟨h1, h2⟩ := hbound z (by simp)
      omega
  | M + 1, zs, hnd, hbound => by
    have ih := nodup_length_le_bound M (zs.erase (M + 1))
      (hnd.erase (M + 1))
      (fun x hx => by
        have hmem := List.mem_of_mem_erase hx
        have ⟨h1, h2⟩ := hbound x hmem
        have hne : x ≠ M + 1 := by
          intro heq
          subst heq
          exact hnd.not_mem_erase hx
        omega)
    have hlen : zs.length <= (zs.erase (M + 1)).length + 1 := by
      by_cases hm : (M + 1) ∈ zs
      · rw [List.length_erase_of_mem hm]
        have hpos : 0 < zs.length := List.length_pos_of_mem hm
        omega
      · rw [List.erase_of_not_mem hm]
        omega
    omega

theorem sidon_pair_bound (N : Nat) (A B : List Nat)
    (hA : isSidonSorted A = true)
    (hB : isSidonSorted B = true)
    (hRangeA : inRange1 N A = true)
    (hRangeB : inRange1 N B = true)
    (hdisj : disjoint (posDiffs A) (posDiffs B) = true) :
    A.length * (A.length - 1) / 2 + B.length * (B.length - 1) / 2 <= N - 1 := by
  have hSortA : isStrictlySorted A = true := (Bool.and_eq_true _ _ |>.mp hA).1
  have ndA : noDup (posDiffs A) = true := (Bool.and_eq_true _ _ |>.mp hA).2
  have hSortB : isStrictlySorted B = true := (Bool.and_eq_true _ _ |>.mp hB).1
  have ndB : noDup (posDiffs B) = true := (Bool.and_eq_true _ _ |>.mp hB).2
  have ndAB : (posDiffs A ++ posDiffs B).Nodup :=
    (noDup_iff_nodup _).mp (noDup_append ndA ndB hdisj)
  have hlen : (posDiffs A ++ posDiffs B).length <= N - 1 := by
    apply nodup_length_le_bound (N - 1) (posDiffs A ++ posDiffs B) ndAB
    intro x hx
    rw [List.mem_append] at hx
    cases hx with
    | inl hxA => exact posDiffs_bounds N A hSortA hRangeA x hxA
    | inr hxB => exact posDiffs_bounds N B hSortB hRangeB x hxB
  rw [List.length_append, posDiffs_length A, posDiffs_length B] at hlen
  exact hlen

/-! ## Completeness Bridge for `hasSidonAux` -/

def hasSidonAux (N : Nat) : Nat -> Nat -> List Nat -> List Nat -> Bool
  | 0, _, _, _ => true
  | rem + 1, start, revPrefix, diffs =>
    (List.range' start (N + 1 - start)).any fun x =>
      let newDiffs := revPrefix.map (fun a => x - a)
      noDup newDiffs && disjoint newDiffs diffs &&
        hasSidonAux N rem (x + 1) (x :: revPrefix) (newDiffs ++ diffs)

private theorem mem_posDiffs_of_append_left (pref suf : List Nat) {d : Nat}
    (hd : d ∈ posDiffs pref) : d ∈ posDiffs (pref ++ suf) := by
  induction pref with
  | nil => nomatch hd
  | cons a pref' ih =>
    simp only [List.cons_append, posDiffs, List.mem_append] at hd ⊢
    cases hd with
    | inl hmap =>
      left
      rcases List.mem_map.mp hmap with ⟨b, hb, rfl⟩
      exact List.mem_map.mpr ⟨b, List.mem_append_left suf hb, rfl⟩
    | inr htail =>
      right
      exact ih htail

private theorem mem_posDiffs_cross (pref suf : List Nat) {a b : Nat}
    (ha : a ∈ pref) (hb : b ∈ suf) : b - a ∈ posDiffs (pref ++ suf) := by
  induction pref with
  | nil => nomatch ha
  | cons u pref' ih =>
    simp only [List.cons_append, posDiffs, List.mem_append]
    rcases List.mem_cons.mp ha with rfl | ha'
    · left
      exact List.mem_map.mpr ⟨b, List.mem_append_right pref' hb, rfl⟩
    · right
      exact ih ha'

private theorem mem_posDiffs_append_singleton (pref : List Nat) (x d : Nat) :
    d ∈ posDiffs (pref ++ [x]) <-> d ∈ pref.map (fun a => x - a) ∨ d ∈ posDiffs pref := by
  induction pref with
  | nil => simp [posDiffs]
  | cons a pref' ih =>
    simp only [List.cons_append, posDiffs, List.map_append, List.map_cons, List.map_nil,
      List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    rw [ih]
    constructor
    · intro h
      rcases h with (h1 | h2) | (h3 | h4)
      · exact Or.inr (Or.inl h1)
      · exact Or.inl (Or.inl h2)
      · exact Or.inl (Or.inr h3)
      · exact Or.inr (Or.inr h4)
    · intro h
      rcases h with (h1 | h2) | (h3 | h4)
      · exact Or.inl (Or.inr h1)
      · exact Or.inr (Or.inl h2)
      · exact Or.inl (Or.inl h3)
      · exact Or.inr (Or.inr h4)

private theorem posDiffs_step_props (pref : List Nat) (x : Nat) (rest : List Nat)
    (hnd : (posDiffs (pref ++ x :: rest)).Nodup) :
    (pref.map (fun a => x - a)).Nodup ∧
    (∀ d ∈ pref.map (fun a => x - a), d ∉ posDiffs pref) := by
  induction pref with
  | nil => simp [posDiffs]
  | cons a pref' ih =>
    simp only [List.cons_append, posDiffs] at hnd
    have ⟨hndMap, hndTail, hdisj⟩ := List.nodup_append.mp hnd
    have ⟨ihNodup, ihDisj⟩ := ih hndTail
    have hxMemMap : x - a ∈ (pref' ++ x :: rest).map (fun b => b - a) :=
      List.mem_map.mpr ⟨x, List.mem_append_right pref' (by simp), rfl⟩
    constructor
    · rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, ihNodup⟩
      intro hmem
      rcases List.mem_map.mp hmem with ⟨u, hu, heq⟩
      have hxu : x - u ∈ posDiffs (pref' ++ x :: rest) :=
        mem_posDiffs_cross pref' (x :: rest) hu (by simp)
      exact hdisj (x - a) hxMemMap (x - u) hxu heq.symm
    · intro d hd hdPref
      rw [List.map_cons, List.mem_cons] at hd
      rw [posDiffs, List.mem_append] at hdPref
      cases hd with
      | inl hda =>
        subst hda
        cases hdPref with
        | inl hmap =>
          rw [List.map_append, List.map_cons] at hndMap
          have ⟨_, _, hdisjM⟩ := List.nodup_append.mp hndMap
          exact hdisjM (x - a) hmap (x - a) (by simp) rfl
        | inr htail =>
          have hmemTail : x - a ∈ posDiffs (pref' ++ x :: rest) :=
            mem_posDiffs_of_append_left pref' (x :: rest) htail
          exact hdisj (x - a) hxMemMap (x - a) hmemTail rfl
      | inr hd' =>
        rcases List.mem_map.mp hd' with ⟨u, hu, rfl⟩
        cases hdPref with
        | inl hmap =>
          have hmemMap : x - u ∈ (pref' ++ x :: rest).map (fun b => b - a) := by
            rcases List.mem_map.mp hmap with ⟨b, hb, hbeq⟩
            exact List.mem_map.mpr ⟨b, List.mem_append_left (x :: rest) hb, hbeq⟩
          have hmemTail : x - u ∈ posDiffs (pref' ++ x :: rest) :=
            mem_posDiffs_cross pref' (x :: rest) hu (by simp)
          exact hdisj (x - u) hmemMap (x - u) hmemTail rfl
        | inr htail =>
          exact ihDisj (x - u) (List.mem_map.mpr ⟨u, hu, rfl⟩) htail

private theorem isStrictlySorted_append_right (pref suf : List Nat)
    (h : isStrictlySorted (pref ++ suf) = true) :
    isStrictlySorted suf = true := by
  induction pref with
  | nil => exact h
  | cons a pref' ih => exact ih (isStrictlySorted_tail h)

private theorem posDiffs_nodup_prefix (pref suf : List Nat)
    (hnd : (posDiffs (pref ++ suf)).Nodup) :
    (posDiffs pref).Nodup := by
  induction pref with
  | nil => simp [posDiffs]
  | cons a pref' ih =>
    simp only [List.cons_append, posDiffs] at hnd ⊢
    have ⟨hndMap, hndTail, hdisj⟩ := List.nodup_append.mp hnd
    rw [List.map_append] at hndMap
    have ⟨hndMapPref, _, _⟩ := List.nodup_append.mp hndMap
    refine List.nodup_append.mpr ⟨hndMapPref, ih hndTail, ?_⟩
    intro d hd1 e hd2 hde
    subst hde
    have h1 : d ∈ (pref' ++ suf).map (fun b => b - a) := by
      rw [List.map_append]
      exact List.mem_append_left _ hd1
    have h2 : d ∈ posDiffs (pref' ++ suf) := mem_posDiffs_of_append_left pref' suf hd2
    exact hdisj d h1 d h2 rfl

private theorem isStrictlySorted_prefix (pref suf : List Nat)
    (h : isStrictlySorted (pref ++ suf) = true) :
    isStrictlySorted pref = true := by
  induction pref with
  | nil => rfl
  | cons a pref' ih =>
    cases pref' with
    | nil => rfl
    | cons b pref'' =>
      simp only [List.cons_append, isStrictlySorted, Bool.and_eq_true] at h ⊢
      exact ⟨h.1, ih h.2⟩

private theorem nodup_reverse_of_nodup : ∀ {xs : List Nat}, xs.Nodup -> xs.reverse.Nodup
  | [], _ => by simp
  | a :: rest, h => by
    rw [List.nodup_cons] at h
    rw [List.reverse_cons]
    refine List.nodup_append.mpr ⟨nodup_reverse_of_nodup h.2, by simp, ?_⟩
    intro x hx y hy hxy
    simp only [List.mem_singleton] at hy
    subst hy; subst hxy
    exact h.1 (List.mem_reverse.mp hx)

theorem hasSidonAux_complete (N : Nat) :
    ∀ (rem : Nat) (start : Nat) (pref suf diffs : List Nat),
      suf.length = rem ->
      isStrictlySorted (pref ++ suf) = true ->
      (posDiffs (pref ++ suf)).Nodup ->
      (∀ x ∈ suf, start <= x ∧ x <= N) ->
      (∀ d, d ∈ diffs <-> d ∈ posDiffs pref) ->
      hasSidonAux N rem start pref.reverse diffs = true
  | 0, _, _, _, _, _, _, _, _, _ => rfl
  | rem + 1, start, pref, suf, diffs, hlen, hsort, hnd, hrange, hdiffs => by
    cases suf with
    | nil => simp at hlen
    | cons x rest =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [hasSidonAux, List.any_eq_true, Bool.and_eq_true]
      refine ⟨x, ?_, ⟨⟨?_, ?_⟩, ?_⟩⟩
      · have ⟨hlo, hhi⟩ := hrange x (by simp)
        rw [List.mem_range']
        refine ⟨x - start, ?_, by omega⟩
        omega
      · rw [noDup_iff_nodup, List.map_reverse]
        exact nodup_reverse_of_nodup (posDiffs_step_props pref x rest hnd).1
      · rw [disjoint_iff]
        intro d hd1 hd2
        rw [List.map_reverse, List.mem_reverse] at hd1
        have hdPref : d ∈ posDiffs pref := (hdiffs d).mp hd2
        exact (posDiffs_step_props pref x rest hnd).2 d hd1 hdPref
      · have hrev : x :: pref.reverse = (pref ++ [x]).reverse := by
          simp [List.reverse_append]
        rw [hrev]
        have hassoc : (pref ++ [x]) ++ rest = pref ++ x :: rest := by
          simp [List.append_assoc]
        apply hasSidonAux_complete N rem (x + 1) (pref ++ [x]) rest
          (pref.reverse.map (fun a => x - a) ++ diffs)
          hlen
          (by rw [hassoc]; exact hsort)
          (by rw [hassoc]; exact hnd)
        · intro y hy
          have ⟨_, hyHi⟩ := hrange y (List.mem_cons_of_mem x hy)
          have hSufSort : isStrictlySorted (x :: rest) = true :=
            isStrictlySorted_append_right pref (x :: rest) hsort
          have hxy : x < y := isStrictlySorted_head_lt x rest hSufSort y hy
          omega
        · intro d
          rw [List.mem_append, List.map_reverse, List.mem_reverse, hdiffs,
            mem_posDiffs_append_singleton]

theorem sidon_card_le_of_hasSidonAux_false (N k : Nat)
    (hfalse : hasSidonAux N (k + 1) 1 [] [] = false)
    (A : List Nat)
    (hSidon : isSidonSorted A = true)
    (hRange : inRange1 N A = true) :
    A.length <= k := by
  by_cases hle : A.length <= k
  · exact hle
  · exfalso
    have hge : k + 1 <= A.length := by omega
    have hsplit : A.take (k + 1) ++ A.drop (k + 1) = A := List.take_append_drop (k + 1) A
    have hSortA : isStrictlySorted A = true := (Bool.and_eq_true _ _ |>.mp hSidon).1
    have hNdA : (posDiffs A).Nodup := (noDup_iff_nodup _).mp (Bool.and_eq_true _ _ |>.mp hSidon).2
    have hTakeLen : (A.take (k + 1)).length = k + 1 := by
      rw [List.length_take]
      omega
    have hTakeSort : isStrictlySorted (A.take (k + 1)) = true :=
      isStrictlySorted_prefix (A.take (k + 1)) (A.drop (k + 1)) (by rw [hsplit]; exact hSortA)
    have hTakeNd : (posDiffs (A.take (k + 1))).Nodup :=
      posDiffs_nodup_prefix (A.take (k + 1)) (A.drop (k + 1)) (by rw [hsplit]; exact hNdA)
    have hTakeRange : ∀ x ∈ A.take (k + 1), 1 <= x ∧ x <= N := by
      intro x hx
      have hxA : x ∈ A := List.mem_of_mem_take hx
      have h := List.all_eq_true.mp hRange x hxA
      simp only [decide_eq_true_eq, Bool.and_eq_true] at h
      exact h
    have htrue : hasSidonAux N (k + 1) 1 [] [] = true :=
      hasSidonAux_complete N (k + 1) 1 [] (A.take (k + 1)) []
        hTakeLen hTakeSort hTakeNd hTakeRange (by simp [posDiffs])
    rw [hfalse] at htrue
    cases htrue

/-! ## Finite Decide Checks & Certified Consequences for N = 10, 11, 12, 13, 14 -/

theorem no_sidon_5_in_10 : hasSidonAux 10 5 1 [] [] = false := by
  decide

theorem no_sidon_5_in_11 : hasSidonAux 11 5 1 [] [] = false := by
  decide

theorem sidon_card_le_4_for_10 (A : List Nat)
    (hSidon : isSidonSorted A = true)
    (hRange : inRange1 10 A = true) :
    A.length <= 4 :=
  sidon_card_le_of_hasSidonAux_false 10 4 no_sidon_5_in_10 A hSidon hRange

theorem sidon_card_le_4_for_11 (A : List Nat)
    (hSidon : isSidonSorted A = true)
    (hRange : inRange1 11 A = true) :
    A.length <= 4 :=
  sidon_card_le_of_hasSidonAux_false 11 4 no_sidon_5_in_11 A hSidon hRange

def witnessA10 : List Nat := [1, 2, 9]
def witnessB10 : List Nat := [1, 4, 6, 10]

theorem n10_witness_valid :
    isSidonSorted witnessA10 = true ∧
    isSidonSorted witnessB10 = true ∧
    inRange1 10 witnessA10 = true ∧
    inRange1 10 witnessB10 = true ∧
    disjoint (posDiffs witnessA10) (posDiffs witnessB10) = true ∧
    witnessA10.length * (witnessA10.length - 1) / 2 +
      witnessB10.length * (witnessB10.length - 1) / 2 = 9 := by
  decide

theorem n10_exceeds_max_single_sidon_by_3 :
    ∀ S : List Nat, isSidonSorted S = true -> inRange1 10 S = true ->
      S.length * (S.length - 1) / 2 + 3 <=
        witnessA10.length * (witnessA10.length - 1) / 2 +
          witnessB10.length * (witnessB10.length - 1) / 2 := by
  intro S hS hR
  have hle : S.length <= 4 := sidon_card_le_4_for_10 S hS hR
  have hval : witnessA10.length * (witnessA10.length - 1) / 2 +
      witnessB10.length * (witnessB10.length - 1) / 2 = 9 := n10_witness_valid.2.2.2.2.2
  rw [hval]
  have hchoose : S.length * (S.length - 1) / 2 <= 6 := by
    have : S.length = 0 ∨ S.length = 1 ∨ S.length = 2 ∨ S.length = 3 ∨ S.length = 4 := by omega
    rcases this with h | h | h | h | h <;> simp [h]
  omega

def witnessA12 : List Nat := [1, 7]
def witnessB12 : List Nat := [1, 2, 5, 10, 12]

theorem n12_witness_valid :
    isSidonSorted witnessA12 = true ∧
    isSidonSorted witnessB12 = true ∧
    inRange1 12 witnessA12 = true ∧
    inRange1 12 witnessB12 = true ∧
    disjoint (posDiffs witnessA12) (posDiffs witnessB12) = true ∧
    witnessA12.length * (witnessA12.length - 1) / 2 +
      witnessB12.length * (witnessB12.length - 1) / 2 = 11 := by
  decide

def witnessA13 : List Nat := [1, 5]
def witnessB13 : List Nat := [1, 2, 8, 10, 13]

theorem n13_witness_valid :
    isSidonSorted witnessA13 = true ∧
    isSidonSorted witnessB13 = true ∧
    inRange1 13 witnessA13 = true ∧
    inRange1 13 witnessB13 = true ∧
    disjoint (posDiffs witnessA13) (posDiffs witnessB13) = true ∧
    witnessA13.length * (witnessA13.length - 1) / 2 +
      witnessB13.length * (witnessB13.length - 1) / 2 = 11 := by
  decide

def witnessA14Eq : List Nat := [1, 2, 11, 14]
def witnessB14Eq : List Nat := [1, 5, 7, 12]

theorem n14_equal_size_witness_valid :
    isSidonSorted witnessA14Eq = true ∧
    isSidonSorted witnessB14Eq = true ∧
    inRange1 14 witnessA14Eq = true ∧
    inRange1 14 witnessB14Eq = true ∧
    witnessA14Eq.length = witnessB14Eq.length ∧
    disjoint (posDiffs witnessA14Eq) (posDiffs witnessB14Eq) = true ∧
    witnessA14Eq.length * (witnessA14Eq.length - 1) / 2 +
      witnessB14Eq.length * (witnessB14Eq.length - 1) / 2 = 12 := by
  decide

#print axioms posDiffs_length
#print axioms posDiffs_bounds
#print axioms sidon_pair_bound
#print axioms hasSidonAux_complete
#print axioms sidon_card_le_of_hasSidonAux_false
#print axioms sidon_card_le_4_for_10
#print axioms sidon_card_le_4_for_11
#print axioms n10_exceeds_max_single_sidon_by_3
#print axioms n10_witness_valid
#print axioms n12_witness_valid
#print axioms n13_witness_valid
#print axioms n14_equal_size_witness_valid

end Erdos43Audit
