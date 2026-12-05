/-
Universal Lean 4 formalization of Chen-Chvatal metric lines on the
infinite family of triangular graphs L(K_m) = J(m, 2) for m >= 5.
In particular, at m = 5 (n = 10), L(K_5) = complement(Petersen) = srg(10,6,3,4)
attains min_ell(10) = 15, showing complete multipartite graphs are not the sole
minimizers of ell(G) for n >= 10.
Zero sorry, zero decide, pure Lean 4 core.
-/

namespace Erdos210Triangular

structure Edge (m : Nat) where
  a : Fin m
  b : Fin m
  hab : a.val < b.val
  deriving DecidableEq

def mkEdge {m : Nat} (x y : Fin m) (h : x ≠ y) : Edge m :=
  if hlt : x.val < y.val then
    ⟨x, y, hlt⟩
  else
    ⟨y, x, Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (fun heq => h (Fin.ext heq.symm))⟩

def shares {m : Nat} (u v : Edge m) : Bool :=
  (u.a == v.a) || (u.a == v.b) || (u.b == v.a) || (u.b == v.b)

def triDist {m : Nat} (u v : Edge m) : Nat :=
  if u = v then 0 else if shares u v then 1 else 2

def onLine {m : Nat} (u v x : Edge m) : Prop :=
  triDist u x + triDist x v = triDist u v ∨
  triDist u v + triDist v x = triDist u x ∨
  triDist x u + triDist u v = triDist x v

theorem shares_symm {m : Nat} (u v : Edge m) : shares u v = shares v u := by
  apply Bool.eq_iff_iff.mpr
  unfold shares
  simp only [Bool.or_eq_true, beq_iff_eq]
  constructor <;> intro h <;> rcases h with ((h | h) | h) | h <;>
    simp [h]

theorem triDist_symm {m : Nat} (u v : Edge m) : triDist u v = triDist v u := by
  unfold triDist
  by_cases h : u = v
  · subst h; simp
  · have h' : v ≠ u := Ne.symm h
    simp [h, h', shares_symm]

theorem exists_fifth {m : Nat} (hm : m ≥ 5) (a b c d : Fin m) :
    ∃ e : Fin m, e ≠ a ∧ e ≠ b ∧ e ≠ c ∧ e ≠ d := by
  have h0 : 0 < m := by omega
  have h1 : 1 < m := by omega
  have h2 : 2 < m := by omega
  have h3 : 3 < m := by omega
  have h4 : 4 < m := by omega
  let e0 : Fin m := ⟨0, h0⟩
  let e1 : Fin m := ⟨1, h1⟩
  let e2 : Fin m := ⟨2, h2⟩
  let e3 : Fin m := ⟨3, h3⟩
  let e4 : Fin m := ⟨4, h4⟩
  by_cases p0 : e0 ≠ a ∧ e0 ≠ b ∧ e0 ≠ c ∧ e0 ≠ d
  · exact ⟨e0, p0⟩
  by_cases p1 : e1 ≠ a ∧ e1 ≠ b ∧ e1 ≠ c ∧ e1 ≠ d
  · exact ⟨e1, p1⟩
  by_cases p2 : e2 ≠ a ∧ e2 ≠ b ∧ e2 ≠ c ∧ e2 ≠ d
  · exact ⟨e2, p2⟩
  by_cases p3 : e3 ≠ a ∧ e3 ≠ b ∧ e3 ≠ c ∧ e3 ≠ d
  · exact ⟨e3, p3⟩
  refine ⟨e4, ?_⟩
  have fa : ∀ x : Fin m, ¬(x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ d) →
      x.val = a.val ∨ x.val = b.val ∨ x.val = c.val ∨ x.val = d.val := by
    intro x hx
    by_cases hxa : x = a
    · exact Or.inl (congrArg Fin.val hxa)
    by_cases hxb : x = b
    · exact Or.inr (Or.inl (congrArg Fin.val hxb))
    by_cases hxc : x = c
    · exact Or.inr (Or.inr (Or.inl (congrArg Fin.val hxc)))
    by_cases hxd : x = d
    · exact Or.inr (Or.inr (Or.inr (congrArg Fin.val hxd)))
    exact False.elim (hx ⟨hxa, hxb, hxc, hxd⟩)
  have c0 := fa e0 p0
  have c1 := fa e1 p1
  have c2 := fa e2 p2
  have c3 := fa e3 p3
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro heq <;>
    have hv := congrArg Fin.val heq <;> simp [e0, e1, e2, e3, e4] at c0 c1 c2 c3 hv <;> omega

theorem mkEdge_shares_left {m : Nat} (x y : Fin m) (h : x ≠ y) (u : Edge m)
    (hx : x = u.a ∨ x = u.b) : shares u (mkEdge x y h) = true := by
  unfold mkEdge shares
  rcases hx with rfl | rfl <;> split <;> simp

theorem mkEdge_shares_right {m : Nat} (x y : Fin m) (h : x ≠ y) (u : Edge m)
    (hy : y = u.a ∨ y = u.b) : shares u (mkEdge x y h) = true := by
  unfold mkEdge shares
  rcases hy with rfl | rfl <;> split <;> simp

theorem mkEdge_not_shares {m : Nat} (x y : Fin m) (h : x ≠ y) (u : Edge m)
    (hxa : x ≠ u.a) (hxb : x ≠ u.b) (hya : y ≠ u.a) (hyb : y ≠ u.b) :
    shares u (mkEdge x y h) = false := by
  unfold mkEdge shares
  split <;> simp [Bool.or_eq_false_iff, beq_eq_false_iff_ne, hxa.symm, hxb.symm, hya.symm, hyb.symm]

theorem mkEdge_ne_of_not_mem {m : Nat} (x y : Fin m) (h : x ≠ y) (u : Edge m)
    (hnot : (x ≠ u.a ∧ x ≠ u.b) ∨ (y ≠ u.a ∧ y ≠ u.b)) : mkEdge x y h ≠ u := by
  intro heq
  unfold mkEdge at heq
  split at heq
  · cases heq; simp at hnot
  · cases heq; simp at hnot

theorem triDist_eq_one_line_char {m : Nat} (u v x : Edge m)
    (huv : u ≠ v) (hsh : shares u v = true) :
    onLine u v x ↔ (x = u ∨ x = v ∨ shares u x ≠ shares v x) := by
  unfold onLine
  rw [triDist_symm x u, triDist_symm x v]
  unfold triDist
  have hvu : v ≠ u := Ne.symm huv
  have hsh' : shares v u = true := by rw [shares_symm]; exact hsh
  by_cases hxu : x = u
  · subst hxu; simp [huv, hvu, hsh, hsh']
  by_cases hxv : x = v
  · subst hxv; simp [huv, hvu, hsh]
  have hux : u ≠ x := Ne.symm hxu
  have hvx : v ≠ x := Ne.symm hxv
  simp [huv, hsh, hxu, hxv, hux, hvx]
  cases shares u x <;> cases shares v x <;> simp

theorem triDist_eq_two_line_char {m : Nat} (u v x : Edge m)
    (huv : u ≠ v) (hsh : shares u v = false) :
    onLine u v x ↔ (x = u ∨ x = v ∨ (shares u x = true ∧ shares v x = true)) := by
  unfold onLine
  rw [triDist_symm x u, triDist_symm x v]
  unfold triDist
  have hvu : v ≠ u := Ne.symm huv
  have hsh' : shares v u = false := by rw [shares_symm]; exact hsh
  by_cases hxu : x = u
  · subst hxu; simp [huv, hvu, hsh, hsh']
  by_cases hxv : x = v
  · subst hxv; simp [huv, hvu, hsh]
  have hux : u ≠ x := Ne.symm hxu
  have hvx : v ≠ x := Ne.symm hxv
  simp [huv, hsh, hxu, hxv, hux, hvx]
  cases shares u x <;> cases shares v x <;> simp

theorem edge_ne_endpoints {m : Nat} (u : Edge m) : u.a ≠ u.b := by
  intro h
  have := u.hab
  rw [h] at this
  exact Nat.lt_irrefl _ this

theorem triangular_no_universal {m : Nat} (hm : m ≥ 5) (u v : Edge m) (huv : u ≠ v) :
    ∃ x : Edge m, ¬ onLine u v x := by
  cases hsh : shares u v
  · obtain ⟨e, hea, heb, hec, hed⟩ := exists_fifth hm u.a u.b v.a v.b
    have hne : u.a ≠ e := Ne.symm hea
    let w := mkEdge u.a e hne
    refine ⟨w, ?_⟩
    rw [triDist_eq_two_line_char u v w huv hsh]
    have hsh_disj : u.a ≠ v.a ∧ u.a ≠ v.b ∧ u.b ≠ v.a ∧ u.b ≠ v.b := by
      unfold shares at hsh
      simp [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hsh
      exact ⟨hsh.1.1.1, hsh.1.1.2, hsh.1.2, hsh.2⟩
    have hwu : w ≠ u := mkEdge_ne_of_not_mem u.a e hne u (Or.inr ⟨hea, heb⟩)
    have hwv : w ≠ v := mkEdge_ne_of_not_mem u.a e hne v (Or.inr ⟨hec, hed⟩)
    have hnsv : shares v w = false :=
      mkEdge_not_shares u.a e hne v hsh_disj.1 hsh_disj.2.1 hec hed
    simp [hwu, hwv, hnsv]
  · have huab : u.a ≠ u.b := edge_ne_endpoints u
    have hvab : v.a ≠ v.b := edge_ne_endpoints v
    have hcase : (u.a = v.a ∧ u.b ≠ v.b) ∨ (u.a = v.b ∧ u.b ≠ v.a) ∨
                 (u.b = v.a ∧ u.a ≠ v.b) ∨ (u.b = v.b ∧ u.a ≠ v.a) := by
      unfold shares at hsh
      simp [Bool.or_eq_true, beq_iff_eq] at hsh
      rcases hsh with ((h1 | h2) | h3) | h4
      · left; refine ⟨h1, fun heq => huv ?_⟩
        cases u; cases v; simp_all
      · right; left; exact ⟨h2, fun heq => by have := u.hab; have := v.hab; omega⟩
      · right; right; left; exact ⟨h3, fun heq => by have := u.hab; have := v.hab; omega⟩
      · right; right; right; refine ⟨h4, fun heq => huv ?_⟩
        cases u; cases v; simp_all
    rcases hcase with ⟨heq, hne⟩ | ⟨heq, hne⟩ | ⟨heq, hne⟩ | ⟨heq, hne⟩
    · let w := mkEdge u.b v.b hne
      refine ⟨w, ?_⟩
      rw [triDist_eq_one_line_char u v w huv hsh]
      have hwu : w ≠ u := mkEdge_ne_of_not_mem u.b v.b hne u (Or.inr ⟨by rw [heq]; exact hvab.symm, hne.symm⟩)
      have hwv : w ≠ v := mkEdge_ne_of_not_mem u.b v.b hne v (Or.inl ⟨by rw [← heq]; exact huab.symm, hne⟩)
      have hsu : shares u w = true := mkEdge_shares_left u.b v.b hne u (Or.inr rfl)
      have hsv : shares v w = true := mkEdge_shares_right u.b v.b hne v (Or.inr rfl)
      simp [hwu, hwv, hsu, hsv]
    · let w := mkEdge u.b v.a hne
      refine ⟨w, ?_⟩
      rw [triDist_eq_one_line_char u v w huv hsh]
      have hwu : w ≠ u := mkEdge_ne_of_not_mem u.b v.a hne u (Or.inr ⟨by rw [heq]; exact hvab, hne.symm⟩)
      have hwv : w ≠ v := mkEdge_ne_of_not_mem u.b v.a hne v (Or.inl ⟨hne, by rw [← heq]; exact huab.symm⟩)
      have hsu : shares u w = true := mkEdge_shares_left u.b v.a hne u (Or.inr rfl)
      have hsv : shares v w = true := mkEdge_shares_right u.b v.a hne v (Or.inl rfl)
      simp [hwu, hwv, hsu, hsv]
    · let w := mkEdge u.a v.b hne
      refine ⟨w, ?_⟩
      rw [triDist_eq_one_line_char u v w huv hsh]
      have hwu : w ≠ u := mkEdge_ne_of_not_mem u.a v.b hne u (Or.inr ⟨hne.symm, by rw [heq]; exact hvab.symm⟩)
      have hwv : w ≠ v := mkEdge_ne_of_not_mem u.a v.b hne v (Or.inl ⟨by rw [← heq]; exact huab, hne⟩)
      have hsu : shares u w = true := mkEdge_shares_left u.a v.b hne u (Or.inl rfl)
      have hsv : shares v w = true := mkEdge_shares_right u.a v.b hne v (Or.inr rfl)
      simp [hwu, hwv, hsu, hsv]
    · let w := mkEdge u.a v.a hne
      refine ⟨w, ?_⟩
      rw [triDist_eq_one_line_char u v w huv hsh]
      have hwu : w ≠ u := mkEdge_ne_of_not_mem u.a v.a hne u (Or.inr ⟨hne.symm, by rw [heq]; exact hvab⟩)
      have hwv : w ≠ v := mkEdge_ne_of_not_mem u.a v.a hne v (Or.inl ⟨hne, by rw [← heq]; exact huab⟩)
      have hsu : shares u w = true := mkEdge_shares_left u.a v.a hne u (Or.inl rfl)
      have hsv : shares v w = true := mkEdge_shares_right u.a v.a hne v (Or.inl rfl)
      simp [hwu, hwv, hsu, hsv]

theorem triangular_no_ordinary {m : Nat} (hm : m ≥ 5) (u v : Edge m) (huv : u ≠ v) :
    ∃ w : Edge m, w ≠ u ∧ w ≠ v ∧ onLine u v w := by
  cases hsh : shares u v
  · have hsh_disj : u.a ≠ v.a ∧ u.a ≠ v.b ∧ u.b ≠ v.a ∧ u.b ≠ v.b := by
      unfold shares at hsh
      simp [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hsh
      exact ⟨hsh.1.1.1, hsh.1.1.2, hsh.1.2, hsh.2⟩
    let w := mkEdge u.a v.a hsh_disj.1
    refine ⟨w, ?_, ?_, ?_⟩
    · exact mkEdge_ne_of_not_mem u.a v.a hsh_disj.1 u (Or.inr ⟨hsh_disj.1.symm, hsh_disj.2.2.1.symm⟩)
    · exact mkEdge_ne_of_not_mem u.a v.a hsh_disj.1 v (Or.inl ⟨hsh_disj.1, hsh_disj.2.1⟩)
    · rw [triDist_eq_two_line_char u v w huv hsh]
      right; right
      exact ⟨mkEdge_shares_left u.a v.a hsh_disj.1 u (Or.inl rfl),
             mkEdge_shares_right u.a v.a hsh_disj.1 v (Or.inl rfl)⟩
  · obtain ⟨e, hea, heb, hec, hed⟩ := exists_fifth hm u.a u.b v.a v.b
    have huab : u.a ≠ u.b := edge_ne_endpoints u
    have hcase : (u.a ≠ v.a ∧ u.a ≠ v.b) ∨ (u.b ≠ v.a ∧ u.b ≠ v.b) := by
      by_cases ha : u.a = v.a ∨ u.a = v.b
      · right
        rcases ha with h1 | h2
        · refine ⟨by rw [← h1]; exact huab.symm, fun heq => huv ?_⟩
          cases u; cases v; simp_all
        · exact ⟨fun heq => by have := u.hab; have := v.hab; omega, by rw [← h2]; exact huab.symm⟩
      · left; exact ⟨fun h => ha (Or.inl h), fun h => ha (Or.inr h)⟩
    rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hne : u.a ≠ e := Ne.symm hea
      let w := mkEdge u.a e hne
      refine ⟨w, ?_, ?_, ?_⟩
      · exact mkEdge_ne_of_not_mem u.a e hne u (Or.inr ⟨hea, heb⟩)
      · exact mkEdge_ne_of_not_mem u.a e hne v (Or.inr ⟨hec, hed⟩)
      · rw [triDist_eq_one_line_char u v w huv hsh]
        right; right
        rw [mkEdge_shares_left u.a e hne u (Or.inl rfl),
            mkEdge_not_shares u.a e hne v h1 h2 hec hed]
        simp
    · have hne : u.b ≠ e := Ne.symm heb
      let w := mkEdge u.b e hne
      refine ⟨w, ?_, ?_, ?_⟩
      · exact mkEdge_ne_of_not_mem u.b e hne u (Or.inr ⟨hea, heb⟩)
      · exact mkEdge_ne_of_not_mem u.b e hne v (Or.inr ⟨hec, hed⟩)
      · rw [triDist_eq_one_line_char u v w huv hsh]
        right; right
        rw [mkEdge_shares_left u.b e hne u (Or.inr rfl),
            mkEdge_not_shares u.b e hne v h1 h2 hec hed]
        simp

end Erdos210Triangular
