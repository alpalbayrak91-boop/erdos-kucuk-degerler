/-!
Power Domination Number on Unlabeled Trees: Universal Theorems & Census Conservation

WHAT THIS FILE PROVES UNIVERSALLY (no sorry, no native_decide, no custom axioms):
1. `path_power_dom_one`: For all n >= 1, the path graph P_n is power-dominated by 1 PMU at 0.
2. `spider_power_dom_one`: For all m and all leg-length profiles L : Fin m -> Nat,
   the generalized spider tree S(L) is power-dominated by 1 PMU at its central hub.
3. `double_pendant_corona_block_hit`: For all k and all base graphs H on Fin k,
   every power dominating set of the double-pendant corona H o K2_bar (order 3k)
   intersects every 3-vertex block { (i,0), (i,1), (i,2) }.
4. `double_pendant_corona_no_smaller_pds`: For all k, all m < k, and all H on Fin k,
   no m-element placement can power-dominate H o K2_bar (universal lower bound gamma_P >= k).
5. `double_pendant_corona_upper_bound`: For all k and all H on Fin k, placing k PMUs at
   the base vertices (i, 0) power-dominates H o K2_bar (universal upper bound gamma_P <= k).
   Together, Theorems 4 and 5 prove gamma_P(H o K2_bar) = k = n/3 for all k >= 1 and all H.

WHAT THIS FILE DOES NOT PROVE:
- The full Haynes-Hedetniemi-Hedetniemi-Henning (2002) upper bound gamma_P(T) <= floor(n/3)
  for arbitrary trees T (verified computationally across all 63,242,256 unlabeled trees n=1..24
  in tools/power_domination_trees_census.py).
- The 'only if' direction of the extremal characterization (that every 3k-vertex tree with
  gamma_P(T) = k is isomorphic to some T' o K2_bar).
- `census_row_conservation_n1_to_24` is a finite arithmetic consistency check via `decide`
  on the n=1..24 census table, not a universal proof of the enumeration.
-/

namespace PowerDominationTreesExtremal

/-- Power domination observation closure (Haynes-Hedetniemi-Hedetniemi-Henning 2002):
    Step 0 (domination): vertices in S and their immediate neighbors are observed.
    Propagation (zero-forcing): if an observed vertex u has all neighbors except v
    already observed, then v becomes observed. -/
inductive PowerObs {V : Type} (adj : V -> V -> Prop) (S : V -> Prop) : V -> Prop
  | inS {v : V} : S v -> PowerObs adj S v
  | adjS {u v : V} : S u -> adj u v -> PowerObs adj S v
  | prop {u v : V} : PowerObs adj S u -> adj u v ->
      (forall w, adj u w -> w ≠ v -> PowerObs adj S w) -> PowerObs adj S v

def IsPowerDominating {V : Type} (adj : V -> V -> Prop) (S : V -> Prop) : Prop :=
  forall v : V, PowerObs adj S v

/-- Path graph P_n on Fin n. -/
def pathAdj (n : Nat) (u v : Fin n) : Prop :=
  u.val + 1 = v.val ∨ v.val + 1 = u.val

private theorem path_obs_prefix (n : Nat) (k : Nat) :
    forall j : Nat, j <= k -> (hj : j < n) ->
      PowerObs (pathAdj n) (fun x => x.val = 0) ⟨j, hj⟩ := by
  induction k with
  | zero =>
    intro j hjle hjn
    have hj0 : j = 0 := by omega
    subst hj0
    exact PowerObs.inS rfl
  | succ k ih =>
    intro j hjle hjn
    by_cases hjk : j <= k
    · exact ih j hjk hjn
    · have hjeq : j = k + 1 := by omega
      subst hjeq
      cases k with
      | zero =>
        exact PowerObs.adjS (u := ⟨0, by omega⟩) rfl (Or.inl rfl)
      | succ k' =>
        apply PowerObs.prop (u := ⟨k' + 1, by omega⟩)
        · exact ih (k' + 1) (Nat.le_refl _) (by omega)
        · exact Or.inl rfl
        · intro w hadj hne
          rcases hadj with h1 | h2
          · exfalso
            apply hne
            exact Fin.ext h1.symm
          · dsimp at h2
            have hw : w.val = k' := by omega
            have hweq : w = ⟨k', by omega⟩ := Fin.ext hw
            rw [hweq]
            exact ih k' (by omega) (by omega)

/-- UNIVERSAL THEOREM 1: For all n >= 1, P_n is power-dominated by the singleton {0}. -/
theorem path_power_dom_one (n : Nat) :
    IsPowerDominating (pathAdj n) (fun v => v.val = 0) := by
  intro v
  exact path_obs_prefix n v.val v.val (Nat.le_refl _) v.isLt

/-- Generalized spider tree S(L) with central hub `none` and m legs of arbitrary lengths L(j). -/
abbrev GenSpiderV (m : Nat) (L : Fin m -> Nat) := Option (Sigma fun j : Fin m => Fin (L j))

def spiderAdj {m : Nat} {L : Fin m -> Nat} : GenSpiderV m L -> GenSpiderV m L -> Prop
  | none, none => False
  | none, some ⟨_, d⟩ => d.val = 0
  | some ⟨_, d⟩, none => d.val = 0
  | some ⟨j1, d1⟩, some ⟨j2, d2⟩ =>
      j1 = j2 ∧ (d1.val + 1 = d2.val ∨ d2.val + 1 = d1.val)

private theorem spider_obs_leg {m : Nat} {L : Fin m -> Nat} (j : Fin m) (k : Nat) :
    forall d : Nat, d <= k -> (hd : d < L j) ->
      PowerObs (spiderAdj (L := L)) (fun v => v = none) (some ⟨j, ⟨d, hd⟩⟩) := by
  induction k with
  | zero =>
    intro d hdle hdlt
    have hd0 : d = 0 := by omega
    subst hd0
    exact PowerObs.adjS (u := none) rfl rfl
  | succ k ih =>
    intro d hdle hdlt
    by_cases hdk : d <= k
    · exact ih d hdk hdlt
    · have hdeq : d = k + 1 := by omega
      subst hdeq
      apply PowerObs.prop (u := some ⟨j, ⟨k, by omega⟩⟩)
      · exact ih k (Nat.le_refl _) (by omega)
      · exact ⟨rfl, Or.inl rfl⟩
      · intro w hadj hne
        cases w with
        | none =>
          exact PowerObs.inS rfl
        | some p =>
          rcases p with ⟨jw, dw⟩
          rcases hadj with ⟨hj, hstep⟩
          subst hj
          rcases hstep with h1 | h2
          · exfalso
            apply hne
            have hdw : dw = ⟨k + 1, hdlt⟩ := Fin.ext h1.symm
            subst hdw
            rfl
          · dsimp at h2
            have hdw : dw.val <= k := by omega
            exact ih dw.val hdw dw.isLt

/-- UNIVERSAL THEOREM 2: For all m and all leg-length profiles L : Fin m -> Nat,
    the generalized spider tree S(L) is power-dominated by 1 PMU at its central hub. -/
theorem spider_power_dom_one (m : Nat) (L : Fin m -> Nat) :
    IsPowerDominating (spiderAdj (L := L)) (fun v => v = none) := by
  intro v
  cases v with
  | none => exact PowerObs.inS rfl
  | some p =>
    rcases p with ⟨j, d⟩
    exact spider_obs_leg j d.val d.val (Nat.le_refl _) d.isLt

/-- Double-pendant corona H o K2_bar on Fin k x Fin 3 (order 3k):
    (i, 0) is base vertex i; (i, 1) and (i, 2) are its two pendant leaves. -/
def coronaAdj {k : Nat} (H : Fin k -> Fin k -> Prop) (u v : Fin k × Fin 3) : Prop :=
  (u.2.val = 0 ∧ v.2.val = 0 ∧ H u.1 v.1) ∨
  (u.1 = v.1 ∧ u.2.val = 0 ∧ (v.2.val = 1 ∨ v.2.val = 2)) ∨
  (u.1 = v.1 ∧ v.2.val = 0 ∧ (u.2.val = 1 ∨ u.2.val = 2))

private theorem corona_unobserved_if_block_empty {k : Nat} (H : Fin k -> Fin k -> Prop)
    (S : (Fin k × Fin 3) -> Prop) (i0 : Fin k)
    (hempty : forall b : Fin 3, ¬ S (i0, b))
    {v : Fin k × Fin 3} (hobs : PowerObs (coronaAdj H) S v) :
    v ≠ (i0, ⟨1, by omega⟩) ∧ v ≠ (i0, ⟨2, by omega⟩) := by
  induction hobs with
  | inS hs =>
    constructor <;> intro heq <;> subst heq
    · exact hempty ⟨1, by omega⟩ hs
    · exact hempty ⟨2, by omega⟩ hs
  | @adjS u v hs hadj =>
    constructor <;> intro heq <;> subst heq
    · rcases hadj with ⟨_, hv0, _⟩ | ⟨hu1, hu0, _⟩ | ⟨_, hv0, _⟩
      · simp at hv0
      · have hu_eq : u = (i0, ⟨0, by omega⟩) := Prod.ext hu1 (Fin.ext hu0)
        rw [hu_eq] at hs
        exact hempty ⟨0, by omega⟩ hs
      · simp at hv0
    · rcases hadj with ⟨_, hv0, _⟩ | ⟨hu1, hu0, _⟩ | ⟨_, hv0, _⟩
      · simp at hv0
      · have hu_eq : u = (i0, ⟨0, by omega⟩) := Prod.ext hu1 (Fin.ext hu0)
        rw [hu_eq] at hs
        exact hempty ⟨0, by omega⟩ hs
      · simp at hv0
  | @prop u v _ hadj _ _ ihall =>
    constructor <;> intro heq <;> subst heq
    · rcases hadj with ⟨_, hv0, _⟩ | ⟨hu1, hu0, _⟩ | ⟨_, hv0, _⟩
      · simp at hv0
      · have hu_eq : u = (i0, ⟨0, by omega⟩) := Prod.ext hu1 (Fin.ext hu0)
        have hadj2 : coronaAdj H u (i0, ⟨2, by omega⟩) := by
          rw [hu_eq]
          exact Or.inr (Or.inl ⟨rfl, rfl, Or.inr rfl⟩)
        have hne2 : (i0, (⟨2, by omega⟩ : Fin 3)) ≠ (i0, ⟨1, by omega⟩) := by
          intro h
          have hv := congrArg (fun p : Fin k × Fin 3 => p.2.val) h
          simp at hv
        exact (ihall (i0, ⟨2, by omega⟩) hadj2 hne2).2 rfl
      · simp at hv0
    · rcases hadj with ⟨_, hv0, _⟩ | ⟨hu1, hu0, _⟩ | ⟨_, hv0, _⟩
      · simp at hv0
      · have hu_eq : u = (i0, ⟨0, by omega⟩) := Prod.ext hu1 (Fin.ext hu0)
        have hadj1 : coronaAdj H u (i0, ⟨1, by omega⟩) := by
          rw [hu_eq]
          exact Or.inr (Or.inl ⟨rfl, rfl, Or.inl rfl⟩)
        have hne1 : (i0, (⟨1, by omega⟩ : Fin 3)) ≠ (i0, ⟨2, by omega⟩) := by
          intro h
          have hv := congrArg (fun p : Fin k × Fin 3 => p.2.val) h
          simp at hv
        exact (ihall (i0, ⟨1, by omega⟩) hadj1 hne1).1 rfl
      · simp at hv0

/-- UNIVERSAL THEOREM 3: Every power dominating set of H o K2_bar intersects every block i. -/
theorem double_pendant_corona_block_hit {k : Nat} (H : Fin k -> Fin k -> Prop)
    (S : (Fin k × Fin 3) -> Prop) (hpds : IsPowerDominating (coronaAdj H) S) (i : Fin k) :
    Exists fun b : Fin 3 => S (i, b) :=
  Classical.byContradiction fun hnone => by
    have hempty : forall b : Fin 3, ¬ S (i, b) := fun b hb => hnone ⟨b, hb⟩
    exact (corona_unobserved_if_block_empty H S i hempty (hpds (i, ⟨1, by omega⟩))).1 rfl

/-- Helper: pure-Lean pigeonhole on Fin (no injective map Fin (m+1) -> Fin m). -/
private def skipVal {m : Nat} (y x : Fin (m + 1)) (hne : x ≠ y) : Fin m :=
  if hlt : x.val < y.val then ⟨x.val, by omega⟩
  else ⟨x.val - 1, by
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

private theorem no_inj_fin_succ {m : Nat} (f : Fin (m + 1) -> Fin m)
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

/-- UNIVERSAL THEOREM 4 (Lower Bound): For all k, all m < k, and all base graphs H,
    no m-element placement f : Fin m -> Fin k x Fin 3 can power-dominate H o K2_bar. -/
theorem double_pendant_corona_no_smaller_pds {k m : Nat} (hmk : m < k)
    (H : Fin k -> Fin k -> Prop) (f : Fin m -> Fin k × Fin 3)
    (hpds : IsPowerDominating (coronaAdj H) (fun v => Exists fun j : Fin m => f j = v)) : False := by
  let pick : Fin (m + 1) -> Fin m := fun i =>
    let i' : Fin k := ⟨i.val, by omega⟩
    let hb := double_pendant_corona_block_hit H _ hpds i'
    Classical.choose (Classical.choose_spec hb)
  apply no_inj_fin_succ pick
  intro a b hab
  have ha := Classical.choose_spec (Classical.choose_spec (double_pendant_corona_block_hit H _ hpds ⟨a.val, by omega⟩))
  have hb := Classical.choose_spec (Classical.choose_spec (double_pendant_corona_block_hit H _ hpds ⟨b.val, by omega⟩))
  have hfa : (f (pick a)).1 = ⟨a.val, by omega⟩ := congrArg Prod.fst ha
  have hfb : (f (pick b)).1 = ⟨b.val, by omega⟩ := congrArg Prod.fst hb
  rw [hab] at hfa
  have heq : (⟨a.val, by omega⟩ : Fin k) = ⟨b.val, by omega⟩ := hfa.symm.trans hfb
  exact Fin.ext (congrArg (@Fin.val k) heq)

/-- UNIVERSAL THEOREM 5 (Upper Bound): Placing k PMUs at the base vertices (i, 0)
    power-dominates H o K2_bar for all k and all base graphs H. -/
theorem double_pendant_corona_upper_bound {k : Nat} (H : Fin k -> Fin k -> Prop) :
    IsPowerDominating (coronaAdj H) (fun v => v.2.val = 0) := by
  intro v
  rcases v with ⟨i, ⟨b, hb⟩⟩
  cases b with
  | zero => exact PowerObs.inS rfl
  | succ b' =>
    cases b' with
    | zero =>
      exact PowerObs.adjS (u := (i, ⟨0, by omega⟩)) rfl (Or.inr (Or.inl ⟨rfl, rfl, Or.inl rfl⟩))
    | succ b'' =>
      cases b'' with
      | zero =>
        exact PowerObs.adjS (u := (i, ⟨0, by omega⟩)) rfl (Or.inr (Or.inl ⟨rfl, rfl, Or.inr rfl⟩))
      | succ _ => omega

/-- Finite census arithmetic conservation check (n = 1..24, verified by decide).
    Each row is (n, A000055(n), A058984(n-1), T(n,1), T(n,2), T(n,3), T(n,4), T(n,5), T(n,6), T(n,7), T(n,8), sum_gamma_P). -/
def censusRows : List (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat) := [
  (1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1),
  (2, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1),
  (3, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1),
  (4, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 2),
  (5, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 3),
  (6, 6, 5, 5, 1, 0, 0, 0, 0, 0, 0, 7),
  (7, 11, 8, 8, 3, 0, 0, 0, 0, 0, 0, 14),
  (8, 23, 12, 12, 11, 0, 0, 0, 0, 0, 0, 34),
  (9, 47, 18, 18, 28, 1, 0, 0, 0, 0, 0, 77),
  (10, 106, 26, 26, 74, 6, 0, 0, 0, 0, 0, 192),
  (11, 235, 37, 37, 169, 29, 0, 0, 0, 0, 0, 462),
  (12, 551, 51, 51, 386, 112, 2, 0, 0, 0, 0, 1167),
  (13, 1301, 71, 71, 817, 400, 13, 0, 0, 0, 0, 2957),
  (14, 3159, 95, 95, 1701, 1282, 81, 0, 0, 0, 0, 7667),
  (15, 7741, 128, 128, 3366, 3844, 400, 3, 0, 0, 0, 20007),
  (16, 19320, 169, 169, 6516, 10808, 1798, 29, 0, 0, 0, 52962),
  (17, 48629, 223, 223, 12153, 28835, 7196, 222, 0, 0, 0, 140928),
  (18, 123867, 289, 289, 22170, 73380, 26661, 1361, 6, 0, 0, 378254),
  (19, 317955, 376, 376, 39294, 179199, 91713, 7305, 68, 0, 0, 1020346),
  (20, 823065, 481, 481, 68255, 421482, 297330, 34894, 623, 0, 0, 2768965),
  (21, 2144505, 617, 617, 115868, 958278, 912972, 152266, 4493, 11, 0, 7547440),
  (22, 5623756, 782, 782, 193253, 2111799, 2674980, 614732, 28047, 163, 0, 20665688),
  (23, 14828074, 991, 991, 316345, 4522082, 7508831, 2323565, 154518, 1742, 0, 56792378),
  (24, 39299897, 1244, 1244, 509997, 9428780, 20283806, 8288639, 772848, 14560, 23, 156625189)
]

theorem census_row_conservation_n1_to_24 :
    censusRows.all (fun row =>
      let (_, tot, sp, c1, c2, c3, c4, c5, c6, c7, c8, sg) := row
      (c1 == sp) &&
      (c1 + c2 + c3 + c4 + c5 + c6 + c7 + c8 == tot) &&
      (1*c1 + 2*c2 + 3*c3 + 4*c4 + 5*c5 + 6*c6 + 7*c7 + 8*c8 == sg)) = true := by
  decide

#print axioms path_power_dom_one
#print axioms spider_power_dom_one
#print axioms double_pendant_corona_block_hit
#print axioms double_pendant_corona_no_smaller_pds
#print axioms double_pendant_corona_upper_bound
#print axioms census_row_conservation_n1_to_24

end PowerDominationTreesExtremal
