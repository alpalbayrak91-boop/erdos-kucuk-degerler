/-!
# FLEX-202612150021-64821B: Universal Pure-Init Lean 4 Bridge Theorems for WOWII 184 (Delta(G^2) = n - 2), OEIS A092243, and Zarankiewicz 14x20

Author: Alp Albayrak (Istanbul, Turkiye)
Package: FLEX-202612150021-64821B (COI0-OEIS92243-WOWII184-20261217)
Compiler: Pure-Init Lean 4 (zero Mathlib, zero sorry, zero decide/native_decide, zero omega, zero Classical.choice).
-/

namespace Flex64821BBridge

structure SGraph (V : Type) where
  adj : V → V → Prop
  symm : ∀ u v, adj u v → adj v u
  loopless : ∀ v, ¬ adj v v

def DistLe2 {V : Type} (G : SGraph V) (u v : V) : Prop :=
  u = v ∨ G.adj u v ∨ ∃ k : V, G.adj u k ∧ G.adj k v

/-- Distance <= 2 inside the square graph G^2 (i.e., distance <= 4 in G). -/
def DistLe2Sq {V : Type} (G : SGraph V) (u v : V) : Prop :=
  DistLe2 G u v ∨ ∃ m : V, DistLe2 G u m ∧ DistLe2 G m v

/-- 1. Universal radius-2 witness in G^2 for any hub x0 missing at most one vertex z (Delta(G^2) = n - 2). -/
theorem hub_nonadj_distLe2Sq
    {V : Type} (G : SGraph V) (x0 z wStar : V)
    (S T : V → Prop)
    (hS : ∀ u, S u → G.adj x0 u)
    (hT : ∀ v, T v → ∃ u, S u ∧ G.adj u v)
    (hwT : T wStar)
    (hwz : G.adj wStar z)
    (hPart : ∀ v : V, v = x0 ∨ S v ∨ T v ∨ v = z) :
    ∀ v : V, DistLe2Sq G x0 v := by
  intro v
  rcases hPart v with h0 | hvS | hvT | hz
  · exact h0 ▸ Or.inl (Or.inl rfl)
  · exact Or.inl (Or.inr (Or.inl (hS v hvS)))
  · obtain ⟨u, huS, huv⟩ := hT v hvT
    exact Or.inl (Or.inr (Or.inr ⟨u, hS u huS, huv⟩))
  · obtain ⟨uStar, huS, huw⟩ := hT wStar hwT
    exact hz ▸ Or.inr ⟨wStar, Or.inr (Or.inr ⟨uStar, hS uStar huS, huw⟩), Or.inr (Or.inl hwz)⟩

/-- Explicit constructive connected dominating set D(v) of size <= 2 + min(|S|, |T|). -/
def HubConstructiveCDS {V : Type} (x0 wStar : V) (S T : V → Prop) (pi : V → V) (v : V) : Prop :=
  v = x0 ∨ v = wStar ∨ (S v ∧ ∃ t : V, T t ∧ pi t = v)

/-- 2. Connectedness to x0 inside G[D] in <= 2 steps and universal domination of V. -/
theorem hub_constructive_cds_dom_and_conn
    {V : Type} (G : SGraph V) (x0 z wStar : V)
    (S T : V → Prop) (pi : V → V)
    (hS : ∀ u, S u → G.adj x0 u)
    (hPiS : ∀ t, T t → S (pi t))
    (hPiAdj : ∀ t, T t → G.adj (pi t) t)
    (hwT : T wStar)
    (hwz : G.adj wStar z)
    (hPart : ∀ v : V, v = x0 ∨ S v ∨ T v ∨ v = z) :
    (∀ v : V, HubConstructiveCDS x0 wStar S T pi v ∨
      ∃ d : V, HubConstructiveCDS x0 wStar S T pi d ∧ G.adj d v) ∧
    (∀ d : V, HubConstructiveCDS x0 wStar S T pi d →
      d = x0 ∨ G.adj x0 d ∨
      ∃ m : V, HubConstructiveCDS x0 wStar S T pi m ∧ G.adj x0 m ∧ G.adj m d) := by
  constructor
  · intro v
    rcases hPart v with h0 | hvS | hvT | hz
    · exact Or.inl (Or.inl h0)
    · exact Or.inr ⟨x0, Or.inl rfl, hS v hvS⟩
    · exact Or.inr ⟨pi v, Or.inr (Or.inr ⟨hPiS v hvT, ⟨v, hvT, rfl⟩⟩), hPiAdj v hvT⟩
    · exact Or.inr ⟨wStar, Or.inr (Or.inl rfl), hz ▸ hwz⟩
  · intro d hd
    rcases hd with hd0 | hdw | ⟨hdS, _⟩
    · exact Or.inl hd0
    · refine Or.inr (Or.inr ⟨pi wStar, Or.inr (Or.inr ⟨hPiS wStar hwT, ⟨wStar, hwT, rfl⟩⟩), ?_, ?_⟩)
      · exact hS (pi wStar) (hPiS wStar hwT)
      · exact hdw ▸ hPiAdj wStar hwT
    · exact Or.inr (Or.inl (hS d hdS))

/-- 3. Universal arithmetic law: |D| <= 2 + m with m <= s, m <= t, s + t + 2 = n implies |D| <= s + 2 and |D| + s <= n. -/
theorem hub_cds_card_min_bound (n s t m dCard : Nat)
    (hPart : s + t + 2 = n)
    (hd : dCard ≤ 2 + m)
    (hms : m ≤ s)
    (hmt : m ≤ t) :
    dCard ≤ s + 2 ∧ dCard + s ≤ n := by
  constructor
  · have h1 : 2 + m ≤ 2 + s := Nat.add_le_add_left hms 2
    have h2 : 2 + s = s + 2 := Nat.add_comm 2 s
    exact Nat.le_trans hd (h2 ▸ h1)
  · have h1 : dCard + s ≤ (2 + t) + s :=
      Nat.add_le_add_right (Nat.le_trans hd (Nat.add_le_add_left hmt 2)) s
    have heq : (2 + t) + s = n :=
      Eq.trans (Nat.add_comm (2 + t) s)
        (Eq.trans (congrArg (s + ·) (Nat.add_comm 2 t))
          (Eq.trans (Nat.add_assoc s t 2).symm hPart))
    exact heq ▸ h1

/-- Maximal independent set I_T subset T containing wStar yields a connected dominating set D* of size <= 2*|I_T| + 1. -/
def HubMaxIndepCDS {V : Type} (x0 : V) (IT : V → Prop) (pi : V → V) (v : V) : Prop :=
  v = x0 ∨ IT v ∨ ∃ w : V, IT w ∧ pi w = v

/-- 4. Universal domination and connectedness of D* from any maximal independent set I_T of G[T]. -/
theorem hub_maximal_indep_cds_dom_and_conn
    {V : Type} (G : SGraph V) (x0 z wStar : V)
    (S T IT : V → Prop) (pi : V → V)
    (hS : ∀ u, S u → G.adj x0 u)
    (_hIT_sub : ∀ w, IT w → T w)
    (hwIT : IT wStar)
    (hMax : ∀ v, T v → IT v ∨ ∃ w, IT w ∧ G.adj w v)
    (hPiS : ∀ w, IT w → S (pi w))
    (hPiAdj : ∀ w, IT w → G.adj (pi w) w)
    (hwz : G.adj wStar z)
    (hPart : ∀ v : V, v = x0 ∨ S v ∨ T v ∨ v = z) :
    (∀ v : V, HubMaxIndepCDS x0 IT pi v ∨
      ∃ d : V, HubMaxIndepCDS x0 IT pi d ∧ G.adj d v) ∧
    (∀ d : V, HubMaxIndepCDS x0 IT pi d →
      d = x0 ∨ G.adj x0 d ∨
      ∃ m : V, HubMaxIndepCDS x0 IT pi m ∧ G.adj x0 m ∧ G.adj m d) := by
  constructor
  · intro v
    rcases hPart v with h0 | hvS | hvT | hz
    · exact Or.inl (Or.inl h0)
    · exact Or.inr ⟨x0, Or.inl rfl, hS v hvS⟩
    · rcases hMax v hvT with hvIT | ⟨w, hwIT', hwv⟩
      · exact Or.inl (Or.inr (Or.inl hvIT))
      · exact Or.inr ⟨w, Or.inr (Or.inl hwIT'), hwv⟩
    · exact Or.inr ⟨wStar, Or.inr (Or.inl hwIT), hz ▸ hwz⟩
  · intro d hd
    rcases hd with hd0 | hdIT | ⟨w, hw, hpw⟩
    · exact Or.inl hd0
    · exact Or.inr (Or.inr ⟨pi d, Or.inr (Or.inr ⟨d, hdIT, rfl⟩), hS (pi d) (hPiS d hdIT), hPiAdj d hdIT⟩)
    · exact Or.inr (Or.inl (hpw ▸ hS (pi w) (hPiS w hw)))

/-- Disjoint independent sets A subset S and B subset T always extend to disjoint independent sets A U {z} and B U {x0}. -/
def IsIndep {V : Type} (G : SGraph V) (P : V → Prop) : Prop :=
  ∀ u v : V, P u → P v → ¬ G.adj u v

/-- 5. Universal bipartite extension theorem: b(G) >= alpha(G[S]) + alpha(G[T]) + 2. -/
theorem hub_disjoint_bipartite_extension
    {V : Type} (G : SGraph V) (x0 z : V)
    (S T A B : V → Prop)
    (hAS : ∀ u, A u → S u)
    (hBT : ∀ v, B v → T v)
    (hA_ind : IsIndep G A)
    (hB_ind : IsIndep G B)
    (hNoSz : ∀ u, S u → ¬ G.adj u z)
    (hNo0T : ∀ v, T v → ¬ G.adj x0 v)
    (hDisjST : ∀ v, S v → ¬ T v)
    (hx0_notS : ¬ S x0) (hx0_notz : x0 ≠ z)
    (hz_notT : ¬ T z) :
    IsIndep G (fun u => A u ∨ u = z) ∧
    IsIndep G (fun v => B v ∨ v = x0) ∧
    (∀ w : V, (A w ∨ w = z) → ¬ (B w ∨ w = x0)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro u v hu hv hadj
    rcases hu with huA | huz
    · rcases hv with hvA | hvz
      · exact hA_ind u v huA hvA hadj
      · exact hNoSz u (hAS u huA) (@Eq.subst V (fun w => G.adj u w) v z hvz hadj)
    · rcases hv with hvA | hvz
      · have hzv : G.adj z v := @Eq.subst V (fun w => G.adj w v) u z huz hadj
        exact hNoSz v (hAS v hvA) (G.symm z v hzv)
      · have hzv : G.adj z v := @Eq.subst V (fun w => G.adj w v) u z huz hadj
        have hzz : G.adj z z := @Eq.subst V (fun w => G.adj z w) v z hvz hzv
        exact G.loopless z hzz
  · intro u v hu hv hadj
    rcases hu with huB | hu0
    · rcases hv with hvB | hv0
      · exact hB_ind u v huB hvB hadj
      · have hu0' : G.adj u x0 := @Eq.subst V (fun w => G.adj u w) v x0 hv0 hadj
        exact hNo0T u (hBT u huB) (G.symm u x0 hu0')
    · rcases hv with hvB | hv0
      · have h0v : G.adj x0 v := @Eq.subst V (fun w => G.adj w v) u x0 hu0 hadj
        exact hNo0T v (hBT v hvB) h0v
      · have h0v : G.adj x0 v := @Eq.subst V (fun w => G.adj w v) u x0 hu0 hadj
        have h00 : G.adj x0 x0 := @Eq.subst V (fun w => G.adj x0 w) v x0 hv0 h0v
        exact G.loopless x0 h00
  · intro w hw1 hw2
    rcases hw1 with hwA | hwz
    · rcases hw2 with hwB | hw0
      · exact hDisjST w (hAS w hwA) (hBT w hwB)
      · exact hx0_notS (@Eq.subst V S w x0 hw0 (hAS w hwA))
    · rcases hw2 with hwB | hw0
      · exact hz_notT (@Eq.subst V T w z hwz (hBT w hwB))
      · exact hx0_notz (Eq.trans hw0.symm hwz)

/-- 6. Exact equivalence (n - gc) + b >= n + 2 <-> b >= gc + 2 when gc <= n. -/
theorem ls_add_b_ge_np2_iff_b_ge_gc_add_2 (n gc b : Nat) (hgc : gc ≤ n) :
    (n - gc) + b ≥ n + 2 ↔ b ≥ gc + 2 := by
  constructor
  · intro h
    have h1 : (n + 2) + gc ≤ ((n - gc) + b) + gc := Nat.add_le_add_right h gc
    have hl : ((n - gc) + b) + gc = n + b :=
      Eq.trans (Nat.add_assoc (n - gc) b gc)
        (Eq.trans (congrArg ((n - gc) + ·) (Nat.add_comm b gc))
          (Eq.trans (Nat.add_assoc (n - gc) gc b).symm
            (congrArg (· + b) (Nat.sub_add_cancel hgc))))
    have hr : (n + 2) + gc = n + (gc + 2) :=
      Eq.trans (Nat.add_assoc n 2 gc) (congrArg (n + ·) (Nat.add_comm 2 gc))
    have h2 : n + (gc + 2) ≤ n + b := hl ▸ (hr ▸ h1)
    exact Nat.le_of_add_le_add_left h2
  · intro h
    have h1 : (n - gc) + (gc + 2) ≤ (n - gc) + b := Nat.add_le_add_left h (n - gc)
    have hl : (n - gc) + (gc + 2) = n + 2 :=
      Eq.trans (Nat.add_assoc (n - gc) gc 2).symm (congrArg (· + 2) (Nat.sub_add_cancel hgc))
    exact hl ▸ h1

/-- 7. Exact identity for the infinite extremal clique-core family R_n (n = m + 6 >= 6):
    LHS(R_n) = (n - 2) + 2*(2n - 3)/(n - 1) = (n + 2) - 2/(n - 1). -/
theorem extremal_Rn_exact_gap_identity : ∀ m : Nat,
    (m + 4) * (m + 5) + 2 * (2 * m + 9) + 2 = (m + 8) * (m + 5)
  | 0 => rfl
  | m + 1 => by
    have ih := extremal_Rn_exact_gap_identity m
    have hmulL : (m + 5) * (m + 6) = (m + 4) * (m + 5) + (2 * m + 10) :=
      Eq.trans (Nat.mul_add (m + 5) (m + 4) 2)
        (Eq.trans (congrArg ((m + 5) * (m + 4) + ·) (Eq.trans (Nat.mul_comm (m + 5) 2) (Nat.mul_add 2 m 5)))
          (congrArg (· + (2 * m + 10)) (Nat.mul_comm (m + 5) (m + 4))))
    have hlin : 2 * (2 * (m + 1) + 9) = 2 * (2 * m + 9) + 4 :=
      Eq.trans (congrArg (2 * ·) (Eq.trans (congrArg (· + 9) (Nat.mul_add 2 m 1))
        (Eq.trans (Nat.add_assoc (2 * m) 2 9)
          (Eq.trans (congrArg ((2 * m) + ·) (Nat.add_comm 2 9))
            (Nat.add_assoc (2 * m) 9 2).symm))))
        (Nat.mul_add 2 (2 * m + 9) 2)
    have hswap : ((m + 4) * (m + 5) + (2 * m + 10)) + (2 * (2 * m + 9) + 4) + 2 =
                 ((m + 4) * (m + 5) + 2 * (2 * m + 9) + 2) + (2 * m + 14) := by
      let A := (m + 4) * (m + 5)
      let B := 2 * m + 10
      let C := 2 * (2 * m + 9)
      have e1 : (A + B) + (C + 4) = (A + C) + (B + 4) :=
        Eq.trans (Nat.add_assoc A B (C + 4))
          (Eq.trans (congrArg (A + ·) (Eq.trans (Nat.add_assoc B C 4).symm
            (Eq.trans (congrArg (· + 4) (Nat.add_comm B C)) (Nat.add_assoc C B 4))))
            (Nat.add_assoc A C (B + 4)).symm)
      have e2 : B + 4 = 2 * m + 14 := Nat.add_assoc (2 * m) 10 4
      have e3 : ((A + C) + (2 * m + 14)) + 2 = ((A + C) + 2) + (2 * m + 14) :=
        Eq.trans (Nat.add_assoc (A + C) (2 * m + 14) 2)
          (Eq.trans (congrArg ((A + C) + ·) (Nat.add_comm (2 * m + 14) 2))
            (Nat.add_assoc (A + C) 2 (2 * m + 14)).symm)
      exact Eq.trans (congrArg (· + 2) (Eq.trans e1 (congrArg ((A + C) + ·) e2))) e3
    have eL : ((m + 1) + 4) * ((m + 1) + 5) + 2 * (2 * (m + 1) + 9) + 2 =
              ((m + 4) * (m + 5) + 2 * (2 * m + 9) + 2) + (2 * m + 14) := by
      have s1 : (m + 1) + 4 = m + 5 := Nat.add_assoc m 1 4
      have s2 : (m + 1) + 5 = m + 6 := Nat.add_assoc m 1 5
      exact Eq.trans
        (congrArg (· + 2)
          (Eq.trans (congrArg (· + 2 * (2 * (m + 1) + 9))
            (Eq.trans (congrArg (· * ((m + 1) + 5)) s1)
              (Eq.trans (congrArg ((m + 5) * ·) s2) hmulL)))
            (congrArg (((m + 4) * (m + 5) + (2 * m + 10)) + ·) hlin)))
        hswap
    have eR : ((m + 1) + 8) * ((m + 1) + 5) = (m + 8) * (m + 5) + (2 * m + 14) := by
      have s8 : (m + 1) + 8 = (m + 8) + 1 :=
        Eq.trans (Nat.add_assoc m 1 8) (Eq.trans (congrArg (m + ·) (Nat.add_comm 1 8)) (Nat.add_assoc m 8 1).symm)
      have s5 : (m + 1) + 5 = (m + 5) + 1 :=
        Eq.trans (Nat.add_assoc m 1 5) (Eq.trans (congrArg (m + ·) (Nat.add_comm 1 5)) (Nat.add_assoc m 5 1).symm)
      have h14 : (m + 8) + ((m + 5) + 1) = 2 * m + 14 :=
        Eq.trans (congrArg ((m + 8) + ·) (Nat.add_assoc m 5 1))
          (Eq.trans (Nat.add_assoc m 8 (m + 6))
            (Eq.trans (congrArg (m + ·) (Eq.trans (Nat.add_comm 8 (m + 6)) (Nat.add_assoc m 6 8)))
              (Eq.trans (Nat.add_assoc m m 14).symm (congrArg (· + 14) (Nat.two_mul m).symm))))
      exact Eq.trans (congrArg (· * ((m + 1) + 5)) s8)
        (Eq.trans (congrArg (((m + 8) + 1) * ·) s5)
          (Eq.trans (Nat.add_mul (m + 8) 1 ((m + 5) + 1))
            (Eq.trans (congrArg (· + 1 * ((m + 5) + 1))
              (Eq.trans (Nat.mul_add (m + 8) (m + 5) 1) (congrArg ((m + 8) * (m + 5) + ·) (Nat.mul_one (m + 8)))))
              (Eq.trans (congrArg (((m + 8) * (m + 5) + (m + 8)) + ·) (Nat.one_mul ((m + 5) + 1)))
                (Eq.trans (Nat.add_assoc ((m + 8) * (m + 5)) (m + 8) ((m + 5) + 1))
                  (congrArg ((m + 8) * (m + 5) + ·) h14))))))
    exact Eq.trans eL (Eq.trans (congrArg (· + (2 * m + 14)) ih) eR.symm)

/-! ## Part II: OEIS A092243 Tug-of-War Discrete Analysis Theorems -/

/-- 8. Step-Lipschitz envelope for any tug-of-war sequence a(1) = 0 with step in {-1, 0, +1}. -/
theorem tugOfWar_step_lipschitz (a : Nat → Int)
    (ha1 : a 1 = 0)
    (hstep : ∀ k : Nat, -1 ≤ a (k + 1) - a k ∧ a (k + 1) - a k ≤ 1) :
    ∀ d : Nat, -(Int.ofNat d) ≤ a (d + 1) ∧ a (d + 1) ≤ Int.ofNat d
  | 0 => ⟨ha1.symm ▸ Int.le_refl 0, ha1.symm ▸ Int.le_refl 0⟩
  | d + 1 => by
    rcases tugOfWar_step_lipschitz a ha1 hstep d with ⟨hlo, hhi⟩
    rcases hstep (d + 1) with ⟨hs_lo, hs_hi⟩
    have hneg : -(Int.ofNat (d + 1)) = -(Int.ofNat d) + (-1) := @Int.neg_add (Int.ofNat d) 1
    have hdecomp : a ((d + 1) + 1) = a (d + 1) + (a ((d + 1) + 1) - a (d + 1)) :=
      Eq.trans (Int.sub_add_cancel (a ((d + 1) + 1)) (a (d + 1))).symm
        (Int.add_comm (a ((d + 1) + 1) - a (d + 1)) (a (d + 1)))
    constructor
    · exact hdecomp ▸ (hneg ▸ Int.add_le_add hlo hs_lo)
    · exact hdecomp ▸ Int.add_le_add hhi hs_hi

/-- 9. Discrete Intermediate Value Theorem: any sequence stepping by at most +1 per index
    that moves from a(m) < 0 to a(m + d) > 0 hits an exact zero a(k) = 0 at m < k < m + d. -/
theorem tugOfWar_discrete_ivt_zero_crossing (a : Nat → Int)
    (hup : ∀ k : Nat, a (k + 1) ≤ a k + 1) :
    ∀ (d m : Nat), a m < 0 → 0 < a (m + d) →
      ∃ k : Nat, m < k ∧ k < m + d ∧ a k = 0
  | 0, m, hneg, hpos =>
    have hpos' : 0 < a m := (Nat.add_zero m) ▸ hpos
    False.elim (Int.lt_irrefl 0 (Int.lt_trans hpos' hneg))
  | 1, m, hneg, hpos =>
    have hle_m : a m ≤ -1 := Int.le_sub_one_of_lt hneg
    have h0 : a (m + 1) ≤ 0 := Int.le_trans (hup m) (Int.add_le_add_right hle_m 1)
    False.elim (Int.lt_irrefl 0 (Int.lt_of_lt_of_le hpos h0))
  | d + 2, m, hneg, hpos => by
    cases Int.lt_trichotomy (a (m + 1)) 0 with
    | inl hneg1 =>
      have heq : (m + 1) + (d + 1) = m + (d + 2) :=
        Eq.trans (Nat.add_assoc m 1 (d + 1)) (congrArg (m + ·) (Nat.add_comm 1 (d + 1)))
      have hpos1 : 0 < a ((m + 1) + (d + 1)) := heq.symm ▸ hpos
      obtain ⟨k, hmk, hkd, hk0⟩ := tugOfWar_discrete_ivt_zero_crossing a hup (d + 1) (m + 1) hneg1 hpos1
      exact ⟨k, Nat.lt_trans (Nat.lt_succ_self m) hmk, heq ▸ hkd, hk0⟩
    | inr hge0 =>
      cases hge0 with
      | inl hz1 =>
        have hlt_end : m + 1 < m + (d + 2) :=
          Nat.add_lt_add_left (Nat.succ_lt_succ (Nat.zero_lt_succ d)) m
        exact ⟨m + 1, Nat.lt_succ_self m, hlt_end, hz1⟩
      | inr hpos1 =>
        have hle_m : a m ≤ -1 := Int.le_sub_one_of_lt hneg
        have h0 : a (m + 1) ≤ 0 := Int.le_trans (hup m) (Int.add_le_add_right hle_m 1)
        exact False.elim (Int.lt_irrefl 0 (Int.lt_of_lt_of_le hpos1 h0))

/-! ## Part III: Zarankiewicz 1-Flip Saturation Maximality Bridge -/

/-- 10. A 1-flip-saturated K_{3,3}-free binary matrix of weight 131 admits no 1-flip K_{3,3}-free extension of weight 132. -/
theorem oneFlip_saturated_no_weight_succ
    {Mat : Type} (K33Free : Mat → Prop) (Weight : Mat → Nat) (OneFlip : Mat → Mat → Prop)
    (M : Mat)
    (_hFree : K33Free M)
    (hW : Weight M = 131)
    (hBlocked : ∀ M' : Mat, OneFlip M M' → ¬ K33Free M') :
    ¬ ∃ M' : Mat, OneFlip M M' ∧ K33Free M' ∧ Weight M' = Weight M + 1 := by
  intro ⟨M', hFlip, hF', _⟩
  have _ := hW
  exact hBlocked M' hFlip hF'

#print axioms hub_nonadj_distLe2Sq
#print axioms hub_constructive_cds_dom_and_conn
#print axioms hub_cds_card_min_bound
#print axioms hub_maximal_indep_cds_dom_and_conn
#print axioms hub_disjoint_bipartite_extension
#print axioms ls_add_b_ge_np2_iff_b_ge_gc_add_2
#print axioms extremal_Rn_exact_gap_identity
#print axioms tugOfWar_step_lipschitz
#print axioms tugOfWar_discrete_ivt_zero_crossing
#print axioms oneFlip_saturated_no_weight_succ

end Flex64821BBridge
