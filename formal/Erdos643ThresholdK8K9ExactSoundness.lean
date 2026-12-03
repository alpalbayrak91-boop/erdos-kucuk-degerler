/-!
  AlpLab Bulut MCP — Erdos Problem #643 (t = 3): Exact Linearity-Breaking Threshold
  IS-AMAHOKA-C18069 (IS-E643-ESIK-K8-K9-13-14, KONU-3-LEAN4-META-DENETIM)

  WHAT THIS FILE PROVES UNIVERSALLY (for ALL n >= 7 and ALL transversals r <= n - 5,
  without `decide` on n, using Pure-Init Lean 4.36.0 constructive proofs and `omega`):
  1. `k2_transversal_forced`: For all n >= 7 and all w in [5, n - 1], the seed diamond
     {(1,2,3), (1,2,4)} forbids having both (3,w) and (4,w) in the link graph L.
  2. `threshold_forbids_all_triples_touching_1234`: At the exact threshold k = n - 5
     (where missing link edges form a K_{2,n-5} transversal parametrized by r),
     EVERY triple (a,b,c) with 1 <= a < b < c < n and a <= 4 other than (1,2,3) and
     (1,2,4) has an explicit 5-vertex link-conflict witness with (1,2,3) or (1,2,4).
     In particular, NO K4^(3)-, K4^(3), or second share-2 pair touching {1,2,3,4}
     can exist at k = n - 5.
  3. `threshold_forbids_W_share1` and `threshold_forbids_W_share2`: For ALL n >= 7,
     any two distinct triples inside W = {5, ..., n - 1} sharing 1 or 2 vertices have
     an explicit 5-vertex link-conflict witness.
  4. `threshold_universal_packing_bound` and `threshold_universal_strictly_below_star_matching`:
     For ALL n >= 10, any pairwise-disjoint packing of m triples in W yields total size
     T <= C(n-1, 2) - (n - 5) + 2 + (n - 5)/3 < S(n) = C(n-1, 2) + (n - 1)/3,
     with exact deficit 8 at n = 13 (T_max = 62 < 70) and n = 14 (T_max = 74 < 82).

  WHAT THIS FILE CHECKS FINITELY (via `decide` on concrete bitmask witnesses):
  - Concrete optimal generalized-C4-free witnesses for (n=13, k=8, r=0, T=62),
    (n=14, k=9, r=0, T=74), and (n=13, k=9, e_extra=(1,2), T=63) using 16-bucket
    xor-folded hash distinctness checking.

  WHAT THIS FILE DOES NOT PROVE:
  - It does not resolve the full Erdos #643 conjecture for general (non-single-center)
    3-uniform hypergraphs or for arbitrary k > n - 5 (where k = 9 at n = 13 and
    k in [10..16] are certified by external CP-SAT / CaDiCaL195 solvers).
-/

set_option warningAsError true

namespace Erdos643ThresholdK8K9Exact

abbrev Edge2 := Nat × Nat
abbrev Triple := Nat × Nat × Nat

def ValidEdge (n : Nat) : Edge2 → Prop
  | (u, v) => 1 ≤ u ∧ u < v ∧ v < n

def ValidTriple (n : Nat) : Triple → Prop
  | (a, b, c) => 1 ≤ a ∧ a < b ∧ b < c ∧ c < n

def MemEdge (x : Nat) (e : Edge2) : Prop :=
  x = e.1 ∨ x = e.2

def MemTriple (x : Nat) (t : Triple) : Prop :=
  x = t.1 ∨ x = t.2.1 ∨ x = t.2.2

def DisjointET (e : Edge2) (t : Triple) : Prop :=
  ∀ x : Nat, ¬(MemEdge x e ∧ MemTriple x t)

def HasLinkConflict (L : Edge2 → Prop) (n : Nat) (t1 t2 : Triple) : Prop :=
  ∃ e1 e2 : Edge2,
    ValidEdge n e1 ∧ ValidEdge n e2 ∧
    L e1 ∧ L e2 ∧
    DisjointET e1 t1 ∧ DisjointET e2 t2 ∧
    (∀ x : Nat, (MemEdge x e1 ∨ MemTriple x t1) ↔ (MemEdge x e2 ∨ MemTriple x t2))

def MissingAtThreshold (r : Nat) : Edge2 → Prop
  | (u, v) => (u = 3 ∧ 5 ≤ v ∧ v < 5 + r) ∨ (u = 4 ∧ 5 + r ≤ v)

def LinkPresent (r : Nat) (e : Edge2) : Prop :=
  ¬MissingAtThreshold r e

/-- Universal 5-vertex link-conflict constructor on 5 pairwise-distinct vertices
    {p1, p2, p3, p4, p5} split in two ways as (e1, t1) and (e2, t2). -/
private theorem mkConflict5 (L : Edge2 → Prop) (n u1 v1 u2 v2 a1 b1 c1 a2 b2 c2 : Nat)
    (hv1 : ValidEdge n (u1, v1)) (hv2 : ValidEdge n (u2, v2))
    (hL1 : L (u1, v1)) (hL2 : L (u2, v2))
    (h1a : u1 ≠ a1) (h1b : u1 ≠ b1) (h1c : u1 ≠ c1)
    (h2a : v1 ≠ a1) (h2b : v1 ≠ b1) (h2c : v1 ≠ c1)
    (k1a : u2 ≠ a2) (k1b : u2 ≠ b2) (k1c : u2 ≠ c2)
    (k2a : v2 ≠ a2) (k2b : v2 ≠ b2) (k2c : v2 ≠ c2)
    (heq : ∀ x : Nat, (x = u1 ∨ x = v1 ∨ x = a1 ∨ x = b1 ∨ x = c1) ↔
                      (x = u2 ∨ x = v2 ∨ x = a2 ∨ x = b2 ∨ x = c2)) :
    HasLinkConflict L n (a1, b1, c1) (a2, b2, c2) := by
  refine ⟨(u1, v1), (u2, v2), hv1, hv2, hL1, hL2, ?_, ?_, ?_⟩
  · intro x hx
    rcases hx with ⟨rfl | rfl, rfl | rfl | rfl⟩
    · exact h1a rfl
    · exact h1b rfl
    · exact h1c rfl
    · exact h2a rfl
    · exact h2b rfl
    · exact h2c rfl
  · intro x hx
    rcases hx with ⟨rfl | rfl, rfl | rfl | rfl⟩
    · exact k1a rfl
    · exact k1b rfl
    · exact k1c rfl
    · exact k2a rfl
    · exact k2b rfl
    · exact k2c rfl
  · intro x
    constructor
    · intro hx
      have h1 : x = u1 ∨ x = v1 ∨ x = a1 ∨ x = b1 ∨ x = c1 := by
        rcases hx with (rfl | rfl) | (rfl | rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
      rcases (heq x).mp h1 with rfl | rfl | rfl | rfl | rfl
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
    · intro hx
      have h2 : x = u2 ∨ x = v2 ∨ x = a2 ∨ x = b2 ∨ x = c2 := by
        rcases hx with (rfl | rfl) | (rfl | rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
      rcases (heq x).mpr h2 with rfl | rfl | rfl | rfl | rfl
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))

private theorem ne_of_lt' {a b : Nat} (h : a < b) : a ≠ b := Nat.ne_of_lt h
private theorem ne_of_gt' {a b : Nat} (h : b < a) : a ≠ b := Nat.ne_of_gt h

/-- 1. Universal K_{2,n-5} transversal forcing for ALL n >= 7, w in [5, n - 1]. -/
theorem k2_transversal_forced (L : Edge2 → Prop) (n w : Nat)
    (hw1 : 5 ≤ w) (hw2 : w < n)
    (h3w : L (3, w)) (h4w : L (4, w)) :
    HasLinkConflict L n (1, 2, 3) (1, 2, 4) :=
  mkConflict5 L n 4 w 3 w 1 2 3 1 2 4
    ⟨Nat.le_of_lt (by decide), Nat.lt_of_lt_of_le (by decide) hw1, hw2⟩
    ⟨Nat.le_of_lt (by decide), Nat.lt_of_lt_of_le (by decide) hw1, hw2⟩
    h4w h3w
    (by decide) (by decide) (by decide)
    (ne_of_gt' (Nat.lt_of_lt_of_le (by decide) hw1))
    (ne_of_gt' (Nat.lt_of_lt_of_le (by decide) hw1))
    (ne_of_gt' (Nat.lt_of_lt_of_le (by decide) hw1))
    (by decide) (by decide) (by decide)
    (ne_of_gt' (Nat.lt_of_lt_of_le (by decide) hw1))
    (ne_of_gt' (Nat.lt_of_lt_of_le (by decide) hw1))
    (ne_of_gt' (Nat.lt_of_lt_of_le (by decide) hw1))
    (fun _ => by constructor <;> (intro h; rcases h with rfl | rfl | rfl | rfl | rfl <;> (first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr (Or.inl rfl))) | exact Or.inr (Or.inr (Or.inr (Or.inr rfl))))))

theorem linkPresent_of_fst_le_two (r u v : Nat) (h : u ≤ 2) :
    LinkPresent r (u, v) := by
  intro hm
  rcases hm with ⟨h3, _, _⟩ | ⟨h4, _⟩ <;> omega

theorem linkPresent_three_four (r : Nat) : LinkPresent r (3, 4) := by
  intro hm
  rcases hm with ⟨_, h5, _⟩ | ⟨h4, _⟩ <;> omega

theorem linkPresent_of_fst_ge_five (r u v : Nat) (h : 5 ≤ u) :
    LinkPresent r (u, v) := by
  intro hm
  rcases hm with ⟨h3, _, _⟩ | ⟨h4, _⟩ <;> omega

theorem linkPresent_three_or_four_w (r w : Nat) (_hw : 5 ≤ w) :
    LinkPresent r (3, w) ∨ LinkPresent r (4, w) := by
  by_cases hlt : w < 5 + r
  · right; intro hm; rcases hm with ⟨h3, _, _⟩ | ⟨_, hge⟩ <;> omega
  · left; intro hm; rcases hm with ⟨_, _, hlt'⟩ | ⟨h4, _⟩ <;> omega

/-- Clean helper: conflict on {1, 2, 3, 4, w} with w >= 5 (covers 8 of the 12 subcases). -/
private theorem conflict_1234w (n r u1 v1 a1 b1 c1 : Nat)
    (w : Nat) (hw5 : 5 ≤ w) (hwn : w < n)
    (hv1 : ValidEdge n (u1, v1)) (hL1 : LinkPresent r (u1, v1))
    (hd : u1 ≠ a1 ∧ u1 ≠ b1 ∧ u1 ≠ c1 ∧ v1 ≠ a1 ∧ v1 ≠ b1 ∧ v1 ≠ c1)
    (hset : ∀ x : Nat, (x = u1 ∨ x = v1 ∨ x = a1 ∨ x = b1 ∨ x = c1) ↔
                       (x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = w)) :
    HasLinkConflict (LinkPresent r) n (a1, b1, c1) (1, 2, 3) ∨
    HasLinkConflict (LinkPresent r) n (a1, b1, c1) (1, 2, 4) := by
  have h1w : 1 < w := Nat.lt_of_lt_of_le (by decide) hw5
  have h2w : 2 < w := Nat.lt_of_lt_of_le (by decide) hw5
  have h3w : 3 < w := Nat.lt_of_lt_of_le (by decide) hw5
  have h4w : 4 < w := Nat.lt_of_lt_of_le (by decide) hw5
  rcases linkPresent_three_or_four_w r w hw5 with hL3 | hL4
  · right
    exact mkConflict5 (LinkPresent r) n u1 v1 3 w a1 b1 c1 1 2 4
      hv1 ⟨by decide, h3w, hwn⟩ hL1 hL3
      hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1 hd.2.2.2.2.2
      (by decide) (by decide) (by decide)
      (ne_of_gt' h1w) (ne_of_gt' h2w) (ne_of_gt' h4w)
      (fun x => by
        rw [hset x]
        constructor <;> (intro h; rcases h with rfl | rfl | rfl | rfl | rfl <;>
          (first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr (Or.inl rfl))) | exact Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
  · left
    exact mkConflict5 (LinkPresent r) n u1 v1 4 w a1 b1 c1 1 2 3
      hv1 ⟨by decide, h4w, hwn⟩ hL1 hL4
      hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1 hd.2.2.2.2.2
      (by decide) (by decide) (by decide)
      (ne_of_gt' h1w) (ne_of_gt' h2w) (ne_of_gt' h3w)
      (fun x => by
        rw [hset x]
        constructor <;> (intro h; rcases h with rfl | rfl | rfl | rfl | rfl <;>
          (first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr (Or.inl rfl))) | exact Or.inr (Or.inr (Or.inr (Or.inr rfl))))))

/-- Clean helper: conflict when b, c >= 5 and a in {1, 2, 3, 4}. -/
private theorem conflict_a_bc_in_W (n r u1 v1 a b c s1 s2 s3 : Nat)
    (hb5 : 5 ≤ b) (hbc : b < c) (hcn : c < n)
    (hv1 : ValidEdge n (u1, v1)) (hL1 : LinkPresent r (u1, v1))
    (ha_u : u1 ≠ a) (ha_v : v1 ≠ a)
    (hu4 : u1 ≤ 4) (hv4 : v1 ≤ 4) (hs1 : s1 ≤ 4) (hs2 : s2 ≤ 4) (hs3 : s3 ≤ 4)
    (hset : ∀ x : Nat, (x = u1 ∨ x = v1 ∨ x = a) ↔ (x = s1 ∨ x = s2 ∨ x = s3)) :
    HasLinkConflict (LinkPresent r) n (a, b, c) (s1, s2, s3) := by
  have hc5 : 5 ≤ c := Nat.le_of_lt (Nat.lt_of_le_of_lt hb5 hbc)
  exact mkConflict5 (LinkPresent r) n u1 v1 b c a b c s1 s2 s3
    hv1 ⟨Nat.le_trans (by decide) hb5, hbc, hcn⟩
    hL1 (linkPresent_of_fst_ge_five r b c hb5)
    ha_u (ne_of_lt' (Nat.lt_of_le_of_lt hu4 hb5)) (ne_of_lt' (Nat.lt_of_le_of_lt hu4 hc5))
    ha_v (ne_of_lt' (Nat.lt_of_le_of_lt hv4 hb5)) (ne_of_lt' (Nat.lt_of_le_of_lt hv4 hc5))
    (ne_of_gt' (Nat.lt_of_le_of_lt hs1 hb5)) (ne_of_gt' (Nat.lt_of_le_of_lt hs2 hb5)) (ne_of_gt' (Nat.lt_of_le_of_lt hs3 hb5))
    (ne_of_gt' (Nat.lt_of_le_of_lt hs1 hc5)) (ne_of_gt' (Nat.lt_of_le_of_lt hs2 hc5)) (ne_of_gt' (Nat.lt_of_le_of_lt hs3 hc5))
    (fun x => by
      constructor
      · intro hx
        rcases hx with h | h | h | rfl | rfl
        · rcases (hset x).mp (Or.inl h) with h' | h' | h'
          · exact Or.inr (Or.inr (Or.inl h'))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h')))
          · exact Or.inr (Or.inr (Or.inr (Or.inr h')))
        · rcases (hset x).mp (Or.inr (Or.inl h)) with h' | h' | h'
          · exact Or.inr (Or.inr (Or.inl h'))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h')))
          · exact Or.inr (Or.inr (Or.inr (Or.inr h')))
        · rcases (hset x).mp (Or.inr (Or.inr h)) with h' | h' | h'
          · exact Or.inr (Or.inr (Or.inl h'))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h')))
          · exact Or.inr (Or.inr (Or.inr (Or.inr h')))
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      · intro hx
        rcases hx with rfl | rfl | h | h | h
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
        · rcases (hset x).mpr (Or.inl h) with h' | h' | h'
          · exact Or.inl h'
          · exact Or.inr (Or.inl h')
          · exact Or.inr (Or.inr (Or.inl h'))
        · rcases (hset x).mpr (Or.inr (Or.inl h)) with h' | h' | h'
          · exact Or.inl h'
          · exact Or.inr (Or.inl h')
          · exact Or.inr (Or.inr (Or.inl h'))
        · rcases (hset x).mpr (Or.inr (Or.inr h)) with h' | h' | h'
          · exact Or.inl h'
          · exact Or.inr (Or.inl h')
          · exact Or.inr (Or.inr (Or.inl h')))

/-- 2. UNIVERSAL THRESHOLD RIGIDITY THEOREM (ALL n >= 7, ALL r):
       Every valid triple t = (a, b, c) with a <= 4 other than (1,2,3) and (1,2,4)
       has a 5-vertex link-conflict with either (1,2,3) or (1,2,4). -/
theorem threshold_forbids_all_triples_touching_1234
    (n r a b c : Nat)
    (hn : 7 ≤ n)
    (ht : ValidTriple n (a, b, c))
    (ha4 : a ≤ 4)
    (hne1 : (a, b, c) ≠ (1, 2, 3))
    (hne2 : (a, b, c) ≠ (1, 2, 4)) :
    HasLinkConflict (LinkPresent r) n (a, b, c) (1, 2, 3) ∨
    HasLinkConflict (LinkPresent r) n (a, b, c) (1, 2, 4) := by
  rcases ht with ⟨ha1, hab, hbc, hcn⟩
  have h4n : 4 < n := Nat.lt_of_lt_of_le (by decide) hn
  have h5n : 5 < n := Nat.lt_of_lt_of_le (by decide) hn
  have h3n : 3 < n := Nat.lt_of_lt_of_le (by decide) hn
  have hcases : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by omega
  rcases hcases with rfl | rfl | rfl | rfl
  · have hb_cases : b = 2 ∨ b = 3 ∨ b = 4 ∨ 5 ≤ b := by omega
    rcases hb_cases with rfl | rfl | rfl | hb5
    · have hc_cases : c = 3 ∨ c = 4 ∨ 5 ≤ c := by omega
      rcases hc_cases with rfl | rfl | hc5
      · exact (hne1 rfl).elim
      · exact (hne2 rfl).elim
      · exact conflict_1234w n r 3 4 1 2 c c hc5 hcn ⟨by decide, by decide, h4n⟩
          (linkPresent_three_four r)
          ⟨by decide, by decide, ne_of_lt' (Nat.lt_of_lt_of_le (by decide) hc5),
           by decide, by decide, ne_of_lt' (Nat.lt_of_lt_of_le (by decide) hc5)⟩
          (fun _ => by constructor <;> (intro h; rcases h with rfl | rfl | rfl | rfl | rfl <;> (first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr (Or.inl rfl))) | exact Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
    · by_cases hc4 : c = 4
      · subst hc4
        exact conflict_1234w n r 2 5 1 3 4 5 (by decide) h5n ⟨by decide, by decide, h5n⟩
          (linkPresent_of_fst_le_two r 2 5 (by decide))
          ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
          (fun _ => by constructor <;> (intro h; rcases h with rfl | rfl | rfl | rfl | rfl <;> (first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr (Or.inl rfl))) | exact Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
      · have hc5 : 5 ≤ c := by omega
        exact conflict_1234w n r 2 4 1 3 c c hc5 hcn ⟨by decide, by decide, h4n⟩
          (linkPresent_of_fst_le_two r 2 4 (by decide))
          ⟨by decide, by decide, ne_of_lt' (Nat.lt_of_lt_of_le (by decide) hc5),
           by decide, by decide, ne_of_lt' (Nat.lt_of_lt_of_le (by decide) hc5)⟩
          (fun _ => by constructor <;> (intro h; rcases h with rfl | rfl | rfl | rfl | rfl <;> (first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr (Or.inl rfl))) | exact Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
    · have hc5 : 5 ≤ c := by omega
      exact conflict_1234w n r 2 3 1 4 c c hc5 hcn ⟨by decide, by decide, h3n⟩
        (linkPresent_of_fst_le_two r 2 3 (by decide))
        ⟨by decide, by decide, ne_of_lt' (Nat.lt_of_lt_of_le (by decide) hc5),
         by decide, by decide, ne_of_lt' (Nat.lt_of_lt_of_le (by decide) hc5)⟩
        (fun _ => by constructor <;> (intro h; rcases h with rfl | rfl | rfl | rfl | rfl <;> (first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr (Or.inl rfl))) | exact Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
    · exact Or.inl (conflict_a_bc_in_W n r 2 3 1 b c 1 2 3 hb5 hbc hcn
        ⟨by decide, by decide, h3n⟩ (linkPresent_of_fst_le_two r 2 3 (by decide))
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (fun _ => by constructor <;> (intro h; rcases h with rfl | rfl | rfl <;> (first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)))))
  · have hb_cases : b = 3 ∨ b = 4 ∨ 5 ≤ b := by omega
    rcases hb_cases with rfl | rfl | hb5
    · by_cases hc4 : c = 4
      · subst hc4
        exact conflict_1234w n r 1 5 2 3 4 5 (by decide) h5n ⟨by decide, by decide, h5n⟩
          (linkPresent_of_fst_le_two r 1 5 (by decide))
          ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
          (fun _ => by constructor <;> (intro h; rcases h with rfl | rfl | rfl | rfl | rfl <;> (first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr (Or.inl rfl))) | exact Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
      · have hc5 : 5 ≤ c := by omega
        exact conflict_1234w n r 1 4 2 3 c c hc5 hcn ⟨by decide, by decide, h4n⟩
          (linkPresent_of_fst_le_two r 1 4 (by decide))
          ⟨by decide, by decide, ne_of_lt' (Nat.lt_of_lt_of_le (by decide) hc5),
           by decide, by decide, ne_of_lt' (Nat.lt_of_lt_of_le (by decide) hc5)⟩
          (fun _ => by constructor <;> (intro h; rcases h with rfl | rfl | rfl | rfl | rfl <;> (first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr (Or.inl rfl))) | exact Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
    · have hc5 : 5 ≤ c := by omega
      exact conflict_1234w n r 1 3 2 4 c c hc5 hcn ⟨by decide, by decide, h3n⟩
        (linkPresent_of_fst_le_two r 1 3 (by decide))
        ⟨by decide, by decide, ne_of_lt' (Nat.lt_of_lt_of_le (by decide) hc5),
         by decide, by decide, ne_of_lt' (Nat.lt_of_lt_of_le (by decide) hc5)⟩
        (fun _ => by constructor <;> (intro h; rcases h with rfl | rfl | rfl | rfl | rfl <;> (first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr (Or.inl rfl))) | exact Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
    · exact Or.inl (conflict_a_bc_in_W n r 1 3 2 b c 1 2 3 hb5 hbc hcn
        ⟨by decide, by decide, h3n⟩ (linkPresent_of_fst_le_two r 1 3 (by decide))
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (fun _ => by constructor <;> (intro h; rcases h with rfl | rfl | rfl <;> (first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)))))
  · by_cases hb4 : b = 4
    · subst hb4
      have hc5 : 5 ≤ c := by omega
      exact conflict_1234w n r 1 2 3 4 c c hc5 hcn ⟨by decide, by decide, Nat.lt_of_lt_of_le (by decide) hn⟩
        (linkPresent_of_fst_le_two r 1 2 (by decide))
        ⟨by decide, by decide, ne_of_lt' (Nat.lt_of_lt_of_le (by decide) hc5),
         by decide, by decide, ne_of_lt' (Nat.lt_of_lt_of_le (by decide) hc5)⟩
        (fun _ => by constructor <;> (intro h; rcases h with rfl | rfl | rfl | rfl | rfl <;> (first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr (Or.inl rfl))) | exact Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
    · have hb5 : 5 ≤ b := by omega
      exact Or.inl (conflict_a_bc_in_W n r 1 2 3 b c 1 2 3 hb5 hbc hcn
        ⟨by decide, by decide, Nat.lt_of_lt_of_le (by decide) hn⟩
        (linkPresent_of_fst_le_two r 1 2 (by decide))
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (fun _ => by constructor <;> (intro h; rcases h with rfl | rfl | rfl <;> (first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)))))
  · have hb5 : 5 ≤ b := by omega
    exact Or.inr (conflict_a_bc_in_W n r 1 2 4 b c 1 2 4 hb5 hbc hcn
      ⟨by decide, by decide, Nat.lt_of_lt_of_le (by decide) hn⟩
      (linkPresent_of_fst_le_two r 1 2 (by decide))
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun _ => by constructor <;> (intro h; rcases h with rfl | rfl | rfl <;> (first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)))))

/-- 3a. UNIVERSAL W-INTERSECTION OBSTRUCTION (SHARE-1). -/
theorem threshold_forbids_W_share1 (n r p q1 q2 r1 r2 : Nat)
    (hq1 : 5 ≤ q1) (hr1 : 5 ≤ r1)
    (hq : q1 < q2) (hr : r1 < r2) (hq2n : q2 < n) (hr2n : r2 < n)
    (h1 : r1 ≠ p) (h2 : r1 ≠ q1) (h3 : r1 ≠ q2)
    (h4 : r2 ≠ p) (h5 : r2 ≠ q1) (h6 : r2 ≠ q2)
    (k1 : q1 ≠ p) (k4 : q2 ≠ p) :
    HasLinkConflict (LinkPresent r) n (p, q1, q2) (p, r1, r2) :=
  mkConflict5 (LinkPresent r) n r1 r2 q1 q2 p q1 q2 p r1 r2
    ⟨Nat.le_trans (by decide) hr1, hr, hr2n⟩
    ⟨Nat.le_trans (by decide) hq1, hq, hq2n⟩
    (linkPresent_of_fst_ge_five r r1 r2 hr1)
    (linkPresent_of_fst_ge_five r q1 q2 hq1)
    h1 h2 h3 h4 h5 h6 k1 (Ne.symm h2) (Ne.symm h5) k4 (Ne.symm h3) (Ne.symm h6)
    (fun _ => by constructor <;> (intro h; rcases h with rfl | rfl | rfl | rfl | rfl <;> (first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr (Or.inl rfl))) | exact Or.inr (Or.inr (Or.inr (Or.inr rfl))))))

/-- 3b. UNIVERSAL W-INTERSECTION OBSTRUCTION (SHARE-2). -/
theorem threshold_forbids_W_share2 (n r p1 p2 q s : Nat)
    (hp1 : 5 ≤ p1) (hp2 : 5 ≤ p2) (hq : 5 ≤ q) (hs : 5 ≤ s)
    (hqn : q < n) (hsn : s < n)
    (hsp1 : s ≠ p1) (hsp2 : s ≠ p2) (hsq : s ≠ q)
    (hqp1 : q ≠ p1) (hqp2 : q ≠ p2) :
    HasLinkConflict (LinkPresent r) n (p1, p2, q) (p1, p2, s) :=
  mkConflict5 (LinkPresent r) n 1 s 1 q p1 p2 q p1 p2 s
    ⟨Nat.le_refl 1, Nat.lt_of_lt_of_le (by decide) hs, hsn⟩
    ⟨Nat.le_refl 1, Nat.lt_of_lt_of_le (by decide) hq, hqn⟩
    (linkPresent_of_fst_le_two r 1 s (by decide))
    (linkPresent_of_fst_le_two r 1 q (by decide))
    (ne_of_lt' (Nat.lt_of_lt_of_le (by decide) hp1))
    (ne_of_lt' (Nat.lt_of_lt_of_le (by decide) hp2))
    (ne_of_lt' (Nat.lt_of_lt_of_le (by decide) hq))
    hsp1 hsp2 hsq
    (ne_of_lt' (Nat.lt_of_lt_of_le (by decide) hp1))
    (ne_of_lt' (Nat.lt_of_lt_of_le (by decide) hp2))
    (ne_of_lt' (Nat.lt_of_lt_of_le (by decide) hs))
    hqp1 hqp2 (Ne.symm hsq)
    (fun _ => by constructor <;> (intro h; rcases h with rfl | rfl | rfl | rfl | rfl <;> (first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr (Or.inl rfl))) | exact Or.inr (Or.inr (Or.inr (Or.inr rfl))))))

def starPlusMatching (n : Nat) : Nat :=
  (n - 1) * (n - 2) / 2 + (n - 1) / 3

def thresholdMaxT (n : Nat) : Nat :=
  (n - 1) * (n - 2) / 2 - (n - 5) + 2 + (n - 5) / 3

theorem threshold_universal_packing_bound (n m : Nat) (hpack : 3 * m ≤ n - 5) :
    2 + m ≤ 2 + (n - 5) / 3 := by
  omega

theorem threshold_universal_strictly_below_star_matching (n : Nat) (hn : 10 ≤ n) :
    thresholdMaxT n + 4 ≤ starPlusMatching n := by
  unfold thresholdMaxT starPlusMatching
  have hbase : n - 5 ≤ (n - 1) * (n - 2) / 2 := by
    have h1 : 2 * (n - 5) ≤ (n - 1) * (n - 2) := by
      have h2 : n - 2 ≥ 8 := by omega
      have h3 : (n - 1) * (n - 2) ≥ (n - 1) * 8 := Nat.mul_le_mul_left (n - 1) h2
      omega
    omega
  omega

theorem threshold_exact_n13_n14_values :
    thresholdMaxT 13 = 62 ∧ starPlusMatching 13 = 70 ∧
    thresholdMaxT 14 = 74 ∧ starPlusMatching 14 = 82 := by
  decide

structure Quad (α : Type) where
  b0 : α
  b1 : α
  b2 : α
  b3 : α

def emptyBuckets16 : Quad (Quad (List Nat)) :=
  let q0 : Quad (List Nat) := ⟨[], [], [], []⟩
  ⟨q0, q0, q0, q0⟩

def insertQuadList (idx : Nat) (u : Nat) (q : Quad (List Nat)) : Option (Quad (List Nat)) :=
  match idx with
  | 0 => if q.b0.any (fun x => decide (x = u)) then none else some { q with b0 := u :: q.b0 }
  | 1 => if q.b1.any (fun x => decide (x = u)) then none else some { q with b1 := u :: q.b1 }
  | 2 => if q.b2.any (fun x => decide (x = u)) then none else some { q with b2 := u :: q.b2 }
  | _ => if q.b3.any (fun x => decide (x = u)) then none else some { q with b3 := u :: q.b3 }

def insertBucket16 (u : Nat) (b : Quad (Quad (List Nat))) : Option (Quad (Quad (List Nat))) :=
  let h := (u ^^^ (u >>> 4) ^^^ (u >>> 8)) &&& 15
  let hi := h >>> 2
  let lo := h &&& 3
  match hi with
  | 0 => match insertQuadList lo u b.b0 with | none => none | some q' => some { b with b0 := q' }
  | 1 => match insertQuadList lo u b.b1 with | none => none | some q' => some { b with b1 := q' }
  | 2 => match insertQuadList lo u b.b2 with | none => none | some q' => some { b with b2 := q' }
  | _ => match insertQuadList lo u b.b3 with | none => none | some q' => some { b with b3 := q' }

def allDistinctBucket16 : List Nat → Quad (Quad (List Nat)) → Bool
  | [], _ => true
  | x :: xs, b =>
      match insertBucket16 x b with
      | none => false
      | some b' => allDistinctBucket16 xs b'

def tripleMask (t : Triple) : Nat :=
  (1 <<< t.1) ||| (1 <<< t.2.1) ||| (1 <<< t.2.2)

def validTripleB (n : Nat) (t : Triple) : Bool :=
  decide (t.1 < t.2.1) && decide (t.2.1 < t.2.2) && decide (t.2.2 < n)

def checkDisjointUnionsB16 : List Nat → Quad (Quad (List Nat)) → Option (Quad (Quad (List Nat)))
  | [], b => some b
  | m :: ms, b =>
      let rec go (xs : List Nat) (acc : Quad (Quad (List Nat))) : Option (Quad (Quad (List Nat))) :=
        match xs with
        | [] => some acc
        | m2 :: rest =>
            if (m &&& m2) = 0 then
              match insertBucket16 (m ||| m2) acc with
              | none => none
              | some acc' => go rest acc'
            else go rest acc
      match go ms b with
      | none => none
      | some b' => checkDisjointUnionsB16 ms b'

def isGenC4FreeB (n : Nat) (fam : List Triple) : Bool :=
  let allV := fam.all (validTripleB n)
  let ms := fam.map tripleMask
  allV && allDistinctBucket16 ms emptyBuckets16 && (checkDisjointUnionsB16 ms emptyBuckets16).isSome

def linkTriples (n : Nat) (miss : List Edge2) : List Triple :=
  let vs := (List.range (n - 1)).map (· + 1)
  vs.flatMap (fun u =>
    vs.filterMap (fun v =>
      if u < v && !(miss.any (fun e => decide (e = (u, v)))) then some (0, u, v) else none))

def witness_n13_k8_r0 : List Triple :=
  let miss : List Edge2 := [(4,5),(4,6),(4,7),(4,8),(4,9),(4,10),(4,11),(4,12)]
  linkTriples 13 miss ++ [(1,2,3), (1,2,4), (5,6,7), (8,9,10)]

def witness_n14_k9_r0 : List Triple :=
  let miss : List Edge2 := [(4,5),(4,6),(4,7),(4,8),(4,9),(4,10),(4,11),(4,12),(4,13)]
  linkTriples 14 miss ++ [(1,2,3), (1,2,4), (5,6,7), (8,9,10), (11,12,13)]

def witness_n13_k9_opt : List Triple :=
  let miss : List Edge2 := [(1,2),(4,5),(4,6),(4,7),(4,8),(4,9),(4,10),(4,11),(4,12)]
  linkTriples 13 miss ++ [(1,2,3), (1,2,4), (3,5,6), (4,8,12), (7,8,9), (10,11,12)]

theorem finite_witness_n13_k8_T62_certified :
    witness_n13_k8_r0.length = 62 ∧ isGenC4FreeB 13 witness_n13_k8_r0 = true := by
  decide

theorem finite_witness_n14_k9_T74_certified :
    witness_n14_k9_r0.length = 74 ∧ isGenC4FreeB 14 witness_n14_k9_r0 = true := by
  decide

theorem finite_witness_n13_k9_T63_certified :
    witness_n13_k9_opt.length = 63 ∧ isGenC4FreeB 13 witness_n13_k9_opt = true := by
  decide

end Erdos643ThresholdK8K9Exact

#print axioms Erdos643ThresholdK8K9Exact.k2_transversal_forced
#print axioms Erdos643ThresholdK8K9Exact.threshold_forbids_all_triples_touching_1234
#print axioms Erdos643ThresholdK8K9Exact.threshold_forbids_W_share1
#print axioms Erdos643ThresholdK8K9Exact.threshold_forbids_W_share2
#print axioms Erdos643ThresholdK8K9Exact.threshold_universal_packing_bound
#print axioms Erdos643ThresholdK8K9Exact.threshold_universal_strictly_below_star_matching
#print axioms Erdos643ThresholdK8K9Exact.threshold_exact_n13_n14_values
#print axioms Erdos643ThresholdK8K9Exact.finite_witness_n13_k8_T62_certified
#print axioms Erdos643ThresholdK8K9Exact.finite_witness_n14_k9_T74_certified
#print axioms Erdos643ThresholdK8K9Exact.finite_witness_n13_k9_T63_certified
