/-!
# Zero-Choice Pure-Init Formalization of Prime-Sum and Prime-Difference Hamiltonian Paths (G_n^{+-})

Author: Alp Albayrak (Independent researcher, Istanbul, Turkiye, ORCID: 0009-0008-9737-4477)
Package: FLEX-202612151216-25C38A (K4-OEIS-PRIME-SUM-DIFF-P22) | KONU-4-ONCU-ARGE-VITRIN

## Scope Disclosure (What This File Proves vs. External Enumeration)
Pure-Init Lean 4 (no imports, no sorry, no decide/native_decide, no Classical.choice,
no Quot.sound, clean under `-DwarningAsError=true` and external Rust kernel `nanoda_bin`):
1. `prime_sum_opposite_parity`: Universal bipartiteness of G_n^+ and G_n^{+-} for all a, b >= 1.
2. `adjPM_both_odd_primes_and_min_bounds` & `adjPM_symm`: Every edge {a, b} of G_n^{+-} is
   symmetric, flips vertex parity, has odd prime sum a + b >= 5, and odd prime difference
   absDiff a b >= 3 (in particular absDiff a b != 2 universally).
3. `pmWalk_endpoint_parity` & `no_odd_closed_pmWalk`: Universal walk parity law on G_n^{+-} and
   impossibility of odd-length closed walks (hence C(2k + 1) = 0 for all k).
4. `even_ham_walk_opposite_endpoints` & `odd_ham_walk_both_endpoints_odd`:
   - On even n = 2k (walk length 2k - 1), every alternating walk has opposite-parity endpoints
     (justifying the 1-to-1 O -> E orientation bijection in Middle-Edge Meet-in-the-Middle).
   - On odd n = 2k + 1 (walk length 2k, with k + 1 odd vertices and k even vertices), every
     walk visiting k + 1 odds and k evens starts and ends at odd vertices.
5. `even_vertex_two_distinct_neighbors_in_odd_simple_walk` &
   `even_deg2_forced_both_neighbors_in_odd_simple_walk`: On odd n = 2k + 1, every visited even
   vertex lies strictly in the interior with two distinct odd neighbors; hence any degree-2 even
   vertex e with N(e) subseteq {a, b} forces BOTH edges {a, e} and {e, b} into every Hamiltonian
   path (formally justifying the exact 3 - 34 - 27 chain contraction on G_35^{+-}).
6. Complete constructive explanation of the initial zero plateau a(2..9) = 0 (without decide):
   - `no_adjPM_G2` (n = 2 has no edges),
   - `vertex3_isolated_G7` (vertex 3 is isolated across G_3^{+-} .. G_7^{+-}),
   - `component_1467_closed_G8` & `pmWalk_trapped_in_1467_G8` (G_8^{+-} splits into disconnected
     components {1, 4, 6, 7} and {2, 3, 5, 8}),
   - `vertex6_unique_neighbor_G9` (even leaf 6 blocks G_9^{+-} via Theorem 7).
7. Constructive bottleneck certificates explaining the non-monotonic drops up to n = 36:
   - `vertex19_unique_neighbor_G21`: N_{G_21}(19) = {12} (C(20) = 0 and n = 19..21 dip),
   - `vertex31_only_12_or_28_G35`: N_{G_35}(31) subseteq {12, 28} (n = 31 dip: 488201863 -> 169941986),
   - `vertex34_only_3_or_27_G36`: N_{G_36}(34) subseteq {3, 27} (first even-index drop at n = 34:
     11944675193 -> 3307900056, odd forced-interior drop at n = 35: 3307900056 -> 2262109166).

What it does NOT prove inside Lean: exact finite Hamiltonian path counts P_undir(1..35) and cycle
counts C(2..34), which are independently verified across four clean-room algorithms and multiple
math engines in `tools/k4_prime_sum_diff_paths_carbon_coi0.py` and `tools/k4_prime_sum_diff_mitm_n35.cpp`.
-/

namespace AlpLab.Konu4PrimeSumDiffZeroChoice

/-- Structural parity predicate avoiding Nat.mod and omega/Classical.choice. -/
def isOdd : Nat → Bool
  | 0 => false
  | 1 => true
  | n + 2 => isOdd n

/-- Direct Boolean XOR avoiding BEq/Decidable synthesis. -/
def bxor : Bool → Bool → Bool
  | false, b => b
  | true, b => !b

/-- Structural symmetric absolute difference on Nat avoiding Decidable `if` choice. -/
def absDiff : Nat → Nat → Nat
  | 0, b => b
  | a + 1, 0 => a + 1
  | a + 1, b + 1 => absDiff a b

theorem absDiff_comm : ∀ a b : Nat, absDiff a b = absDiff b a
  | 0, 0 => rfl
  | 0, _ + 1 => rfl
  | _ + 1, 0 => rfl
  | a + 1, b + 1 => absDiff_comm a b

theorem bxor_false_right : ∀ b : Bool, bxor b false = b
  | false => rfl
  | true => rfl

theorem bxor_true_right : ∀ b : Bool, bxor b true = !b
  | false => rfl
  | true => rfl

theorem bxor_not_left : ∀ a b : Bool, bxor (!a) b = !(bxor a b)
  | false, false => rfl
  | false, true => rfl
  | true, false => rfl
  | true, true => rfl

theorem bxor_not_right : ∀ a b : Bool, bxor a (!b) = !(bxor a b)
  | false, false => rfl
  | false, true => rfl
  | true, false => rfl
  | true, true => rfl

theorem not_not_bool : ∀ b : Bool, (!!b) = b
  | false => rfl
  | true => rfl

theorem bxor_eq_true_to_not : ∀ a b : Bool, bxor a b = true → b = !a
  | false, true, _ => rfl
  | true, false, _ => rfl
  | false, false, h => Bool.noConfusion h
  | true, true, h => Bool.noConfusion h

theorem isOdd_succ : ∀ n : Nat, isOdd (n + 1) = !(isOdd n)
  | 0 => rfl
  | 1 => rfl
  | n + 2 => isOdd_succ n

theorem isOdd_add : ∀ a b : Nat, isOdd (a + b) = bxor (isOdd a) (isOdd b)
  | a, 0 => (bxor_false_right (isOdd a)).symm
  | a, b + 1 =>
    Eq.trans (congrArg isOdd (Nat.add_succ a b))
      (Eq.trans (isOdd_succ (a + b))
        (Eq.trans (congrArg Bool.not (isOdd_add a b))
          (Eq.trans (bxor_not_right (isOdd a) (isOdd b)).symm
            (congrArg (bxor (isOdd a)) (isOdd_succ b).symm))))

theorem isOdd_two_mul : ∀ k : Nat, isOdd (2 * k) = false
  | 0 => rfl
  | k + 1 => isOdd_two_mul k

theorem isOdd_two_mul_add_one (k : Nat) : isOdd (2 * k + 1) = true :=
  Eq.trans (isOdd_succ (2 * k)) (congrArg Bool.not (isOdd_two_mul k))

theorem exists_two_mul_of_even : ∀ n : Nat, isOdd n = false → ∃ k : Nat, 2 * k = n
  | 0, _ => ⟨0, rfl⟩
  | 1, h => Bool.noConfusion h
  | n + 2, h =>
    match exists_two_mul_of_even n h with
    | ⟨k, hk⟩ => ⟨k + 1, congrArg (fun x => x + 2) hk⟩

theorem isOdd_absDiff : ∀ a b : Nat, isOdd (absDiff a b) = bxor (isOdd a) (isOdd b)
  | 0, 0 => rfl
  | 0, _ + 1 => rfl
  | a + 1, 0 => (bxor_false_right (isOdd (a + 1))).symm
  | a + 1, b + 1 =>
    have h1 : bxor (isOdd (a + 1)) (isOdd (b + 1)) = bxor (!(isOdd a)) (!(isOdd b)) :=
      Eq.trans (congrArg (fun x => bxor x (isOdd (b + 1))) (isOdd_succ a))
        (congrArg (bxor (!(isOdd a))) (isOdd_succ b))
    have h2 : bxor (!(isOdd a)) (!(isOdd b)) = bxor (isOdd a) (isOdd b) :=
      Eq.trans (bxor_not_left (isOdd a) (!(isOdd b)))
        (Eq.trans (congrArg Bool.not (bxor_not_right (isOdd a) (isOdd b)))
          (not_not_bool (bxor (isOdd a) (isOdd b))))
    Eq.trans (isOdd_absDiff a b) (Eq.trans h2.symm h1.symm)

/-- Constructive primality predicate on Nat (no Mathlib). -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d q : Nat, d * q = p → d = 1 ∨ q = 1

theorem not_isPrime_one : ¬ IsPrime 1 := fun h =>
  nomatch h.1

theorem not_isPrime_factor (n d q : Nat) (hd : d ≠ 1) (hq : q ≠ 1) (hmul : d * q = n) :
    ¬ IsPrime n := fun hp =>
  match hp.2 d q hmul with
  | Or.inl h1 => hd h1
  | Or.inr h2 => hq h2

theorem prime_even_eq_two {p : Nat} (hp : IsPrime p) (heven : isOdd p = false) : p = 2 :=
  match exists_two_mul_of_even p heven with
  | ⟨k, hk⟩ =>
    match hp.2 2 k hk with
    | Or.inl h21 => nomatch h21
    | Or.inr hk1 => Eq.trans hk.symm (congrArg (fun x => 2 * x) hk1)

theorem sum_eq_two_forces_one_one : ∀ a b : Nat, 1 ≤ a → 1 ≤ b → a + b = 2 → a = 1 ∧ b = 1
  | 0, _, ha, _, _ => nomatch ha
  | _, 0, _, hb, _ => nomatch hb
  | 1, 1, _, _, _ => ⟨rfl, rfl⟩
  | 1, b + 2, _, _, h =>
    have h1 : (1 + b) + 2 = 2 := h
    have h2 : 1 + b = 0 := Nat.succ.inj (Nat.succ.inj h1)
    have h3 : Nat.succ b = 0 := Eq.trans (Nat.add_comm b 1) h2
    Nat.noConfusion h3
  | a + 2, b + 1, _, _, h =>
    have h1 : (a + 2) + b = 1 := Nat.succ.inj h
    have h2 : Nat.succ (Nat.succ (a + b)) = 1 :=
      Eq.trans (Eq.trans (Nat.succ_add (a + 1) b) (congrArg Nat.succ (Nat.succ_add a b))).symm h1
    nomatch Nat.succ.inj h2

/-- Theorem 1 (Zero-Choice Universal Bipartiteness): Distinct positive integers with prime sum
    have strictly opposite parity. -/
theorem prime_sum_opposite_parity {a b : Nat} (ha : 1 ≤ a) (hb : 1 ≤ b) (hne : a ≠ b)
    (hp : IsPrime (a + b)) : isOdd b = !(isOdd a) :=
  match hpar : bxor (isOdd a) (isOdd b) with
  | true => bxor_eq_true_to_not (isOdd a) (isOdd b) hpar
  | false =>
    have heven : isOdd (a + b) = false := Eq.trans (isOdd_add a b) hpar
    have h2 : a + b = 2 := prime_even_eq_two hp heven
    have h11 := sum_eq_two_forces_one_one a b ha hb h2
    False.elim (hne (Eq.trans h11.1 h11.2.symm))

/-- Edge predicate of G_n^{+-}: a, b >= 1 distinct with both a + b and abs(a - b) prime. -/
def AdjPM (a b : Nat) : Prop :=
  1 ≤ a ∧ 1 ≤ b ∧ a ≠ b ∧ IsPrime (a + b) ∧ IsPrime (absDiff a b)

theorem adjPM_symm {a b : Nat} (h : AdjPM a b) : AdjPM b a :=
  ⟨h.2.1, h.1, fun hba => h.2.2.1 hba.symm,
   Nat.add_comm a b ▸ h.2.2.2.1,
   absDiff_comm a b ▸ h.2.2.2.2⟩

theorem two_ne_one : (2 : Nat) ≠ 1 := fun h => nomatch h
theorem three_ne_one : (3 : Nat) ≠ 1 := fun h => nomatch h
theorem five_ne_one : (5 : Nat) ≠ 1 := fun h => nomatch h
theorem seven_ne_one : (7 : Nat) ≠ 1 := fun h => nomatch h
theorem nine_ne_one : (9 : Nat) ≠ 1 := fun h => nomatch h
theorem eleven_ne_one : (11 : Nat) ≠ 1 := fun h => nomatch h
theorem thirteen_ne_one : (13 : Nat) ≠ 1 := fun h => nomatch h
theorem fifteen_ne_one : (15 : Nat) ≠ 1 := fun h => nomatch h
theorem seventeen_ne_one : (17 : Nat) ≠ 1 := fun h => nomatch h
theorem nineteen_ne_one : (19 : Nat) ≠ 1 := fun h => nomatch h
theorem twentyone_ne_one : (21 : Nat) ≠ 1 := fun h => nomatch h
theorem twentythree_ne_one : (23 : Nat) ≠ 1 := fun h => nomatch h

theorem sum_lt_five_no_adjPM : ∀ a b : Nat, AdjPM a b → 5 ≤ a + b
  | 0, _, h => nomatch h.1
  | _, 0, h => nomatch h.2.1
  | 1, 1, h => False.elim (h.2.2.1 rfl)
  | 1, 2, h => False.elim (not_isPrime_one h.2.2.2.2)
  | 2, 1, h => False.elim (not_isPrime_one h.2.2.2.2)
  | 1, 3, h => False.elim (not_isPrime_factor 4 2 2 two_ne_one two_ne_one rfl h.2.2.2.1)
  | 2, 2, h => False.elim (h.2.2.1 rfl)
  | 3, 1, h => False.elim (not_isPrime_factor 4 2 2 two_ne_one two_ne_one rfl h.2.2.2.1)
  | 1, b + 4, _ =>
    Nat.add_comm 1 (b + 4) ▸ Nat.le_add_left 5 b
  | 2, b + 3, _ =>
    have heq : b + 5 = 2 + (b + 3) :=
      Eq.trans (Nat.add_assoc b 2 3).symm
        (Eq.trans (congrArg (fun x => x + 3) (Nat.add_comm b 2)) (Nat.add_assoc 2 b 3))
    heq ▸ Nat.le_add_left 5 b
  | 3, b + 2, _ =>
    have heq : b + 5 = 3 + (b + 2) :=
      Eq.trans (Nat.add_assoc b 3 2).symm
        (Eq.trans (congrArg (fun x => x + 2) (Nat.add_comm b 3)) (Nat.add_assoc 3 b 2))
    heq ▸ Nat.le_add_left 5 b
  | a + 4, b + 1, _ =>
    Nat.succ_le_succ (Nat.le_trans (Nat.le_add_left 4 a) (Nat.le_add_right (a + 4) b))

theorem ge_three_of_prime_odd : ∀ d : Nat, IsPrime d → isOdd d = true → 3 ≤ d
  | 0, hp, _ => nomatch hp.1
  | 1, hp, _ => nomatch hp.1
  | 2, _, hodd => Bool.noConfusion hodd
  | d + 3, _, _ => Nat.le_add_left 3 d

theorem bxor_self_not : ∀ b : Bool, bxor b (!b) = true
  | false => rfl
  | true => rfl

/-- Theorem 2 (Universal Odd-Prime & No-Difference-2 Law for G_n^{+-}):
    Every edge {a, b} in G_n^{+-} flips parity, has odd prime sum >= 5, and odd prime
    absolute difference >= 3 (in particular absDiff a b != 2 universally). -/
theorem adjPM_both_odd_primes_and_min_bounds {a b : Nat} (h : AdjPM a b) :
    isOdd b = !(isOdd a) ∧
    isOdd (a + b) = true ∧
    isOdd (absDiff a b) = true ∧
    5 ≤ a + b ∧
    3 ≤ absDiff a b ∧
    absDiff a b ≠ 2 :=
  let hopp : isOdd b = !(isOdd a) :=
    prime_sum_opposite_parity h.1 h.2.1 h.2.2.1 h.2.2.2.1
  let hbx : bxor (isOdd a) (isOdd b) = true :=
    Eq.trans (congrArg (bxor (isOdd a)) hopp) (bxor_self_not (isOdd a))
  let hsumOdd : isOdd (a + b) = true := Eq.trans (isOdd_add a b) hbx
  let hdiffOdd : isOdd (absDiff a b) = true := Eq.trans (isOdd_absDiff a b) hbx
  let hsum5 : 5 ≤ a + b := sum_lt_five_no_adjPM a b h
  let hdiff3 : 3 ≤ absDiff a b := ge_three_of_prime_odd (absDiff a b) h.2.2.2.2 hdiffOdd
  let hne2 : absDiff a b ≠ 2 := fun h2 =>
    Bool.noConfusion (Eq.trans (congrArg isOdd h2).symm hdiffOdd)
  ⟨hopp, hsumOdd, hdiffOdd, hsum5, hdiff3, hne2⟩

/-- Walk of length L edges in G_n^{+-} from u to w. -/
inductive PMWalk : Nat → Nat → Nat → Type where
  | nil (u : Nat) : PMWalk 0 u u
  | cons {L u v w : Nat} : AdjPM u v → PMWalk L v w → PMWalk (L + 1) u w

/-- Theorem 3 (Universal Walk Endpoint Parity Law): -/
theorem pmWalk_endpoint_parity : ∀ {L u w : Nat}, PMWalk L u w →
    isOdd w = bxor (isOdd u) (isOdd L)
  | 0, u, _, PMWalk.nil _ => (bxor_false_right (isOdd u)).symm
  | L + 1, u, _w, PMWalk.cons (v := v) huv rest =>
    let hopp := (adjPM_both_odd_primes_and_min_bounds huv).1
    let ih := pmWalk_endpoint_parity rest
    have hstep : bxor (isOdd v) (isOdd L) = bxor (isOdd u) (isOdd (L + 1)) :=
      Eq.trans (congrArg (fun x => bxor x (isOdd L)) hopp)
        (Eq.trans (bxor_not_left (isOdd u) (isOdd L))
          (Eq.trans (bxor_not_right (isOdd u) (isOdd L)).symm
            (congrArg (bxor (isOdd u)) (isOdd_succ L).symm)))
    Eq.trans ih hstep

theorem bool_ne_not_self : ∀ b : Bool, b = !b → False
  | false, h => Bool.noConfusion h
  | true, h => Bool.noConfusion h

/-- Theorem 4 (Universal Impossibility of Odd-Length Closed Walks -> C(2k+1) = 0): -/
theorem no_odd_closed_pmWalk (k u : Nat) (w : PMWalk (2 * k + 1) u u) : False :=
  let hp := pmWalk_endpoint_parity w
  let h1 : bxor (isOdd u) (isOdd (2 * k + 1)) = !(isOdd u) :=
    Eq.trans (congrArg (bxor (isOdd u)) (isOdd_two_mul_add_one k)) (bxor_true_right (isOdd u))
  bool_ne_not_self (isOdd u) (Eq.trans hp h1)

/-- Theorem 5 (Even-Order Hamiltonian Walk Opposite-Parity Endpoint Law):
    On n = 2(m + 1) vertices (walk length 2m + 1), endpoints have strictly opposite parity. -/
theorem even_ham_walk_opposite_endpoints (m u w : Nat) (pw : PMWalk (2 * m + 1) u w) :
    isOdd w = !(isOdd u) :=
  Eq.trans (pmWalk_endpoint_parity pw)
    (Eq.trans (congrArg (bxor (isOdd u)) (isOdd_two_mul_add_one m)) (bxor_true_right (isOdd u)))

/-- Vertex list visited along a PMWalk. -/
def walkVertices : ∀ {L u w : Nat}, PMWalk L u w → List Nat
  | 0, u, _, PMWalk.nil _ => [u]
  | _ + 1, u, _, PMWalk.cons _ rest => u :: walkVertices rest

def oddBit (x : Nat) : Nat :=
  match isOdd x with
  | true => 1
  | false => 0

def evenBit (x : Nat) : Nat :=
  match isOdd x with
  | true => 0
  | false => 1

def countOddList : List Nat → Nat
  | [] => 0
  | x :: xs => oddBit x + countOddList xs

def countEvenList : List Nat → Nat
  | [] => 0
  | x :: xs => evenBit x + countEvenList xs

theorem oddBit_of_true {x : Nat} (h : isOdd x = true) : oddBit x = 1 := by
  unfold oddBit; rw [h]

theorem oddBit_of_false {x : Nat} (h : isOdd x = false) : oddBit x = 0 := by
  unfold oddBit; rw [h]

theorem evenBit_of_true {x : Nat} (h : isOdd x = true) : evenBit x = 0 := by
  unfold evenBit; rw [h]

theorem evenBit_of_false {x : Nat} (h : isOdd x = false) : evenBit x = 1 := by
  unfold evenBit; rw [h]

theorem one_add_zero_add (n : Nat) : 1 + (0 + n) = n + 1 :=
  Eq.trans (congrArg (fun x => 1 + x) (Nat.zero_add n)) (Nat.add_comm 1 n)

theorem zero_add_one_add (n : Nat) : 0 + (1 + n) = n + 1 :=
  Eq.trans (Nat.zero_add (1 + n)) (Nat.add_comm 1 n)

theorem even_length_walk_color_counts :
    ∀ (k : Nat) {u w : Nat} (pw : PMWalk (2 * k) u w),
      (isOdd u = true → countOddList (walkVertices pw) = k + 1 ∧ countEvenList (walkVertices pw) = k) ∧
      (isOdd u = false → countOddList (walkVertices pw) = k ∧ countEvenList (walkVertices pw) = k + 1)
  | 0, _u, _, PMWalk.nil _ =>
    ⟨fun hu =>
      ⟨Eq.trans (congrArg (fun x => x + 0) (oddBit_of_true hu)) rfl,
       Eq.trans (congrArg (fun x => x + 0) (evenBit_of_true hu)) rfl⟩,
     fun hu =>
      ⟨Eq.trans (congrArg (fun x => x + 0) (oddBit_of_false hu)) rfl,
       Eq.trans (congrArg (fun x => x + 0) (evenBit_of_false hu)) rfl⟩⟩
  | k + 1, u, _w, PMWalk.cons (v := v) huv (PMWalk.cons (v := z) hvz rest) =>
    let hopp1 := (adjPM_both_odd_primes_and_min_bounds huv).1
    let hopp2 := (adjPM_both_odd_primes_and_min_bounds hvz).1
    let huz : isOdd z = isOdd u :=
      Eq.trans hopp2 (Eq.trans (congrArg Bool.not hopp1) (not_not_bool (isOdd u)))
    let ih := even_length_walk_color_counts k rest
    ⟨fun hu =>
      let hv : isOdd v = false := Eq.trans hopp1 (congrArg Bool.not hu)
      let hz : isOdd z = true := Eq.trans huz hu
      let ⟨ihO, ihE⟩ := ih.1 hz
      have hO : oddBit u + (oddBit v + countOddList (walkVertices rest)) = k + 2 :=
        Eq.trans (congrArg (fun x => x + (oddBit v + countOddList (walkVertices rest))) (oddBit_of_true hu))
          (Eq.trans (congrArg (fun x => 1 + (x + countOddList (walkVertices rest))) (oddBit_of_false hv))
            (Eq.trans (one_add_zero_add (countOddList (walkVertices rest)))
              (congrArg Nat.succ ihO)))
      have hE : evenBit u + (evenBit v + countEvenList (walkVertices rest)) = k + 1 :=
        Eq.trans (congrArg (fun x => x + (evenBit v + countEvenList (walkVertices rest))) (evenBit_of_true hu))
          (Eq.trans (congrArg (fun x => 0 + (x + countEvenList (walkVertices rest))) (evenBit_of_false hv))
            (Eq.trans (zero_add_one_add (countEvenList (walkVertices rest)))
              (congrArg Nat.succ ihE)))
      ⟨hO, hE⟩,
     fun hu =>
      let hv : isOdd v = true := Eq.trans hopp1 (congrArg Bool.not hu)
      let hz : isOdd z = false := Eq.trans huz hu
      let ⟨ihO, ihE⟩ := ih.2 hz
      have hO : oddBit u + (oddBit v + countOddList (walkVertices rest)) = k + 1 :=
        Eq.trans (congrArg (fun x => x + (oddBit v + countOddList (walkVertices rest))) (oddBit_of_false hu))
          (Eq.trans (congrArg (fun x => 0 + (x + countOddList (walkVertices rest))) (oddBit_of_true hv))
            (Eq.trans (zero_add_one_add (countOddList (walkVertices rest)))
              (congrArg Nat.succ ihO)))
      have hE : evenBit u + (evenBit v + countEvenList (walkVertices rest)) = k + 2 :=
        Eq.trans (congrArg (fun x => x + (evenBit v + countEvenList (walkVertices rest))) (evenBit_of_false hu))
          (Eq.trans (congrArg (fun x => 1 + (x + countEvenList (walkVertices rest))) (evenBit_of_true hv))
            (Eq.trans (one_add_zero_add (countEvenList (walkVertices rest)))
              (congrArg Nat.succ ihE)))
      ⟨hO, hE⟩⟩

theorem succ_ne_self : ∀ k : Nat, k + 1 = k → False
  | 0, h => Nat.noConfusion h
  | k + 1, h => succ_ne_self k (Nat.succ.inj h)

/-- Theorem 6 (Odd-Order Forced Odd Endpoints Theorem):
    On n = 2k + 1 vertices (which has k + 1 odd numbers and k even numbers), any walk of
    length 2k visiting k + 1 odd vertices starts and ends at odd vertices. -/
theorem odd_ham_walk_both_endpoints_odd (k u w : Nat) (pw : PMWalk (2 * k) u w)
    (hOddCount : countOddList (walkVertices pw) = k + 1) :
    isOdd u = true ∧ isOdd w = true :=
  let hu : isOdd u = true :=
    match h : isOdd u with
    | true => rfl
    | false =>
      let hbad := ((even_length_walk_color_counts k pw).2 h).1
      False.elim (succ_ne_self k (Eq.trans hOddCount.symm hbad))
  let hw : isOdd w = true :=
    Eq.trans (pmWalk_endpoint_parity pw)
      (Eq.trans (congrArg (bxor (isOdd u)) (isOdd_two_mul k))
        (Eq.trans (bxor_false_right (isOdd u)) hu))
  ⟨hu, hw⟩

/-- Explicit list membership and non-duplication avoiding List.Mem typeclass differences. -/
def InList (x : Nat) : List Nat → Prop
  | [] => False
  | y :: ys => x = y ∨ InList x ys

inductive NodupList : List Nat → Prop where
  | nil : NodupList []
  | cons {x : Nat} {xs : List Nat} : (∀ y, InList y xs → x ≠ y) → NodupList xs → NodupList (x :: xs)

theorem walkVertices_head_inList : ∀ {L u w : Nat} (pw : PMWalk L u w), InList u (walkVertices pw)
  | 0, _, _, PMWalk.nil _ => Or.inl rfl
  | _ + 1, _, _, PMWalk.cons _ _ => Or.inl rfl

/-- Theorem 7 (Minority-Part Interior Two-Neighbor Law):
    In any simple walk of even length 2k starting at an odd vertex, EVERY visited even vertex e
    has two DISTINCT neighbors u1 != u2 in G_n^{+-} (so any even leaf deg(e) <= 1 blocks P(2k+1)=0). -/
theorem even_vertex_two_distinct_neighbors_in_odd_simple_walk :
    ∀ (k : Nat) {u w : Nat} (pw : PMWalk (2 * k) u w),
      isOdd u = true →
      NodupList (walkVertices pw) →
      ∀ e : Nat, InList e (walkVertices pw) → isOdd e = false →
        ∃ u1 u2 : Nat, u1 ≠ u2 ∧ AdjPM u1 e ∧ AdjPM e u2
  | 0, _u, _, PMWalk.nil _, hu, _, _e, hmem, he =>
    match hmem with
    | Or.inl heu => Bool.noConfusion (Eq.trans he.symm (Eq.trans (congrArg isOdd heu) hu))
    | Or.inr hnil => False.elim hnil
  | k + 1, u, _, PMWalk.cons (v := _v) huv (PMWalk.cons (v := z) hvz rest), hu, hnd, e, hmem, he =>
    let hopp1 := (adjPM_both_odd_primes_and_min_bounds huv).1
    let hopp2 := (adjPM_both_odd_primes_and_min_bounds hvz).1
    let hz : isOdd z = true :=
      Eq.trans hopp2 (Eq.trans (congrArg Bool.not hopp1) (Eq.trans (not_not_bool (isOdd u)) hu))
    match hnd with
    | NodupList.cons hnu (NodupList.cons _ hnd2) =>
      match hmem with
      | Or.inl heu => Bool.noConfusion (Eq.trans he.symm (Eq.trans (congrArg isOdd heu) hu))
      | Or.inr (Or.inl hev) =>
        let huz_ne : u ≠ z := hnu z (Or.inr (walkVertices_head_inList rest))
        ⟨u, z, huz_ne, hev.symm ▸ huv, hev.symm ▸ hvz⟩
      | Or.inr (Or.inr hmem2) =>
        even_vertex_two_distinct_neighbors_in_odd_simple_walk k rest hz hnd2 e hmem2 he

/-- Theorem 8 (Degree-2 Even Vertex Forced Interior Chain Theorem on Odd n = 2k + 1):
    If a visited even vertex e in an odd-order simple walk has at most two neighbors {a, b}
     among the vertices of the walk, then BOTH edges {a, e} and {b, e} occur (with a != b).
    This formally justifies Engine 4's exact 3 - 34 - 27 chain contraction on G_35^{+-}. -/
theorem even_deg2_forced_both_neighbors_in_odd_simple_walk
    (k : Nat) {u w : Nat} (pw : PMWalk (2 * k) u w)
    (hu : isOdd u = true) (hnd : NodupList (walkVertices pw))
    (e a b : Nat) (hmem : InList e (walkVertices pw)) (he : isOdd e = false)
    (hdeg2 : ∀ y : Nat, AdjPM y e → y = a ∨ y = b) :
    a ≠ b ∧ AdjPM a e ∧ AdjPM b e :=
  match even_vertex_two_distinct_neighbors_in_odd_simple_walk k pw hu hnd e hmem he with
  | ⟨u1, u2, hne12, hu1e, heu2⟩ =>
    let hu2e : AdjPM u2 e := adjPM_symm heu2
    match hdeg2 u1 hu1e, hdeg2 u2 hu2e with
    | Or.inl h1a, Or.inl h2a => False.elim (hne12 (Eq.trans h1a h2a.symm))
    | Or.inr h1b, Or.inr h2b => False.elim (hne12 (Eq.trans h1b h2b.symm))
    | Or.inl h1a, Or.inr h2b => ⟨fun hab => hne12 (Eq.trans h1a (Eq.trans hab h2b.symm)), h1a ▸ hu1e, h2b ▸ hu2e⟩
    | Or.inr h1b, Or.inl h2a => ⟨fun hab => hne12 (Eq.trans h1b (Eq.trans hab.symm h2a.symm)), h2a ▸ hu2e, h1b ▸ hu1e⟩

/-- Theorem 9 (Initial Zero Plateau n = 2): G_2^{+-} has no edges. -/
theorem no_adjPM_G2 : ∀ (a b : Nat), 1 ≤ a → a ≤ 2 → 1 ≤ b → b ≤ 2 → ¬ AdjPM a b
  | 0, _, ha, _, _, _, _ => nomatch ha
  | _, 0, _, _, hb, _, _ => nomatch hb
  | 1, 1, _, _, _, _, hadj => hadj.2.2.1 rfl
  | 1, 2, _, _, _, _, hadj => not_isPrime_one hadj.2.2.2.2
  | 2, 1, _, _, _, _, hadj => not_isPrime_one hadj.2.2.2.2
  | 2, 2, _, _, _, _, hadj => hadj.2.2.1 rfl
  | a + 3, _, _, ha2, _, _, _ => Nat.not_le_of_gt (Nat.le_add_left 3 a) ha2
  | 1, b + 3, _, _, _, hb2, _ => Nat.not_le_of_gt (Nat.le_add_left 3 b) hb2
  | 2, b + 3, _, _, _, hb2, _ => Nat.not_le_of_gt (Nat.le_add_left 3 b) hb2

/-- Theorem 10 (Initial Zero Plateau n = 3..7): Vertex 3 is isolated in G_7^{+-},
    proving P_undir(n) = 0 for all n in {3, 4, 5, 6, 7} without search. -/
theorem vertex3_isolated_G7 : ∀ (b : Nat), 1 ≤ b → b ≤ 7 → ¬ AdjPM 3 b
  | 0, hb1, _, _ => nomatch hb1
  | 1, _, _, hadj => Bool.noConfusion ((adjPM_both_odd_primes_and_min_bounds hadj).1)
  | 2, _, _, hadj => not_isPrime_one hadj.2.2.2.2
  | 3, _, _, hadj => hadj.2.2.1 rfl
  | 4, _, _, hadj => not_isPrime_one hadj.2.2.2.2
  | 5, _, _, hadj => Bool.noConfusion ((adjPM_both_odd_primes_and_min_bounds hadj).1)
  | 6, _, _, hadj => not_isPrime_factor 9 3 3 three_ne_one three_ne_one rfl hadj.2.2.2.1
  | 7, _, _, hadj => Bool.noConfusion ((adjPM_both_odd_primes_and_min_bounds hadj).1)
  | b + 8, _, hb7, _ => Nat.not_le_of_gt (Nat.le_add_left 8 b) hb7

/-- Component predicate for {1, 4, 6, 7} in G_8^{+-}. -/
def InComp1467 (x : Nat) : Prop := x = 1 ∨ x = 4 ∨ x = 6 ∨ x = 7

theorem vertex1_neighbors_G8 : ∀ (b : Nat), 1 ≤ b → b ≤ 8 → AdjPM 1 b → b = 4 ∨ b = 6
  | 0, hb1, _, _ => nomatch hb1
  | 1, _, _, hadj => False.elim (hadj.2.2.1 rfl)
  | 2, _, _, hadj => False.elim (not_isPrime_one hadj.2.2.2.2)
  | 3, _, _, hadj => Bool.noConfusion ((adjPM_both_odd_primes_and_min_bounds hadj).1)
  | 4, _, _, _ => Or.inl rfl
  | 5, _, _, hadj => Bool.noConfusion ((adjPM_both_odd_primes_and_min_bounds hadj).1)
  | 6, _, _, _ => Or.inr rfl
  | 7, _, _, hadj => Bool.noConfusion ((adjPM_both_odd_primes_and_min_bounds hadj).1)
  | 8, _, _, hadj => False.elim (not_isPrime_factor 9 3 3 three_ne_one three_ne_one rfl hadj.2.2.2.1)
  | b + 9, _, hb8, _ => False.elim (Nat.not_le_of_gt (Nat.le_add_left 9 b) hb8)

theorem vertex4_neighbors_G8 : ∀ (b : Nat), 1 ≤ b → b ≤ 8 → AdjPM 4 b → b = 1 ∨ b = 7
  | 0, hb1, _, _ => nomatch hb1
  | 1, _, _, _ => Or.inl rfl
  | 2, _, _, hadj => Bool.noConfusion ((adjPM_both_odd_primes_and_min_bounds hadj).1)
  | 3, _, _, hadj => False.elim (not_isPrime_one hadj.2.2.2.2)
  | 4, _, _, hadj => False.elim (hadj.2.2.1 rfl)
  | 5, _, _, hadj => False.elim (not_isPrime_one hadj.2.2.2.2)
  | 6, _, _, hadj => Bool.noConfusion ((adjPM_both_odd_primes_and_min_bounds hadj).1)
  | 7, _, _, _ => Or.inr rfl
  | 8, _, _, hadj => Bool.noConfusion ((adjPM_both_odd_primes_and_min_bounds hadj).1)
  | b + 9, _, hb8, _ => False.elim (Nat.not_le_of_gt (Nat.le_add_left 9 b) hb8)

/-- Theorem 13 (Constructive n = 9 Even-Leaf Certificate, placed here so G_8 also reuses it):
    In G_9^{+-}, even vertex 6 has unique neighbor 1. Combined with Theorem 7, P_undir(9) = 0. -/
theorem vertex6_unique_neighbor_G9 : ∀ (b : Nat), 1 ≤ b → b ≤ 9 → AdjPM 6 b → b = 1
  | 0, hb1, _, _ => nomatch hb1
  | 1, _, _, _ => rfl
  | 2, _, _, hadj => Bool.noConfusion ((adjPM_both_odd_primes_and_min_bounds hadj).1)
  | 3, _, _, hadj => False.elim (not_isPrime_factor 9 3 3 three_ne_one three_ne_one rfl hadj.2.2.2.1)
  | 4, _, _, hadj => Bool.noConfusion ((adjPM_both_odd_primes_and_min_bounds hadj).1)
  | 5, _, _, hadj => False.elim (not_isPrime_one hadj.2.2.2.2)
  | 6, _, _, hadj => False.elim (hadj.2.2.1 rfl)
  | 7, _, _, hadj => False.elim (not_isPrime_one hadj.2.2.2.2)
  | 8, _, _, hadj => Bool.noConfusion ((adjPM_both_odd_primes_and_min_bounds hadj).1)
  | 9, _, _, hadj => False.elim (not_isPrime_factor 15 3 5 three_ne_one five_ne_one rfl hadj.2.2.2.1)
  | b + 10, _, hb9, _ => False.elim (Nat.not_le_of_gt (Nat.le_add_left 10 b) hb9)

theorem vertex7_neighbors_G8 : ∀ (b : Nat), 1 ≤ b → b ≤ 8 → AdjPM 7 b → b = 4
  | 0, hb1, _, _ => nomatch hb1
  | 1, _, _, hadj => Bool.noConfusion ((adjPM_both_odd_primes_and_min_bounds hadj).1)
  | 2, _, _, hadj => False.elim (not_isPrime_factor 9 3 3 three_ne_one three_ne_one rfl hadj.2.2.2.1)
  | 3, _, _, hadj => Bool.noConfusion ((adjPM_both_odd_primes_and_min_bounds hadj).1)
  | 4, _, _, _ => rfl
  | 5, _, _, hadj => Bool.noConfusion ((adjPM_both_odd_primes_and_min_bounds hadj).1)
  | 6, _, _, hadj => False.elim (not_isPrime_one hadj.2.2.2.2)
  | 7, _, _, hadj => False.elim (hadj.2.2.1 rfl)
  | 8, _, _, hadj => False.elim (not_isPrime_one hadj.2.2.2.2)
  | b + 9, _, hb8, _ => False.elim (Nat.not_le_of_gt (Nat.le_add_left 9 b) hb8)

/-- Theorem 11 (G_8^{+-} Disconnection Closure Law): {1, 4, 6, 7} has no edges leaving into {2, 3, 5, 8}. -/
theorem component_1467_closed_G8 {u v : Nat} (hu : InComp1467 u) (hv1 : 1 ≤ v) (hv8 : v ≤ 8)
    (hadj : AdjPM u v) : InComp1467 v :=
  match hu with
  | Or.inl h1 =>
    match vertex1_neighbors_G8 v hv1 hv8 (h1 ▸ hadj) with
    | Or.inl h4 => Or.inr (Or.inl h4)
    | Or.inr h6 => Or.inr (Or.inr (Or.inl h6))
  | Or.inr (Or.inl h4) =>
    match vertex4_neighbors_G8 v hv1 hv8 (h4 ▸ hadj) with
    | Or.inl h1 => Or.inl h1
    | Or.inr h7 => Or.inr (Or.inr (Or.inr h7))
  | Or.inr (Or.inr (Or.inl h6)) =>
    Or.inl (vertex6_unique_neighbor_G9 v hv1 (Nat.le_trans hv8 (Nat.le_succ 8)) (h6 ▸ hadj))
  | Or.inr (Or.inr (Or.inr h7)) =>
    Or.inr (Or.inl (vertex7_neighbors_G8 v hv1 hv8 (h7 ▸ hadj)))

def AllLe8 : List Nat → Prop
  | [] => True
  | x :: xs => (1 ≤ x ∧ x ≤ 8) ∧ AllLe8 xs

/-- Theorem 12 (G_8^{+-} Walk Trap Theorem -> P_undir(8) = 0):
    Every walk in G_8^{+-} starting in {1, 4, 6, 7} ends in {1, 4, 6, 7} (never reaching {2, 3, 5, 8}). -/
theorem pmWalk_trapped_in_1467_G8 : ∀ {L u w : Nat} (pw : PMWalk L u w),
    AllLe8 (walkVertices pw) → InComp1467 u → InComp1467 w
  | 0, _, _, PMWalk.nil _, _, hu => hu
  | _ + 1, _, _, PMWalk.cons (v := v) huv rest, hall, hu =>
    let hv_bounds : 1 ≤ v ∧ v ≤ 8 :=
      match rest, hall.2 with
      | PMWalk.nil _, hrest => hrest.1
      | PMWalk.cons _ _, hrest => hrest.1
    let hv : InComp1467 v := component_1467_closed_G8 hu hv_bounds.1 hv_bounds.2 huv
    pmWalk_trapped_in_1467_G8 rest hall.2 hv

/-- Theorem 14 (Constructive n = 19..21 Degree-1 Bottleneck Certificate):
    Across {1..21}, vertex 19 has unique neighbor 12 in G_21^{+-}, explaining both C(20) = 0
    (OEIS A227050(10) = 0) and the n = 19..21 bottleneck before edge {19, 22} opens at n = 22. -/
theorem vertex19_unique_neighbor_G21 : ∀ (b : Nat), 1 ≤ b → b ≤ 21 → AdjPM 19 b → b = 12
  | 0, hb1, _, _ => nomatch hb1
  | 1, _, _, hadj => Bool.noConfusion ((adjPM_both_odd_primes_and_min_bounds hadj).1)
  | 2, _, _, hadj => False.elim (not_isPrime_factor 21 3 7 three_ne_one seven_ne_one rfl hadj.2.2.2.1)
  | 3, _, _, hadj => Bool.noConfusion ((adjPM_both_odd_primes_and_min_bounds hadj).1)
  | 4, _, _, hadj => False.elim (not_isPrime_factor 15 3 5 three_ne_one five_ne_one rfl hadj.2.2.2.2)
  | 5, _, _, hadj => Bool.noConfusion ((adjPM_both_odd_primes_and_min_bounds hadj).1)
  | 6, _, _, hadj => False.elim (not_isPrime_factor 25 5 5 five_ne_one five_ne_one rfl hadj.2.2.2.1)
  | 7, _, _, hadj => Bool.noConfusion ((adjPM_both_odd_primes_and_min_bounds hadj).1)
  | 8, _, _, hadj => False.elim (not_isPrime_factor 27 3 9 three_ne_one nine_ne_one rfl hadj.2.2.2.1)
  | 9, _, _, hadj => Bool.noConfusion ((adjPM_both_odd_primes_and_min_bounds hadj).1)
  | 10, _, _, hadj => False.elim (not_isPrime_factor 9 3 3 three_ne_one three_ne_one rfl hadj.2.2.2.2)
  | 11, _, _, hadj => Bool.noConfusion ((adjPM_both_odd_primes_and_min_bounds hadj).1)
  | 12, _, _, _ => rfl
  | 13, _, _, hadj => Bool.noConfusion ((adjPM_both_odd_primes_and_min_bounds hadj).1)
  | 14, _, _, hadj => False.elim (not_isPrime_factor 33 3 11 three_ne_one eleven_ne_one rfl hadj.2.2.2.1)
  | 15, _, _, hadj => Bool.noConfusion ((adjPM_both_odd_primes_and_min_bounds hadj).1)
  | 16, _, _, hadj => False.elim (not_isPrime_factor 35 5 7 five_ne_one seven_ne_one rfl hadj.2.2.2.1)
  | 17, _, _, hadj => Bool.noConfusion ((adjPM_both_odd_primes_and_min_bounds hadj).1)
  | 18, _, _, hadj => False.elim (not_isPrime_one hadj.2.2.2.2)
  | 19, _, _, hadj => False.elim (hadj.2.2.1 rfl)
  | 20, _, _, hadj => False.elim (not_isPrime_factor 39 3 13 three_ne_one thirteen_ne_one rfl hadj.2.2.2.1)
  | 21, _, _, hadj => Bool.noConfusion ((adjPM_both_odd_primes_and_min_bounds hadj).1)
  | b + 22, _, hb21, _ =>
    False.elim (Nat.not_le_of_gt (Nat.le_add_left 22 b) hb21)

/-- Theorem 15 (Constructive n = 31..35 Degree-2 Bottleneck Certificate):
    Across {1..35}, odd vertex 31 has neighbors strictly inside {12, 28}, explaining the
    n = 31 drop (488201863 -> 169941986) and justifying Engine 4's v = 31 decomposition. -/
theorem vertex31_only_12_or_28_G35 : ∀ (b : Nat), 1 ≤ b → b ≤ 35 → AdjPM 31 b → b = 12 ∨ b = 28
  | 0, hb1, _, _ => nomatch hb1
  | 1, _, _, hadj => Bool.noConfusion ((adjPM_both_odd_primes_and_min_bounds hadj).1)
  | 2, _, _, hadj => False.elim (not_isPrime_factor 33 3 11 three_ne_one eleven_ne_one rfl hadj.2.2.2.1)
  | 3, _, _, hadj => Bool.noConfusion ((adjPM_both_odd_primes_and_min_bounds hadj).1)
  | 4, _, _, hadj => False.elim (not_isPrime_factor 35 5 7 five_ne_one seven_ne_one rfl hadj.2.2.2.1)
  | 5, _, _, hadj => Bool.noConfusion ((adjPM_both_odd_primes_and_min_bounds hadj).1)
  | 6, _, _, hadj => False.elim (not_isPrime_factor 25 5 5 five_ne_one five_ne_one rfl hadj.2.2.2.2)
  | 7, _, _, hadj => Bool.noConfusion ((adjPM_both_odd_primes_and_min_bounds hadj).1)
  | 8, _, _, hadj => False.elim (not_isPrime_factor 39 3 13 three_ne_one thirteen_ne_one rfl hadj.2.2.2.1)
  | 9, _, _, hadj => Bool.noConfusion ((adjPM_both_odd_primes_and_min_bounds hadj).1)
  | 10, _, _, hadj => False.elim (not_isPrime_factor 21 3 7 three_ne_one seven_ne_one rfl hadj.2.2.2.2)
  | 11, _, _, hadj => Bool.noConfusion ((adjPM_both_odd_primes_and_min_bounds hadj).1)
  | 12, _, _, _ => Or.inl rfl
  | 13, _, _, hadj => Bool.noConfusion ((adjPM_both_odd_primes_and_min_bounds hadj).1)
  | 14, _, _, hadj => False.elim (not_isPrime_factor 45 3 15 three_ne_one fifteen_ne_one rfl hadj.2.2.2.1)
  | 15, _, _, hadj => Bool.noConfusion ((adjPM_both_odd_primes_and_min_bounds hadj).1)
  | 16, _, _, hadj => False.elim (not_isPrime_factor 15 3 5 three_ne_one five_ne_one rfl hadj.2.2.2.2)
  | 17, _, _, hadj => Bool.noConfusion ((adjPM_both_odd_primes_and_min_bounds hadj).1)
  | 18, _, _, hadj => False.elim (not_isPrime_factor 49 7 7 seven_ne_one seven_ne_one rfl hadj.2.2.2.1)
  | 19, _, _, hadj => Bool.noConfusion ((adjPM_both_odd_primes_and_min_bounds hadj).1)
  | 20, _, _, hadj => False.elim (not_isPrime_factor 51 3 17 three_ne_one seventeen_ne_one rfl hadj.2.2.2.1)
  | 21, _, _, hadj => Bool.noConfusion ((adjPM_both_odd_primes_and_min_bounds hadj).1)
  | 22, _, _, hadj => False.elim (not_isPrime_factor 9 3 3 three_ne_one three_ne_one rfl hadj.2.2.2.2)
  | 23, _, _, hadj => Bool.noConfusion ((adjPM_both_odd_primes_and_min_bounds hadj).1)
  | 24, _, _, hadj => False.elim (not_isPrime_factor 55 5 11 five_ne_one eleven_ne_one rfl hadj.2.2.2.1)
  | 25, _, _, hadj => Bool.noConfusion ((adjPM_both_odd_primes_and_min_bounds hadj).1)
  | 26, _, _, hadj => False.elim (not_isPrime_factor 57 3 19 three_ne_one nineteen_ne_one rfl hadj.2.2.2.1)
  | 27, _, _, hadj => Bool.noConfusion ((adjPM_both_odd_primes_and_min_bounds hadj).1)
  | 28, _, _, _ => Or.inr rfl
  | 29, _, _, hadj => Bool.noConfusion ((adjPM_both_odd_primes_and_min_bounds hadj).1)
  | 30, _, _, hadj => False.elim (not_isPrime_one hadj.2.2.2.2)
  | 31, _, _, hadj => False.elim (hadj.2.2.1 rfl)
  | 32, _, _, hadj => False.elim (not_isPrime_one hadj.2.2.2.2)
  | 33, _, _, hadj => Bool.noConfusion ((adjPM_both_odd_primes_and_min_bounds hadj).1)
  | 34, _, _, hadj => False.elim (not_isPrime_factor 65 5 13 five_ne_one thirteen_ne_one rfl hadj.2.2.2.1)
  | 35, _, _, hadj => Bool.noConfusion ((adjPM_both_odd_primes_and_min_bounds hadj).1)
  | b + 36, _, hb35, _ => False.elim (Nat.not_le_of_gt (Nat.le_add_left 36 b) hb35)

/-- Theorem 16 (Constructive n = 34..36 Even Degree-2 Bottleneck Certificate):
    Across {1..36}, even vertex 34 has neighbors strictly inside {3, 27}, explaining the
    first even-index drop at n = 34 (11944675193 -> 3307900056) and, via Theorem 8, forcing
    the contiguous chain 3 - 34 - 27 in every Hamiltonian path of G_35^{+-} (2262109166). -/
theorem vertex34_only_3_or_27_G36 : ∀ (b : Nat), 1 ≤ b → b ≤ 36 → AdjPM 34 b → b = 3 ∨ b = 27
  | 0, hb1, _, _ => nomatch hb1
  | 1, _, _, hadj => False.elim (not_isPrime_factor 35 5 7 five_ne_one seven_ne_one rfl hadj.2.2.2.1)
  | 2, _, _, hadj => Bool.noConfusion ((adjPM_both_odd_primes_and_min_bounds hadj).1)
  | 3, _, _, _ => Or.inl rfl
  | 4, _, _, hadj => Bool.noConfusion ((adjPM_both_odd_primes_and_min_bounds hadj).1)
  | 5, _, _, hadj => False.elim (not_isPrime_factor 39 3 13 three_ne_one thirteen_ne_one rfl hadj.2.2.2.1)
  | 6, _, _, hadj => Bool.noConfusion ((adjPM_both_odd_primes_and_min_bounds hadj).1)
  | 7, _, _, hadj => False.elim (not_isPrime_factor 27 3 9 three_ne_one nine_ne_one rfl hadj.2.2.2.2)
  | 8, _, _, hadj => Bool.noConfusion ((adjPM_both_odd_primes_and_min_bounds hadj).1)
  | 9, _, _, hadj => False.elim (not_isPrime_factor 25 5 5 five_ne_one five_ne_one rfl hadj.2.2.2.2)
  | 10, _, _, hadj => Bool.noConfusion ((adjPM_both_odd_primes_and_min_bounds hadj).1)
  | 11, _, _, hadj => False.elim (not_isPrime_factor 45 3 15 three_ne_one fifteen_ne_one rfl hadj.2.2.2.1)
  | 12, _, _, hadj => Bool.noConfusion ((adjPM_both_odd_primes_and_min_bounds hadj).1)
  | 13, _, _, hadj => False.elim (not_isPrime_factor 21 3 7 three_ne_one seven_ne_one rfl hadj.2.2.2.2)
  | 14, _, _, hadj => Bool.noConfusion ((adjPM_both_odd_primes_and_min_bounds hadj).1)
  | 15, _, _, hadj => False.elim (not_isPrime_factor 49 7 7 seven_ne_one seven_ne_one rfl hadj.2.2.2.1)
  | 16, _, _, hadj => Bool.noConfusion ((adjPM_both_odd_primes_and_min_bounds hadj).1)
  | 17, _, _, hadj => False.elim (not_isPrime_factor 51 3 17 three_ne_one seventeen_ne_one rfl hadj.2.2.2.1)
  | 18, _, _, hadj => Bool.noConfusion ((adjPM_both_odd_primes_and_min_bounds hadj).1)
  | 19, _, _, hadj => False.elim (not_isPrime_factor 15 3 5 three_ne_one five_ne_one rfl hadj.2.2.2.2)
  | 20, _, _, hadj => Bool.noConfusion ((adjPM_both_odd_primes_and_min_bounds hadj).1)
  | 21, _, _, hadj => False.elim (not_isPrime_factor 55 5 11 five_ne_one eleven_ne_one rfl hadj.2.2.2.1)
  | 22, _, _, hadj => Bool.noConfusion ((adjPM_both_odd_primes_and_min_bounds hadj).1)
  | 23, _, _, hadj => False.elim (not_isPrime_factor 57 3 19 three_ne_one nineteen_ne_one rfl hadj.2.2.2.1)
  | 24, _, _, hadj => Bool.noConfusion ((adjPM_both_odd_primes_and_min_bounds hadj).1)
  | 25, _, _, hadj => False.elim (not_isPrime_factor 9 3 3 three_ne_one three_ne_one rfl hadj.2.2.2.2)
  | 26, _, _, hadj => Bool.noConfusion ((adjPM_both_odd_primes_and_min_bounds hadj).1)
  | 27, _, _, _ => Or.inr rfl
  | 28, _, _, hadj => Bool.noConfusion ((adjPM_both_odd_primes_and_min_bounds hadj).1)
  | 29, _, _, hadj => False.elim (not_isPrime_factor 63 3 21 three_ne_one twentyone_ne_one rfl hadj.2.2.2.1)
  | 30, _, _, hadj => Bool.noConfusion ((adjPM_both_odd_primes_and_min_bounds hadj).1)
  | 31, _, _, hadj => False.elim (not_isPrime_factor 65 5 13 five_ne_one thirteen_ne_one rfl hadj.2.2.2.1)
  | 32, _, _, hadj => Bool.noConfusion ((adjPM_both_odd_primes_and_min_bounds hadj).1)
  | 33, _, _, hadj => False.elim (not_isPrime_one hadj.2.2.2.2)
  | 34, _, _, hadj => False.elim (hadj.2.2.1 rfl)
  | 35, _, _, hadj => False.elim (not_isPrime_one hadj.2.2.2.2)
  | 36, _, _, hadj => Bool.noConfusion ((adjPM_both_odd_primes_and_min_bounds hadj).1)
  | b + 37, _, hb36, _ => False.elim (Nat.not_le_of_gt (Nat.le_add_left 37 b) hb36)


/-- Theorem 17 (Constructive n = 24..38 Persistent Degree-3 Certificate for Vertex 19):
    Across {1..38}, odd vertex 19 has neighbors strictly inside {12, 22, 24}, proving
    deg_{G_n}(19) <= 3 for all n <= 38 and justifying root-disjoint degree-3 vertex elimination. -/
theorem vertex19_neighbors_G38 : ∀ (b : Nat), 1 ≤ b → b ≤ 38 → AdjPM 19 b → b = 12 ∨ b = 22 ∨ b = 24
  | 0, hb1, _, _ => nomatch hb1
  | 1, _, _, hadj => Bool.noConfusion ((adjPM_both_odd_primes_and_min_bounds hadj).1)
  | 2, _, _, hadj => False.elim (not_isPrime_factor 21 3 7 three_ne_one seven_ne_one rfl hadj.2.2.2.1)
  | 3, _, _, hadj => Bool.noConfusion ((adjPM_both_odd_primes_and_min_bounds hadj).1)
  | 4, _, _, hadj => False.elim (not_isPrime_factor 15 3 5 three_ne_one five_ne_one rfl hadj.2.2.2.2)
  | 5, _, _, hadj => Bool.noConfusion ((adjPM_both_odd_primes_and_min_bounds hadj).1)
  | 6, _, _, hadj => False.elim (not_isPrime_factor 25 5 5 five_ne_one five_ne_one rfl hadj.2.2.2.1)
  | 7, _, _, hadj => Bool.noConfusion ((adjPM_both_odd_primes_and_min_bounds hadj).1)
  | 8, _, _, hadj => False.elim (not_isPrime_factor 27 3 9 three_ne_one nine_ne_one rfl hadj.2.2.2.1)
  | 9, _, _, hadj => Bool.noConfusion ((adjPM_both_odd_primes_and_min_bounds hadj).1)
  | 10, _, _, hadj => False.elim (not_isPrime_factor 9 3 3 three_ne_one three_ne_one rfl hadj.2.2.2.2)
  | 11, _, _, hadj => Bool.noConfusion ((adjPM_both_odd_primes_and_min_bounds hadj).1)
  | 12, _, _, _ => Or.inl rfl
  | 13, _, _, hadj => Bool.noConfusion ((adjPM_both_odd_primes_and_min_bounds hadj).1)
  | 14, _, _, hadj => False.elim (not_isPrime_factor 33 3 11 three_ne_one eleven_ne_one rfl hadj.2.2.2.1)
  | 15, _, _, hadj => Bool.noConfusion ((adjPM_both_odd_primes_and_min_bounds hadj).1)
  | 16, _, _, hadj => False.elim (not_isPrime_factor 35 5 7 five_ne_one seven_ne_one rfl hadj.2.2.2.1)
  | 17, _, _, hadj => Bool.noConfusion ((adjPM_both_odd_primes_and_min_bounds hadj).1)
  | 18, _, _, hadj => False.elim (not_isPrime_one hadj.2.2.2.2)
  | 19, _, _, hadj => False.elim (hadj.2.2.1 rfl)
  | 20, _, _, hadj => False.elim (not_isPrime_one hadj.2.2.2.2)
  | 21, _, _, hadj => Bool.noConfusion ((adjPM_both_odd_primes_and_min_bounds hadj).1)
  | 22, _, _, _ => Or.inr (Or.inl rfl)
  | 23, _, _, hadj => Bool.noConfusion ((adjPM_both_odd_primes_and_min_bounds hadj).1)
  | 24, _, _, _ => Or.inr (Or.inr rfl)
  | 25, _, _, hadj => Bool.noConfusion ((adjPM_both_odd_primes_and_min_bounds hadj).1)
  | 26, _, _, hadj => False.elim (not_isPrime_factor 45 3 15 three_ne_one fifteen_ne_one rfl hadj.2.2.2.1)
  | 27, _, _, hadj => Bool.noConfusion ((adjPM_both_odd_primes_and_min_bounds hadj).1)
  | 28, _, _, hadj => False.elim (not_isPrime_factor 9 3 3 three_ne_one three_ne_one rfl hadj.2.2.2.2)
  | 29, _, _, hadj => Bool.noConfusion ((adjPM_both_odd_primes_and_min_bounds hadj).1)
  | 30, _, _, hadj => False.elim (not_isPrime_factor 49 7 7 seven_ne_one seven_ne_one rfl hadj.2.2.2.1)
  | 31, _, _, hadj => Bool.noConfusion ((adjPM_both_odd_primes_and_min_bounds hadj).1)
  | 32, _, _, hadj => False.elim (not_isPrime_factor 51 3 17 three_ne_one seventeen_ne_one rfl hadj.2.2.2.1)
  | 33, _, _, hadj => Bool.noConfusion ((adjPM_both_odd_primes_and_min_bounds hadj).1)
  | 34, _, _, hadj => False.elim (not_isPrime_factor 15 3 5 three_ne_one five_ne_one rfl hadj.2.2.2.2)
  | 35, _, _, hadj => Bool.noConfusion ((adjPM_both_odd_primes_and_min_bounds hadj).1)
  | 36, _, _, hadj => False.elim (not_isPrime_factor 55 5 11 five_ne_one eleven_ne_one rfl hadj.2.2.2.1)
  | 37, _, _, hadj => Bool.noConfusion ((adjPM_both_odd_primes_and_min_bounds hadj).1)
  | 38, _, _, hadj => False.elim (not_isPrime_factor 57 3 19 three_ne_one nineteen_ne_one rfl hadj.2.2.2.1)
  | b + 39, _, hb38, _ => False.elim (Nat.not_le_of_gt (Nat.le_add_left 39 b) hb38)

/-- Theorem 18 (Constructive n = 36..38 Degree-3 Certificate for Vertex 31):
    Across {1..38}, odd vertex 31 has neighbors strictly inside {12, 28, 36}. -/
theorem vertex31_neighbors_G38 : ∀ (b : Nat), 1 ≤ b → b ≤ 38 → AdjPM 31 b → b = 12 ∨ b = 28 ∨ b = 36
  | 0, hb1, _, _ => nomatch hb1
  | 1, _, _, hadj => Bool.noConfusion ((adjPM_both_odd_primes_and_min_bounds hadj).1)
  | 2, _, _, hadj => False.elim (not_isPrime_factor 33 3 11 three_ne_one eleven_ne_one rfl hadj.2.2.2.1)
  | 3, _, _, hadj => Bool.noConfusion ((adjPM_both_odd_primes_and_min_bounds hadj).1)
  | 4, _, _, hadj => False.elim (not_isPrime_factor 35 5 7 five_ne_one seven_ne_one rfl hadj.2.2.2.1)
  | 5, _, _, hadj => Bool.noConfusion ((adjPM_both_odd_primes_and_min_bounds hadj).1)
  | 6, _, _, hadj => False.elim (not_isPrime_factor 25 5 5 five_ne_one five_ne_one rfl hadj.2.2.2.2)
  | 7, _, _, hadj => Bool.noConfusion ((adjPM_both_odd_primes_and_min_bounds hadj).1)
  | 8, _, _, hadj => False.elim (not_isPrime_factor 39 3 13 three_ne_one thirteen_ne_one rfl hadj.2.2.2.1)
  | 9, _, _, hadj => Bool.noConfusion ((adjPM_both_odd_primes_and_min_bounds hadj).1)
  | 10, _, _, hadj => False.elim (not_isPrime_factor 21 3 7 three_ne_one seven_ne_one rfl hadj.2.2.2.2)
  | 11, _, _, hadj => Bool.noConfusion ((adjPM_both_odd_primes_and_min_bounds hadj).1)
  | 12, _, _, _ => Or.inl rfl
  | 13, _, _, hadj => Bool.noConfusion ((adjPM_both_odd_primes_and_min_bounds hadj).1)
  | 14, _, _, hadj => False.elim (not_isPrime_factor 45 3 15 three_ne_one fifteen_ne_one rfl hadj.2.2.2.1)
  | 15, _, _, hadj => Bool.noConfusion ((adjPM_both_odd_primes_and_min_bounds hadj).1)
  | 16, _, _, hadj => False.elim (not_isPrime_factor 15 3 5 three_ne_one five_ne_one rfl hadj.2.2.2.2)
  | 17, _, _, hadj => Bool.noConfusion ((adjPM_both_odd_primes_and_min_bounds hadj).1)
  | 18, _, _, hadj => False.elim (not_isPrime_factor 49 7 7 seven_ne_one seven_ne_one rfl hadj.2.2.2.1)
  | 19, _, _, hadj => Bool.noConfusion ((adjPM_both_odd_primes_and_min_bounds hadj).1)
  | 20, _, _, hadj => False.elim (not_isPrime_factor 51 3 17 three_ne_one seventeen_ne_one rfl hadj.2.2.2.1)
  | 21, _, _, hadj => Bool.noConfusion ((adjPM_both_odd_primes_and_min_bounds hadj).1)
  | 22, _, _, hadj => False.elim (not_isPrime_factor 9 3 3 three_ne_one three_ne_one rfl hadj.2.2.2.2)
  | 23, _, _, hadj => Bool.noConfusion ((adjPM_both_odd_primes_and_min_bounds hadj).1)
  | 24, _, _, hadj => False.elim (not_isPrime_factor 55 5 11 five_ne_one eleven_ne_one rfl hadj.2.2.2.1)
  | 25, _, _, hadj => Bool.noConfusion ((adjPM_both_odd_primes_and_min_bounds hadj).1)
  | 26, _, _, hadj => False.elim (not_isPrime_factor 57 3 19 three_ne_one nineteen_ne_one rfl hadj.2.2.2.1)
  | 27, _, _, hadj => Bool.noConfusion ((adjPM_both_odd_primes_and_min_bounds hadj).1)
  | 28, _, _, _ => Or.inr (Or.inl rfl)
  | 29, _, _, hadj => Bool.noConfusion ((adjPM_both_odd_primes_and_min_bounds hadj).1)
  | 30, _, _, hadj => False.elim (not_isPrime_one hadj.2.2.2.2)
  | 31, _, _, hadj => False.elim (hadj.2.2.1 rfl)
  | 32, _, _, hadj => False.elim (not_isPrime_one hadj.2.2.2.2)
  | 33, _, _, hadj => Bool.noConfusion ((adjPM_both_odd_primes_and_min_bounds hadj).1)
  | 34, _, _, hadj => False.elim (not_isPrime_factor 65 5 13 five_ne_one thirteen_ne_one rfl hadj.2.2.2.1)
  | 35, _, _, hadj => Bool.noConfusion ((adjPM_both_odd_primes_and_min_bounds hadj).1)
  | 36, _, _, _ => Or.inr (Or.inr rfl)
  | 37, _, _, hadj => Bool.noConfusion ((adjPM_both_odd_primes_and_min_bounds hadj).1)
  | 38, _, _, hadj => False.elim (not_isPrime_factor 69 3 23 three_ne_one twentythree_ne_one rfl hadj.2.2.2.1)
  | b + 39, _, hb38, _ => False.elim (Nat.not_le_of_gt (Nat.le_add_left 39 b) hb38)

/-- Theorem 19 (Constructive n = 37..38 Even Degree-3 Certificate for Vertex 34):
    Across {1..38}, even vertex 34 has neighbors strictly inside {3, 27, 37}. -/
theorem vertex34_neighbors_G38 : ∀ (b : Nat), 1 ≤ b → b ≤ 38 → AdjPM 34 b → b = 3 ∨ b = 27 ∨ b = 37
  | 0, hb1, _, _ => nomatch hb1
  | 1, _, _, hadj => False.elim (not_isPrime_factor 35 5 7 five_ne_one seven_ne_one rfl hadj.2.2.2.1)
  | 2, _, _, hadj => Bool.noConfusion ((adjPM_both_odd_primes_and_min_bounds hadj).1)
  | 3, _, _, _ => Or.inl rfl
  | 4, _, _, hadj => Bool.noConfusion ((adjPM_both_odd_primes_and_min_bounds hadj).1)
  | 5, _, _, hadj => False.elim (not_isPrime_factor 39 3 13 three_ne_one thirteen_ne_one rfl hadj.2.2.2.1)
  | 6, _, _, hadj => Bool.noConfusion ((adjPM_both_odd_primes_and_min_bounds hadj).1)
  | 7, _, _, hadj => False.elim (not_isPrime_factor 27 3 9 three_ne_one nine_ne_one rfl hadj.2.2.2.2)
  | 8, _, _, hadj => Bool.noConfusion ((adjPM_both_odd_primes_and_min_bounds hadj).1)
  | 9, _, _, hadj => False.elim (not_isPrime_factor 25 5 5 five_ne_one five_ne_one rfl hadj.2.2.2.2)
  | 10, _, _, hadj => Bool.noConfusion ((adjPM_both_odd_primes_and_min_bounds hadj).1)
  | 11, _, _, hadj => False.elim (not_isPrime_factor 45 3 15 three_ne_one fifteen_ne_one rfl hadj.2.2.2.1)
  | 12, _, _, hadj => Bool.noConfusion ((adjPM_both_odd_primes_and_min_bounds hadj).1)
  | 13, _, _, hadj => False.elim (not_isPrime_factor 21 3 7 three_ne_one seven_ne_one rfl hadj.2.2.2.2)
  | 14, _, _, hadj => Bool.noConfusion ((adjPM_both_odd_primes_and_min_bounds hadj).1)
  | 15, _, _, hadj => False.elim (not_isPrime_factor 49 7 7 seven_ne_one seven_ne_one rfl hadj.2.2.2.1)
  | 16, _, _, hadj => Bool.noConfusion ((adjPM_both_odd_primes_and_min_bounds hadj).1)
  | 17, _, _, hadj => False.elim (not_isPrime_factor 51 3 17 three_ne_one seventeen_ne_one rfl hadj.2.2.2.1)
  | 18, _, _, hadj => Bool.noConfusion ((adjPM_both_odd_primes_and_min_bounds hadj).1)
  | 19, _, _, hadj => False.elim (not_isPrime_factor 15 3 5 three_ne_one five_ne_one rfl hadj.2.2.2.2)
  | 20, _, _, hadj => Bool.noConfusion ((adjPM_both_odd_primes_and_min_bounds hadj).1)
  | 21, _, _, hadj => False.elim (not_isPrime_factor 55 5 11 five_ne_one eleven_ne_one rfl hadj.2.2.2.1)
  | 22, _, _, hadj => Bool.noConfusion ((adjPM_both_odd_primes_and_min_bounds hadj).1)
  | 23, _, _, hadj => False.elim (not_isPrime_factor 57 3 19 three_ne_one nineteen_ne_one rfl hadj.2.2.2.1)
  | 24, _, _, hadj => Bool.noConfusion ((adjPM_both_odd_primes_and_min_bounds hadj).1)
  | 25, _, _, hadj => False.elim (not_isPrime_factor 9 3 3 three_ne_one three_ne_one rfl hadj.2.2.2.2)
  | 26, _, _, hadj => Bool.noConfusion ((adjPM_both_odd_primes_and_min_bounds hadj).1)
  | 27, _, _, _ => Or.inr (Or.inl rfl)
  | 28, _, _, hadj => Bool.noConfusion ((adjPM_both_odd_primes_and_min_bounds hadj).1)
  | 29, _, _, hadj => False.elim (not_isPrime_factor 63 3 21 three_ne_one twentyone_ne_one rfl hadj.2.2.2.1)
  | 30, _, _, hadj => Bool.noConfusion ((adjPM_both_odd_primes_and_min_bounds hadj).1)
  | 31, _, _, hadj => False.elim (not_isPrime_factor 65 5 13 five_ne_one thirteen_ne_one rfl hadj.2.2.2.1)
  | 32, _, _, hadj => Bool.noConfusion ((adjPM_both_odd_primes_and_min_bounds hadj).1)
  | 33, _, _, hadj => False.elim (not_isPrime_one hadj.2.2.2.2)
  | 34, _, _, hadj => False.elim (hadj.2.2.1 rfl)
  | 35, _, _, hadj => False.elim (not_isPrime_one hadj.2.2.2.2)
  | 36, _, _, hadj => Bool.noConfusion ((adjPM_both_odd_primes_and_min_bounds hadj).1)
  | 37, _, _, _ => Or.inr (Or.inr rfl)
  | 38, _, _, hadj => Bool.noConfusion ((adjPM_both_odd_primes_and_min_bounds hadj).1)
  | b + 39, _, hb38, _ => False.elim (Nat.not_le_of_gt (Nat.le_add_left 39 b) hb38)

/-- Theorem 20 (Degree-3 Even Vertex 3-Pair Interior Decomposition Theorem on Odd n = 2k + 1):
    If a visited even vertex e in an odd-order simple walk has neighbors strictly inside {a, b, c},
    then e cannot be an endpoint and MUST traverse one of the 3 unordered pairs {a, b}, {a, c}, or {b, c}.
    Together with Theorem 19, this formally justifies the exact 3-branch interior contraction of
    even vertex 34 ({3, 27}, {3, 37}, {27, 37}) on G_37^{+-}. -/
theorem even_deg3_forced_pair_in_odd_simple_walk
    (k : Nat) {u w : Nat} (pw : PMWalk (2 * k) u w)
    (hu : isOdd u = true) (hnd : NodupList (walkVertices pw))
    (e a b c : Nat) (hmem : InList e (walkVertices pw)) (he : isOdd e = false)
    (hdeg3 : ∀ y : Nat, AdjPM y e → y = a ∨ y = b ∨ y = c) :
    (a ≠ b ∧ AdjPM a e ∧ AdjPM b e) ∨
    (a ≠ c ∧ AdjPM a e ∧ AdjPM c e) ∨
    (b ≠ c ∧ AdjPM b e ∧ AdjPM c e) :=
  match even_vertex_two_distinct_neighbors_in_odd_simple_walk k pw hu hnd e hmem he with
  | ⟨u1, u2, hne12, hu1e, heu2⟩ =>
    let hu2e : AdjPM u2 e := adjPM_symm heu2
    match hdeg3 u1 hu1e, hdeg3 u2 hu2e with
    | Or.inl h1a, Or.inl h2a => False.elim (hne12 (Eq.trans h1a h2a.symm))
    | Or.inr (Or.inl h1b), Or.inr (Or.inl h2b) => False.elim (hne12 (Eq.trans h1b h2b.symm))
    | Or.inr (Or.inr h1c), Or.inr (Or.inr h2c) => False.elim (hne12 (Eq.trans h1c h2c.symm))
    | Or.inl h1a, Or.inr (Or.inl h2b) =>
      Or.inl ⟨fun hab => hne12 (Eq.trans h1a (Eq.trans hab h2b.symm)), h1a ▸ hu1e, h2b ▸ hu2e⟩
    | Or.inr (Or.inl h1b), Or.inl h2a =>
      Or.inl ⟨fun hab => hne12 (Eq.trans h1b (Eq.trans hab.symm h2a.symm)), h2a ▸ hu2e, h1b ▸ hu1e⟩
    | Or.inl h1a, Or.inr (Or.inr h2c) =>
      Or.inr (Or.inl ⟨fun hac => hne12 (Eq.trans h1a (Eq.trans hac h2c.symm)), h1a ▸ hu1e, h2c ▸ hu2e⟩)
    | Or.inr (Or.inr h1c), Or.inl h2a =>
      Or.inr (Or.inl ⟨fun hac => hne12 (Eq.trans h1c (Eq.trans hac.symm h2a.symm)), h2a ▸ hu2e, h1c ▸ hu1e⟩)
    | Or.inr (Or.inl h1b), Or.inr (Or.inr h2c) =>
      Or.inr (Or.inr ⟨fun hbc => hne12 (Eq.trans h1b (Eq.trans hbc h2c.symm)), h1b ▸ hu1e, h2c ▸ hu2e⟩)
    | Or.inr (Or.inr h1c), Or.inr (Or.inl h2b) =>
      Or.inr (Or.inr ⟨fun hbc => hne12 (Eq.trans h1c (Eq.trans hbc.symm h2b.symm)), h2b ▸ hu2e, h1c ▸ hu1e⟩)

end AlpLab.Konu4PrimeSumDiffZeroChoice

#print axioms AlpLab.Konu4PrimeSumDiffZeroChoice.prime_sum_opposite_parity
#print axioms AlpLab.Konu4PrimeSumDiffZeroChoice.adjPM_both_odd_primes_and_min_bounds
#print axioms AlpLab.Konu4PrimeSumDiffZeroChoice.pmWalk_endpoint_parity
#print axioms AlpLab.Konu4PrimeSumDiffZeroChoice.no_odd_closed_pmWalk
#print axioms AlpLab.Konu4PrimeSumDiffZeroChoice.even_ham_walk_opposite_endpoints
#print axioms AlpLab.Konu4PrimeSumDiffZeroChoice.odd_ham_walk_both_endpoints_odd
#print axioms AlpLab.Konu4PrimeSumDiffZeroChoice.even_vertex_two_distinct_neighbors_in_odd_simple_walk
#print axioms AlpLab.Konu4PrimeSumDiffZeroChoice.even_deg2_forced_both_neighbors_in_odd_simple_walk
#print axioms AlpLab.Konu4PrimeSumDiffZeroChoice.no_adjPM_G2
#print axioms AlpLab.Konu4PrimeSumDiffZeroChoice.vertex3_isolated_G7
#print axioms AlpLab.Konu4PrimeSumDiffZeroChoice.component_1467_closed_G8
#print axioms AlpLab.Konu4PrimeSumDiffZeroChoice.pmWalk_trapped_in_1467_G8
#print axioms AlpLab.Konu4PrimeSumDiffZeroChoice.vertex6_unique_neighbor_G9
#print axioms AlpLab.Konu4PrimeSumDiffZeroChoice.vertex19_unique_neighbor_G21
#print axioms AlpLab.Konu4PrimeSumDiffZeroChoice.vertex31_only_12_or_28_G35
#print axioms AlpLab.Konu4PrimeSumDiffZeroChoice.vertex34_only_3_or_27_G36

#print axioms AlpLab.Konu4PrimeSumDiffZeroChoice.vertex19_neighbors_G38
#print axioms AlpLab.Konu4PrimeSumDiffZeroChoice.vertex31_neighbors_G38
#print axioms AlpLab.Konu4PrimeSumDiffZeroChoice.vertex34_neighbors_G38
#print axioms AlpLab.Konu4PrimeSumDiffZeroChoice.even_deg3_forced_pair_in_odd_simple_walk
