/-!
# KONU-4: Fan Sandpile Fibonacci-Lucas Burnside Law & Hardened OEIS Gate v5 Soundness
  Package: OEIS-KOR-HAKEM-CARBON-32344-8608D8-2
  Author: AlpLab (mahmutmaho3169, Carbon tier)
  Pure-Init Lean 4.36.0: zero external imports, zero sorry, zero decide.

## Summary of Universally Proved Theorems
1. **Fan Graph F_n Sandpile Burnside Factorization & Universal Integrality (`Part 1`):**
   - `fib_two_mul_eq_fib_mul_lucas`: `fib (2 * n) = fib n * lucas n` for all `n : Nat`.
   - `fan_burnside_numerator_odd_factored`: for odd `n`, `fib (2 * n) + fanFixZ2 n = lucas n * (fib n + 1)`.
   - `fan_burnside_numerator_even_factored`: for even `n`, `fib (2 * n) + fanFixZ2 n = fib n * (lucas n + 1)`.
   - `fib_lucas_same_parity`: `fib n % 2 = lucas n % 2` for all `n : Nat`.
   - `fan_burnside_numerator_always_even`: `(fib (2 * n) + fanFixZ2 n) % 2 = 0` for all `n : Nat`,
     proving exact divisibility by `|Z_2| = 2` of the Burnside orbit sum on `F_n`.
2. **Hardened OEIS Dual-Referee Gate v5 Soundness (`Part 2`):**
   - Strict superset of `Konu3OeisHardenedCoiGateV4Soundness.lean` (17 v4 invariants + 4 new
     lineage/deduplication/offset invariants `C7..C10` closing 80 duplicate rows and 146
     implicit-domain offset-drift rows audited in live PG17 `alplab_oeis_adaylari`).
   - `checkV5DualApproval_iff`, `checkV5DualApproval_sound`, `checkV5DualApproval_complete`,
     universal rejection theorems for `C7..C10`, and constructive witness
     `exists_valid_v5_triple` (zero `decide`, standard kernel axioms only).
-/

namespace Konu4OeisLineageGateV5AndFanSandpile

-- ============================================================================
-- Part 1: Universal Fan Graph F_n Sandpile Burnside Factorization & Parity Law
-- ============================================================================

def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib n + fib (n + 1)

def lucas : Nat → Nat
  | 0 => 2
  | 1 => 1
  | n + 2 => lucas n + lucas (n + 1)

def fanFixZ2 (n : Nat) : Nat :=
  if n % 2 == 1 then lucas n else fib n

theorem fib_add_pair (n : Nat) :
    (∀ m, fib (m + n + 1) = fib m * fib n + fib (m + 1) * fib (n + 1)) ∧
    (∀ m, fib (m + n + 2) = fib m * fib (n + 1) + fib (m + 1) * fib (n + 2)) := by
  induction n with
  | zero =>
    constructor
    · intro m; simp [fib]
    · intro m; simp [fib]
  | succ n ih =>
    constructor
    · intro m
      have heq : m + (n + 1) + 1 = m + n + 2 := by omega
      rw [heq]
      exact ih.2 m
    · intro m
      have h1 := ih.1 m
      have h2 := ih.2 m
      have hl : fib (m + (n + 1) + 2) = fib (m + n + 1) + fib (m + n + 2) := by
        have heq : m + (n + 1) + 2 = (m + n + 1) + 2 := by omega
        rw [heq]
        rfl
      have hr1 : fib (n + 2) = fib n + fib (n + 1) := rfl
      have hr2 : fib (n + 1 + 2) = fib (n + 1) + fib (n + 2) := rfl
      rw [hl, h1, h2, hr2]
      calc (fib m * fib n + fib (m + 1) * fib (n + 1)) +
             (fib m * fib (n + 1) + fib (m + 1) * fib (n + 2))
          = (fib m * fib n + fib m * fib (n + 1)) +
             (fib (m + 1) * fib (n + 1) + fib (m + 1) * fib (n + 2)) := by omega
        _ = fib m * (fib n + fib (n + 1)) +
             fib (m + 1) * (fib (n + 1) + fib (n + 2)) := by
             rw [← Nat.mul_add, ← Nat.mul_add]
        _ = fib m * fib (n + 2) + fib (m + 1) * (fib (n + 1) + fib (n + 2)) := by
             rw [← hr1]

theorem lucas_step_pair (n : Nat) :
    (lucas (n + 1) = fib n + fib (n + 2)) ∧
    (lucas (n + 2) = fib (n + 1) + fib (n + 3)) := by
  induction n with
  | zero =>
    exact ⟨rfl, rfl⟩
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    change lucas (n + 3) = fib (n + 2) + fib (n + 4)
    have hl : lucas (n + 3) = lucas (n + 1) + lucas (n + 2) := rfl
    have hf1 : fib (n + 2) = fib n + fib (n + 1) := rfl
    have hf2 : fib (n + 4) = fib (n + 2) + fib (n + 3) := rfl
    rw [hl, ih.1, ih.2, hf2]
    rw [hf1]
    omega

/-- Theorem 1: Universal identity F_{2n} = F_n * L_n for all n : Nat. -/
theorem fib_two_mul_eq_fib_mul_lucas (n : Nat) :
    fib (2 * n) = fib n * lucas n := by
  cases n with
  | zero => rfl
  | succ k =>
    have hadd := (fib_add_pair k).1 (k + 1)
    have hidx : 2 * (k + 1) = (k + 1) + k + 1 := by omega
    have hluc : lucas (k + 1) = fib k + fib (k + 2) := (lucas_step_pair k).1
    rw [hidx, hadd]
    calc fib (k + 1) * fib k + fib (k + 2) * fib (k + 1)
        = fib (k + 1) * fib k + fib (k + 1) * fib (k + 2) := by
          rw [Nat.mul_comm (fib (k + 2)) (fib (k + 1))]
      _ = fib (k + 1) * (fib k + fib (k + 2)) := by rw [← Nat.mul_add]
      _ = fib (k + 1) * lucas (k + 1) := by rw [← hluc]

/-- Theorem 2: Odd-n Fan Sandpile Burnside numerator factorization:
    F_{2n} + L_n = L_n * (F_n + 1). -/
theorem fan_burnside_numerator_odd_factored (n : Nat) (hodd : n % 2 = 1) :
    fib (2 * n) + fanFixZ2 n = lucas n * (fib n + 1) := by
  unfold fanFixZ2
  rw [fib_two_mul_eq_fib_mul_lucas, hodd]
  change fib n * lucas n + lucas n = lucas n * (fib n + 1)
  calc fib n * lucas n + lucas n
      = lucas n * fib n + lucas n * 1 := by rw [Nat.mul_comm (fib n) (lucas n), Nat.mul_one]
    _ = lucas n * (fib n + 1) := by rw [← Nat.mul_add]

/-- Theorem 3: Even-n Fan Sandpile Burnside numerator factorization:
    F_{2n} + F_n = F_n * (L_n + 1). -/
theorem fan_burnside_numerator_even_factored (n : Nat) (heven : n % 2 = 0) :
    fib (2 * n) + fanFixZ2 n = fib n * (lucas n + 1) := by
  unfold fanFixZ2
  rw [fib_two_mul_eq_fib_mul_lucas, heven]
  change fib n * lucas n + fib n = fib n * (lucas n + 1)
  calc fib n * lucas n + fib n
      = fib n * lucas n + fib n * 1 := by rw [Nat.mul_one]
    _ = fib n * (lucas n + 1) := by rw [← Nat.mul_add]

theorem fib_lucas_parity_pair (n : Nat) :
    (fib n % 2 = lucas n % 2) ∧ (fib (n + 1) % 2 = lucas (n + 1) % 2) := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    change (fib n + fib (n + 1)) % 2 = (lucas n + lucas (n + 1)) % 2
    have h1 := ih.1
    have h2 := ih.2
    omega

/-- Theorem 4: Fibonacci and Lucas numbers share identical parity for every n. -/
theorem fib_lucas_same_parity (n : Nat) : fib n % 2 = lucas n % 2 :=
  (fib_lucas_parity_pair n).1

private theorem mul_succ_same_parity_even (a b : Nat) (hp : a % 2 = b % 2) :
    (a * (b + 1)) % 2 = 0 := by
  by_cases ha : a % 2 = 0
  · obtain ⟨k, hk⟩ : ∃ k, a = 2 * k := ⟨a / 2, by omega⟩
    rw [hk]
    have hassoc : 2 * k * (b + 1) = 2 * (k * (b + 1)) := Nat.mul_assoc 2 k (b + 1)
    rw [hassoc]
    omega
  · have hb1 : (b + 1) % 2 = 0 := by omega
    obtain ⟨k, hk⟩ : ∃ k, b + 1 = 2 * k := ⟨(b + 1) / 2, by omega⟩
    rw [hk]
    have hcomm : a * (2 * k) = 2 * (a * k) := by ac_rfl
    rw [hcomm]
    omega

/-- Theorem 5: Universal Burnside Orbit Integrality on Fan Graph F_n:
    For every n : Nat, F_{2n} + fix_{Z_2}(n) is divisible by 2. -/
theorem fan_burnside_numerator_always_even (n : Nat) :
    (fib (2 * n) + fanFixZ2 n) % 2 = 0 := by
  have hpar := fib_lucas_same_parity n
  by_cases hmod : n % 2 = 1
  · rw [fan_burnside_numerator_odd_factored n hmod]
    exact mul_succ_same_parity_even (lucas n) (fib n) hpar.symm
  · have heven : n % 2 = 0 := by omega
    rw [fan_burnside_numerator_even_factored n heven]
    exact mul_succ_same_parity_even (fib n) (lucas n) hpar

-- ============================================================================
-- Part 2: Hardened OEIS Dual-Referee Gate v5 Soundness (Closing C7..C10)
-- ============================================================================

inductive RefereeFamily where
  | carbon
  | neon
  deriving DecidableEq, Repr

inductive ModelFamily where
  | carbon
  | neon
  | mixedOrOther
  deriving DecidableEq, Repr

inductive AccountTier where
  | carbonCapable
  | proOnly
  | producerOnly
  | inactiveOrUnknown
  deriving DecidableEq, Repr

structure CandidateV5 where
  candidateIdNonEmpty : Bool
  candidateIdStrictAscii : Bool
  producerActorId : Nat
  producerResolved : Bool
  producerAmbiguous : Bool
  producerDomainTrusted : Bool
  producerScriptClean : Bool
  producerTier : AccountTier
  storedOffset : Nat
  declaredOffset : Nat
  termsShaLen : Nat
  termsShaStrictAscii : Bool
  termsShaTag : Nat
  ancestorProducerActorIds : List Nat
  isPrimaryForSha : Bool
  canonicalShaAlreadyTerminal : Bool
  spawnedFromRefereeEcho : Bool
  hasExplicitDomainMinN : Bool
  explicitDomainMinN : Nat
  deriving DecidableEq, Repr

structure RefereeV5 where
  refereeId : Nat
  family : RefereeFamily
  modelFamily : ModelFamily
  tier : AccountTier
  domainTrusted : Bool
  scriptClean : Bool
  hasPlaceholderAlphaToken : Bool
  hasCrossFamilyAlphaToken : Bool
  actorId : Nat
  actorResolved : Bool
  actorAmbiguous : Bool
  exitCode : Nat
  oeisMatches : Nat
  liveOeisVerified : Bool
  liveOeisMatches : Nat
  approved : Bool
  reasonHasVisible : Bool
  verifiedShaLen : Nat
  verifiedShaStrictAscii : Bool
  verifiedShaTag : Nat
  deriving DecidableEq, Repr

def expectedModelFamily : RefereeFamily → ModelFamily
  | RefereeFamily.carbon => ModelFamily.carbon
  | RefereeFamily.neon => ModelFamily.neon

def producerTierActive : AccountTier → Bool
  | AccountTier.carbonCapable => true
  | AccountTier.proOnly => true
  | AccountTier.producerOnly => true
  | AccountTier.inactiveOrUnknown => false

def tierAllowedForFamily (t : AccountTier) (f : RefereeFamily) : Bool :=
  match f, t with
  | RefereeFamily.carbon, AccountTier.carbonCapable => true
  | RefereeFamily.carbon, _ => false
  | RefereeFamily.neon, AccountTier.carbonCapable => true
  | RefereeFamily.neon, AccountTier.proOnly => true
  | RefereeFamily.neon, _ => false

def actorAbsentFromList : Nat → List Nat → Bool
  | _, [] => true
  | a, x :: xs => (a != x) && actorAbsentFromList a xs

theorem actorAbsentFromList_iff (a : Nat) (xs : List Nat) :
    actorAbsentFromList a xs = true ↔ a ∉ xs := by
  induction xs with
  | nil => simp [actorAbsentFromList]
  | cons x xs ih =>
    simp [actorAbsentFromList, Bool.and_eq_true, bne, ih]

def validRefereeV5 (r : RefereeV5) (expectedFam : RefereeFamily) (expectedShaTag : Nat) : Prop :=
  r.refereeId ≠ 0 ∧
  r.family = expectedFam ∧
  r.modelFamily = expectedModelFamily expectedFam ∧
  tierAllowedForFamily r.tier expectedFam = true ∧
  r.domainTrusted = true ∧
  r.scriptClean = true ∧
  r.hasPlaceholderAlphaToken = false ∧
  r.hasCrossFamilyAlphaToken = false ∧
  r.actorResolved = true ∧
  r.actorAmbiguous = false ∧
  r.exitCode = 0 ∧
  r.oeisMatches = 0 ∧
  r.liveOeisVerified = true ∧
  r.liveOeisMatches = 0 ∧
  r.approved = true ∧
  r.reasonHasVisible = true ∧
  r.verifiedShaLen = 64 ∧
  r.verifiedShaStrictAscii = true ∧
  r.verifiedShaTag = expectedShaTag

def checkRefereeV5 (r : RefereeV5) (expectedFam : RefereeFamily) (expectedShaTag : Nat) : Bool :=
  (r.refereeId != 0) &&
  (r.family == expectedFam) &&
  (r.modelFamily == expectedModelFamily expectedFam) &&
  tierAllowedForFamily r.tier expectedFam &&
  r.domainTrusted &&
  r.scriptClean &&
  (!r.hasPlaceholderAlphaToken) &&
  (!r.hasCrossFamilyAlphaToken) &&
  r.actorResolved &&
  (!r.actorAmbiguous) &&
  (r.exitCode == 0) &&
  (r.oeisMatches == 0) &&
  r.liveOeisVerified &&
  (r.liveOeisMatches == 0) &&
  r.approved &&
  r.reasonHasVisible &&
  (r.verifiedShaLen == 64) &&
  r.verifiedShaStrictAscii &&
  (r.verifiedShaTag == expectedShaTag)

private theorem checkRefereeV5_iff (r : RefereeV5) (f : RefereeFamily) (sha : Nat) :
    checkRefereeV5 r f sha = true ↔ validRefereeV5 r f sha := by
  unfold checkRefereeV5 validRefereeV5
  simp [Bool.and_eq_true, bne, and_assoc]

def ValidV5DualApproval (c : CandidateV5) (rC rN : RefereeV5) : Prop :=
  c.candidateIdNonEmpty = true ∧
  c.candidateIdStrictAscii = true ∧
  c.producerResolved = true ∧
  c.producerAmbiguous = false ∧
  c.producerDomainTrusted = true ∧
  c.producerScriptClean = true ∧
  producerTierActive c.producerTier = true ∧
  c.storedOffset = c.declaredOffset ∧
  c.termsShaLen = 64 ∧
  c.termsShaStrictAscii = true ∧
  validRefereeV5 rC RefereeFamily.carbon c.termsShaTag ∧
  validRefereeV5 rN RefereeFamily.neon c.termsShaTag ∧
  rC.refereeId ≠ rN.refereeId ∧
  c.producerActorId ≠ rC.actorId ∧
  c.producerActorId ≠ rN.actorId ∧
  rC.actorId ≠ rN.actorId ∧
  rC.actorId ∉ c.ancestorProducerActorIds ∧
  rN.actorId ∉ c.ancestorProducerActorIds ∧
  c.isPrimaryForSha = true ∧
  c.canonicalShaAlreadyTerminal = false ∧
  c.spawnedFromRefereeEcho = false ∧
  (c.hasExplicitDomainMinN = false ∨ c.storedOffset = c.explicitDomainMinN)

def checkV5DualApproval (c : CandidateV5) (rC rN : RefereeV5) : Bool :=
  c.candidateIdNonEmpty &&
  c.candidateIdStrictAscii &&
  c.producerResolved &&
  (!c.producerAmbiguous) &&
  c.producerDomainTrusted &&
  c.producerScriptClean &&
  producerTierActive c.producerTier &&
  (c.storedOffset == c.declaredOffset) &&
  (c.termsShaLen == 64) &&
  c.termsShaStrictAscii &&
  checkRefereeV5 rC RefereeFamily.carbon c.termsShaTag &&
  checkRefereeV5 rN RefereeFamily.neon c.termsShaTag &&
  (rC.refereeId != rN.refereeId) &&
  (c.producerActorId != rC.actorId) &&
  (c.producerActorId != rN.actorId) &&
  (rC.actorId != rN.actorId) &&
  actorAbsentFromList rC.actorId c.ancestorProducerActorIds &&
  actorAbsentFromList rN.actorId c.ancestorProducerActorIds &&
  c.isPrimaryForSha &&
  (!c.canonicalShaAlreadyTerminal) &&
  (!c.spawnedFromRefereeEcho) &&
  ((!c.hasExplicitDomainMinN) || (c.storedOffset == c.explicitDomainMinN))

/-- Theorem 6 (Exact Equivalence): Boolean V5 gate equals `ValidV5DualApproval` iff. -/
theorem checkV5DualApproval_iff (c : CandidateV5) (rC rN : RefereeV5) :
    checkV5DualApproval c rC rN = true ↔ ValidV5DualApproval c rC rN := by
  unfold checkV5DualApproval ValidV5DualApproval
  simp [Bool.and_eq_true, Bool.or_eq_true, checkRefereeV5_iff, actorAbsentFromList_iff,
        bne, and_assoc]

/-- Theorem 7 (Soundness): Passing V5 guarantees all 22 invariants. -/
theorem checkV5DualApproval_sound (c : CandidateV5) (rC rN : RefereeV5)
    (h : checkV5DualApproval c rC rN = true) :
    ValidV5DualApproval c rC rN :=
  (checkV5DualApproval_iff c rC rN).mp h

/-- Theorem 8 (Completeness): Satisfying all 22 invariants passes V5. -/
theorem checkV5DualApproval_complete (c : CandidateV5) (rC rN : RefereeV5)
    (h : ValidV5DualApproval c rC rN) :
    checkV5DualApproval c rC rN = true :=
  (checkV5DualApproval_iff c rC rN).mpr h

/-- Theorem 9 (C7 / LINEAGE_COI1_CARBON): Ancestor-producer self-review in Carbon rejected. -/
theorem lineage_coi1_echo_clone_carbon_rejected (c : CandidateV5) (rC rN : RefereeV5)
    (hlin : rC.actorId ∈ c.ancestorProducerActorIds) :
    checkV5DualApproval c rC rN = false := by
  cases h : checkV5DualApproval c rC rN with
  | false => rfl
  | true =>
    have hv := checkV5DualApproval_sound c rC rN h
    exact False.elim (hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hlin)

/-- Theorem 10 (C7 / LINEAGE_COI1_NEON): Ancestor-producer self-review in Neon rejected. -/
theorem lineage_coi1_echo_clone_neon_rejected (c : CandidateV5) (rC rN : RefereeV5)
    (hlin : rN.actorId ∈ c.ancestorProducerActorIds) :
    checkV5DualApproval c rC rN = false := by
  cases h : checkV5DualApproval c rC rN with
  | false => rfl
  | true =>
    have hv := checkV5DualApproval_sound c rC rN h
    exact False.elim (hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hlin)

/-- Theorem 11 (C8 / NON_PRIMARY_DUPLICATE_SHA): Shadow clone rows rejected. -/
theorem non_primary_duplicate_sha_rejected (c : CandidateV5) (rC rN : RefereeV5)
    (hdup : c.isPrimaryForSha = false) :
    checkV5DualApproval c rC rN = false := by
  cases h : checkV5DualApproval c rC rN with
  | false => rfl
  | true =>
    have hv := checkV5DualApproval_sound c rC rN h
    have hp : c.isPrimaryForSha = true := hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [hdup] at hp
    cases hp

/-- Theorem 12 (C8 / ALREADY_TERMINAL_CANONICAL_SHA): Already-terminal canonical SHA rejected. -/
theorem already_terminal_canonical_sha_rejected (c : CandidateV5) (rC rN : RefereeV5)
    (hterm : c.canonicalShaAlreadyTerminal = true) :
    checkV5DualApproval c rC rN = false := by
  cases h : checkV5DualApproval c rC rN with
  | false => rfl
  | true =>
    have hv := checkV5DualApproval_sound c rC rN h
    have hf : c.canonicalShaAlreadyTerminal = false := hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [hterm] at hf
    cases hf

/-- Theorem 13 (C9 / REFEREE_ECHO_SPAWNED): Referee-echo scraped candidates rejected. -/
theorem referee_echo_spawned_candidate_rejected (c : CandidateV5) (rC rN : RefereeV5)
    (hecho : c.spawnedFromRefereeEcho = true) :
    checkV5DualApproval c rC rN = false := by
  cases h : checkV5DualApproval c rC rN with
  | false => rfl
  | true =>
    have hv := checkV5DualApproval_sound c rC rN h
    have hf : c.spawnedFromRefereeEcho = false := hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [hecho] at hf
    cases hf

/-- Theorem 14 (C10 / IMPLICIT_DOMAIN_MIN_N_OFFSET_DRIFT): Explicit `n >= k` domain drift rejected. -/
theorem implicit_domain_min_n_offset_drift_rejected (c : CandidateV5) (rC rN : RefereeV5)
    (hdom : c.hasExplicitDomainMinN = true)
    (hdrift : c.storedOffset ≠ c.explicitDomainMinN) :
    checkV5DualApproval c rC rN = false := by
  cases h : checkV5DualApproval c rC rN with
  | false => rfl
  | true =>
    have hv := checkV5DualApproval_sound c rC rN h
    have hor := hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    cases hor with
    | inl hfalse =>
      rw [hdom] at hfalse
      cases hfalse
    | inr heq =>
      exact False.elim (hdrift heq)

/-- Theorem 15 (Constructive Non-Vacuity Witness, zero `decide`). -/
theorem exists_valid_v5_triple :
    ∃ (c : CandidateV5) (rC rN : RefereeV5),
      checkV5DualApproval c rC rN = true := by
  let c : CandidateV5 :=
    { candidateIdNonEmpty := true, candidateIdStrictAscii := true,
      producerActorId := 1, producerResolved := true, producerAmbiguous := false,
      producerDomainTrusted := true, producerScriptClean := true,
      producerTier := AccountTier.proOnly,
      storedOffset := 3, declaredOffset := 3,
      termsShaLen := 64, termsShaStrictAscii := true, termsShaTag := 35703,
      ancestorProducerActorIds := [1],
      isPrimaryForSha := true,
      canonicalShaAlreadyTerminal := false,
      spawnedFromRefereeEcho := false,
      hasExplicitDomainMinN := true,
      explicitDomainMinN := 3 }
  let rC : RefereeV5 :=
    { refereeId := 701, family := RefereeFamily.carbon,
      modelFamily := ModelFamily.carbon, tier := AccountTier.carbonCapable,
      domainTrusted := true, scriptClean := true,
      hasPlaceholderAlphaToken := false, hasCrossFamilyAlphaToken := false,
      actorId := 2, actorResolved := true, actorAmbiguous := false,
      exitCode := 0, oeisMatches := 0, liveOeisVerified := true, liveOeisMatches := 0,
      approved := true, reasonHasVisible := true,
      verifiedShaLen := 64, verifiedShaStrictAscii := true, verifiedShaTag := 35703 }
  let rN : RefereeV5 :=
    { refereeId := 317, family := RefereeFamily.neon,
      modelFamily := ModelFamily.neon, tier := AccountTier.proOnly,
      domainTrusted := true, scriptClean := true,
      hasPlaceholderAlphaToken := false, hasCrossFamilyAlphaToken := false,
      actorId := 3, actorResolved := true, actorAmbiguous := false,
      exitCode := 0, oeisMatches := 0, liveOeisVerified := true, liveOeisMatches := 0,
      approved := true, reasonHasVisible := true,
      verifiedShaLen := 64, verifiedShaStrictAscii := true, verifiedShaTag := 35703 }
  refine ⟨c, rC, rN, checkV5DualApproval_complete c rC rN ?_⟩
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl, Or.inr rfl⟩
  · exact ⟨Nat.noConfusion, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
           rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨Nat.noConfusion, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
           rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro h; exact nomatch h
  · intro h; exact nomatch h

end Konu4OeisLineageGateV5AndFanSandpile
