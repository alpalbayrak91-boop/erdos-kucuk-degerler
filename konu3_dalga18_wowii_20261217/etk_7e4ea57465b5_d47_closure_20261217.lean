/-!
# AlpLab Bulut v15 — KONU-3-LEAN4-META-DENETIM (KOMUTAN-DALGA-20261217-18-fsporkulubu9 / KOL-8)
# Hedef Kayit: ETK-7E4EA57465B5 (ultra-4 -> ultra-5 Dalga 47 D47-3b Akran Elestirisi Kapanisi)
# Birincil Okuma Makbuzlari: OKU-240D8B1341E673F7 (Dalga 47), OKU-FA706D8018797AE9 (ultra-4), OKU-ADCDFE82C2723EF3 (Dalga 48)
# Kural Uyumu: Pure-Init Lean 4 (0 import), 0 chr(36), 0 ozel aksiyom
-/

inductive NodupL {α : Type} : List α → Prop where
  | nil : NodupL []
  | cons {x : α} {xs : List α} : x ∉ xs → NodupL xs → NodupL (x :: xs)

def nodupB {α : Type} [DecidableEq α] : List α → Bool
  | [] => true
  | x :: xs => !(decide (x ∈ xs)) && nodupB xs

theorem nodupB_eq_true_iff {α : Type} [DecidableEq α] :
    ∀ (xs : List α), nodupB xs = true ↔ NodupL xs
  | [] => ⟨fun _ => NodupL.nil, fun _ => rfl⟩
  | x :: xs => by
      simp only [nodupB, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
      constructor
      · rintro ⟨hx, hxs⟩
        exact NodupL.cons hx ((nodupB_eq_true_iff xs).1 hxs)
      · intro h
        cases h with
        | cons hx hxs => exact ⟨hx, (nodupB_eq_true_iff xs).2 hxs⟩

def eraseFirst {α : Type} [DecidableEq α] (a : α) : List α → List α
  | [] => []
  | y :: ys => if a = y then ys else y :: eraseFirst a ys

theorem length_eraseFirst_add_one {α : Type} [DecidableEq α] (a : α) :
    ∀ {ys : List α}, a ∈ ys → (eraseFirst a ys).length + 1 = ys.length
  | [], h => nomatch h
  | y :: ys, h => by
      simp only [eraseFirst]
      by_cases hay : a = y
      · simp [hay]
      · simp only [hay, ↓reduceIte, List.length_cons]
        cases h with
        | head => exact absurd rfl hay
        | tail _ hmem =>
            have ih := length_eraseFirst_add_one a hmem
            omega

theorem mem_eraseFirst_of_ne {α : Type} [DecidableEq α] {a z : α} (hne : z ≠ a) :
    ∀ {ys : List α}, z ∈ ys → z ∈ eraseFirst a ys
  | [], h => nomatch h
  | y :: ys, h => by
      simp only [eraseFirst]
      by_cases hay : a = y
      · subst hay
        simp only [↓reduceIte]
        cases h with
        | head => exact absurd rfl hne
        | tail _ hmem => exact hmem
      · simp only [hay, ↓reduceIte, List.mem_cons]
        cases h with
        | head => exact Or.inl rfl
        | tail _ hmem => exact Or.inr (mem_eraseFirst_of_ne hne hmem)

theorem length_le_of_nodup_sub {α : Type} [DecidableEq α] :
    ∀ {xs ys : List α}, NodupL xs → (∀ x ∈ xs, x ∈ ys) → xs.length ≤ ys.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, ys, NodupL.cons hx hnd, hsub => by
      have hx_ys : x ∈ ys := hsub x (List.Mem.head _)
      have hlen : (eraseFirst x ys).length + 1 = ys.length :=
        length_eraseFirst_add_one x hx_ys
      have hsub' : ∀ z ∈ xs, z ∈ eraseFirst x ys := by
        intro z hz
        have hne : z ≠ x := fun hzx => hx (hzx ▸ hz)
        exact mem_eraseFirst_of_ne hne (hsub z (List.Mem.tail _ hz))
      have ih := length_le_of_nodup_sub hnd hsub'
      simp only [List.length_cons]
      omega

theorem length_remove_eq_sub_one {α : Type} [DecidableEq α] (a : α) :
    ∀ {xs : List α}, NodupL xs → a ∈ xs →
      (xs.filter (fun x => !(decide (x = a)))).length + 1 = xs.length
  | [], _, h => nomatch h
  | x :: xs, NodupL.cons hx hnd, hmem => by
      simp only [List.filter]
      by_cases hxa : x = a
      · subst hxa
        simp only [decide_true, Bool.not_true, List.length_cons]
        have hzero : xs.filter (fun z => !(decide (z = x))) = xs := by
          rw [List.filter_eq_self]
          intro z hz
          simp only [Bool.not_eq_true', decide_eq_false_iff_not]
          exact fun hzx => hx (hzx ▸ hz)
        rw [hzero]
      · have hne : decide (x = a) = false := decide_eq_false hxa
        simp only [hne, Bool.not_false, List.length_cons]
        cases hmem with
        | head => exact absurd rfl hxa
        | tail _ hm =>
            have ih := length_remove_eq_sub_one a hnd hm
            omega

abbrev SetZ := List Int
abbrev FamZ := List SetZ

def memZ (x : Int) (s : SetZ) : Bool := decide (x ∈ s)

def insertZ (x : Int) : SetZ → SetZ
  | [] => [x]
  | y :: ys =>
      if x < y then x :: y :: ys
      else if x = y then y :: ys
      else y :: insertZ x ys

def mkSetZ : List Int → SetZ
  | [] => []
  | x :: xs => insertZ x (mkSetZ xs)

def isSortedZ : SetZ → Bool
  | [] => true
  | [_] => true
  | x :: y :: rest => decide (x < y) && isSortedZ (y :: rest)

theorem isSortedZ_imp_gt_all :
    ∀ {x : Int} {xs : SetZ}, isSortedZ (x :: xs) = true → ∀ z ∈ xs, x < z
  | _, [], _, z, hz => nomatch hz
  | x, y :: rest, h, z, hz => by
      simp only [isSortedZ, Bool.and_eq_true, decide_eq_true_eq] at h
      cases hz with
      | head => exact h.1
      | tail _ hmem =>
          have hyz := isSortedZ_imp_gt_all h.2 z hmem
          omega

theorem isSortedZ_tail {x : Int} {xs : SetZ} (h : isSortedZ (x :: xs) = true) :
    isSortedZ xs = true := by
  cases xs with
  | nil => rfl
  | cons y rest =>
      simp only [isSortedZ, Bool.and_eq_true] at h
      exact h.2

theorem isSortedZ_nodup : ∀ {s : SetZ}, isSortedZ s = true → NodupL s
  | [], _ => NodupL.nil
  | x :: xs, h => by
      refine NodupL.cons ?_ (isSortedZ_nodup (isSortedZ_tail h))
      intro hmem
      have hlt := isSortedZ_imp_gt_all h x hmem
      omega

theorem mem_insertZ_iff (x : Int) : ∀ (s : SetZ) (z : Int), z ∈ insertZ x s ↔ z = x ∨ z ∈ s
  | [], z => by simp [insertZ]
  | y :: ys, z => by
      simp only [insertZ]
      by_cases hxy : x < y
      · simp [hxy]
      · simp only [hxy, ↓reduceIte]
        by_cases heq : x = y
        · subst heq
          simp only [↓reduceIte, List.mem_cons]
          constructor
          · rintro (rfl | h); exact Or.inl rfl; exact Or.inr (Or.inr h)
          · rintro (rfl | rfl | h); exact Or.inl rfl; exact Or.inl rfl; exact Or.inr h
        · simp only [heq, ↓reduceIte, List.mem_cons, mem_insertZ_iff x ys z]
          constructor
          · rintro (rfl | rfl | h); exact Or.inr (Or.inl rfl); exact Or.inl rfl; exact Or.inr (Or.inr h)
          · rintro (rfl | rfl | h); exact Or.inr (Or.inl rfl); exact Or.inl rfl; exact Or.inr (Or.inr h)

theorem isSortedZ_insertZ (x : Int) :
    ∀ {s : SetZ}, isSortedZ s = true → isSortedZ (insertZ x s) = true
  | [], _ => rfl
  | y :: ys, hs => by
      simp only [insertZ]
      by_cases hxy : x < y
      · simp [hxy, isSortedZ, hs]
      · simp only [hxy, ↓reduceIte]
        by_cases heq : x = y
        · simp [heq, hs]
        · have hyx : y < x := by omega
          simp only [heq, ↓reduceIte]
          have ih := isSortedZ_insertZ x (isSortedZ_tail hs)
          cases ys with
          | nil => simp [insertZ, isSortedZ, hyx]
          | cons w ws =>
              simp only [isSortedZ, Bool.and_eq_true, decide_eq_true_eq] at hs
              rw [insertZ] at ih ⊢
              by_cases hxw : x < w
              · simp [hxw, isSortedZ, hyx, hs.2]
              · simp only [hxw, ↓reduceIte] at ih ⊢
                by_cases hxweq : x = w
                · subst hxweq; simp [isSortedZ, hs.1, hs.2]
                · simp only [hxweq, ↓reduceIte] at ih ⊢; simp [isSortedZ, hs.1, ih]

theorem isSortedZ_mkSetZ : ∀ (l : List Int), isSortedZ (mkSetZ l) = true
  | [] => rfl
  | x :: xs => isSortedZ_insertZ x (isSortedZ_mkSetZ xs)

theorem mem_mkSetZ_iff : ∀ (l : List Int) (z : Int), z ∈ mkSetZ l ↔ z ∈ l
  | [], _ => Iff.rfl
  | x :: xs, z => by simp only [mkSetZ, mem_insertZ_iff, mem_mkSetZ_iff xs z, List.mem_cons]

theorem isSortedZ_ext_eq :
    ∀ {A B : SetZ}, isSortedZ A = true → isSortedZ B = true →
      (∀ z : Int, z ∈ A ↔ z ∈ B) → A = B
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, h => nomatch (h b).2 (List.Mem.head _)
  | a :: _, [], _, _, h => nomatch (h a).1 (List.Mem.head _)
  | a :: as, b :: bs, hA, hB, h => by
      have haB : a ∈ b :: bs := (h a).1 (List.Mem.head _)
      have hbA : b ∈ a :: as := (h b).2 (List.Mem.head _)
      have hab : a = b := by
        cases haB with
        | head => rfl
        | tail _ ha_bs =>
            have hba : b < a := isSortedZ_imp_gt_all hB a ha_bs
            cases hbA with
            | head => rfl
            | tail _ hb_as =>
                have hab' : a < b := isSortedZ_imp_gt_all hA b hb_as
                omega
      subst hab
      congr 1
      refine isSortedZ_ext_eq (isSortedZ_tail hA) (isSortedZ_tail hB) ?_
      intro z
      constructor
      · intro hzas
        have hlt : a < z := isSortedZ_imp_gt_all hA z hzas
        have hzB : z ∈ a :: bs := (h z).1 (List.Mem.tail _ hzas)
        cases hzB with | head => omega | tail _ hzbs => exact hzbs
      · intro hzbs
        have hlt : a < z := isSortedZ_imp_gt_all hB z hzbs
        have hzA : z ∈ a :: as := (h z).2 (List.Mem.tail _ hzbs)
        cases hzA with | head => omega | tail _ hzas => exact hzas

def interZ (a b : SetZ) : SetZ := a.filter (fun x => memZ x b)
def diffZ (a b : SetZ) : SetZ := a.filter (fun x => !(memZ x b))
def unionZ (a b : SetZ) : SetZ := mkSetZ (a ++ b)

def isAPStepAux (d : Int) : SetZ → Bool
  | [] => true
  | [_] => true
  | x :: y :: rest => decide (y - x = d) && isAPStepAux d (y :: rest)

def isAPZ : SetZ → Bool
  | [] => true
  | [_] => true
  | x :: y :: rest => isAPStepAux (y - x) (x :: y :: rest)

def apStepZ : SetZ → Int
  | x :: y :: _ => y - x
  | _ => 0

def minZ : SetZ → Int
  | [] => 0
  | x :: _ => x

def maxZ : SetZ → Int
  | [] => 0
  | [x] => x
  | _ :: y :: ys => maxZ (y :: ys)

def memFam (s : SetZ) (B : FamZ) : Bool := decide (s ∈ B)
def noDupFam (B : FamZ) : Bool := nodupB B

def allPairsZ : SetZ → FamZ
  | [] => []
  | x :: xs => (xs.map (fun y => [x, y])) ++ allPairsZ xs

def uSet (B : FamZ) : SetZ :=
  B.foldr unionZ []

def coreSet : FamZ → SetZ
  | [] => []
  | [X] => mkSetZ X
  | X :: Xs => interZ (mkSetZ X) (coreSet Xs)

def ySet (B : FamZ) : SetZ := diffZ (uSet B) (coreSet B)

def covByFamZ (F : FamZ) (p : SetZ) : Bool :=
  match p with
  | [u, v] => F.any (fun A => memZ u A && memZ v A)
  | _ => false

def avdByFamZ (F : FamZ) (p : SetZ) : Bool :=
  match p with
  | [u, v] => F.any (fun A => !(memZ u A) && !(memZ v A))
  | _ => false

def ntpSet (B : FamZ) : FamZ :=
  (allPairsZ (uSet B)).filter (fun p => covByFamZ B p && avdByFamZ B p)

def psiVal (B : FamZ) : Int :=
  1 + ((ySet B).length : Int) + ((ntpSet B).length : Int) - (B.length : Int)

def badPairsL (L : SetZ) (c : Int) : FamZ :=
  (allPairsZ L).filter (fun p => !(isAPZ (insertZ c p)))

def dedupFamAux (acc : FamZ) : FamZ → FamZ
  | [] => acc
  | p :: ps => if memFam p acc then dedupFamAux acc ps else dedupFamAux (acc ++ [p]) ps

def badPairsG (G : FamZ) (c : Int) : FamZ :=
  G.foldl (fun acc L => dedupFamAux acc (badPairsL L c)) []

def isSymWindowZ (c : Int) (L : SetZ) : Bool :=
  match L with
  | [a, b, d, e] =>
      decide (a < b ∧ b < c ∧ c < d ∧ d < e ∧ c - b = d - c ∧ c - a = 2 * (d - c) ∧ e - c = 2 * (d - c))
  | _ => false

def winSubFam (G : FamZ) (c : Int) : FamZ :=
  G.filter (isSymWindowZ c)

def wSymVal (G : FamZ) (c : Int) : Nat :=
  (winSubFam G c).length

def legalBFamZ (B : FamZ) : Bool :=
  noDupFam B &&
  B.all isSortedZ &&
  B.all (fun X => B.all (fun Y =>
    if X = Y then true
    else
      let I := interZ X Y
      !(I.isEmpty) && isAPZ I))

def cLegalGFamZ (G : FamZ) (c : Int) : Bool :=
  noDupFam G &&
  G.all (fun L => isSortedZ L && decide (3 ≤ L.length) && !(memZ c L)) &&
  G.all (fun L1 => G.all (fun L2 =>
    if L1 = L2 then true
    else isAPZ (insertZ c (interZ L1 L2))))

def crossNonemptyFamZ (B G : FamZ) : Bool :=
  G.all (fun L => B.all (fun X => !(interZ L X).isEmpty))

def crossAPFamZ (B G : FamZ) : Bool :=
  G.all (fun L => B.all (fun X =>
    let I := interZ L X
    !(I.isEmpty) && isAPZ I))

def legalTripleFamZ (B G : FamZ) (c : Int) : Bool :=
  legalBFamZ B &&
  !(B.isEmpty) &&
  decide (2 ≤ (coreSet B).length) &&
  !(memZ c (uSet B)) &&
  cLegalGFamZ G c &&
  crossAPFamZ B G

def g0Fam (B G : FamZ) : FamZ :=
  G.filter (fun L => (interZ L (coreSet B)).isEmpty)

def starSlackVal (G : FamZ) (c : Int) : Int :=
  ((badPairsG G c).length : Int) + (wSymVal G c : Int) - (G.length : Int)

def kappaSetFam (B G : FamZ) (c : Int) : FamZ :=
  (badPairsG G c).filter (fun p => memFam p (ntpSet B))

def diffFam (A C : FamZ) : FamZ :=
  A.filter (fun p => !(memFam p C))

def outBadFam (B G : FamZ) (c : Int) : FamZ :=
  diffFam (badPairsG G c) (ntpSet B)

def xUnivZ (B G : FamZ) : SetZ :=
  unionZ (uSet B) (uSet G)

def pPlusZ (B G : FamZ) : SetZ :=
  diffZ (xUnivZ B G) (coreSet B)

def isTransversalZ (B : FamZ) (p : SetZ) : Bool :=
  match p with
  | [u, v] => B.all (fun X => memZ u X || memZ v X)
  | _ => false

def isGoodPairZ (c : Int) (p : SetZ) : Bool :=
  isAPZ (insertZ c p)

def qPlusZ (B G : FamZ) (c : Int) : FamZ :=
  (allPairsZ (xUnivZ B G)).filter (fun p =>
    let tr := isTransversalZ B p
    ((!tr) && (covByFamZ B p || covByFamZ G p)) ||
    (tr && (!(isGoodPairZ c p)) && covByFamZ G p))

def hWinSymVal (B G : FamZ) (c : Int) : Int :=
  psiVal B + (wSymVal G c : Int) + ((outBadFam B G c).length : Int) - (G.length : Int)

def hWinSymProp (B G : FamZ) (c : Int) : Prop :=
  0 ≤ hWinSymVal B G c

def psiPlusVal (B G : FamZ) (c : Int) : Int :=
  1 + ((pPlusZ B G).length : Int) + ((qPlusZ B G c).length : Int) - (B.length : Int) - (G.length : Int)

theorem isSortedZ_filter (p : Int → Bool) :
    ∀ {s : SetZ}, isSortedZ s = true → isSortedZ (s.filter p) = true
  | [], _ => rfl
  | x :: xs, hs => by
      have htail := isSortedZ_filter p (isSortedZ_tail hs)
      simp only [List.filter]
      cases hp : p x
      · exact htail
      · cases hfilt : xs.filter p with
        | nil => rfl
        | cons y ys =>
            rw [hfilt] at htail
            have hy_mem : y ∈ xs.filter p := by rw [hfilt]; exact List.Mem.head _
            have hy_xs : y ∈ xs := (List.mem_filter.1 hy_mem).1
            have hxy : x < y := isSortedZ_imp_gt_all hs y hy_xs
            simp [isSortedZ, hxy, htail]

theorem isSortedZ_uSet : ∀ (B : FamZ), isSortedZ (uSet B) = true
  | [] => rfl
  | X :: Xs => isSortedZ_mkSetZ (X ++ uSet Xs)

theorem minZ_le_maxZ_of_sorted :
    ∀ {X : SetZ}, X ≠ [] → isSortedZ X = true → minZ X ≤ maxZ X
  | [], h, _ => absurd rfl h
  | [_], _, _ => Int.le_refl _
  | _ :: y :: rest, _, hs => by
      have ih := minZ_le_maxZ_of_sorted (by simp) (isSortedZ_tail hs)
      simp only [isSortedZ, Bool.and_eq_true, decide_eq_true_eq] at hs
      simp only [minZ, maxZ] at ih ⊢
      omega

theorem mem_bounds_of_sorted :
    ∀ {X : SetZ} {z : Int}, isSortedZ X = true → z ∈ X → minZ X ≤ z ∧ z ≤ maxZ X
  | [], _, _, hz => nomatch hz
  | [x], _, _, hz => by
      simp only [List.mem_singleton] at hz; subst hz; exact ⟨Int.le_refl _, Int.le_refl _⟩
  | x :: y :: rest, z, hs, hz => by
      have htail := isSortedZ_tail hs
      cases hz with
      | head =>
          have hmm := minZ_le_maxZ_of_sorted (by simp) hs
          exact ⟨Int.le_refl _, hmm⟩
      | tail _ hmem =>
          have ih := mem_bounds_of_sorted htail hmem
          have hxy : x < z := isSortedZ_imp_gt_all hs z hmem
          simp only [minZ, maxZ] at ih ⊢
          omega

theorem minZ_mem_of_ne_nil : ∀ {X : SetZ}, X ≠ [] → minZ X ∈ X
  | [], h => absurd rfl h
  | _ :: _, _ => List.Mem.head _

theorem maxZ_mem_of_ne_nil : ∀ {X : SetZ}, X ≠ [] → maxZ X ∈ X
  | [], h => absurd rfl h
  | [_], _ => List.Mem.head _
  | _ :: y :: rest, _ => List.Mem.tail _ (maxZ_mem_of_ne_nil (X := y :: rest) (by simp))

theorem apStepZ_pos_of_sorted {X : SetZ} (hs : isSortedZ X = true) (hlen : 2 ≤ X.length) :
    0 < apStepZ X := by
  cases X with
  | nil => simp at hlen
  | cons _ xs =>
      cases xs with
      | nil => simp at hlen
      | cons _ _ =>
          simp only [isSortedZ, Bool.and_eq_true, decide_eq_true_eq] at hs
          simp only [apStepZ]; omega

theorem isAPStepAux_mem_iff {d : Int} (hd : 0 < d) :
    ∀ {X : SetZ}, X ≠ [] → isAPStepAux d X = true →
      ∀ z : Int, (z ∈ X ↔ minZ X ≤ z ∧ z ≤ maxZ X ∧ (z - minZ X) % d = 0)
  | [], h, _, _ => absurd rfl h
  | [_], _, _, z => by
      simp only [List.mem_singleton, minZ, maxZ]
      constructor
      · rintro rfl; simp
      · rintro ⟨_, _, _⟩; omega
  | a :: b :: rest, _, hap, z => by
      simp only [isAPStepAux, Bool.and_eq_true, decide_eq_true_eq] at hap
      have hba : b = a + d := by omega
      subst hba
      have ih_self := isAPStepAux_mem_iff hd (X := (a + d) :: rest) (by simp) hap.2 (a + d)
      have ih := isAPStepAux_mem_iff hd (X := (a + d) :: rest) (by simp) hap.2 z
      simp only [List.mem_cons, minZ, maxZ] at ih_self ih ⊢
      constructor
      · rintro (rfl | hmem)
        · have hmax := (ih_self.1 (Or.inl trivial)).2.1
          refine ⟨Int.le_refl _, by omega, by simp⟩
        · rcases ih.1 hmem with ⟨_, h2, hmod⟩
          have hshift : z - a = (z - (a + d)) + d := by omega
          rw [hshift, Int.add_emod_right]
          exact ⟨by omega, h2, hmod⟩
      · rintro ⟨h1, h2, hmod⟩
        by_cases hlt : z < a + d
        · left
          have hrem : (z - a) % d = z - a := Int.emod_eq_of_lt (by omega) (by omega)
          omega
        · right
          refine ih.2 ⟨by omega, h2, ?_⟩
          have hshift : z - a = (z - (a + d)) + d := by omega
          rw [hshift, Int.add_emod_right] at hmod
          exact hmod

theorem canon_ap_mem_iff_setZ {X : SetZ}
    (hs : isSortedZ X = true) (hap : isAPZ X = true) (hlen : 2 ≤ X.length) :
    ∀ z : Int, z ∈ X ↔ minZ X ≤ z ∧ z ≤ maxZ X ∧ (z - minZ X) % apStepZ X = 0 := by
  have hd : 0 < apStepZ X := apStepZ_pos_of_sorted hs hlen
  cases X with
  | nil => simp at hlen
  | cons _ xs =>
      cases xs with
      | nil => simp at hlen
      | cons _ _ =>
          intro z; exact isAPStepAux_mem_iff hd (by simp) hap z

theorem canon_ap_span_eq_len_sub_one_mul_step :
    ∀ {X : SetZ}, isSortedZ X = true → isAPZ X = true → 2 ≤ X.length →
      maxZ X - minZ X = ((X.length - 1 : Nat) : Int) * apStepZ X
  | [], _, _, hlen => by simp at hlen
  | [_], _, _, hlen => by simp at hlen
  | [x, y], _, _, _ => by simp only [maxZ, minZ, List.length, apStepZ]; omega
  | x :: y :: z :: rest, hs, hap, _ => by
      have hsTail : isSortedZ (y :: z :: rest) = true := isSortedZ_tail hs
      simp only [isAPZ, isAPStepAux, Bool.and_eq_true, decide_eq_true_eq] at hap
      have hapTail : isAPZ (y :: z :: rest) = true := by
        change isAPStepAux (z - y) (y :: z :: rest) = true
        rw [hap.2.1]; simp [isAPStepAux, hap.2.1, hap.2.2]
      have ih := canon_ap_span_eq_len_sub_one_mul_step hsTail hapTail (by simp)
      have hstep : apStepZ (y :: z :: rest) = y - x := by simp only [apStepZ]; exact hap.2.1
      rw [hstep] at ih
      have hmax : maxZ (x :: y :: z :: rest) = maxZ (y :: z :: rest) := rfl
      have hmin : minZ (x :: y :: z :: rest) = x := rfl
      have hminT : minZ (y :: z :: rest) = y := rfl
      have hstX : apStepZ (x :: y :: z :: rest) = y - x := rfl
      rw [hmax, hmin, hstX]
      rw [hminT] at ih
      have hlenCast : (((x :: y :: z :: rest).length - 1 : Nat) : Int) =
          (((y :: z :: rest).length - 1 : Nat) : Int) + 1 := by simp only [List.length]; omega
      rw [hlenCast, Int.add_mul, Int.one_mul]; omega

theorem canon_ap_eq_of_min_max_step_setZ {X1 X2 : SetZ}
    (hs1 : isSortedZ X1 = true) (hap1 : isAPZ X1 = true) (hl1 : 2 ≤ X1.length)
    (hs2 : isSortedZ X2 = true) (hap2 : isAPZ X2 = true) (hl2 : 2 ≤ X2.length)
    (hmin : minZ X1 = minZ X2) (hmax : maxZ X1 = maxZ X2) (hstep : apStepZ X1 = apStepZ X2) :
    X1 = X2 := by
  refine isSortedZ_ext_eq hs1 hs2 ?_
  intro z
  rw [canon_ap_mem_iff_setZ hs1 hap1 hl1 z, canon_ap_mem_iff_setZ hs2 hap2 hl2 z,
      hmin, hmax, hstep]

theorem coreSet_sub_member_audit :
    ∀ {B : FamZ} {X : SetZ}, X ∈ B → ∀ z ∈ coreSet B, z ∈ X
  | [], _, hX, _, _ => nomatch hX
  | [W], X, hX, z, hz => by
      simp only [List.mem_singleton] at hX; subst hX
      simp only [coreSet] at hz; exact (mem_mkSetZ_iff X z).1 hz
  | W :: Y0 :: Ys, X, hX, z, hz => by
      simp only [coreSet, interZ, List.mem_filter, memZ, decide_eq_true_eq] at hz
      cases hX with
      | head => exact (mem_mkSetZ_iff W z).1 hz.1
      | tail _ hTail => exact coreSet_sub_member_audit (B := Y0 :: Ys) hTail z hz.2

theorem isSortedZ_coreSet : ∀ (B : FamZ), isSortedZ (coreSet B) = true
  | [] => rfl
  | [X] => isSortedZ_mkSetZ X
  | X :: _ :: _ => isSortedZ_filter _ (isSortedZ_mkSetZ X)

/-! ## Bolum 2: AP-Gerceklestirilemezlik (|ntp|=1 Orbit Eliminasyonu) -/

theorem minZ_maxZ_diffZ_singleton_of_interior {M : SetZ} {y : Int}
    (hsM : isSortedZ M = true) (hNe : M ≠ [])
    (hyMin : minZ M < y) (hyMax : y < maxZ M) :
    diffZ M [y] ≠ [] ∧
    minZ (diffZ M [y]) = minZ M ∧
    maxZ (diffZ M [y]) = maxZ M := by
  have hsA : isSortedZ (diffZ M [y]) = true := isSortedZ_filter _ hsM
  have hMinInA : minZ M ∈ diffZ M [y] := by
    unfold diffZ
    rw [List.mem_filter, Bool.not_eq_true', memZ, decide_eq_false_iff_not, List.mem_singleton]
    exact ⟨minZ_mem_of_ne_nil hNe, by omega⟩
  have hMaxInA : maxZ M ∈ diffZ M [y] := by
    unfold diffZ
    rw [List.mem_filter, Bool.not_eq_true', memZ, decide_eq_false_iff_not, List.mem_singleton]
    exact ⟨maxZ_mem_of_ne_nil hNe, by omega⟩
  have hANe : diffZ M [y] ≠ [] := by intro hNil; rw [hNil] at hMinInA; nomatch hMinInA
  have hASubM : ∀ z ∈ diffZ M [y], z ∈ M := fun _ hz => (List.mem_filter.1 hz).1
  have hMinBounds := mem_bounds_of_sorted hsA hMinInA
  have hMinAInM := mem_bounds_of_sorted hsM (hASubM (minZ (diffZ M [y])) (minZ_mem_of_ne_nil hANe))
  have hMaxBounds := mem_bounds_of_sorted hsA hMaxInA
  have hMaxAInM := mem_bounds_of_sorted hsM (hASubM (maxZ (diffZ M [y])) (maxZ_mem_of_ne_nil hANe))
  exact ⟨hANe, by omega, by omega⟩

theorem two_interior_ap_erasures_impossible_famZ {M : SetZ} {y1 y2 : Int}
    (hsM : isSortedZ M = true) (hlen4 : 4 ≤ M.length)
    (hy1 : y1 ∈ M) (hy2 : y2 ∈ M) (hne12 : y1 ≠ y2)
    (hMin1 : minZ M < y1) (hMax1 : y1 < maxZ M)
    (hMin2 : minZ M < y2) (hMax2 : y2 < maxZ M)
    (hap1 : isAPZ (diffZ M [y1]) = true)
    (hap2 : isAPZ (diffZ M [y2]) = true) : False := by
  have hMNe : M ≠ [] := by intro h; rw [h] at hlen4; simp at hlen4
  let A1 := diffZ M [y1]
  let A2 := diffZ M [y2]
  have hs1 : isSortedZ A1 = true := isSortedZ_filter _ hsM
  have hs2 : isSortedZ A2 = true := isSortedZ_filter _ hsM
  have hEqFilt : ∀ (u : Int), diffZ M [u] = M.filter (fun x => !(decide (x = u))) := by
    intro u; unfold diffZ memZ; simp only [List.mem_singleton]
  have hLen1 : A1.length + 1 = M.length := by
    dsimp [A1]; rw [hEqFilt y1]; exact length_remove_eq_sub_one y1 (isSortedZ_nodup hsM) hy1
  have hLen2 : A2.length + 1 = M.length := by
    dsimp [A2]; rw [hEqFilt y2]; exact length_remove_eq_sub_one y2 (isSortedZ_nodup hsM) hy2
  have hLenEq : A1.length = A2.length := by omega
  have hLen2_1 : 2 ≤ A1.length := by omega
  have hLen2_2 : 2 ≤ A2.length := by omega
  rcases minZ_maxZ_diffZ_singleton_of_interior hsM hMNe hMin1 hMax1 with ⟨_, hMinA1, hMaxA1⟩
  rcases minZ_maxZ_diffZ_singleton_of_interior hsM hMNe hMin2 hMax2 with ⟨_, hMinA2, hMaxA2⟩
  have hSpan1 := canon_ap_span_eq_len_sub_one_mul_step hs1 hap1 hLen2_1
  have hSpan2 := canon_ap_span_eq_len_sub_one_mul_step hs2 hap2 hLen2_2
  have hMulEq : ((A1.length - 1 : Nat) : Int) * apStepZ A1 =
      ((A1.length - 1 : Nat) : Int) * apStepZ A2 := by
    dsimp only [A1, A2] at *
    rw [← hSpan1, hMinA1, hMaxA1, ← hMinA2, ← hMaxA2, hSpan2, hLenEq]
  have hStepEq : apStepZ A1 = apStepZ A2 := by
    have hKPos : 0 < ((A1.length - 1 : Nat) : Int) := by omega
    by_cases hlt : apStepZ A1 < apStepZ A2
    · have := Int.mul_lt_mul_of_pos_left hlt hKPos; omega
    · by_cases hgt : apStepZ A2 < apStepZ A1
      · have := Int.mul_lt_mul_of_pos_left hgt hKPos; omega
      · omega
  have hA1EqA2 : A1 = A2 :=
    canon_ap_eq_of_min_max_step_setZ hs1 hap1 hLen2_1 hs2 hap2 hLen2_2
      (hMinA1.trans hMinA2.symm) (hMaxA1.trans hMaxA2.symm) hStepEq
  have hy1InA2 : y1 ∈ A2 := by
    dsimp [A2]; unfold diffZ
    rw [List.mem_filter, Bool.not_eq_true', memZ, decide_eq_false_iff_not, List.mem_singleton]
    exact ⟨hy1, hne12⟩
  rw [← hA1EqA2] at hy1InA2
  dsimp [A1] at hy1InA2; unfold diffZ at hy1InA2
  rw [List.mem_filter, Bool.not_eq_true', memZ, decide_eq_false_iff_not, List.mem_singleton] at hy1InA2
  exact hy1InA2.2 rfl

theorem cephe_b_coatom_four_in_Y_not_legalBFamZ {B : FamZ} {y1 y2 y3 y4 : Int}
    (hLB : legalBFamZ B = true)
    (hUB : uSet B ∈ B)
    (hy1 : y1 ∈ ySet B) (hy2 : y2 ∈ ySet B) (hy3 : y3 ∈ ySet B) (hy4 : y4 ∈ ySet B)
    (h12 : y1 < y2) (h23 : y2 < y3) (h34 : y3 < y4)
    (hC2 : diffZ (uSet B) [y2] ∈ B)
    (hC3 : diffZ (uSet B) [y3] ∈ B) : False := by
  let M := uSet B
  have hsM : isSortedZ M = true := isSortedZ_uSet B
  have hy1M : y1 ∈ M := (List.mem_filter.1 hy1).1
  have hy2M : y2 ∈ M := (List.mem_filter.1 hy2).1
  have hy3M : y3 ∈ M := (List.mem_filter.1 hy3).1
  have hy4M : y4 ∈ M := (List.mem_filter.1 hy4).1
  have hb1 := mem_bounds_of_sorted hsM hy1M
  have hb4 := mem_bounds_of_sorted hsM hy4M
  have hMin2 : minZ M < y2 := by omega
  have hMax2 : y2 < maxZ M := by omega
  have hMin3 : minZ M < y3 := by omega
  have hMax3 : y3 < maxZ M := by omega
  have hLen4 : 4 ≤ M.length := by
    have hs4 : isSortedZ [y1, y2, y3, y4] = true := by
      simp only [isSortedZ, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨h12, h23, h34, trivial⟩
    refine length_le_of_nodup_sub (isSortedZ_nodup hs4) ?_
    intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> assumption
  unfold legalBFamZ at hLB
  simp only [Bool.and_eq_true, List.all_eq_true] at hLB
  have hPairs := hLB.2
  have hInterSelf : ∀ (u : Int), u ∈ M → interZ M (diffZ M [u]) = diffZ M [u] ∧ M ≠ diffZ M [u] := by
    intro u huM
    refine ⟨?_, ?_⟩
    · refine isSortedZ_ext_eq (isSortedZ_filter _ hsM) (isSortedZ_filter _ hsM) (fun z => ?_)
      simp only [interZ, diffZ, List.mem_filter, memZ, Bool.not_eq_true',
        decide_eq_true_eq, decide_eq_false_iff_not]
      exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
    · intro hEq
      have huIn : u ∈ diffZ M [u] := hEq ▸ huM
      unfold diffZ at huIn
      rw [List.mem_filter, Bool.not_eq_true', memZ, decide_eq_false_iff_not, List.mem_singleton] at huIn
      exact huIn.2 rfl
  rcases hInterSelf y2 hy2M with ⟨hI2, hNe2⟩
  rcases hInterSelf y3 hy3M with ⟨hI3, hNe3⟩
  have hP2 := hPairs M hUB (diffZ M [y2]) hC2
  simp only [hNe2, ↓reduceIte, Bool.and_eq_true] at hP2
  rw [hI2] at hP2
  have hP3 := hPairs M hUB (diffZ M [y3]) hC3
  simp only [hNe3, ↓reduceIte, Bool.and_eq_true] at hP3
  rw [hI3] at hP3
  exact two_interior_ap_erasures_impossible_famZ hsM hLen4 hy2M hy3M (by omega)
    hMin2 hMax2 hMin3 hMax3 hP2.2 hP3.2

/-! ## Bolum 3: ETK-7E4EA57465B5 Evrensel Bad_c = [] Kapanisi ve Core-CrossAP kappa = [] Geometri Engeli -/

theorem mem_allPairsZ_of_lt : ∀ {s : SetZ} {u v : Int},
    isSortedZ s = true → u ∈ s → v ∈ s → u < v → [u, v] ∈ allPairsZ s
  | [], _, _, _, hu, _, _ => nomatch hu
  | x :: xs, u, v, hs, hu, hv, huv => by
      simp only [allPairsZ, List.mem_append, List.mem_map]
      cases hu with
      | head =>
          cases hv with
          | head => omega
          | tail _ hvxs => exact Or.inl ⟨v, hvxs, rfl⟩
      | tail _ huxs =>
          cases hv with
          | head =>
              have hxv : x < u := isSortedZ_imp_gt_all hs u huxs
              omega
          | tail _ hvxs =>
              exact Or.inr (mem_allPairsZ_of_lt (isSortedZ_tail hs) huxs hvxs huv)

theorem mem_allPairsZ_elems : ∀ {s p : SetZ},
    isSortedZ s = true → p ∈ allPairsZ s →
    ∃ u v : Int, u ∈ s ∧ v ∈ s ∧ u < v ∧ p = [u, v]
  | [], _, _, hp => nomatch hp
  | x :: xs, p, hs, hp => by
      simp only [allPairsZ, List.mem_append, List.mem_map] at hp
      rcases hp with ⟨v, hv, rfl⟩ | hpTail
      · exact ⟨x, v, List.Mem.head _, List.Mem.tail _ hv, isSortedZ_imp_gt_all hs v hv, rfl⟩
      · rcases mem_allPairsZ_elems (isSortedZ_tail hs) hpTail with ⟨u, v, hu, hv, huv, rfl⟩
        exact ⟨u, v, List.Mem.tail _ hu, List.Mem.tail _ hv, huv, rfl⟩

theorem mem_dedupFamAux_iff : ∀ (acc xs : FamZ) (q : SetZ),
    q ∈ dedupFamAux acc xs ↔ q ∈ acc ∨ q ∈ xs
  | acc, [], q => by simp [dedupFamAux]
  | acc, p :: ps, q => by
      simp only [dedupFamAux]
      by_cases hp : memFam p acc = true
      · rw [if_pos hp, mem_dedupFamAux_iff acc ps q, List.mem_cons]
        have hpIn : p ∈ acc := of_decide_eq_true hp
        constructor
        · rintro (h | h); exact Or.inl h; exact Or.inr (Or.inr h)
        · rintro (h | rfl | h); exact Or.inl h; exact Or.inl hpIn; exact Or.inr h
      · rw [if_neg hp, mem_dedupFamAux_iff (acc ++ [p]) ps q, List.mem_append, List.mem_singleton, List.mem_cons]
        constructor
        · rintro ((h | rfl) | h); exact Or.inl h; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr h)
        · rintro (h | rfl | h); exact Or.inl (Or.inl h); exact Or.inl (Or.inr rfl); exact Or.inr h

theorem mem_foldl_badPairs_iff (c : Int) :
    ∀ (Gs : FamZ) (acc : FamZ) (p : SetZ),
      p ∈ Gs.foldl (fun a L => dedupFamAux a (badPairsL L c)) acc ↔
      p ∈ acc ∨ ∃ L ∈ Gs, p ∈ badPairsL L c
  | [], acc, p => by simp
  | L :: Gs, acc, p => by
      simp only [List.foldl, mem_foldl_badPairs_iff c Gs _ p, mem_dedupFamAux_iff, List.mem_cons]
      constructor
      · rintro ((hAcc | hL) | ⟨M, hM, hPM⟩)
        · exact Or.inl hAcc
        · exact Or.inr ⟨L, Or.inl rfl, hL⟩
        · exact Or.inr ⟨M, Or.inr hM, hPM⟩
      · rintro (hAcc | ⟨M, rfl | hM, hPM⟩)
        · exact Or.inl (Or.inl hAcc)
        · exact Or.inl (Or.inr hPM)
        · exact Or.inr ⟨M, hM, hPM⟩

theorem insertZ_pair_lt_left {c u v : Int} (hcu : c < u) :
    insertZ c [u, v] = [c, u, v] := by
  simp only [insertZ, hcu, ↓reduceIte]

theorem insertZ_pair_lt_mid {c u v : Int} (huc : u < c) (hcv : c < v) :
    insertZ c [u, v] = [u, c, v] := by
  have h1 : ¬ (c < u) := by omega
  have h2 : ¬ (c = u) := by omega
  simp only [insertZ, h1, h2, hcv, ↓reduceIte]

theorem insertZ_pair_lt_right {c u v : Int} (_huv : u < v) (hvc : v < c) (huc : u < c) :
    insertZ c [u, v] = [u, v, c] := by
  have h1 : ¬ (c < u) := by omega
  have h2 : ¬ (c = u) := by omega
  have h3 : ¬ (c < v) := by omega
  have h4 : ¬ (c = v) := by omega
  simp only [insertZ, h1, h2, h3, h4, ↓reduceIte]

theorem isAPZ_three_eq {x y z : Int} (h : isAPZ [x, y, z] = true) : z - y = y - x := by
  simp only [isAPZ, isAPStepAux, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2.1

theorem no_zero_badPairs_ray_famZ {L : SetZ} {c : Int}
    (hsL : isSortedZ L = true) (hL3 : 3 ≤ L.length) (hcL : c ∉ L)
    (hBadNil : badPairsL L c = []) : False := by
  cases L with
  | nil => simp at hL3
  | cons a r1 =>
      cases r1 with
      | nil => simp at hL3
      | cons b r2 =>
          cases r2 with
          | nil => simp at hL3
          | cons e rest =>
              have hab : a < b := isSortedZ_imp_gt_all hsL b (List.Mem.head _)
              have hbe : b < e := isSortedZ_imp_gt_all (isSortedZ_tail hsL) e (List.Mem.head _)
              have hae : a < e := by omega
              have haL : a ∈ a :: b :: e :: rest := List.Mem.head _
              have hbL : b ∈ a :: b :: e :: rest := List.Mem.tail _ (List.Mem.head _)
              have heL : e ∈ a :: b :: e :: rest := List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
              have hcNeA : c ≠ a := fun h => hcL (h ▸ haL)
              have hcNeB : c ≠ b := fun h => hcL (h ▸ hbL)
              have hcNeE : c ≠ e := fun h => hcL (h ▸ heL)
              have hGood : ∀ u v : Int, u ∈ a :: b :: e :: rest → v ∈ a :: b :: e :: rest → u < v →
                  isAPZ (insertZ c [u, v]) = true := by
                intro u v hu hv huv
                cases hAp : isAPZ (insertZ c [u, v]) with
                | true => rfl
                | false =>
                    exfalso
                    have hpIn : [u, v] ∈ badPairsL (a :: b :: e :: rest) c := by
                      unfold badPairsL; rw [List.mem_filter]
                      exact ⟨mem_allPairsZ_of_lt hsL hu hv huv, by simp [hAp]⟩
                    rw [hBadNil] at hpIn; nomatch hpIn
              have h1 := hGood a b haL hbL hab
              have h2 := hGood a e haL heL hae
              have h3 := hGood b e hbL heL hbe
              by_cases hca : c < a
              · rw [insertZ_pair_lt_left hca] at h1 h2
                have e1 := isAPZ_three_eq h1
                have e2 := isAPZ_three_eq h2
                omega
              · by_cases hcb : c < b
                · have hac : a < c := by omega
                  rw [insertZ_pair_lt_mid hac hcb] at h1
                  rw [insertZ_pair_lt_mid hac (by omega)] at h2
                  have e1 := isAPZ_three_eq h1
                  have e2 := isAPZ_three_eq h2
                  omega
                · by_cases hce : c < e
                  · have hbc : b < c := by omega
                    rw [insertZ_pair_lt_mid (by omega) hce] at h2
                    rw [insertZ_pair_lt_mid hbc hce] at h3
                    have e2 := isAPZ_three_eq h2
                    have e3 := isAPZ_three_eq h3
                    omega
                  · have hec : e < c := by omega
                    rw [insertZ_pair_lt_right hae hec (by omega)] at h2
                    rw [insertZ_pair_lt_right hbe hec (by omega)] at h3
                    have e2 := isAPZ_three_eq h2
                    have e3 := isAPZ_three_eq h3
                    omega

theorem etk_7e4ea57465b5_badPairs_nil_forces_G_nil_and_hWin_eq_psi_famZ (B G : FamZ) (c : Int)
    (hCL : cLegalGFamZ G c = true) (hBadNil : badPairsG G c = []) :
    G = [] ∧ starSlackVal G c = 0 ∧ kappaSetFam B G c = [] ∧
    diffFam (ntpSet B) (badPairsG G c) = ntpSet B ∧
    hWinSymVal B G c = psiVal B := by
  have hGNil : G = [] := by
    cases hGC : G with
    | nil => rfl
    | cons L _ =>
        exfalso
        have hLG : L ∈ G := by rw [hGC]; exact List.Mem.head _
        unfold cLegalGFamZ at hCL
        simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', memZ,
          decide_eq_true_eq, decide_eq_false_iff_not] at hCL
        rcases hCL.1.2 L hLG with ⟨⟨hsL, hL3⟩, hcL⟩
        have hBLNil : badPairsL L c = [] := by
          cases hBL : badPairsL L c with
          | nil => rfl
          | cons p _ =>
              exfalso
              have hpL : p ∈ badPairsL L c := by rw [hBL]; exact List.Mem.head _
              have hpG : p ∈ badPairsG G c := by
                unfold badPairsG
                exact (mem_foldl_badPairs_iff c G [] p).2 (Or.inr ⟨L, hLG, hpL⟩)
              rw [hBadNil] at hpG; nomatch hpG
        exact no_zero_badPairs_ray_famZ hsL hL3 hcL hBLNil
  subst hGNil
  have hDiff : diffFam (ntpSet B) (badPairsG [] c) = ntpSet B := by
    unfold diffFam badPairsG
    rw [List.filter_eq_self]
    intro _ _; rfl
  refine ⟨rfl, rfl, rfl, hDiff, ?_⟩
  unfold hWinSymVal wSymVal winSubFam outBadFam diffFam badPairsG
  simp only [List.foldl, List.filter, List.length]
  omega

theorem len_ge_three_of_three_distinct {P : SetZ} {a b e : Int}
    (ha : a ∈ P) (hb : b ∈ P) (he : e ∈ P)
    (hab : a ≠ b) (hae : a ≠ e) (hbe : b ≠ e) : 3 ≤ P.length := by
  have hnd : NodupL [a, b, e] := by
    refine NodupL.cons ?_ (NodupL.cons ?_ (NodupL.cons (fun h => nomatch h) NodupL.nil))
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro (rfl | rfl); exact hab rfl; exact hae rfl
    · simp only [List.mem_singleton]; exact hbe
  have hSub : ∀ z ∈ [a, b, e], z ∈ P := by
    intro z hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  exact length_le_of_nodup_sub hnd hSub

theorem exists_mem_of_ne_nil : ∀ {xs : SetZ}, xs ≠ [] → ∃ z : Int, z ∈ xs
  | [], h => absurd rfl h
  | x :: _, _ => ⟨x, List.Mem.head _⟩

theorem etk_7e4ea57465b5_core_crossAP_obstruction_eliminates_kappa_famZ (B G : FamZ) (c : Int)
    (hLT : legalTripleFamZ B G c = true)
    (hG0 : g0Fam B G = [])
    (hNoAP3OnBad : ∀ L ∈ G, ∀ u v : Int, [u, v] ∈ badPairsL L c →
      ∀ P : SetZ, isSortedZ P = true → isAPZ P = true → 3 ≤ P.length →
      (∀ z ∈ P, z ∈ L) → u ∈ P → v ∈ P → False) :
    kappaSetFam B G c = [] := by
  unfold legalTripleFamZ crossAPFamZ at hLT
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, List.all_eq_true] at hLT
  rcases hLT with ⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hCLeg⟩, hCross⟩
  unfold cLegalGFamZ at hCLeg
  simp only [Bool.and_eq_true, List.all_eq_true] at hCLeg
  cases hK : kappaSetFam B G c with
  | nil => rfl
  | cons p _ =>
      exfalso
      have hpK : p ∈ kappaSetFam B G c := by rw [hK]; exact List.Mem.head _
      unfold kappaSetFam at hpK
      rw [List.mem_filter, memFam, decide_eq_true_eq] at hpK
      rcases hpK with ⟨hpBadG, hpNtp⟩
      unfold badPairsG at hpBadG
      rcases (mem_foldl_badPairs_iff c G [] p).1 hpBadG with hNil | ⟨L, hLG, hpBadL⟩
      · nomatch hNil
      · unfold ntpSet at hpNtp
        rw [List.mem_filter, Bool.and_eq_true] at hpNtp
        rcases mem_allPairsZ_elems (isSortedZ_uSet B) hpNtp.1 with ⟨u, v, _, _, huv, hpEq⟩
        subst hpEq
        have hCov := hpNtp.2.1; unfold covByFamZ at hCov; rw [List.any_eq_true] at hCov
        rcases hCov with ⟨W, hWB, hWuv⟩
        simp only [Bool.and_eq_true, memZ, decide_eq_true_eq] at hWuv
        have hAvd := hpNtp.2.2; unfold avdByFamZ at hAvd; rw [List.any_eq_true] at hAvd
        rcases hAvd with ⟨Z, hZB, hZuv⟩
        simp only [Bool.and_eq_true, Bool.not_eq_true', memZ, decide_eq_false_iff_not] at hZuv
        have huNotI : u ∉ coreSet B := fun hI => hZuv.1 (coreSet_sub_member_audit hZB u hI)
        have hvNotI : v ∉ coreSet B := fun hI => hZuv.2 (coreSet_sub_member_audit hZB v hI)
        have hLINe : interZ L (coreSet B) ≠ [] := by
          intro hNil
          have hInG0 : L ∈ g0Fam B G := by
            unfold g0Fam; rw [List.mem_filter]; exact ⟨hLG, by rw [hNil]; rfl⟩
          rw [hG0] at hInG0; nomatch hInG0
        rcases exists_mem_of_ne_nil hLINe with ⟨i0, hi0LI⟩
        unfold interZ at hi0LI; rw [List.mem_filter, memZ, decide_eq_true_eq] at hi0LI
        have hi0W : i0 ∈ W := coreSet_sub_member_audit hWB i0 hi0LI.2
        have hsL : isSortedZ L = true := ((hCLeg.1.2 L hLG).1).1
        have hBadLC := hpBadL; unfold badPairsL at hBadLC
        rcases mem_allPairsZ_elems hsL (List.mem_filter.1 hBadLC).1 with ⟨u1, v1, hu1L, hv1L, _, hPEq⟩
        injection hPEq with huEq hTEq
        injection hTEq with hvEq _
        have huL : u ∈ L := huEq ▸ hu1L
        have hvL : v ∈ L := hvEq ▸ hv1L
        have hsP : isSortedZ (interZ L W) = true := isSortedZ_filter _ hsL
        have hapP : isAPZ (interZ L W) = true := (hCross L hLG W hWB).2
        have huP : u ∈ interZ L W := by
          unfold interZ; rw [List.mem_filter, memZ, decide_eq_true_eq]; exact ⟨huL, hWuv.1⟩
        have hvP : v ∈ interZ L W := by
          unfold interZ; rw [List.mem_filter, memZ, decide_eq_true_eq]; exact ⟨hvL, hWuv.2⟩
        have hi0P : i0 ∈ interZ L W := by
          unfold interZ; rw [List.mem_filter, memZ, decide_eq_true_eq]; exact ⟨hi0LI.1, hi0W⟩
        have hPLen3 : 3 ≤ (interZ L W).length :=
          len_ge_three_of_three_distinct huP hvP hi0P (by omega)
            (fun h => huNotI (h ▸ hi0LI.2)) (fun h => hvNotI (h ▸ hi0LI.2))
        exact hNoAP3OnBad L hLG u v hpBadL (interZ L W) hsP hapP hPLen3
          (fun _ hz => (List.mem_filter.1 hz).1) huP hvP

theorem symWindow_no_ap3_subset_famZ {P : SetZ} {c d : Int}
    (hd : 0 < d) (hsP : isSortedZ P = true) (hapP : isAPZ P = true) (hLen3 : 3 ≤ P.length)
    (hSub : ∀ z ∈ P, z ∈ [c - 2 * d, c - d, c + d, c + 2 * d]) : False := by
  cases P with
  | nil => simp at hLen3
  | cons p0 r1 =>
      cases r1 with
      | nil => simp at hLen3
      | cons p1 r2 =>
          cases r2 with
          | nil => simp at hLen3
          | cons p2 _ =>
              have hp01 : p0 < p1 := isSortedZ_imp_gt_all hsP p1 (List.Mem.head _)
              have hp12 : p1 < p2 := isSortedZ_imp_gt_all (isSortedZ_tail hsP) p2 (List.Mem.head _)
              simp only [isAPZ, isAPStepAux, Bool.and_eq_true, decide_eq_true_eq] at hapP
              have hStepEq : p2 - p1 = p1 - p0 := hapP.2.1
              have m0 := hSub p0 (List.Mem.head _)
              have m1 := hSub p1 (List.Mem.tail _ (List.Mem.head _))
              have m2 := hSub p2 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
              simp only [List.mem_cons, List.not_mem_nil, or_false] at m0 m1 m2
              rcases m0 with h0 | h0 | h0 | h0 <;>
              rcases m1 with h1 | h1 | h1 | h1 <;>
              rcases m2 with h2 | h2 | h2 | h2 <;>
              omega

theorem etk_7e4ea57465b5_subWindow_regime_unconditional_kappa_nil_famZ (B G : FamZ) (c : Int)
    (hLT : legalTripleFamZ B G c = true)
    (hG0 : g0Fam B G = [])
    (hSubWin : ∀ L ∈ G, ∃ d : Int, 0 < d ∧ ∀ z ∈ L, z ∈ [c - 2 * d, c - d, c + d, c + 2 * d]) :
    kappaSetFam B G c = [] := by
  refine etk_7e4ea57465b5_core_crossAP_obstruction_eliminates_kappa_famZ B G c hLT hG0 ?_
  intro L hLG _ _ _ P hsP hapP hLen3 hPSubL _ _
  rcases hSubWin L hLG with ⟨d, hd, hLSub⟩
  exact symWindow_no_ap3_subset_famZ hd hsP hapP hLen3 (fun z hz => hLSub z (hPSubL z hz))

/-! ## Bolum 4: Soyut SAT Karsi-Modeller (CE-ETK-A, CE-ETK-B2), Geometrik Eleme ve Keskinlik Sertifikalari -/

def famB7Y5_abs_ntp1 : FamZ := [
  [-4, -3, -1, 1, 2, 3, 5],
  [-3, -1, 1, 2, 3, 5],
  [-4, -1, 1, 2, 3, 5],
  [-4, -3, 1, 2, 3, 5],
  [-4, -3, -1, 1, 3, 5],
  [-4, -3, -1, 1, 2, 3],
  [-4, -3, 1, 3, 5]
]

def famG_abs_1ray : FamZ := [[-1, 1, 2]]

def famB7Y5_abs_ntp2 : FamZ := [
  [-1, 3, 4, 6],
  [-1, 2, 3, 4],
  [-2, -1, 3, 4],
  [-3, -1, 3, 4],
  [-3, -1, 3, 4, 6],
  [-4, -1, 3, 4],
  [-4, -1, 2, 3, 4]
]

def famG_abs_2ray : FamZ := [[-3, 3, 6], [-4, 2, 4]]

def famB7Y5_ceD48B_ntp2 : FamZ := [
  [-8, -2, 4], [-2, 1, 4], [-8, -2, 1, 4],
  [-2, 4, 10], [-8, -2, 4, 10], [-2, 4, 16], [-2, 4, 22]
]

def famG_ceD48B : FamZ := [[-4, -2, 4], [-2, 1, 2]]

def famB7_ceE : FamZ := [
  [-6, 0, 6, 12], [0, 6, 12, 18], [-12, -6, 0, 6, 12],
  [-12, -6, 0, 6, 12, 18], [-18, -12, -6, 0, 6, 12],
  [-18, -12, -6, 0, 6, 12, 18], [-24, -18, -12, -6, 0, 6, 12, 18]
]

def famG_ceE : FamZ := [[-24, -18, -12, -6, 0, 6, 12, 18]]

def famB7Y5_ceD48D_b1 : FamZ := [
  [1, 3, 4, 5], [2, 3, 5], [1, 3, 5],
  [3, 4, 5], [3, 4, 5, 6], [1, 3, 5, 7], [3, 4, 5, 6, 7]
]

def famG_ceD48D : FamZ := [[1, 2, 4]]

def famB7Y5_ceD48E_nocross : FamZ := [
  [-4, 4, 12], [-4, -2, 4, 12], [-4, 4, 12, 20],
  [-4, 4, 12, 20, 28], [-4, 12, 28], [-20, -4, 12], [-20, -4, 12, 28]
]

def famG_ceD48A : FamZ := [[-4, -2, 4]]

set_option maxRecDepth 4096 in
theorem etk_7e4ea57465b5_abstract_countermodels_and_sharpness_decomposition_famZ :
    (nodupB famB7Y5_abs_ntp1 = true ∧
     famB7Y5_abs_ntp1.all isSortedZ = true ∧
     famB7Y5_abs_ntp1.length = 7 ∧
     (coreSet famB7Y5_abs_ntp1).length = 2 ∧
     (ySet famB7Y5_abs_ntp1).length = 5 ∧
     memFam (coreSet famB7Y5_abs_ntp1) famB7Y5_abs_ntp1 = false ∧
     memZ 0 (uSet famB7Y5_abs_ntp1) = false ∧
     cLegalGFamZ famG_abs_1ray 0 = true ∧
     g0Fam famB7Y5_abs_ntp1 famG_abs_1ray = [] ∧
     crossNonemptyFamZ famB7Y5_abs_ntp1 famG_abs_1ray = true ∧
     (ntpSet famB7Y5_abs_ntp1).length = 1 ∧
     psiVal famB7Y5_abs_ntp1 = 0 ∧
     starSlackVal famG_abs_1ray 0 = 0 ∧
     diffFam (ntpSet famB7Y5_abs_ntp1) (badPairsG famG_abs_1ray 0) = [] ∧
     hWinSymVal famB7Y5_abs_ntp1 famG_abs_1ray 0 = -1 ∧
     psiPlusVal famB7Y5_abs_ntp1 famG_abs_1ray 0 = -1 ∧
     legalBFamZ famB7Y5_abs_ntp1 = false ∧
     crossAPFamZ famB7Y5_abs_ntp1 famG_abs_1ray = false) ∧
    (nodupB famB7Y5_abs_ntp2 = true ∧
     famB7Y5_abs_ntp2.all isSortedZ = true ∧
     famB7Y5_abs_ntp2.length = 7 ∧
     (coreSet famB7Y5_abs_ntp2).length = 3 ∧
     (ySet famB7Y5_abs_ntp2).length = 5 ∧
     memFam (coreSet famB7Y5_abs_ntp2) famB7Y5_abs_ntp2 = false ∧
     memZ 0 (uSet famB7Y5_abs_ntp2) = false ∧
     cLegalGFamZ famG_abs_2ray 0 = true ∧
     g0Fam famB7Y5_abs_ntp2 famG_abs_2ray = [] ∧
     crossNonemptyFamZ famB7Y5_abs_ntp2 famG_abs_2ray = true ∧
     (ntpSet famB7Y5_abs_ntp2).length = 2 ∧
     psiVal famB7Y5_abs_ntp2 = 1 ∧
     starSlackVal famG_abs_2ray 0 = 0 ∧
     diffFam (ntpSet famB7Y5_abs_ntp2) (badPairsG famG_abs_2ray 0) = [] ∧
     hWinSymVal famB7Y5_abs_ntp2 famG_abs_2ray 0 = -1 ∧
     psiPlusVal famB7Y5_abs_ntp2 famG_abs_2ray 0 = -1 ∧
     crossAPFamZ famB7Y5_abs_ntp2 famG_abs_2ray = false) ∧
    (legalTripleFamZ famB7Y5_ceD48B_ntp2 famG_ceD48B 0 = true ∧
     g0Fam famB7Y5_ceD48B_ntp2 famG_ceD48B = [] ∧
     starSlackVal famG_ceD48B 0 = 0 ∧
     kappaSetFam famB7Y5_ceD48B_ntp2 famG_ceD48B 0 = [] ∧
     (diffFam (ntpSet famB7Y5_ceD48B_ntp2) (badPairsG famG_ceD48B 0)).length = 2 ∧
     hWinSymVal famB7Y5_ceD48B_ntp2 famG_ceD48B 0 = 1 ∧
     psiPlusVal famB7Y5_ceD48B_ntp2 famG_ceD48B 0 = 4) ∧
    (legalTripleFamZ famB7_ceE famG_ceE 5 = true ∧
     g0Fam famB7_ceE famG_ceE = [] ∧
     diffFam (ntpSet famB7_ceE) (badPairsG famG_ceE 5) = [] ∧
     starSlackVal famG_ceE 5 = 27 ∧
     hWinSymVal famB7_ceE famG_ceE 5 = 26 ∧
     psiPlusVal famB7_ceE famG_ceE 5 = 26 ∧
     legalTripleFamZ famB7Y5_ceD48B_ntp2 [] 0 = true ∧
     starSlackVal [] 0 = 0 ∧
     badPairsG [] 0 = [] ∧
     hWinSymVal famB7Y5_ceD48B_ntp2 [] 0 = 1 ∧
     psiPlusVal famB7Y5_ceD48B_ntp2 [] 0 = 1) ∧
    (legalTripleFamZ famB7Y5_ceD48D_b1 famG_ceD48D 0 = true ∧
     (g0Fam famB7Y5_ceD48D_b1 famG_ceD48D).length = 1 ∧
     starSlackVal famG_ceD48D 0 = 0 ∧
     (kappaSetFam famB7Y5_ceD48D_b1 famG_ceD48D 0).length = 1 ∧
     legalBFamZ famB7Y5_ceD48E_nocross = true ∧
     cLegalGFamZ famG_ceD48A 0 = true ∧
     g0Fam famB7Y5_ceD48E_nocross famG_ceD48A = [] ∧
     crossAPFamZ famB7Y5_ceD48E_nocross famG_ceD48A = false ∧
     starSlackVal famG_ceD48A 0 = 0 ∧
     (kappaSetFam famB7Y5_ceD48E_nocross famG_ceD48A 0).length = 1) :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
   ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
   ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
   ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
   ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

theorem ce_etk_A_eliminated_by_legalB_and_crossAP_famZ :
    legalBFamZ famB7Y5_abs_ntp1 = false ∧
    crossAPFamZ famB7Y5_abs_ntp1 famG_abs_1ray = false ∧
    legalTripleFamZ famB7Y5_abs_ntp1 famG_abs_1ray 0 = false ∧
    isAPZ (interZ [-4, -1, 1, 2, 3, 5] [-4, -3, -1, 1, 3, 5]) = false ∧
    isAPZ (interZ [-1, 1, 2] [-4, -3, -1, 1, 2, 3, 5]) = false :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem ce_etk_B2_eliminated_by_crossAP_famZ :
    (ntpSet famB7Y5_abs_ntp2).length = 2 ∧
    psiVal famB7Y5_abs_ntp2 = 1 ∧
    crossNonemptyFamZ famB7Y5_abs_ntp2 famG_abs_2ray = true ∧
    crossAPFamZ famB7Y5_abs_ntp2 famG_abs_2ray = false ∧
    legalTripleFamZ famB7Y5_abs_ntp2 famG_abs_2ray 0 = false ∧
    isAPZ (interZ [-3, 3, 6] [-3, -1, 3, 4, 6]) = false ∧
    isAPZ (interZ [-4, 2, 4] [-4, -1, 2, 3, 4]) = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

#print axioms two_interior_ap_erasures_impossible_famZ
#print axioms cephe_b_coatom_four_in_Y_not_legalBFamZ
#print axioms etk_7e4ea57465b5_badPairs_nil_forces_G_nil_and_hWin_eq_psi_famZ
#print axioms etk_7e4ea57465b5_core_crossAP_obstruction_eliminates_kappa_famZ
#print axioms symWindow_no_ap3_subset_famZ
#print axioms etk_7e4ea57465b5_subWindow_regime_unconditional_kappa_nil_famZ
#print axioms etk_7e4ea57465b5_abstract_countermodels_and_sharpness_decomposition_famZ
#print axioms ce_etk_A_eliminated_by_legalB_and_crossAP_famZ
#print axioms ce_etk_B2_eliminated_by_crossAP_famZ
