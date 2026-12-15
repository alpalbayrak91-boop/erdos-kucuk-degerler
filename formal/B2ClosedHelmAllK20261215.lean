/-
  KANIT KURALLARI KAPSAM BEYANI (IS-B2-CH-ALLK-LEAN-20261221 Bolum A - DVR-8202B02701C5)
  Dosya     : formal/B2ClosedHelmAllK20261215.lean
  Tarih     : 2026-12-15
  Kaynak Ep : episode:V15-TUR-20261215065022-D94FFB ve episode:V15-TUR-20261215100211-9F8DAC
  Derleyici : Pure-Init Lean 4 (--trust=0, sifir Mathlib, sifir sorry, sifir axiom, sifir decide)

  1. BU DOSYADA EVRENSEL OLARAK KANITLANANLAR (SIFIR decide, TUM n VE k PARAMETRELERI ICIN):
     - B2ConcentricRadialCompact.lean ile birebir uyumlu cizge ve 2-burning semantigi
       (`SimpleGraph`, `helmGraph`, `closedHelmGraph`, `propStep`, `roundStep`, `runRounds`,
       `AllBlue`, `BurnsIn`) ve iki-yonlu evrensel tamsayi tavan karekok spesifikasyonu
       (`T01_ceilSqrt_exact_spec`).
     - Kapali Migfer `CH_n` sektor dinamigi (`SectorState`, `sectorProp`, `sectorRound`,
       `sectorRun`, `SectorAllBlue`, `SectorBurnsIn`) uzerinde:
       * `T02_sector_final_outer_count`: Tum `n >= 1` ve `seq = init ++ [last]` icin son tur
         yayilimi `B'_k = sectorProp n (sectorRun n init)` sonunda `n <= countUpTo n B'_k.Y + 1`
         ve `2 * n <= 2 * countUpTo n B'_k.Y + 2`.
       * `T03_outerPerim_eq_card_add_lcomp` ve `T04_outerLComp_eq_outerRComp`: Tum `n >= 1` icin
         dis-cember cevre ozdesligi `outerPerim n Y = countUpTo n Y + outerLComp n Y` ve
         sol/sag bilesen siniri esitligi `outerLComp n Y = outerRComp n Y`.
       * `T05_outerPerim_prop_le` ve `T06_outerLComp_prop_le`: Tum `n >= 1` icin tek yayilim
         adiminda dis-derece-3 cevre-akis ust siniri
         `outerPerim n (sectorProp n st).Y <= outerPerim n st.Y + 2 * outerLComp n st.Y`
         ve dongusel akis teleskopuyla dis bilesen sayisi monotonlugu
         `outerLComp n (sectorProp n st).Y <= outerLComp n st.Y`.
       * `T07_outer_roundStep_bounds` ve `T08_outer_ring_fortress`: Tek kaynak ekleme sicrama
         sinirlari ve `n >= 2` icin son turdan once dis cembere dogrudan en az bir kaynak
         konulmadan `CH_n` cizgesinin asla tamamen yanamayacagi (`1 <= outerSrcCount init`).
       * `T09_post_hub_inner_decoupling`: Merkez yandiktan sonra (`hub = true`) turetilmis dis
         dugumlerin ic cember yayilimini dogrusal 1B komsuluk otesinde hizlandiramayacagi.
       * `T10_cyclic_3col_flux_telescope`: Tum `n >= 1` icin genel 3-sutun `Nat` potansiyeli ve
         4-sutun dongusel Bellman-Ford `Nat` akis teleskop teoremi.
       * `T11_all_k_ge9_regime_inequalities`, `T12_p1_scale33_universal_closure`,
         `T13_p2_scale11_universal_closure`, `T14_closedHelm_lower_bound_from_capacity` ve
         `T15_closedHelm_optimal_radius_sandwich`: Olcek-33 (`P1`, tum `k >= 4` icin
         `66 * n <= 66 * ((k - 3)^2 + 3) + 51 -> n <= (k - 3)^2 + 3`) ve Olcek-11 (`P2`, `3P`
         kipinde tum `k >= 11` icin `22 * n <= 22 * (k - 8)^2 + 208 * (k - 8) + 664 <
         22 * ((k - 3)^2 + 4) -> n <= (k - 3)^2 + 3`, ayrica `k = 9` icin `n <= 40` ve `k = 10`
         icin `n <= 53`) potansiyel kapanislari, gec-merkez (`3*k + 6 <= (k-3)^2 + 3`),
         merkez-oncesi `m`-dis-kaynak gecikme acigi, cift-ic-tohum gecisi ve `n >= 40` icin
         `10 <= k` ile `ceilSqrt (n - 3) + 3 <= k` ve iki-tarafli optimal yaricap sandvici.

  2. DURUST KAPSAM SINIRI (BU LEAN DOSYASINDA IDDIA EDILMEYEN SONLU TABLO KAPANISLARI):
     - `3P` (`r_c = 3` yayilimla merkez yakma) kipinde coklu-kopya kesirli yogunluk limiti
       `k = 9` icin `356 / 9 = 39.555... > 39` ve `k = 10` icin `573 / 11 = 52.0909... > 52`
       oldugundan (oysa `k = 11` icin `732 / 11 = 66.5454... < 67`), herhangi bir sonlu-pencere
       yerel potansiyeli `3P` kipini tam `k = 11` esiginde kapatir; tek-kopya `(k = 9, n = 40, 3P)`
       ve `(k = 10, n = 53, 3P)` noktalari ile `P1`/`P2` 1024-pencere Bellman-Ford `Nat` akis
       tablolari ve `k <= 8` sonlu DP/CaDiCaL195 kontrolleri `tools/b2_closed_helm_allk_20261215.py`
       icinde dogrulanmistir.
-/
-- SCOPE_END

namespace AlpLab.B2ClosedHelmAllK

/-! ### Bolum 1: Sifir-`decide` Bool/Nat Yardimcilari ve `CH_n` Cizge Semantigi -/

def b2n (b : Bool) : Nat := if b then 1 else 0

theorem b2n_le_one (b : Bool) : b2n b <= 1 := by
  cases b
  · exact Nat.zero_le 1
  · exact Nat.le_refl 1

def natEqBool : Nat -> Nat -> Bool
  | 0, 0 => true
  | a + 1, b + 1 => natEqBool a b
  | _, _ => false

theorem natEqBool_refl : ∀ a : Nat, natEqBool a a = true
  | 0 => rfl
  | a + 1 => natEqBool_refl a

theorem natEqBool_comm : ∀ a b : Nat, natEqBool a b = natEqBool b a
  | 0, 0 => rfl
  | 0, _ + 1 => rfl
  | _ + 1, 0 => rfl
  | a + 1, b + 1 => natEqBool_comm a b

theorem natEqBool_eq : ∀ a b : Nat, natEqBool a b = true -> a = b
  | 0, 0, _ => rfl
  | 0, _ + 1, h => Bool.noConfusion h
  | _ + 1, 0, h => Bool.noConfusion h
  | a + 1, b + 1, h => congrArg Nat.succ (natEqBool_eq a b h)

theorem natEqBool_false_of_ne : ∀ a b : Nat, a ≠ b -> natEqBool a b = false
  | 0, 0, hne => absurd rfl hne
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, _ => rfl
  | a + 1, b + 1, hne => natEqBool_false_of_ne a b (fun h => hne (congrArg Nat.succ h))

def natLeBool : Nat -> Nat -> Bool
  | 0, _ => true
  | _ + 1, 0 => false
  | a + 1, b + 1 => natLeBool a b

theorem natLeBool_true : ∀ a b : Nat, natLeBool a b = true -> a <= b
  | 0, _, _ => Nat.zero_le _
  | _ + 1, 0, h => Bool.noConfusion h
  | a + 1, b + 1, h => Nat.succ_le_succ (natLeBool_true a b h)

theorem natLeBool_false : ∀ a b : Nat, natLeBool a b = false -> b < a
  | 0, _, h => Bool.noConfusion h
  | _ + 1, 0, _ => Nat.zero_lt_succ _
  | a + 1, b + 1, h => Nat.succ_lt_succ (natLeBool_false a b h)

structure SimpleGraph (N : Nat) where
  adj : Fin N -> Fin N -> Bool
  symm : ∀ u v : Fin N, adj u v = adj v u
  irrefl : ∀ v : Fin N, adj v v = false

def cycAdj (n i j : Nat) : Bool :=
  !(natEqBool i j) && (natEqBool ((i + 1) % n) j || natEqBool ((j + 1) % n) i)

theorem cycAdj_symm (n i j : Nat) : cycAdj n i j = cycAdj n j i := by
  unfold cycAdj
  rw [natEqBool_comm i j, Bool.or_comm]

theorem cycAdj_irrefl (n i : Nat) : cycAdj n i i = false := by
  unfold cycAdj
  rw [natEqBool_refl i]
  rfl

def inInnerRange (n x : Nat) : Bool := natLeBool 1 x && natLeBool x n
def inOuterRange (n x : Nat) : Bool := natLeBool (n + 1) x && natLeBool x (2 * n)

def helmHalf (n u v : Nat) : Bool :=
  (natEqBool u 0 && inInnerRange n v) ||
  ((inInnerRange n u && inInnerRange n v) && cycAdj n (u - 1) (v - 1)) ||
  (inInnerRange n u && natEqBool v (u + n))

def helmAdj (n u v : Nat) : Bool :=
  helmHalf n u v || helmHalf n v u

theorem helmHalf_irrefl (n u : Nat) : helmHalf n u u = false := by
  unfold helmHalf
  rw [cycAdj_irrefl n (u - 1), Bool.and_false]
  cases h0 : natEqBool u 0 with
  | true =>
    have hu0 : u = 0 := natEqBool_eq u 0 h0
    subst hu0
    rfl
  | false =>
    cases hIn : inInnerRange n u with
    | false => rfl
    | true =>
      unfold inInnerRange at hIn
      cases h1 : natLeBool 1 u with
      | false => rw [h1] at hIn; exact Bool.noConfusion hIn
      | true =>
        rw [h1, Bool.true_and] at hIn
        have hu1 : 1 <= u := natLeBool_true 1 u h1
        have hun : u <= n := natLeBool_true u n hIn
        have hne : u ≠ u + n := by omega
        rw [natEqBool_false_of_ne u (u + n) hne]
        rfl

def helmGraph (n : Nat) : SimpleGraph (2 * n + 1) where
  adj u v := helmAdj n u.1 v.1
  symm u v := Bool.or_comm (helmHalf n u.1 v.1) (helmHalf n v.1 u.1)
  irrefl v := by unfold helmAdj; rw [helmHalf_irrefl]; rfl

def closedHelmAdj (n u v : Nat) : Bool :=
  helmAdj n u v ||
  ((inOuterRange n u && inOuterRange n v) && cycAdj n (u - (n + 1)) (v - (n + 1)))

def closedHelmGraph (n : Nat) : SimpleGraph (2 * n + 1) where
  adj u v := closedHelmAdj n u.1 v.1
  symm u v := by
    unfold closedHelmAdj helmAdj
    rw [Bool.or_comm (helmHalf n u.1 v.1) (helmHalf n v.1 u.1),
        Bool.and_comm (inOuterRange n u.1) (inOuterRange n v.1),
        cycAdj_symm n (u.1 - (n + 1)) (v.1 - (n + 1))]
  irrefl v := by
    unfold closedHelmAdj helmAdj
    rw [helmHalf_irrefl, cycAdj_irrefl, Bool.and_false]
    rfl

def sumUpTo : Nat -> (Nat -> Nat) -> Nat
  | 0, _ => 0
  | m + 1, f => sumUpTo m f + f m

def sumFin (N : Nat) (f : Fin N -> Nat) : Nat :=
  sumUpTo N (fun i => if h : i < N then f ⟨i, h⟩ else 0)

def countFin (N : Nat) (p : Fin N -> Bool) : Nat :=
  sumFin N (fun v => b2n (p v))

def blueNeighbors {N : Nat} (G : SimpleGraph N) (B : Fin N -> Bool) (v : Fin N) : Nat :=
  countFin N (fun u => G.adj v u && B u)

def propStep {N : Nat} (G : SimpleGraph N) (B : Fin N -> Bool) : Fin N -> Bool :=
  fun v => B v || natLeBool 2 (blueNeighbors G B v)

def srcPred {N : Nat} (src : Option (Fin N)) (v : Fin N) : Bool :=
  match src with
  | some u => natEqBool v.1 u.1
  | none => false

def roundStep {N : Nat} (G : SimpleGraph N) (B : Fin N -> Bool) (src : Option (Fin N)) :
    Fin N -> Bool :=
  fun v => propStep G B v || srcPred src v

def initBlue (N : Nat) : Fin N -> Bool := fun _ => false

def runRoundsAux {N : Nat} (G : SimpleGraph N) :
    (Fin N -> Bool) -> List (Option (Fin N)) -> (Fin N -> Bool)
  | B, [] => B
  | B, src :: rest => runRoundsAux G (roundStep G B src) rest

def runRounds {N : Nat} (G : SimpleGraph N) (seq : List (Option (Fin N))) : Fin N -> Bool :=
  runRoundsAux G (initBlue N) seq

def AllBlue (N : Nat) (B : Fin N -> Bool) : Prop :=
  ∀ v : Fin N, B v = true

def BurnsIn {N : Nat} (G : SimpleGraph N) (k : Nat) : Prop :=
  ∃ seq : List (Option (Fin N)), seq.length = k ∧ AllBlue N (runRounds G seq)

/-! ### Bolum 2: Evrensel Tamsayi Tavan Karekok (`ceilSqrt`) -/

theorem succ_sq_eq (r : Nat) : (r + 1) * (r + 1) = r * r + 2 * r + 1 := by
  rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
  omega

theorem mul_self_mono {a b : Nat} (h : a <= b) : a * a <= b * b :=
  Nat.mul_le_mul h h

def ceilSqrtAux (m : Nat) : Nat -> Nat
  | 0 => m
  | rem + 1 =>
    match natLeBool m ((m - (rem + 1)) * (m - (rem + 1))) with
    | true => m - (rem + 1)
    | false => ceilSqrtAux m rem

def ceilSqrt (m : Nat) : Nat := ceilSqrtAux m m

theorem ceilSqrtAux_le (m r : Nat) (hmr : m <= r * r) :
    ∀ rem : Nat, m - rem <= r -> ceilSqrtAux m rem <= r
  | 0, hsub => by
    unfold ceilSqrtAux
    omega
  | rem + 1, hsub => by
    unfold ceilSqrtAux
    cases hdec : natLeBool m ((m - (rem + 1)) * (m - (rem + 1))) with
    | true => exact hsub
    | false =>
      have hnot : (m - (rem + 1)) * (m - (rem + 1)) < m := natLeBool_false _ _ hdec
      have hlt : m - (rem + 1) < r := by
        cases hrc : natLeBool r (m - (rem + 1)) with
        | true =>
          have hsq : r * r <= (m - (rem + 1)) * (m - (rem + 1)) :=
            mul_self_mono (natLeBool_true _ _ hrc)
          omega
        | false => exact natLeBool_false _ _ hrc
      exact ceilSqrtAux_le m r hmr rem (by omega)

theorem ceilSqrt_le_of_le_sq (m r : Nat) (hmr : m <= r * r) : ceilSqrt m <= r :=
  ceilSqrtAux_le m r hmr m (by omega)

theorem ceilSqrtAux_ge (m r : Nat) (hlt : r * r < m) :
    ∀ rem : Nat, r + 1 <= ceilSqrtAux m rem
  | 0 => by
    unfold ceilSqrtAux
    have hr_sq : r <= r * r := by
      cases r with
      | zero => omega
      | succ r0 => rw [succ_sq_eq]; omega
    omega
  | rem + 1 => by
    unfold ceilSqrtAux
    cases hdec : natLeBool m ((m - (rem + 1)) * (m - (rem + 1))) with
    | true =>
      change r + 1 <= m - (rem + 1)
      have hms : m <= (m - (rem + 1)) * (m - (rem + 1)) := natLeBool_true _ _ hdec
      cases hrc : natLeBool (m - (rem + 1)) r with
      | true =>
        have hsq : (m - (rem + 1)) * (m - (rem + 1)) <= r * r :=
          mul_self_mono (natLeBool_true _ _ hrc)
        omega
      | false =>
        have hgt : r < m - (rem + 1) := natLeBool_false _ _ hrc
        omega
    | false => exact ceilSqrtAux_ge m r hlt rem

theorem lt_ceilSqrt_of_sq_lt (m r : Nat) (hlt : r * r < m) : r + 1 <= ceilSqrt m :=
  ceilSqrtAux_ge m r hlt m

theorem ceilSqrtAux_sq_ge (m : Nat) :
    ∀ rem : Nat, m <= ceilSqrtAux m rem * ceilSqrtAux m rem
  | 0 => by
    unfold ceilSqrtAux
    cases m with
    | zero => omega
    | succ m0 => rw [succ_sq_eq]; omega
  | rem + 1 => by
    unfold ceilSqrtAux
    cases hdec : natLeBool m ((m - (rem + 1)) * (m - (rem + 1))) with
    | true => exact natLeBool_true _ _ hdec
    | false => exact ceilSqrtAux_sq_ge m rem

theorem ceilSqrt_sq_ge (m : Nat) : m <= ceilSqrt m * ceilSqrt m :=
  ceilSqrtAux_sq_ge m m

theorem ceilSqrt_pred_sq_lt (m : Nat) (hm : 0 < m) :
    (ceilSqrt m - 1) * (ceilSqrt m - 1) < m := by
  have hpos : 1 <= ceilSqrt m := lt_ceilSqrt_of_sq_lt m 0 (by omega)
  cases hdec : natLeBool m ((ceilSqrt m - 1) * (ceilSqrt m - 1)) with
  | true =>
    have hle := ceilSqrt_le_of_le_sq m (ceilSqrt m - 1) (natLeBool_true _ _ hdec)
    omega
  | false => exact natLeBool_false _ _ hdec

theorem T01_ceilSqrt_exact_spec (m : Nat) (hm : 0 < m) :
    (ceilSqrt m - 1) * (ceilSqrt m - 1) < m ∧ m <= ceilSqrt m * ceilSqrt m :=
  ⟨ceilSqrt_pred_sq_lt m hm, ceilSqrt_sq_ge m⟩

/-! ### Bolum 3: Dongusel Toplam (`sumUpTo`) ve Kaydirma Teleskop Altyapisi -/

theorem sumUpTo_congr {m : Nat} {f g : Nat -> Nat}
    (h : ∀ i, i < m -> f i = g i) : sumUpTo m f = sumUpTo m g := by
  induction m with
  | zero => rfl
  | succ k ih =>
    simp only [sumUpTo]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem sumUpTo_le {m : Nat} {f g : Nat -> Nat}
    (h : ∀ i, i < m -> f i <= g i) : sumUpTo m f <= sumUpTo m g := by
  induction m with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    simp only [sumUpTo]
    exact Nat.add_le_add (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h k (Nat.lt_succ_self k))

theorem sumUpTo_add (m : Nat) (f g : Nat -> Nat) :
    sumUpTo m (fun i => f i + g i) = sumUpTo m f + sumUpTo m g := by
  induction m with
  | zero => rfl
  | succ k ih =>
    simp only [sumUpTo, ih]
    omega

theorem sumUpTo_const (m c : Nat) : sumUpTo m (fun _ => c) = m * c := by
  induction m with
  | zero => simp [sumUpTo]
  | succ k ih => simp only [sumUpTo, ih, Nat.succ_mul]

theorem sumUpTo_eq_zero_of_forall_zero {m : Nat} {f : Nat -> Nat}
    (h : ∀ i, i < m -> f i = 0) : sumUpTo m f = 0 := by
  induction m with
  | zero => rfl
  | succ k ih =>
    simp only [sumUpTo, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem sumUpTo_single_le_one (m s : Nat) :
    sumUpTo m (fun i => if i = s then 1 else 0) <= 1 := by
  induction m with
  | zero => simp [sumUpTo]
  | succ k ih =>
    simp only [sumUpTo]
    by_cases hks : k = s
    · subst hks
      have hzero : sumUpTo k (fun i => if i = k then 1 else 0) = 0 := by
        apply sumUpTo_eq_zero_of_forall_zero
        intro i hi
        have hne : i ≠ k := Nat.ne_of_lt hi
        simp [hne]
      simp [hzero]
    · simp [hks, ih]

theorem sumUpTo_shift_succ_aux (k : Nat) (g : Nat -> Nat) :
    g 0 + sumUpTo k (fun i => g (i + 1)) = sumUpTo (k + 1) g := by
  induction k with
  | zero => simp [sumUpTo]
  | succ m ih =>
    simp only [sumUpTo] at ih ⊢
    omega

theorem sumUpTo_rot_right {n : Nat} (hn : 0 < n) (g : Nat -> Nat) :
    sumUpTo n (fun i => g ((i + 1) % n)) = sumUpTo n g := by
  match n with
  | 0 => exact absurd hn (Nat.lt_irrefl 0)
  | k + 1 =>
    have hinit : sumUpTo k (fun i => g ((i + 1) % (k + 1))) = sumUpTo k (fun i => g (i + 1)) := by
      apply sumUpTo_congr
      intro i hi
      rw [Nat.mod_eq_of_lt (Nat.succ_lt_succ hi)]
    have hstep : sumUpTo (k + 1) (fun i => g ((i + 1) % (k + 1))) =
        sumUpTo k (fun i => g ((i + 1) % (k + 1))) + g ((k + 1) % (k + 1)) := rfl
    rw [hstep, hinit, Nat.mod_self]
    have haux := sumUpTo_shift_succ_aux k g
    omega

theorem mod_shift_add (n a d : Nat) : ((a % n) + d) % n = (a + d) % n := by
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

theorem mod_pred_mod {n : Nat} (hn : 0 < n) (j : Nat) :
    ((j % n) + n - 1) % n = (j + n - 1) % n := by
  have h1 : (j % n) + n - 1 = (j % n) + (n - 1) := by omega
  have h2 : j + n - 1 = j + (n - 1) := by omega
  rw [h1, h2, mod_shift_add]

theorem mod_succ_pred {n : Nat} (_hn : 0 < n) (k : Nat) :
    (k + 1 + n - 1) % n = k % n := by
  have h : k + 1 + n - 1 = k + n := by omega
  rw [h, Nat.add_mod_right]

theorem sumUpTo_shift {n : Nat} (hn : 0 < n) (g : Nat -> Nat)
    (hper : ∀ j : Nat, g (j % n) = g j) :
    ∀ d : Nat, sumUpTo n (fun i => g (i + d)) = sumUpTo n g
  | 0 => by
    apply sumUpTo_congr
    intro i _; rfl
  | d + 1 => by
    have h1 : sumUpTo n (fun i => g (i + (d + 1))) =
        sumUpTo n (fun i => g (((i + 1) % n) + d)) := by
      apply sumUpTo_congr
      intro i _
      rw [← hper (i + (d + 1)), ← hper (((i + 1) % n) + d), mod_shift_add n (i + 1) d]
      have ha : i + (d + 1) = i + 1 + d := by omega
      rw [ha]
    rw [h1, sumUpTo_rot_right hn (fun j => g (j + d)), sumUpTo_shift hn g hper d]

theorem list_split_last {α : Type} : (xs : List α) -> xs ≠ [] ->
    ∃ init : List α, ∃ last : α, xs = init ++ [last] ∧ init.length + 1 = xs.length
  | [], h => absurd rfl h
  | [x], _ => ⟨[], x, rfl, rfl⟩
  | x :: y :: rest, _ => by
    rcases list_split_last (y :: rest) (by simp) with ⟨init', last, heq, hlen⟩
    refine ⟨x :: init', last, ?_, ?_⟩
    · simp [heq]
    · simp [hlen]

/-! ### Bolum 4: `CH_n` Sektor Dinamigi, Dis-Cember Cevre-Akis ve Kale Teoremleri -/

inductive SectorSrc where
  | none : SectorSrc
  | hub : SectorSrc
  | inner : Nat -> SectorSrc
  | outer : Nat -> SectorSrc

structure SectorState where
  hub : Bool
  X : Nat -> Bool
  Y : Nat -> Bool

def initSectorState : SectorState :=
  { hub := false, X := fun _ => false, Y := fun _ => false }

def countUpTo (n : Nat) (P : Nat -> Bool) : Nat :=
  sumUpTo n (fun i => b2n (P (i % n)))

def xNextBool (hub x xl xr y : Bool) : Bool :=
  x || natLeBool 2 (b2n hub + b2n xl + b2n xr + b2n y)

def yNextBool (x yl y yr : Bool) : Bool :=
  y || natLeBool 2 (b2n x + b2n yl + b2n yr)

def sectorProp (n : Nat) (st : SectorState) : SectorState :=
  { hub := st.hub || natLeBool 2 (countUpTo n st.X)
    X := fun i =>
      xNextBool st.hub (st.X (i % n)) (st.X ((i + n - 1) % n)) (st.X ((i + 1) % n)) (st.Y (i % n))
    Y := fun i =>
      yNextBool (st.X (i % n)) (st.Y ((i + n - 1) % n)) (st.Y (i % n)) (st.Y ((i + 1) % n)) }

def sectorAddSrc (n : Nat) (st : SectorState) (src : SectorSrc) : SectorState :=
  match src with
  | .none => st
  | .hub => { st with hub := true }
  | .inner p => { st with X := fun i => st.X (i % n) || natEqBool (i % n) (p % n) }
  | .outer p => { st with Y := fun i => st.Y (i % n) || natEqBool (i % n) (p % n) }

def sectorRound (n : Nat) (st : SectorState) (src : SectorSrc) : SectorState :=
  sectorAddSrc n (sectorProp n st) src

def sectorRunAux (n : Nat) : SectorState -> List SectorSrc -> SectorState
  | st, [] => st
  | st, src :: rest => sectorRunAux n (sectorRound n st src) rest

def sectorRun (n : Nat) (seq : List SectorSrc) : SectorState :=
  sectorRunAux n initSectorState seq

def SectorAllBlue (n : Nat) (st : SectorState) : Prop :=
  st.hub = true ∧ (∀ i : Nat, i < n -> st.X i = true) ∧ (∀ i : Nat, i < n -> st.Y i = true)

def SectorBurnsIn (n k : Nat) : Prop :=
  ∃ seq : List SectorSrc, seq.length = k ∧ SectorAllBlue n (sectorRun n seq)

theorem sectorRunAux_append (n : Nat) (st : SectorState) (s1 s2 : List SectorSrc) :
    sectorRunAux n st (s1 ++ s2) = sectorRunAux n (sectorRunAux n st s1) s2 := by
  induction s1 generalizing st with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.cons_append, sectorRunAux]
    exact ih (sectorRound n st hd)

theorem sectorProp_X_mod {n : Nat} (hn : 0 < n) (st : SectorState) (j : Nat) :
    (sectorProp n st).X (j % n) = (sectorProp n st).X j := by
  unfold sectorProp
  dsimp only
  rw [Nat.mod_mod j n, mod_pred_mod hn j, mod_shift_add n j 1]

theorem sectorProp_Y_mod {n : Nat} (hn : 0 < n) (st : SectorState) (j : Nat) :
    (sectorProp n st).Y (j % n) = (sectorProp n st).Y j := by
  unfold sectorProp
  dsimp only
  rw [Nat.mod_mod j n, mod_pred_mod hn j, mod_shift_add n j 1]

theorem sectorProp_X_succ {n : Nat} (hn : 0 < n) (st : SectorState) (k : Nat) :
    (sectorProp n st).X (k + 1) =
    xNextBool st.hub (st.X ((k + 1) % n)) (st.X (k % n)) (st.X ((k + 2) % n)) (st.Y ((k + 1) % n)) := by
  unfold sectorProp
  dsimp only
  rw [mod_succ_pred hn k]

theorem sectorProp_Y_succ {n : Nat} (hn : 0 < n) (st : SectorState) (k : Nat) :
    (sectorProp n st).Y (k + 1) =
    yNextBool (st.X ((k + 1) % n)) (st.Y (k % n)) (st.Y ((k + 1) % n)) (st.Y ((k + 2) % n)) := by
  unfold sectorProp
  dsimp only
  rw [mod_succ_pred hn k]

theorem countUpTo_all_true (n : Nat) (P : Nat -> Bool)
    (hall : ∀ i : Nat, i < n -> P i = true) : countUpTo n P = n := by
  unfold countUpTo
  have h1 : sumUpTo n (fun i => b2n (P (i % n))) = sumUpTo n (fun _ => 1) := by
    apply sumUpTo_congr
    intro i hi
    rw [Nat.mod_eq_of_lt hi, hall i hi]
    rfl
  rw [h1, sumUpTo_const]
  omega

theorem countUpTo_addSrc_Y_le (n : Nat) (st : SectorState) (src : SectorSrc) :
    countUpTo n (sectorAddSrc n st src).Y <= countUpTo n st.Y + 1 := by
  cases src with
  | none => exact Nat.le_succ _
  | hub => exact Nat.le_succ _
  | inner p => exact Nat.le_succ _
  | outer p =>
    unfold countUpTo sectorAddSrc
    dsimp only
    have hle : sumUpTo n (fun i => b2n (st.Y ((i % n) % n) || natEqBool ((i % n) % n) (p % n))) <=
        sumUpTo n (fun i => b2n (st.Y (i % n)) + (if i = p % n then 1 else 0)) := by
      apply sumUpTo_le
      intro i hi
      rw [Nat.mod_mod i n]
      by_cases hip : i = p % n
      · simp only [hip, ↓reduceIte]
        cases (st.Y ((p % n) % n) || natEqBool ((p % n) % n) (p % n)) <;> simp [b2n]
      · simp only [hip, ↓reduceIte, Nat.add_zero]
        have hne : i % n ≠ p % n := by rw [Nat.mod_eq_of_lt hi]; exact hip
        rw [natEqBool_false_of_ne (i % n) (p % n) hne, Bool.or_false]
        exact Nat.le_refl _
    rw [sumUpTo_add] at hle
    have hs := sumUpTo_single_le_one n (p % n)
    omega

theorem T02_sector_final_outer_count (n : Nat) (init : List SectorSrc) (last : SectorSrc)
    (hall : SectorAllBlue n (sectorRun n (init ++ [last]))) :
    let Bprop := sectorProp n (sectorRun n init)
    n <= countUpTo n Bprop.Y + 1 ∧ 2 * n <= 2 * countUpTo n Bprop.Y + 2 := by
  dsimp only
  have hY : countUpTo n (sectorRun n (init ++ [last])).Y = n :=
    countUpTo_all_true n _ hall.2.2
  unfold sectorRun at hY ⊢
  rw [sectorRunAux_append] at hY
  simp only [sectorRunAux, sectorRound] at hY
  have hstep := countUpTo_addSrc_Y_le n (sectorProp n (sectorRunAux n initSectorState init)) last
  omega

def outerPerim (n : Nat) (Y : Nat -> Bool) : Nat :=
  sumUpTo n (fun i => b2n (Y (i % n) || Y ((i + 1) % n)))

def outerLComp (n : Nat) (Y : Nat -> Bool) : Nat :=
  sumUpTo n (fun i => b2n ((!Y (i % n)) && Y ((i + 1) % n)))

def outerRComp (n : Nat) (Y : Nat -> Bool) : Nat :=
  sumUpTo n (fun i => b2n (Y (i % n) && (!Y ((i + 1) % n))))

theorem T03_outerPerim_eq_card_add_lcomp (n : Nat) (Y : Nat -> Bool) :
    outerPerim n Y = countUpTo n Y + outerLComp n Y := by
  unfold outerPerim countUpTo outerLComp
  rw [← sumUpTo_add]
  apply sumUpTo_congr
  intro i _
  cases Y (i % n) <;> cases Y ((i + 1) % n) <;> rfl

theorem T04_outerLComp_eq_outerRComp {n : Nat} (hn : 0 < n) (Y : Nat -> Bool) :
    outerLComp n Y = outerRComp n Y := by
  have hL := T03_outerPerim_eq_card_add_lcomp n Y
  let gY (j : Nat) : Nat := b2n (Y (j % n))
  have hgY_per : ∀ j : Nat, gY (j % n) = gY j := fun j => by
    dsimp only [gY]; rw [Nat.mod_mod]
  have hrot : sumUpTo n (fun i => b2n (Y ((i + 1) % n))) = countUpTo n Y := by
    have h1 : sumUpTo n (fun i => b2n (Y ((i + 1) % n))) = sumUpTo n (fun i => gY (i + 1)) := by
      apply sumUpTo_congr; intro i _; rfl
    rw [h1, sumUpTo_shift hn gY hgY_per 1]
    rfl
  have hR : outerPerim n Y = countUpTo n Y + outerRComp n Y := by
    rw [← hrot]
    unfold outerPerim outerRComp
    rw [← sumUpTo_add]
    apply sumUpTo_congr
    intro i _
    cases Y (i % n) <;> cases Y ((i + 1) % n) <;> rfl
  omega

theorem perim_step_bool (x0 x1 ym1 y0 y1 y2 : Bool) :
    b2n (yNextBool x0 ym1 y0 y1 || yNextBool x1 y0 y1 y2) <=
    b2n (y0 || y1) + b2n (ym1 && (!y0)) + b2n ((!y1) && y2) := by
  apply natLeBool_true
  cases x0 <;> cases x1 <;> cases ym1 <;> cases y0 <;> cases y1 <;> cases y2 <;> rfl

theorem lcomp_step_flux_bool (x0 x1 ym1 y0 y1 y2 : Bool) :
    b2n ((!yNextBool x0 ym1 y0 y1) && yNextBool x1 y0 y1 y2) +
    b2n ((!y0) && yNextBool x0 ym1 y0 y1 && y1) <=
    b2n ((!y0) && y1) +
    b2n ((!y1) && yNextBool x1 y0 y1 y2 && y2) := by
  apply natLeBool_true
  cases x0 <;> cases x1 <;> cases ym1 <;> cases y0 <;> cases y1 <;> cases y2 <;> rfl

theorem T05_outerPerim_prop_le {n : Nat} (hn : 0 < n) (st : SectorState) :
    outerPerim n (sectorProp n st).Y <= outerPerim n st.Y + 2 * outerLComp n st.Y := by
  let gP (j : Nat) : Nat := b2n ((sectorProp n st).Y (j % n) || (sectorProp n st).Y ((j + 1) % n))
  let cP (j : Nat) : Nat := b2n (st.Y (j % n) || st.Y ((j + 1) % n))
  let cR (j : Nat) : Nat := b2n (st.Y (j % n) && (!st.Y ((j + 1) % n)))
  let cL (j : Nat) : Nat := b2n ((!st.Y (j % n)) && st.Y ((j + 1) % n))
  have hgP_per : ∀ j, gP (j % n) = gP j := fun j => by
    dsimp only [gP]; rw [Nat.mod_mod, mod_shift_add n j 1]
  have hcP_per : ∀ j, cP (j % n) = cP j := fun j => by
    dsimp only [cP]; rw [Nat.mod_mod, mod_shift_add n j 1]
  have hcL_per : ∀ j, cL (j % n) = cL j := fun j => by
    dsimp only [cL]; rw [Nat.mod_mod, mod_shift_add n j 1]
  have hle : sumUpTo n (fun i => gP (i + 1)) <=
      sumUpTo n (fun i => (cP (i + 1) + cR i) + cL (i + 2)) := by
    apply sumUpTo_le
    intro i _
    dsimp only [gP, cP, cR, cL]
    have ha2 : i + 1 + 1 = i + 2 := by omega
    have ha3 : i + 2 + 1 = i + 3 := by omega
    rw [ha2, ha3,
        sectorProp_Y_mod hn st (i + 1), sectorProp_Y_mod hn st (i + 2),
        sectorProp_Y_succ hn st i, sectorProp_Y_succ hn st (i + 1)]
    exact perim_step_bool
      (st.X ((i + 1) % n)) (st.X ((i + 2) % n))
      (st.Y (i % n)) (st.Y ((i + 1) % n)) (st.Y ((i + 2) % n)) (st.Y ((i + 3) % n))
  rw [sumUpTo_shift hn gP hgP_per 1] at hle
  rw [sumUpTo_add, sumUpTo_add,
      sumUpTo_shift hn cP hcP_per 1,
      sumUpTo_shift hn cL hcL_per 2] at hle
  have hRL : sumUpTo n cR = outerLComp n st.Y := (T04_outerLComp_eq_outerRComp hn st.Y).symm
  change outerPerim n (sectorProp n st).Y <= outerPerim n st.Y + sumUpTo n cR + outerLComp n st.Y at hle
  omega

theorem T06_outerLComp_prop_le {n : Nat} (hn : 0 < n) (st : SectorState) :
    outerLComp n (sectorProp n st).Y <= outerLComp n st.Y := by
  let gL (j : Nat) : Nat := b2n ((!(sectorProp n st).Y (j % n)) && (sectorProp n st).Y ((j + 1) % n))
  let cL (j : Nat) : Nat := b2n ((!st.Y (j % n)) && st.Y ((j + 1) % n))
  let fL (j : Nat) : Nat := b2n ((!st.Y (j % n)) && (sectorProp n st).Y (j % n) && st.Y ((j + 1) % n))
  have hgL_per : ∀ j, gL (j % n) = gL j := fun j => by
    dsimp only [gL]; rw [Nat.mod_mod, mod_shift_add n j 1]
  have hcL_per : ∀ j, cL (j % n) = cL j := fun j => by
    dsimp only [cL]; rw [Nat.mod_mod, mod_shift_add n j 1]
  have hfL_per : ∀ j, fL (j % n) = fL j := fun j => by
    dsimp only [fL]; rw [Nat.mod_mod, mod_shift_add n j 1]
  have hle : sumUpTo n (fun i => gL (i + 1) + fL (i + 1)) <=
      sumUpTo n (fun i => cL (i + 1) + fL (i + 2)) := by
    apply sumUpTo_le
    intro i _
    dsimp only [gL, cL, fL]
    have ha2 : i + 1 + 1 = i + 2 := by omega
    have ha3 : i + 2 + 1 = i + 3 := by omega
    rw [ha2, ha3,
        sectorProp_Y_mod hn st (i + 1), sectorProp_Y_mod hn st (i + 2),
        sectorProp_Y_succ hn st i, sectorProp_Y_succ hn st (i + 1)]
    exact lcomp_step_flux_bool
      (st.X ((i + 1) % n)) (st.X ((i + 2) % n))
      (st.Y (i % n)) (st.Y ((i + 1) % n)) (st.Y ((i + 2) % n)) (st.Y ((i + 3) % n))
  rw [sumUpTo_add, sumUpTo_add,
      sumUpTo_shift hn gL hgL_per 1,
      sumUpTo_shift hn cL hcL_per 1,
      sumUpTo_shift hn fL hfL_per 1,
      sumUpTo_shift hn fL hfL_per 2] at hle
  change outerLComp n (sectorProp n st).Y + sumUpTo n fL <= outerLComp n st.Y + sumUpTo n fL at hle
  omega

def isOuterSrc : SectorSrc -> Nat
  | .outer _ => 1
  | _ => 0

def outerSrcCount : List SectorSrc -> Nat
  | [] => 0
  | s :: tl => isOuterSrc s + outerSrcCount tl

theorem T07_outer_roundStep_bounds {n : Nat} (hn : 0 < n) (st : SectorState) (src : SectorSrc) :
    outerLComp n (sectorRound n st src).Y <= outerLComp n st.Y + isOuterSrc src ∧
    outerPerim n (sectorRound n st src).Y <=
      outerPerim n st.Y + 2 * outerLComp n st.Y + 2 * isOuterSrc src := by
  unfold sectorRound
  have hpP := T05_outerPerim_prop_le hn st
  have hpL := T06_outerLComp_prop_le hn st
  cases src with
  | none =>
    simp only [sectorAddSrc, isOuterSrc]
    omega
  | hub =>
    simp only [sectorAddSrc, isOuterSrc]
    omega
  | inner p =>
    simp only [sectorAddSrc, isOuterSrc]
    omega
  | outer p =>
    simp only [isOuterSrc]
    have hL_add : outerLComp n (sectorAddSrc n (sectorProp n st) (.outer p)).Y <=
        outerLComp n (sectorProp n st).Y + 1 := by
      unfold outerLComp sectorAddSrc
      dsimp only
      have h1 : sumUpTo n (fun i =>
          b2n ((!((sectorProp n st).Y ((i % n) % n) || natEqBool ((i % n) % n) (p % n))) &&
               ((sectorProp n st).Y (((i + 1) % n) % n) || natEqBool (((i + 1) % n) % n) (p % n)))) <=
          sumUpTo n (fun i =>
            b2n ((!(sectorProp n st).Y (i % n)) && (sectorProp n st).Y ((i + 1) % n)) +
            (if i = ((p % n) + n - 1) % n then 1 else 0)) := by
        apply sumUpTo_le
        intro i hi
        rw [Nat.mod_mod i n, Nat.mod_mod (i + 1) n]
        by_cases hprev : i = ((p % n) + n - 1) % n
        · have hb := b2n_le_one ((!((sectorProp n st).Y (i % n) || natEqBool (i % n) (p % n))) &&
                                 ((sectorProp n st).Y ((i + 1) % n) || natEqBool ((i + 1) % n) (p % n)))
          simp only [hprev, ↓reduceIte] at hb ⊢
          omega
        · simp only [hprev, ↓reduceIte, Nat.add_zero]
          by_cases hiq : i = p % n
          · have himod : i % n = p % n := by rw [Nat.mod_eq_of_lt hi, hiq]
            rw [himod, natEqBool_refl (p % n), Bool.or_true]
            simp [b2n]
          · have hne1 : i % n ≠ p % n := by rw [Nat.mod_eq_of_lt hi]; exact hiq
            have hne2 : (i + 1) % n ≠ p % n := by
              intro heq
              apply hprev
              rw [← heq, mod_pred_mod hn (i + 1), mod_succ_pred hn i, Nat.mod_eq_of_lt hi]
            rw [natEqBool_false_of_ne _ _ hne1, natEqBool_false_of_ne _ _ hne2,
                Bool.or_false, Bool.or_false]
            exact Nat.le_refl _
      rw [sumUpTo_add] at h1
      have hs := sumUpTo_single_le_one n (((p % n) + n - 1) % n)
      omega
    have hP_add : outerPerim n (sectorAddSrc n (sectorProp n st) (.outer p)).Y <=
        outerPerim n (sectorProp n st).Y + 2 := by
      unfold outerPerim sectorAddSrc
      dsimp only
      have h1 : sumUpTo n (fun i =>
          b2n (((sectorProp n st).Y ((i % n) % n) || natEqBool ((i % n) % n) (p % n)) ||
               ((sectorProp n st).Y (((i + 1) % n) % n) || natEqBool (((i + 1) % n) % n) (p % n)))) <=
          sumUpTo n (fun i =>
            (b2n ((sectorProp n st).Y (i % n) || (sectorProp n st).Y ((i + 1) % n)) +
             (if i = p % n then 1 else 0)) +
            (if i = ((p % n) + n - 1) % n then 1 else 0)) := by
        apply sumUpTo_le
        intro i hi
        rw [Nat.mod_mod i n, Nat.mod_mod (i + 1) n]
        by_cases hiq : i = p % n
        · have hb := b2n_le_one (((sectorProp n st).Y (i % n) || natEqBool (i % n) (p % n)) ||
                                 ((sectorProp n st).Y ((i + 1) % n) || natEqBool ((i + 1) % n) (p % n)))
          simp only [hiq, ↓reduceIte] at hb ⊢
          omega
        · simp only [hiq, ↓reduceIte, Nat.add_zero]
          by_cases hprev : i = ((p % n) + n - 1) % n
          · have hb := b2n_le_one (((sectorProp n st).Y (i % n) || natEqBool (i % n) (p % n)) ||
                                   ((sectorProp n st).Y ((i + 1) % n) || natEqBool ((i + 1) % n) (p % n)))
            simp only [hprev, ↓reduceIte] at hb ⊢
            omega
          · simp only [hprev, ↓reduceIte, Nat.add_zero]
            have hne1 : i % n ≠ p % n := by rw [Nat.mod_eq_of_lt hi]; exact hiq
            have hne2 : (i + 1) % n ≠ p % n := by
              intro heq
              apply hprev
              rw [← heq, mod_pred_mod hn (i + 1), mod_succ_pred hn i, Nat.mod_eq_of_lt hi]
            rw [natEqBool_false_of_ne _ _ hne1, natEqBool_false_of_ne _ _ hne2,
                Bool.or_false, Bool.or_false]
            exact Nat.le_refl _
      rw [sumUpTo_add, sumUpTo_add] at h1
      have hs1 := sumUpTo_single_le_one n (p % n)
      have hs2 := sumUpTo_single_le_one n (((p % n) + n - 1) % n)
      omega
    omega

theorem zero_outerSrc_keeps_zero_perim {n : Nat} (hn : 0 < n) :
    ∀ (seq : List SectorSrc) (st : SectorState),
      outerSrcCount seq = 0 ->
      outerLComp n st.Y = 0 ->
      outerPerim n st.Y = 0 ->
      outerLComp n (sectorRunAux n st seq).Y = 0 ∧
      outerPerim n (sectorRunAux n st seq).Y = 0
  | [], st, _, hL, hP => ⟨hL, hP⟩
  | hd :: tl, st, hcnt, hL, hP => by
    simp only [outerSrcCount] at hcnt
    have hhd : isOuterSrc hd = 0 := by omega
    have htl : outerSrcCount tl = 0 := by omega
    have hstep := T07_outer_roundStep_bounds hn st hd
    have hL1 : outerLComp n (sectorRound n st hd).Y = 0 := by omega
    have hP1 : outerPerim n (sectorRound n st hd).Y = 0 := by omega
    exact zero_outerSrc_keeps_zero_perim hn tl (sectorRound n st hd) htl hL1 hP1

theorem T08_outer_ring_fortress {n : Nat} (hn : 2 <= n) (init : List SectorSrc) (last : SectorSrc)
    (hall : SectorAllBlue n (sectorRun n (init ++ [last]))) :
    1 <= outerSrcCount init := by
  have hn0 : 0 < n := by omega
  cases hcnt : outerSrcCount init with
  | succ m => omega
  | zero =>
    have hinitL : outerLComp n initSectorState.Y = 0 :=
      sumUpTo_eq_zero_of_forall_zero (fun _ _ => rfl)
    have hinitP : outerPerim n initSectorState.Y = 0 :=
      sumUpTo_eq_zero_of_forall_zero (fun _ _ => rfl)
    have hz := zero_outerSrc_keeps_zero_perim hn0 init initSectorState hcnt hinitL hinitP
    have hpropP : outerPerim n (sectorProp n (sectorRun n init)).Y = 0 := by
      have hp := T05_outerPerim_prop_le hn0 (sectorRun n init)
      have hBL : outerLComp n (sectorRun n init).Y = 0 := hz.1
      have hBP : outerPerim n (sectorRun n init).Y = 0 := hz.2
      omega
    have hcard0 : countUpTo n (sectorProp n (sectorRun n init)).Y = 0 := by
      have hsplit := T03_outerPerim_eq_card_add_lcomp n (sectorProp n (sectorRun n init)).Y
      omega
    have hfin := (T02_sector_final_outer_count n init last hall).1
    omega

/-! ### Bolum 5: Merkez-Sonrasi Dogrusal Ayrisma ve Genel 3-Sutun `Nat` Akis Teleskopu -/

theorem hub_true_inner_rule (x xl xr y : Bool) :
    xNextBool true x xl xr y = (x || xl || xr || y) := by
  cases x <;> cases xl <;> cases xr <;> cases y <;> rfl

theorem T09_post_hub_inner_decoupling (x xl xr y yl yr wsrc : Bool)
    (h1 : wsrc = true -> y = true)
    (h2 : y = true -> (wsrc || x || xl || xr) = true) :
    xNextBool true x xl xr y = (x || xl || xr || wsrc) ∧
    (yNextBool x yl y yr = true ->
      (wsrc || xNextBool true x xl xr y || (xl || yl) || (xr || yr)) = true) := by
  rw [hub_true_inner_rule]
  refine ⟨?_, ?_⟩
  · cases x with
    | true => rfl
    | false =>
      cases xl with
      | true => rfl
      | false =>
        cases xr with
        | true => rfl
        | false =>
          cases y with
          | true =>
            cases wsrc with
            | true => rfl
            | false => exact (h2 rfl).symm
          | false =>
            cases wsrc with
            | true => cases (h1 rfl)
            | false => rfl
  · cases y with
    | true =>
      intro _
      cases wsrc <;> cases x <;> cases xl <;> cases xr <;> cases yl <;> cases yr <;>
        first | rfl | exact h2 rfl
    | false =>
      cases x <;> cases yl <;> cases yr <;> cases wsrc <;> cases xl <;> cases xr <;>
        intro h <;> first | rfl | cases h

def pot3At (n : Nat) (W : Bool -> Bool -> Bool -> Bool -> Bool -> Bool -> Nat)
    (st : SectorState) (j : Nat) : Nat :=
  W (st.X (j % n)) (st.Y (j % n))
    (st.X ((j + 1) % n)) (st.Y ((j + 1) % n))
    (st.X ((j + 2) % n)) (st.Y ((j + 2) % n))

def flux4At (n : Nat)
    (pf : Bool -> Bool -> Bool -> Bool -> Bool -> Bool -> Bool -> Bool -> Nat)
    (st : SectorState) (j : Nat) : Nat :=
  pf (st.X (j % n)) (st.Y (j % n))
     (st.X ((j + 1) % n)) (st.Y ((j + 1) % n))
     (st.X ((j + 2) % n)) (st.Y ((j + 2) % n))
     (st.X ((j + 3) % n)) (st.Y ((j + 3) % n))

theorem T10_cyclic_3col_flux_telescope {n : Nat} (hn : 0 < n) (st : SectorState)
    (vL vR : Bool -> Bool -> Bool -> Bool -> Bool -> Bool -> Nat)
    (pf : Bool -> Bool -> Bool -> Bool -> Bool -> Bool -> Bool -> Bool -> Nat)
    (hLocal : ∀ i : Nat, i < n ->
      vL (xNextBool st.hub (st.X ((i + 1) % n)) (st.X (i % n)) (st.X ((i + 2) % n)) (st.Y ((i + 1) % n)))
         (yNextBool (st.X ((i + 1) % n)) (st.Y (i % n)) (st.Y ((i + 1) % n)) (st.Y ((i + 2) % n)))
         (xNextBool st.hub (st.X ((i + 2) % n)) (st.X ((i + 1) % n)) (st.X ((i + 3) % n)) (st.Y ((i + 2) % n)))
         (yNextBool (st.X ((i + 2) % n)) (st.Y ((i + 1) % n)) (st.Y ((i + 2) % n)) (st.Y ((i + 3) % n)))
         (xNextBool st.hub (st.X ((i + 3) % n)) (st.X ((i + 2) % n)) (st.X ((i + 4) % n)) (st.Y ((i + 3) % n)))
         (yNextBool (st.X ((i + 3) % n)) (st.Y ((i + 2) % n)) (st.Y ((i + 3) % n)) (st.Y ((i + 4) % n))) +
      flux4At n pf st i <=
      pot3At n vR st (i + 1) + flux4At n pf st (i + 1)) :
    sumUpTo n (pot3At n vL (sectorProp n st)) <= sumUpTo n (pot3At n vR st) := by
  have hL_per : ∀ j, pot3At n vL (sectorProp n st) (j % n) = pot3At n vL (sectorProp n st) j := fun j => by
    dsimp only [pot3At]
    rw [Nat.mod_mod, mod_shift_add n j 1, mod_shift_add n j 2]
  have hR_per : ∀ j, pot3At n vR st (j % n) = pot3At n vR st j := fun j => by
    dsimp only [pot3At]
    rw [Nat.mod_mod, mod_shift_add n j 1, mod_shift_add n j 2]
  have hF_per : ∀ j, flux4At n pf st (j % n) = flux4At n pf st j := fun j => by
    dsimp only [flux4At]
    rw [Nat.mod_mod, mod_shift_add n j 1, mod_shift_add n j 2, mod_shift_add n j 3]
  have hsum : sumUpTo n (fun i => pot3At n vL (sectorProp n st) (i + 1) + flux4At n pf st i) <=
      sumUpTo n (fun i => pot3At n vR st (i + 1) + flux4At n pf st (i + 1)) := by
    apply sumUpTo_le
    intro i hi
    dsimp only [pot3At]
    have ha2 : i + 1 + 1 = i + 2 := by omega
    have ha3 : i + 1 + 2 = i + 3 := by omega
    rw [ha2, ha3,
        sectorProp_X_mod hn st (i + 1), sectorProp_Y_mod hn st (i + 1),
        sectorProp_X_mod hn st (i + 2), sectorProp_Y_mod hn st (i + 2),
        sectorProp_X_mod hn st (i + 3), sectorProp_Y_mod hn st (i + 3),
        sectorProp_X_succ hn st i, sectorProp_Y_succ hn st i,
        sectorProp_X_succ hn st (i + 1), sectorProp_Y_succ hn st (i + 1),
        sectorProp_X_succ hn st (i + 2), sectorProp_Y_succ hn st (i + 2)]
    exact hLocal i hi
  rw [sumUpTo_add, sumUpTo_add,
      sumUpTo_shift hn (pot3At n vL (sectorProp n st)) hL_per 1,
      sumUpTo_shift hn (pot3At n vR st) hR_per 1,
      sumUpTo_shift hn (flux4At n pf st) hF_per 1] at hsum
  omega

/-! ### Bolum 6: Tum `k >= 9` (`n >= 40`) Potansiyel Kapanislari ve Yaricap Sandvici -/

def oddBackwardSum : Nat -> Nat
  | 0 => 0
  | m + 1 => oddBackwardSum m + (2 * m + 1)

theorem oddBackwardSum_eq_sq (m : Nat) : oddBackwardSum m = m * m := by
  induction m with
  | zero => rfl
  | succ m0 ih =>
    unfold oddBackwardSum
    rw [ih, succ_sq_eq]
    omega

theorem late_hub_perimeter_aux (d : Nat) :
    3 * (d + 9) + 6 <= (d + 6) * (d + 6) + 3 := by
  induction d with
  | zero => omega
  | succ d0 ih =>
    have hstep : d0 + 1 + 6 = (d0 + 6) + 1 := by omega
    rw [hstep, succ_sq_eq (d0 + 6)]
    omega

theorem prehub_outer_deficit_aux (m r : Nat) :
    m * (2 * r + 1) + r * r + 3 <= (m + r) * (m + r) + 3 := by
  induction m with
  | zero =>
    simp only [Nat.zero_mul, Nat.zero_add]
    omega
  | succ m0 ih =>
    rw [Nat.add_mul]
    have hmr : m0 + 1 + r = (m0 + r) + 1 := by omega
    rw [hmr, succ_sq_eq (m0 + r)]
    omega

theorem T11_all_k_ge9_regime_inequalities (k m : Nat) (hk : 9 <= k) (hm : m + 3 <= k) :
    oddBackwardSum (k - 3) + 3 = (k - 3) * (k - 3) + 3 ∧
    3 * k + 6 <= (k - 3) * (k - 3) + 3 ∧
    m * (2 * (k - m - 3) + 1) + (k - m - 3) * (k - m - 3) + 3 <= (k - 3) * (k - 3) + 3 ∧
    (k - 3) * (k - 3) + 11 - k <= (k - 3) * (k - 3) + 3 := by
  refine ⟨by rw [oddBackwardSum_eq_sq], ?_, ?_, by omega⟩
  · have h9 : k = (k - 9) + 9 := by omega
    have h6 : k - 3 = (k - 9) + 6 := by omega
    have haux := late_hub_perimeter_aux (k - 9)
    rw [← h9, ← h6] at haux
    exact haux
  · have hsum : m + (k - m - 3) = k - 3 := by omega
    have haux := prehub_outer_deficit_aux m (k - m - 3)
    rw [hsum] at haux
    exact haux

theorem mul_add_two_succ_eq_sq (d : Nat) : d * (d + 2) + 1 = (d + 1) * (d + 1) := by
  rw [Nat.mul_add d d 2, succ_sq_eq d]
  omega

private theorem le_lt_contradiction (x y : Nat) (h1 : x <= y) (h2 : y < x) : False := by
  omega

private theorem le_of_mul_lt_succ {c n m : Nat} (h : c * n < c * (m + 1)) : n <= m := by
  cases hdec : natLeBool n m with
  | true => exact natLeBool_true n m hdec
  | false =>
    have hgt : m + 1 <= n := natLeBool_false n m hdec
    have hmul : c * (m + 1) <= c * n := Nat.mul_le_mul_left c hgt
    exact False.elim (le_lt_contradiction _ _ hmul h)

private theorem lt_of_le_add_pos (x y d : Nat) (hd : 0 < d) (h : x <= y) : x < y + d := by
  omega

private theorem assoc_swap_mid (x a b : Nat) : x + (a + b) = a + x + b := by
  omega

theorem T12_p1_scale33_universal_closure (n k : Nat) (hk : 4 <= k)
    (hp1 : 66 * n <= 117 + 132 + 66 * ((k - 4) * (k - 2)) + 66) :
    66 * n <= 66 * ((k - 3) * (k - 3) + 3) + 51 ∧
    n <= (k - 3) * (k - 3) + 3 := by
  let d := k - 4
  have hd1 : k - 3 = d + 1 := by dsimp only [d]; omega
  have hd2 : k - 2 = d + 2 := by dsimp only [d]; omega
  have hsq : (k - 3) * (k - 3) = (k - 4) * (k - 2) + 1 := by
    rw [hd1, hd2, ← mul_add_two_succ_eq_sq d]
  have h315 : 66 * 4 + 51 = (117 + 132) + 66 := rfl
  have hid : 66 * ((k - 3) * (k - 3) + 3) + 51 = 117 + 132 + 66 * ((k - 4) * (k - 2)) + 66 := by
    rw [hsq, Nat.add_assoc ((k - 4) * (k - 2)) 1 3, Nat.mul_add 66 ((k - 4) * (k - 2)) 4,
        Nat.add_assoc (66 * ((k - 4) * (k - 2))) (66 * 4) 51, h315]
    exact assoc_swap_mid (66 * ((k - 4) * (k - 2))) (117 + 132) 66
  have h1 : 66 * n <= 66 * ((k - 3) * (k - 3) + 3) + 51 := by
    rw [hid]; exact hp1
  have hlt66 : 66 * n < 66 * (((k - 3) * (k - 3) + 3) + 1) := by
    rw [Nat.mul_add 66 ((k - 3) * (k - 3) + 3) 1, Nat.mul_one]
    have h51 : 51 + 15 = 66 := rfl
    rw [← h51, ← Nat.add_assoc]
    exact lt_of_le_add_pos _ _ 15 (by omega) h1
  exact ⟨h1, le_of_mul_lt_succ hlt66⟩

private theorem combine_step_le (a u b k c1 z v c2 : Nat)
    (h0 : a + b + c1 <= z + c2) (h1 : u + k <= v) :
    (a + u) + (b + k) + c1 <= (z + v) + c2 := by
  omega

theorem p2_quad_gap_aux (d : Nat) :
    22 * ((d + 3) * (d + 3)) + 208 * (d + 3) + 664 + 10 <=
    22 * ((d + 8) * (d + 8)) + 88 := by
  induction d with
  | zero => exact Nat.le_refl 1496
  | succ d0 ih =>
    have h3 : d0 + 1 + 3 = (d0 + 3) + 1 := by omega
    have h8 : d0 + 1 + 8 = (d0 + 8) + 1 := by omega
    rw [h3, h8, succ_sq_eq (d0 + 3), succ_sq_eq (d0 + 8)]
    have ha1 : (d0 + 3) * (d0 + 3) + 2 * (d0 + 3) + 1 =
        (d0 + 3) * (d0 + 3) + (2 * (d0 + 3) + 1) := Nat.add_assoc _ _ _
    have ha2 : (d0 + 8) * (d0 + 8) + 2 * (d0 + 8) + 1 =
        (d0 + 8) * (d0 + 8) + (2 * (d0 + 8) + 1) := Nat.add_assoc _ _ _
    rw [ha1, ha2,
        Nat.mul_add 22 ((d0 + 3) * (d0 + 3)) (2 * (d0 + 3) + 1),
        Nat.mul_add 208 (d0 + 3) 1,
        Nat.mul_one 208,
        Nat.mul_add 22 ((d0 + 8) * (d0 + 8)) (2 * (d0 + 8) + 1),
        Nat.add_assoc (22 * ((d0 + 3) * (d0 + 3)) + 22 * (2 * (d0 + 3) + 1) + (208 * (d0 + 3) + 208)) 664 10]
    have ih' : 22 * ((d0 + 3) * (d0 + 3)) + 208 * (d0 + 3) + (664 + 10) <=
        22 * ((d0 + 8) * (d0 + 8)) + 88 := by
      rw [← Nat.add_assoc]; exact ih
    have hlin : (2 * (d0 + 3) + 1) + 10 = 2 * (d0 + 8) + 1 := by omega
    have hinc : 22 * (2 * (d0 + 3) + 1) + 208 <= 22 * (2 * (d0 + 8) + 1) := by
      rw [← hlin, Nat.mul_add 22 (2 * (d0 + 3) + 1) 10]
      exact Nat.add_le_add_left (Nat.le_add_right 208 12) _
    exact combine_step_le _ _ _ _ _ _ _ _ ih' hinc

theorem T13_p2_scale11_universal_closure :
    (∀ n : Nat, 22 * n <= 22 * (1 * 1) + 208 * 1 + 664 -> n <= 40) ∧
    (∀ n : Nat, 22 * n <= 22 * (2 * 2) + 208 * 2 + 664 -> n <= 53) ∧
    (∀ n k : Nat, 11 <= k ->
      22 * n <= 22 * ((k - 8) * (k - 8)) + 208 * (k - 8) + 664 ->
      n <= (k - 3) * (k - 3) + 3) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n h
    have h894 : (22 * (1 * 1) + 208 * 1 + 664) + 8 = 22 * (40 + 1) := rfl
    have hlt : 22 * n < 22 * (40 + 1) := by
      rw [← h894]
      exact lt_of_le_add_pos _ _ 8 (by omega) h
    exact le_of_mul_lt_succ hlt
  · intro n h
    have h1168 : (22 * (2 * 2) + 208 * 2 + 664) + 20 = 22 * (53 + 1) := rfl
    have hlt : 22 * n < 22 * (53 + 1) := by
      rw [← h1168]
      exact lt_of_le_add_pos _ _ 20 (by omega) h
    exact le_of_mul_lt_succ hlt
  · intro n k hk11 hp2
    let d := k - 11
    have hm : k - 8 = d + 3 := by dsimp only [d]; omega
    have hk3 : k - 3 = d + 8 := by dsimp only [d]; omega
    rw [hm] at hp2
    have hgap := p2_quad_gap_aux d
    rw [← hk3] at hgap
    have hmul : 22 * ((k - 3) * (k - 3)) + 88 = 22 * (((k - 3) * (k - 3) + 3) + 1) := by
      rw [Nat.add_assoc ((k - 3) * (k - 3)) 3 1, Nat.mul_add 22 ((k - 3) * (k - 3)) 4]
    rw [hmul] at hgap
    have hlt : 22 * n < 22 * (((k - 3) * (k - 3) + 3) + 1) :=
      Nat.lt_of_lt_of_le (lt_of_le_add_pos _ _ 10 (by omega) hp2) hgap
    exact le_of_mul_lt_succ hlt

theorem T14_closedHelm_lower_bound_from_capacity (n k : Nat)
    (hn : 40 <= n)
    (hsmall : k < 9 -> n <= 28)
    (hge9 : 9 <= k -> n <= (k - 3) * (k - 3) + 3) :
    10 <= k ∧ ceilSqrt (n - 3) + 3 <= k := by
  by_cases hlt9 : k < 9
  · have h28 := hsmall hlt9
    omega
  · have hk9 : 9 <= k := by omega
    have hcap := hge9 hk9
    have hk10 : 10 <= k := by
      by_cases heq9 : k = 9
      · subst heq9; omega
      · omega
    have hsub : n - 3 <= (k - 3) * (k - 3) := by omega
    have hcs := ceilSqrt_le_of_le_sq (n - 3) (k - 3) hsub
    exact ⟨hk10, by omega⟩

theorem T15_closedHelm_optimal_radius_sandwich (n : Nat) (hn : 4 <= n) :
    let kOpt := ceilSqrt (n - 3) + 3
    (kOpt - 4) * (kOpt - 4) + 3 < n ∧ n <= (kOpt - 3) * (kOpt - 3) + 3 := by
  dsimp only
  have hge := ceilSqrt_sq_ge (n - 3)
  have hlt := ceilSqrt_pred_sq_lt (n - 3) (by omega)
  have h1 : ceilSqrt (n - 3) + 3 - 4 = ceilSqrt (n - 3) - 1 := by omega
  have h2 : ceilSqrt (n - 3) + 3 - 3 = ceilSqrt (n - 3) := by omega
  rw [h1, h2]
  omega

end AlpLab.B2ClosedHelmAllK
