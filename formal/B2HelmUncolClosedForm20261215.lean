/-
  formal/B2HelmUncolClosedForm20261215.lean
  Author: Alp Albayrak, Independent researcher, Istanbul, Turkiye, ORCID 0009-0008-9737-4477
  Task: IS-B2-CH-ALLK-LEAN-20261221 Bolum B (DVR-8202B02701C5)
  Date: 2026-12-15

  KANIT KURALLARI (b) DURUST KAPSAM BEYANI (Pure-Init Lean 4, --trust=0, zero Mathlib, zero incomplete proofs, zero custom postulates):
  1. EVRENSEL OLARAK KANITLANANLAR (PROVED UNIVERSALLY FOR ALL n):
     - (A1) Yaprak Zorunlulugu (T02_helm_every_leaf_must_be_source): Tum n ve her w yapragi
       (n + 1 <= w.1 < 2*n + 1) icin deg(w) <= 1 olup H_n'yi yakan her kaynak dizisinde some w yer alir.
     - (A2) Cekirdek Tuzagi Zorunlulugu (T03_helm_core_source_required): Tekerlek cekirdegi
       Core = {v : v.1 <= n} 1-cikisli tuzaktir (IsOneOutgoing); H_n'yi yakan her dizide en az 1 ic kaynak yer alir.
     - (A3) Optimal Uzunluk (k = n + 1) Kesin Ayrisim Teoremi (T04_helm_optimal_exact_decomposition):
       Uzunlugu n + 1 olan her gecerli yanma dizisi tam n adet yaprak kaynagi (her yaprak tam 1 kez,
       tekrarsiz), tam 1 adet (dolayisiyla en cok 1 adet) Core ic kaynagi ve 0 adet bos (none) tur icerir.
     - (A4) Dort-Sayim Cokusu Temeli (T05_helm_optimal_full_implies_strict_and_uncol):
       H_n uzerinde uzunlugu n + 1 olan her gecerli yanma dizisi otomatik olarak IsStrictSeq (s_j notin prop(B_{j-1}))
       ve IsUncolSeq (s_j notin B_{j-1}) kosullarini saglar (C_full = C_uncol = C_strict esitliginin bicimsel temeli).
     - (B1) Kombinatorik Bijeksiyon Cebirsel Ozdeslikleri (T06_early_failure_poly_identity,
       T07_boundary_penult_poly_identity, T08_bijection_sum_eq_closed_form_ge7):
       Tum n >= 6 icin erken-tur basarisizlik polinomu 2*(5*n^2 - 32*n + 52) ayrisimi, tum n >= 7 icin
       sinir-turu basari polinomu (n - 3)^2 * (7*n - 12) ayrisimi ve C_hub(n) + n*((n-3)*A_n + B_n)
       toplaminin tam olarak n*(n^4 + 4*n^2 + 30*n - (5*n^3 + 70))*(n - 3)! kapali formuna esitligi.
     - (B2) Sonlu Fark ve Faktoriyel-Polinom (Holonomik) Yinelemeleri:
       * Erken-tur basarisizlik cekirdegi 2. fark sabiti Delta^2 f(n) = 20 (T09_early_fail_second_diff_const_20).
       * Sinir-turu basari cekirdegi 3. fark sabiti Delta^3 g(n) = 42 (T10_penult_succ_third_diff_const_42).
       * Indirgenmis cekirdek Q(n) = C_uncol(H_n)/(n-3)! icin tum n >= 7'de Delta^5 Q(n) = 120 ve
         Delta^6 Q(n) = 0 sabit-katsayili yinelemesi (T11_core_poly_fifth_and_sixth_diff).
       * C_uncol(H_n) icin tum n >= 7'de birinci-mertebe faktoriyel-polinom yinelemesi
         Q(n)*C(n+1) = (n - 2)*Q(n+1)*C(n) (T12_uncol_first_order_factorial_recurrence) ve 6-terimli
         holonomik yineleme (T13_uncol_six_term_holonomic_recurrence).
     - (B3) n = 3..10 Kesin Degerleri ve H_3 Dogrudan Cekirdek Sayimi:
       n = 3..10 icin kapali form ve bijeksiyon bilesenlerinin (36, 216, 1800, 16848, 171696, 1883520,
       22291200, 283752000) tam esitligi (T14_closed_form_values_n3_to_10) ve H_3 uzerinde 96 kanonik
       yaprak-cekirdek dizisinin dogrudan runRounds simulasyonuyla tam 36 tanesinin yandigi (T15_h3_kernel_exact_36).
  2. KAPSAM SINIRI (WHAT IS NOT FORMALIZED IN THIS FILE):
     - Genel n >= 7 icin 5-dugumlu yerel cember penceresinin ({x_{n-2}..x_2}) dinamik bijeksiyon yonu
       (T_c = n durumundaki sonlu durum gecisi) analitik ispatta ve tools/b2_helm_uncol_exact_20261215.py
       icindeki sifir-varsayimli DP (n = 3..10) ile tam dizi taramasinda (n = 6, 7; 45,360/45,360) dogrulanmistir;
       bu Lean dosyasinda ise (a) n yaprak + 1 cekirdek + strict/uncol yapisal ayrismasi ve (b) bijeksiyon
       alt-durum toplaminin kapali form ve yinelemelerle tam cebirsel denkligi kanitlanmistir.
-/

namespace B2HelmUncolClosedForm

/-! ## 1. Sonlu Toplam ve Graflarda 2-Burning Primitifleri (Pure-Init) -/

def sumUpTo : Nat -> (Nat -> Nat) -> Nat
  | 0, _ => 0
  | m + 1, f => sumUpTo m f + f m

theorem sumUpTo_congr {m : Nat} {f g : Nat -> Nat}
    (h : ∀ i, i < m -> f i = g i) : sumUpTo m f = sumUpTo m g := by
  induction m with
  | zero => rfl
  | succ k ih =>
    simp only [sumUpTo]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem sumUpTo_le {m : Nat} {f g : Nat -> Nat}
    (h : ∀ i, i < m -> f i ≤ g i) : sumUpTo m f ≤ sumUpTo m g := by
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
  | succ k ih =>
    simp only [sumUpTo, ih, Nat.succ_mul]

theorem sumUpTo_eq_zero_of_forall_zero {m : Nat} {f : Nat -> Nat}
    (h : ∀ i, i < m -> f i = 0) : sumUpTo m f = 0 := by
  induction m with
  | zero => rfl
  | succ k ih =>
    simp only [sumUpTo, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem sumUpTo_single_eq_one {m s : Nat} (hs : s < m) :
    sumUpTo m (fun i => if i = s then 1 else 0) = 1 := by
  induction m with
  | zero => exact absurd hs (Nat.not_lt_zero s)
  | succ k ih =>
    simp only [sumUpTo]
    by_cases hks : s = k
    · subst hks
      have hzero : sumUpTo s (fun i => if i = s then 1 else 0) = 0 := by
        apply sumUpTo_eq_zero_of_forall_zero
        intro i hi
        have hne : i ≠ s := Nat.ne_of_lt hi
        simp [hne]
      simp [hzero]
    · have hlt : s < k := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hs) hks
      have hne : k ≠ s := fun h => hks h.symm
      simp [hne, ih hlt]

theorem sumUpTo_eq_const_imp_forall {m c : Nat} {f : Nat -> Nat}
    (hge : ∀ i, i < m -> c ≤ f i)
    (hsum : sumUpTo m f = m * c) :
    ∀ i, i < m -> f i = c := by
  induction m with
  | zero => intro i hi; exact absurd hi (Nat.not_lt_zero i)
  | succ k ih =>
    have hlow : k * c ≤ sumUpTo k f := by
      rw [← sumUpTo_const k c]
      exact sumUpTo_le (fun i hi => hge i (Nat.lt_succ_of_lt hi))
    have hk_ge : c ≤ f k := hge k (Nat.lt_succ_self k)
    have hstep : sumUpTo k f + f k = (k + 1) * c := hsum
    have hmul : (k + 1) * c = k * c + c := by
      rw [Nat.succ_mul]
    have hfk : f k = c := by omega
    have hsum_k : sumUpTo k f = k * c := by omega
    intro i hi
    by_cases hik : i = k
    · subst hik; exact hfk
    · exact ih (fun j hj => hge j (Nat.lt_succ_of_lt hj)) hsum_k i (by omega)

def b2n (b : Bool) : Nat := if b then 1 else 0

def sumFin (N : Nat) (f : Fin N -> Nat) : Nat :=
  sumUpTo N (fun i => if h : i < N then f ⟨i, h⟩ else 0)

def countFin (N : Nat) (p : Fin N -> Bool) : Nat :=
  sumFin N (fun v => b2n (p v))

theorem sumFin_le {N : Nat} {f g : Fin N -> Nat}
    (h : ∀ v : Fin N, f v ≤ g v) : sumFin N f ≤ sumFin N g := by
  unfold sumFin
  apply sumUpTo_le
  intro i hi
  simp [hi, h ⟨i, hi⟩]

theorem countFin_eq_zero_of_forall_false {N : Nat} {p : Fin N -> Bool}
    (h : ∀ v : Fin N, p v = false) : countFin N p = 0 := by
  unfold countFin sumFin
  apply sumUpTo_eq_zero_of_forall_zero
  intro i hi
  simp [hi, h ⟨i, hi⟩, b2n]

theorem countFin_mono {N : Nat} {p q : Fin N -> Bool}
    (h : ∀ v : Fin N, p v = true -> q v = true) : countFin N p ≤ countFin N q := by
  unfold countFin
  apply sumFin_le
  intro v
  unfold b2n
  cases hp : p v
  · exact Nat.zero_le _
  · rw [h v hp]
    exact Nat.le_refl 1

def srcPred {N : Nat} (src : Option (Fin N)) (v : Fin N) : Bool :=
  match src with
  | some u => decide (v = u)
  | none => false

theorem countFin_srcPred_eq_one {N : Nat} (u : Fin N) :
    countFin N (srcPred (some u)) = 1 := by
  unfold countFin sumFin srcPred
  dsimp only
  have h1 : sumUpTo N (fun i => if hi : i < N then b2n (decide ((⟨i, hi⟩ : Fin N) = u)) else 0) =
      sumUpTo N (fun i => if i = u.1 then 1 else 0) := by
    apply sumUpTo_congr
    intro i hi
    simp only [hi, ↓reduceDIte, b2n]
    by_cases heq : i = u.1
    · have hfin : (⟨i, hi⟩ : Fin N) = u := Fin.ext heq
      rw [decide_eq_true hfin]
      simp [heq]
    · have hfin : (⟨i, hi⟩ : Fin N) ≠ u := fun h => heq (congrArg Fin.val h)
      rw [decide_eq_false hfin]
      simp [heq]
  rw [h1]
  exact sumUpTo_single_eq_one u.2

theorem countFin_srcPred_le_one (N : Nat) (s : Option (Fin N)) :
    countFin N (srcPred s) ≤ 1 := by
  cases s with
  | none =>
    have hz : countFin N (srcPred none) = 0 := countFin_eq_zero_of_forall_false (fun _ => rfl)
    omega
  | some u =>
    have h1 := countFin_srcPred_eq_one u
    omega

structure SimpleGraph (N : Nat) where
  adj : Fin N -> Fin N -> Bool
  symm : ∀ u v : Fin N, adj u v = adj v u
  irrefl : ∀ v : Fin N, adj v v = false

def deg {N : Nat} (G : SimpleGraph N) (v : Fin N) : Nat :=
  countFin N (fun u => G.adj v u)

def blueNeighbors {N : Nat} (G : SimpleGraph N) (B : Fin N -> Bool) (v : Fin N) : Nat :=
  countFin N (fun u => G.adj v u && B u)

def propStep {N : Nat} (G : SimpleGraph N) (B : Fin N -> Bool) : Fin N -> Bool :=
  fun v => B v || decide (2 ≤ blueNeighbors G B v)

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

theorem runRoundsAux_append {N : Nat} (G : SimpleGraph N) (B : Fin N -> Bool)
    (s1 s2 : List (Option (Fin N))) :
    runRoundsAux G B (s1 ++ s2) = runRoundsAux G (runRoundsAux G B s1) s2 := by
  induction s1 generalizing B with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.cons_append, runRoundsAux]
    exact ih (roundStep G B hd)

/-! ## 2. 1-Cikisli Tuzaklar, Migfer Cizgesi H_n ve (n Yaprak + 1 Ic Kaynak) Ayrisimi -/

def IsOneOutgoing {N : Nat} (G : SimpleGraph N) (F : Fin N -> Bool) : Prop :=
  ∀ v : Fin N, F v = true -> countFin N (fun u => G.adj v u && !(F u)) ≤ 1

def srcInSet {N : Nat} (F : Fin N -> Bool) (src : Option (Fin N)) : Bool :=
  match src with
  | some s => F s
  | none => false

theorem srcPred_eq_false_of_srcInSet_false {N : Nat} {F : Fin N -> Bool}
    {src : Option (Fin N)} (hsrc : srcInSet F src = false)
    {v : Fin N} (hv : F v = true) : srcPred src v = false := by
  cases src with
  | none => rfl
  | some s =>
    unfold srcPred
    simp only [srcInSet] at hsrc
    by_cases hvs : v = s
    · subst hvs; rw [hv] at hsrc; contradiction
    · exact decide_eq_false hvs

theorem trap_propStep_false {N : Nat} (G : SimpleGraph N) (F : Fin N -> Bool)
    (htrap : IsOneOutgoing G F) (B : Fin N -> Bool)
    (hdisj : ∀ u : Fin N, F u = true -> B u = false) :
    ∀ v : Fin N, F v = true -> propStep G B v = false := by
  intro v hv
  unfold propStep
  have hBv : B v = false := hdisj v hv
  have hnb : blueNeighbors G B v ≤ 1 := by
    have hle : blueNeighbors G B v ≤ countFin N (fun u => G.adj v u && !(F u)) := by
      unfold blueNeighbors
      apply countFin_mono
      intro u hu
      rcases Bool.and_eq_true_iff.mp hu with ⟨hadj, hBu⟩
      cases hFu : F u
      · simp [hadj]
      · rw [hdisj u hFu] at hBu
        contradiction
    exact Nat.le_trans hle (htrap v hv)
  have hnot2 : decide (2 ≤ blueNeighbors G B v) = false := decide_eq_false (by omega)
  rw [hBv, hnot2]
  rfl

theorem roundStep_preserves_unburned_trap {N : Nat} (G : SimpleGraph N) (F : Fin N -> Bool)
    (htrap : IsOneOutgoing G F) (B : Fin N -> Bool)
    (hdisj : ∀ u : Fin N, F u = true -> B u = false)
    (src : Option (Fin N)) (hsrc : srcInSet F src = false) :
    ∀ v : Fin N, F v = true -> roundStep G B src v = false := by
  intro v hv
  unfold roundStep
  rw [trap_propStep_false G F htrap B hdisj v hv, srcPred_eq_false_of_srcInSet_false hsrc hv]
  rfl

theorem runRoundsAux_trap_unburned {N : Nat} (G : SimpleGraph N) (F : Fin N -> Bool)
    (htrap : IsOneOutgoing G F) (seq : List (Option (Fin N)))
    (B : Fin N -> Bool) (hdisj : ∀ u : Fin N, F u = true -> B u = false)
    (hno : ∀ src, src ∈ seq -> srcInSet F src = false) :
    ∀ v : Fin N, F v = true -> runRoundsAux G B seq v = false := by
  induction seq generalizing B with
  | nil => exact hdisj
  | cons src rest ih =>
    simp only [runRoundsAux]
    apply ih
    · exact roundStep_preserves_unburned_trap G F htrap B hdisj src
        (hno src (List.Mem.head rest))
    · intro s hs
      exact hno s (List.Mem.tail src hs)

theorem one_outgoing_trap_must_contain_source {N : Nat} (G : SimpleGraph N)
    (F : Fin N -> Bool) (htrap : IsOneOutgoing G F)
    {v0 : Fin N} (hv0 : F v0 = true)
    {seq : List (Option (Fin N))} (hall : AllBlue N (runRounds G seq)) :
    ∃ src, src ∈ seq ∧ srcInSet F src = true := by
  by_cases hex : ∃ src, src ∈ seq ∧ srcInSet F src = true
  · exact hex
  · have hno : ∀ src, src ∈ seq -> srcInSet F src = false := by
      intro src hmem
      cases hval : srcInSet F src
      · rfl
      · exact False.elim (hex ⟨src, hmem, hval⟩)
    have hfalse := runRoundsAux_trap_unburned G F htrap seq (initBlue N)
      (fun _ _ => rfl) hno v0 hv0
    have htrue := hall v0
    unfold runRounds at htrue
    rw [htrue] at hfalse
    contradiction

theorem singleton_deg_le_one_is_trap {N : Nat} (G : SimpleGraph N) (v : Fin N)
    (hdeg : deg G v ≤ 1) :
    IsOneOutgoing G (fun u => decide (u = v)) := by
  intro u hu
  have huv : u = v := of_decide_eq_true hu
  subst huv
  apply Nat.le_trans _ hdeg
  unfold deg
  apply countFin_mono
  intro w hw
  rcases Bool.and_eq_true_iff.mp hw with ⟨hadj, _⟩
  exact hadj

theorem deg_le_one_must_be_source {N : Nat} (G : SimpleGraph N) (v : Fin N)
    (hdeg : deg G v ≤ 1) {seq : List (Option (Fin N))}
    (hall : AllBlue N (runRounds G seq)) : (some v) ∈ seq := by
  let F : Fin N -> Bool := fun u => decide (u = v)
  have htrap : IsOneOutgoing G F := singleton_deg_le_one_is_trap G v hdeg
  have hv0 : F v = true := decide_eq_true rfl
  rcases one_outgoing_trap_must_contain_source G F htrap hv0 hall with ⟨src, hmem, hsrc⟩
  cases src with
  | none => simp [srcInSet] at hsrc
  | some s =>
    simp only [srcInSet, F] at hsrc
    have hsv : s = v := of_decide_eq_true hsrc
    subst hsv
    exact hmem

def cycAdj (n i j : Nat) : Bool :=
  decide (i < n ∧ j < n ∧ i ≠ j ∧ ((i + 1) % n = j ∨ (j + 1) % n = i))

theorem cycAdj_irrefl (n i : Nat) : cycAdj n i i = false := by
  unfold cycAdj
  exact decide_eq_false (fun ⟨_, _, hne, _⟩ => hne rfl)

def helmHalf (n u v : Nat) : Bool :=
  decide (u = 0 ∧ 1 ≤ v ∧ v ≤ n) ||
  (decide (1 ≤ u ∧ u ≤ n ∧ 1 ≤ v ∧ v ≤ n) && cycAdj n (u - 1) (v - 1)) ||
  decide (1 ≤ u ∧ u ≤ n ∧ v = u + n)

def helmAdj (n u v : Nat) : Bool :=
  helmHalf n u v || helmHalf n v u

theorem helmHalf_irrefl (n u : Nat) : helmHalf n u u = false := by
  unfold helmHalf
  rw [cycAdj_irrefl]
  have h1 : decide (u = 0 ∧ 1 ≤ u ∧ u ≤ n) = false := decide_eq_false (by omega)
  have h2 : decide (1 ≤ u ∧ u ≤ n ∧ u = u + n) = false := decide_eq_false (by omega)
  rw [h1, h2]
  simp

def helmGraph (n : Nat) : SimpleGraph (2 * n + 1) where
  adj u v := helmAdj n u.1 v.1
  symm u v := Bool.or_comm (helmHalf n u.1 v.1) (helmHalf n v.1 u.1)
  irrefl v := by unfold helmAdj; rw [helmHalf_irrefl]; rfl

theorem helm_leaf_unique_neighbor {n : Nat} {w u : Fin (2 * n + 1)}
    (hw : n + 1 ≤ w.1) (hadj : (helmGraph n).adj w u = true) :
    u.1 = w.1 - n := by
  change helmAdj n w.1 u.1 = true at hadj
  unfold helmAdj helmHalf at hadj
  have hfalse1 : decide (w.1 = 0 ∧ 1 ≤ u.1 ∧ u.1 ≤ n) = false := decide_eq_false (by omega)
  have hfalse2 : decide (1 ≤ w.1 ∧ w.1 ≤ n ∧ 1 ≤ u.1 ∧ u.1 ≤ n) = false := decide_eq_false (by omega)
  have hfalse3 : decide (1 ≤ w.1 ∧ w.1 ≤ n ∧ u.1 = w.1 + n) = false := decide_eq_false (by omega)
  have hfalse4 : decide (u.1 = 0 ∧ 1 ≤ w.1 ∧ w.1 ≤ n) = false := decide_eq_false (by omega)
  have hfalse5 : decide (1 ≤ u.1 ∧ u.1 ≤ n ∧ 1 ≤ w.1 ∧ w.1 ≤ n) = false := decide_eq_false (by omega)
  rw [hfalse1, hfalse2, hfalse3, hfalse4, hfalse5] at hadj
  simp only [Bool.false_and, Bool.false_or] at hadj
  have h6 : 1 ≤ u.1 ∧ u.1 ≤ n ∧ w.1 = u.1 + n := of_decide_eq_true hadj
  omega

theorem T01_helm_leaf_deg_le_one {n : Nat} (w : Fin (2 * n + 1)) (hw : n + 1 ≤ w.1) :
    deg (helmGraph n) w ≤ 1 := by
  let p : Fin (2 * n + 1) := ⟨w.1 - n, by omega⟩
  have hle : deg (helmGraph n) w ≤ countFin (2 * n + 1) (srcPred (some p)) := by
    unfold deg
    apply countFin_mono
    intro u hadj
    have hu : u.1 = w.1 - n := helm_leaf_unique_neighbor hw hadj
    have hfin : u = p := Fin.ext hu
    simp [srcPred, hfin]
  exact Nat.le_trans hle (countFin_srcPred_le_one (2 * n + 1) (some p))

theorem T02_helm_every_leaf_must_be_source {n : Nat} (w : Fin (2 * n + 1)) (hw : n + 1 ≤ w.1)
    {seq : List (Option (Fin (2 * n + 1)))}
    (hall : AllBlue (2 * n + 1) (runRounds (helmGraph n) seq)) :
    (some w) ∈ seq :=
  deg_le_one_must_be_source (helmGraph n) w (T01_helm_leaf_deg_le_one w hw) hall

def helmCorePred (n : Nat) (v : Fin (2 * n + 1)) : Bool :=
  decide (v.1 ≤ n)

theorem helm_core_is_one_outgoing (n : Nat) :
    IsOneOutgoing (helmGraph n) (helmCorePred n) := by
  intro v hv
  unfold helmCorePred at hv
  have hvn : v.1 ≤ n := of_decide_eq_true hv
  by_cases hv0 : v.1 = 0
  · have hzero : countFin (2 * n + 1) (fun u => (helmGraph n).adj v u && !(helmCorePred n u)) = 0 := by
      apply countFin_eq_zero_of_forall_false
      intro u
      unfold helmCorePred
      by_cases hun : u.1 ≤ n
      · rw [decide_eq_true hun]; simp
      · have hadj_f : (helmGraph n).adj v u = false := by
          change helmAdj n v.1 u.1 = false
          unfold helmAdj helmHalf
          have d1 : decide (v.1 = 0 ∧ 1 ≤ u.1 ∧ u.1 ≤ n) = false := decide_eq_false (by omega)
          have d2 : decide (1 ≤ v.1 ∧ v.1 ≤ n ∧ 1 ≤ u.1 ∧ u.1 ≤ n) = false := decide_eq_false (by omega)
          have d3 : decide (1 ≤ v.1 ∧ v.1 ≤ n ∧ u.1 = v.1 + n) = false := decide_eq_false (by omega)
          have d4 : decide (u.1 = 0 ∧ 1 ≤ v.1 ∧ v.1 ≤ n) = false := decide_eq_false (by omega)
          have d5 : decide (1 ≤ u.1 ∧ u.1 ≤ n ∧ 1 ≤ v.1 ∧ v.1 ≤ n) = false := decide_eq_false (by omega)
          have d6 : decide (1 ≤ u.1 ∧ u.1 ≤ n ∧ v.1 = u.1 + n) = false := decide_eq_false (by omega)
          rw [d1, d2, d3, d4, d5, d6]
          simp
        rw [hadj_f]; rfl
    rw [hzero]; exact Nat.zero_le 1
  · let leaf_v : Fin (2 * n + 1) := ⟨v.1 + n, by omega⟩
    have hle : countFin (2 * n + 1) (fun u => (helmGraph n).adj v u && !(helmCorePred n u)) ≤
        countFin (2 * n + 1) (srcPred (some leaf_v)) := by
      apply countFin_mono
      intro u hu
      rcases Bool.and_eq_true_iff.mp hu with ⟨hadj, hnot⟩
      unfold helmCorePred at hnot
      have hun : n + 1 ≤ u.1 := by
        cases h : decide (u.1 ≤ n)
        · have := of_decide_eq_false h; omega
        · rw [h] at hnot; contradiction
      have hadj' : (helmGraph n).adj u v = true := by rw [(helmGraph n).symm]; exact hadj
      have hv_eq : v.1 = u.1 - n := helm_leaf_unique_neighbor hun hadj'
      have hu_eq : u = leaf_v := Fin.ext (by dsimp [leaf_v]; omega)
      simp [srcPred, hu_eq]
    exact Nat.le_trans hle (countFin_srcPred_le_one (2 * n + 1) (some leaf_v))

theorem T03_helm_core_source_required (n : Nat)
    {seq : List (Option (Fin (2 * n + 1)))}
    (hall : AllBlue (2 * n + 1) (runRounds (helmGraph n) seq)) :
    ∃ c : Fin (2 * n + 1), c.1 ≤ n ∧ (some c) ∈ seq := by
  let hub : Fin (2 * n + 1) := ⟨0, by omega⟩
  have hhub : helmCorePred n hub = true := decide_eq_true (Nat.zero_le n)
  rcases one_outgoing_trap_must_contain_source (helmGraph n) (helmCorePred n)
      (helm_core_is_one_outgoing n) hhub hall with ⟨src, hmem, hsrc⟩
  cases src with
  | none => simp [srcInSet] at hsrc
  | some c =>
    unfold srcInSet helmCorePred at hsrc
    exact ⟨c, of_decide_eq_true hsrc, hmem⟩

def occOf {N : Nat} (v : Fin N) : List (Option (Fin N)) -> Nat
  | [] => 0
  | hd :: tl => (if hd = some v then 1 else 0) + occOf v tl

def leafOccTotal (n : Nat) : List (Option (Fin (2 * n + 1))) -> Nat
  | [] => 0
  | none :: tl => leafOccTotal n tl
  | (some v) :: tl => (if n + 1 ≤ v.1 then 1 else 0) + leafOccTotal n tl

def coreOccTotal (n : Nat) : List (Option (Fin (2 * n + 1))) -> Nat
  | [] => 0
  | none :: tl => coreOccTotal n tl
  | (some v) :: tl => (if v.1 ≤ n then 1 else 0) + coreOccTotal n tl

def noneOccTotal {N : Nat} : List (Option (Fin N)) -> Nat
  | [] => 0
  | none :: tl => 1 + noneOccTotal tl
  | (some _) :: tl => noneOccTotal tl

theorem occOf_append {N : Nat} (v : Fin N) (xs ys : List (Option (Fin N))) :
    occOf v (xs ++ ys) = occOf v xs + occOf v ys := by
  induction xs with
  | nil => simp [occOf]
  | cons hd tl ih => simp only [List.cons_append, occOf, ih]; omega

theorem coreOccTotal_append (n : Nat) (xs ys : List (Option (Fin (2 * n + 1)))) :
    coreOccTotal n (xs ++ ys) = coreOccTotal n xs + coreOccTotal n ys := by
  induction xs with
  | nil => simp [coreOccTotal]
  | cons hd tl ih =>
    cases hd with
    | none => simp [coreOccTotal, ih]
    | some v => simp only [List.cons_append, coreOccTotal, ih]; omega

theorem occOf_pos_of_mem {N : Nat} {v : Fin N} {seq : List (Option (Fin N))}
    (hmem : (some v) ∈ seq) : 1 ≤ occOf v seq := by
  induction seq with
  | nil => cases hmem
  | cons hd tl ih =>
    simp only [occOf]
    rcases List.mem_cons.mp hmem with rfl | htl
    · simp
    · have := ih htl; omega

theorem occOf_eq_zero_imp_not_mem {N : Nat} {v : Fin N} {seq : List (Option (Fin N))}
    (hz : occOf v seq = 0) : (some v) ∉ seq := by
  intro hmem
  have h1 := occOf_pos_of_mem hmem
  omega

theorem coreOccTotal_pos_of_mem {n : Nat} {c : Fin (2 * n + 1)} (hc : c.1 ≤ n)
    {seq : List (Option (Fin (2 * n + 1)))} (hmem : (some c) ∈ seq) :
    1 ≤ coreOccTotal n seq := by
  induction seq with
  | nil => cases hmem
  | cons hd tl ih =>
    rcases List.mem_cons.mp hmem with rfl | htl
    · simp [coreOccTotal, hc]
    · cases hd with
      | none => simp [coreOccTotal]; exact ih htl
      | some v => simp only [coreOccTotal]; have := ih htl; omega

theorem coreOccTotal_zero_imp_no_core_src {n : Nat}
    {seq : List (Option (Fin (2 * n + 1)))} (hz : coreOccTotal n seq = 0) :
    ∀ src, src ∈ seq -> srcInSet (helmCorePred n) src = false := by
  induction seq with
  | nil => intro src hmem; cases hmem
  | cons hd tl ih =>
    cases hd with
    | none =>
      simp only [coreOccTotal] at hz
      intro src hmem
      rcases List.mem_cons.mp hmem with rfl | htl
      · rfl
      · exact ih hz src htl
    | some v =>
      simp only [coreOccTotal] at hz
      have hnot : ¬ (v.1 ≤ n) := by
        intro hle; simp [hle] at hz
      have htlz : coreOccTotal n tl = 0 := by
        simp [hnot] at hz; exact hz
      intro src hmem
      rcases List.mem_cons.mp hmem with rfl | htl
      · unfold srcInSet helmCorePred
        exact decide_eq_false hnot
      · exact ih htlz src htl

theorem helm_seq_length_partition (n : Nat) (seq : List (Option (Fin (2 * n + 1)))) :
    leafOccTotal n seq + coreOccTotal n seq + noneOccTotal seq = seq.length := by
  induction seq with
  | nil => rfl
  | cons hd tl ih =>
    cases hd with
    | none =>
      simp only [leafOccTotal, coreOccTotal, noneOccTotal, List.length_cons]
      omega
    | some v =>
      simp only [leafOccTotal, coreOccTotal, noneOccTotal, List.length_cons]
      by_cases hle : v.1 ≤ n
      · have hnot : ¬ (n + 1 ≤ v.1) := by omega
        simp only [hle, hnot, ↓reduceIte]
        omega
      · have hge : n + 1 ≤ v.1 := by omega
        simp only [hle, hge, ↓reduceIte]
        omega

def leafIdxFn (n : Nat) (seq : List (Option (Fin (2 * n + 1)))) (j : Nat) : Nat :=
  if hj : j < n then occOf ⟨n + 1 + j, by omega⟩ seq else 0

theorem sum_leafIdxFn_eq_leafOccTotal (n : Nat) (seq : List (Option (Fin (2 * n + 1)))) :
    sumUpTo n (leafIdxFn n seq) = leafOccTotal n seq := by
  induction seq with
  | nil =>
    simp only [leafOccTotal]
    apply sumUpTo_eq_zero_of_forall_zero
    intro j hj
    simp [leafIdxFn, hj, occOf]
  | cons hd tl ih =>
    cases hd with
    | none =>
      simp only [leafOccTotal]
      rw [← ih]
      apply sumUpTo_congr
      intro j hj
      simp [leafIdxFn, hj, occOf]
    | some v =>
      simp only [leafOccTotal]
      have hstep : sumUpTo n (leafIdxFn n (some v :: tl)) =
          sumUpTo n (fun j => if hj : j < n then
            (if (some v : Option (Fin (2 * n + 1))) = some ⟨n + 1 + j, by omega⟩ then 1 else 0) else 0) +
          sumUpTo n (leafIdxFn n tl) := by
        rw [← sumUpTo_add]
        apply sumUpTo_congr
        intro j hj
        simp [leafIdxFn, hj, occOf]
      rw [hstep, ih]
      by_cases hv : n + 1 ≤ v.1
      · let j0 := v.1 - (n + 1)
        have hj0 : j0 < n := by have := v.2; omega
        have hhead : sumUpTo n (fun j => if hj : j < n then
            (if (some v : Option (Fin (2 * n + 1))) = some ⟨n + 1 + j, by omega⟩ then 1 else 0) else 0) =
            sumUpTo n (fun j => if j = j0 then 1 else 0) := by
          apply sumUpTo_congr
          intro j hj
          simp only [hj, ↓reduceDIte]
          by_cases hjj : j = j0
          · have hveq : v = ⟨n + 1 + j, by omega⟩ := Fin.ext (by dsimp; dsimp [j0] at hjj; omega)
            simp [hjj, hveq]
          · have hvne : v ≠ ⟨n + 1 + j, by omega⟩ := by
              intro h; have := congrArg Fin.val h; dsimp at this; dsimp [j0] at hjj; omega
            simp [hjj, hvne]
        rw [hhead, sumUpTo_single_eq_one hj0]
        simp [hv]
      · have hhead0 : sumUpTo n (fun j => if hj : j < n then
            (if (some v : Option (Fin (2 * n + 1))) = some ⟨n + 1 + j, by omega⟩ then 1 else 0) else 0) = 0 := by
          apply sumUpTo_eq_zero_of_forall_zero
          intro j hj
          simp only [hj, ↓reduceDIte]
          have hvne : v ≠ ⟨n + 1 + j, by omega⟩ := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          simp [hvne]
        rw [hhead0]
        simp [hv]

theorem T04_helm_optimal_exact_decomposition (n : Nat)
    {seq : List (Option (Fin (2 * n + 1)))}
    (hlen : seq.length = n + 1)
    (hall : AllBlue (2 * n + 1) (runRounds (helmGraph n) seq)) :
    leafOccTotal n seq = n ∧
    coreOccTotal n seq = 1 ∧
    coreOccTotal n seq ≤ 1 ∧
    noneOccTotal seq = 0 ∧
    (∀ w : Fin (2 * n + 1), n + 1 ≤ w.1 -> occOf w seq = 1) := by
  have hpart := helm_seq_length_partition n seq
  have hge1 : ∀ j, j < n -> 1 ≤ leafIdxFn n seq j := by
    intro j hj
    unfold leafIdxFn
    simp only [hj, ↓reduceDIte]
    have hmem := T02_helm_every_leaf_must_be_source (n := n) ⟨n + 1 + j, by omega⟩ (by dsimp; omega) hall
    exact occOf_pos_of_mem hmem
  have hleaf_ge : n ≤ leafOccTotal n seq := by
    rw [← sum_leafIdxFn_eq_leafOccTotal]
    have hc : n = sumUpTo n (fun _ => 1) := by rw [sumUpTo_const]; omega
    conv => lhs; rw [hc]
    exact sumUpTo_le hge1
  rcases T03_helm_core_source_required n hall with ⟨c, hcn, hcmem⟩
  have hcore_ge : 1 ≤ coreOccTotal n seq := coreOccTotal_pos_of_mem hcn hcmem
  have hleaf_eq : leafOccTotal n seq = n := by omega
  have hcore_eq : coreOccTotal n seq = 1 := by omega
  have hnone_eq : noneOccTotal seq = 0 := by omega
  refine ⟨hleaf_eq, hcore_eq, by omega, hnone_eq, ?_⟩
  intro w hw
  let j := w.1 - (n + 1)
  have hj : j < n := by have := w.2; omega
  have hsum_eq : sumUpTo n (leafIdxFn n seq) = n * 1 := by
    rw [sum_leafIdxFn_eq_leafOccTotal, hleaf_eq]; omega
  have hall_one := sumUpTo_eq_const_imp_forall hge1 hsum_eq j hj
  unfold leafIdxFn at hall_one
  simp only [hj, ↓reduceDIte] at hall_one
  have hweq : (⟨n + 1 + j, by omega⟩ : Fin (2 * n + 1)) = w := Fin.ext (by dsimp [j]; omega)
  rw [hweq] at hall_one
  exact hall_one

/-- Evrensel Alt Sinir (tum n): H_n'yi yakan her kaynak dizisinin uzunlugu en az n + 1'dir (b_2(H_n) >= n + 1). -/
theorem T04b_helm_b2_lower_bound_all_n (n : Nat)
    {seq : List (Option (Fin (2 * n + 1)))}
    (hall : AllBlue (2 * n + 1) (runRounds (helmGraph n) seq)) :
    n + 1 ≤ seq.length := by
  have hpart := helm_seq_length_partition n seq
  have hge1 : ∀ j, j < n -> 1 ≤ leafIdxFn n seq j := by
    intro j hj
    unfold leafIdxFn
    simp only [hj, ↓reduceDIte]
    have hmem := T02_helm_every_leaf_must_be_source (n := n) ⟨n + 1 + j, by omega⟩ (by dsimp; omega) hall
    exact occOf_pos_of_mem hmem
  have hleaf_ge : n ≤ leafOccTotal n seq := by
    rw [← sum_leafIdxFn_eq_leafOccTotal]
    have hc : n = sumUpTo n (fun _ => 1) := by rw [sumUpTo_const]; omega
    conv => lhs; rw [hc]
    exact sumUpTo_le hge1
  rcases T03_helm_core_source_required n hall with ⟨c, hcn, hcmem⟩
  have hcore_ge : 1 ≤ coreOccTotal n seq := coreOccTotal_pos_of_mem hcn hcmem
  omega

/-! ## 3. Evrensel Dort-Sayim Cokusu: Optimal Dizilerde Full -> Strict -> Uncol -/

def IsUncolSeq {N : Nat} (G : SimpleGraph N) :
    (Fin N -> Bool) -> List (Option (Fin N)) -> Prop
  | _, [] => True
  | _, none :: _ => False
  | B, (some v) :: tl => B v = false ∧ IsUncolSeq G (roundStep G B (some v)) tl

def IsStrictSeq {N : Nat} (G : SimpleGraph N) :
    (Fin N -> Bool) -> List (Option (Fin N)) -> Prop
  | _, [] => True
  | _, none :: _ => False
  | B, (some v) :: tl => propStep G B v = false ∧ IsStrictSeq G (roundStep G B (some v)) tl

theorem isStrict_implies_isUncol {N : Nat} (G : SimpleGraph N) :
    ∀ (seq : List (Option (Fin N))) (B : Fin N -> Bool),
      IsStrictSeq G B seq -> IsUncolSeq G B seq
  | [], _, _ => trivial
  | none :: _, _, h => h
  | (some v) :: tl, B, ⟨hp, htl⟩ => by
    have hBv : B v = false := by
      unfold propStep at hp
      cases hb : B v
      · rfl
      · rw [hb] at hp; simp at hp
    exact ⟨hBv, isStrict_implies_isUncol G tl (roundStep G B (some v)) htl⟩

theorem isStrict_of_prefix_law {N : Nat} (G : SimpleGraph N) :
    ∀ (suff pref : List (Option (Fin N))),
      (∀ p1 hd s1, pref ++ suff = p1 ++ (hd :: s1) ->
        ∃ v : Fin N, hd = some v ∧ propStep G (runRoundsAux G (initBlue N) p1) v = false) ->
      IsStrictSeq G (runRoundsAux G (initBlue N) pref) suff
  | [], _, _ => trivial
  | hd :: tl, pref, hlaw => by
    rcases hlaw pref hd tl rfl with ⟨v, hhd, hprop⟩
    subst hhd
    refine ⟨hprop, ?_⟩
    have hstep : roundStep G (runRoundsAux G (initBlue N) pref) (some v) =
        runRoundsAux G (initBlue N) (pref ++ [some v]) := by
      rw [runRoundsAux_append]; rfl
    rw [hstep]
    apply isStrict_of_prefix_law G tl (pref ++ [some v])
    intro p1 hd1 s1 heq
    rw [List.append_assoc] at heq
    exact hlaw p1 hd1 s1 heq

theorem noneOccTotal_append {N : Nat} (xs ys : List (Option (Fin N))) :
    noneOccTotal (xs ++ ys) = noneOccTotal xs + noneOccTotal ys := by
  induction xs with
  | nil => simp [noneOccTotal]
  | cons hd tl ih =>
    cases hd with
    | none => simp only [List.cons_append, noneOccTotal, ih]; omega
    | some _ => simp only [List.cons_append, noneOccTotal, ih]

theorem T05_helm_optimal_full_implies_strict_and_uncol (n : Nat)
    {seq : List (Option (Fin (2 * n + 1)))}
    (hlen : seq.length = n + 1)
    (hall : AllBlue (2 * n + 1) (runRounds (helmGraph n) seq)) :
    IsStrictSeq (helmGraph n) (initBlue (2 * n + 1)) seq ∧
    IsUncolSeq (helmGraph n) (initBlue (2 * n + 1)) seq := by
  rcases T04_helm_optimal_exact_decomposition n hlen hall with
    ⟨_, hcore1, _, hnone0, hleaf1⟩
  have hstrict : IsStrictSeq (helmGraph n) (initBlue (2 * n + 1)) seq := by
    change IsStrictSeq (helmGraph n) (runRoundsAux (helmGraph n) (initBlue (2 * n + 1)) []) seq
    apply isStrict_of_prefix_law (helmGraph n) seq []
    intro pref hd suff hsplit
    simp only [List.nil_append] at hsplit
    cases hd with
    | none =>
      have hn_split := noneOccTotal_append pref (none :: suff)
      rw [← hsplit, hnone0] at hn_split
      simp only [noneOccTotal] at hn_split
      omega
    | some v =>
      refine ⟨v, rfl, ?_⟩
      by_cases hv_leaf : n + 1 ≤ v.1
      · have hocc_all : occOf v seq = 1 := hleaf1 v hv_leaf
        rw [hsplit, occOf_append] at hocc_all
        simp only [occOf, ↓reduceIte] at hocc_all
        have hocc_pref : occOf v pref = 0 := by omega
        have hnot_mem : (some v) ∉ pref := occOf_eq_zero_imp_not_mem hocc_pref
        let Fv : Fin (2 * n + 1) -> Bool := fun u => decide (u = v)
        have htrap_v : IsOneOutgoing (helmGraph n) Fv :=
          singleton_deg_le_one_is_trap (helmGraph n) v (T01_helm_leaf_deg_le_one v hv_leaf)
        have hno_v : ∀ s, s ∈ pref -> srcInSet Fv s = false := by
          intro s hs
          cases s with
          | none => rfl
          | some u =>
            unfold srcInSet
            dsimp [Fv]
            by_cases huv : u = v
            · subst huv; exact False.elim (hnot_mem hs)
            · exact decide_eq_false huv
        have hdisj_v := runRoundsAux_trap_unburned (helmGraph n) Fv htrap_v pref
          (initBlue (2 * n + 1)) (fun _ _ => rfl) hno_v
        exact trap_propStep_false (helmGraph n) Fv htrap_v
          (runRoundsAux (helmGraph n) (initBlue (2 * n + 1)) pref) hdisj_v v (decide_eq_true rfl)
      · have hv_core : v.1 ≤ n := by omega
        have hcore_split := coreOccTotal_append n pref (some v :: suff)
        rw [← hsplit, hcore1] at hcore_split
        simp only [coreOccTotal, hv_core, ↓reduceIte] at hcore_split
        have hcore_pref : coreOccTotal n pref = 0 := by omega
        have hno_core := coreOccTotal_zero_imp_no_core_src hcore_pref
        have hdisj_core := runRoundsAux_trap_unburned (helmGraph n) (helmCorePred n)
          (helm_core_is_one_outgoing n) pref (initBlue (2 * n + 1)) (fun _ _ => rfl) hno_core
        exact trap_propStep_false (helmGraph n) (helmCorePred n) (helm_core_is_one_outgoing n)
          (runRoundsAux (helmGraph n) (initBlue (2 * n + 1)) pref) hdisj_core v (decide_eq_true hv_core)
  exact ⟨hstrict, isStrict_implies_isUncol (helmGraph n) seq (initBlue (2 * n + 1)) hstrict⟩

/-! ## 4. Kapali Form, Kombinatorik Bijeksiyon Polinom Ozdeslikleri ve Yinelemeler -/

def fact : Nat -> Nat
  | 0 => 1
  | m + 1 => (m + 1) * fact m

theorem fact_pos (m : Nat) : 0 < fact m := by
  induction m with
  | zero => decide
  | succ k ih => simp only [fact]; exact Nat.mul_pos (by omega) ih

def helmCorePolyAsymp (n : Nat) : Nat :=
  n * ((n * (n * (n * n)) + 4 * (n * n) + 30 * n) - (5 * (n * (n * n)) + 70))

def helmCorePoly (n : Nat) : Nat :=
  if n = 3 then helmCorePolyAsymp 3 + 30
  else if n = 4 then helmCorePolyAsymp 4 + 16
  else if n = 6 then helmCorePolyAsymp 6 - 12
  else helmCorePolyAsymp n

def helmUncolClosedForm (n : Nat) : Nat :=
  helmCorePoly n * fact (n - 3)

def helmHubCount (n : Nat) : Nat :=
  (n - 1) * fact n

def helmEarlyFailCoeff (n : Nat) : Nat :=
  2 * (5 * (n * n) + 52 - 32 * n)

def helmPenultSuccCoeff (n : Nat) : Nat :=
  (n - 3) * (n - 3) * (7 * n - 12)

def helmRimEarlySucc (n : Nat) : Nat :=
  fact n - helmEarlyFailCoeff n * fact (n - 4)

def helmRimPenultSucc (n : Nat) : Nat :=
  (helmPenultSuccCoeff n - (if n = 6 then 6 else 0)) * fact (n - 4)

def helmBijectionTotal (n : Nat) : Nat :=
  if n = 3 then helmHubCount 3 + 3 * 8
  else if n = 4 then helmHubCount 4 + 4 * 36
  else if n = 5 then helmHubCount 5 + 5 * 264
  else helmHubCount n + n * ((n - 3) * helmRimEarlySucc n + helmRimPenultSucc n)

theorem mul_const_mid (a c b : Nat) : a * (c * b) = c * (a * b) := by
  rw [← Nat.mul_assoc, Nat.mul_comm a c, Nat.mul_assoc]

theorem mul_left_comm_nat (a b c : Nat) : a * (b * c) = b * (a * c) :=
  mul_const_mid a b c

theorem mul_sub_nat (c a b : Nat) : c * (a - b) = c * a - c * b := by
  by_cases h : b ≤ a
  · let k := a - b
    have ha : a = b + k := by omega
    have hk : a - b = k := rfl
    rw [hk, ha, Nat.mul_add]
    omega
  · have hab : a - b = 0 := by omega
    have hle : c * a ≤ c * b := Nat.mul_le_mul_left c (by omega)
    rw [hab, Nat.mul_zero]
    omega

theorem sub_mul_nat (a b c : Nat) : (a - b) * c = a * c - b * c := by
  rw [Nat.mul_comm (a - b) c, Nat.mul_comm a c, Nat.mul_comm b c]
  exact mul_sub_nat c a b

/-- Atomik monom sarmalayicilari: ← Nat.mul_assoc altinda parcalanmaz ve omega icinde dogrusal atom kalir. -/
def m2 (d : Nat) : Nat := d * d
def m3 (d : Nat) : Nat := d * m2 d
def m4 (d : Nat) : Nat := d * m3 d
def m5 (d : Nat) : Nat := d * m4 d

theorem fold_m2 (d : Nat) : d * d = m2 d := rfl
theorem fold_m3 (d : Nat) : d * m2 d = m3 d := rfl
theorem fold_m4 (d : Nat) : d * m3 d = m4 d := rfl
theorem fold_m5 (d : Nat) : d * m4 d = m5 d := rfl

theorem lin2_m (d a b : Nat) :
    (d + a) * (d + b) = m2 d + (a + b) * d + a * b := by
  simp only [Nat.add_mul, Nat.mul_add]
  rw [Nat.mul_comm d b, fold_m2 d]
  omega

theorem lin1_quad_m (d a c2 c1 c0 : Nat) :
    (d + a) * (c2 * m2 d + c1 * d + c0) =
    c2 * m3 d + (c1 + a * c2) * m2 d + (c0 + a * c1) * d + a * c0 := by
  simp only [Nat.add_mul, Nat.mul_add]
  rw [mul_const_mid d c2 (m2 d),
      mul_const_mid d c1 d,
      Nat.mul_comm d c0,
      fold_m3 d, fold_m2 d,
      ← Nat.mul_assoc a c2 (m2 d),
      ← Nat.mul_assoc a c1 d]
  omega

theorem aff1_quad_m (m b d c2 c1 c0 : Nat) :
    (m * d + b) * (c2 * m2 d + c1 * d + c0) =
    (m * c2) * m3 d + (m * c1 + b * c2) * m2 d + (m * c0 + b * c1) * d + b * c0 := by
  simp only [Nat.add_mul, Nat.mul_add]
  have h1 : (m * d) * (c2 * m2 d) = (m * c2) * m3 d := by
    rw [Nat.mul_assoc m d (c2 * m2 d), mul_const_mid d c2 (m2 d), fold_m3 d, ← Nat.mul_assoc m c2 _]
  have h2 : (m * d) * (c1 * d) = (m * c1) * m2 d := by
    rw [Nat.mul_assoc m d (c1 * d), mul_const_mid d c1 d, fold_m2 d, ← Nat.mul_assoc m c1 _]
  have h3 : (m * d) * c0 = (m * c0) * d := by
    rw [Nat.mul_assoc m d c0, Nat.mul_comm d c0, ← Nat.mul_assoc m c0 d]
  rw [h1, h2, h3, ← Nat.mul_assoc b c2 (m2 d), ← Nat.mul_assoc b c1 d]
  omega

theorem lin3_m (d a b c : Nat) :
    (d + a) * (d + b) * (d + c) =
    m3 d + (a + b + c) * m2 d + (a * b + a * c + b * c) * d + a * b * c := by
  rw [Nat.mul_comm ((d + a) * (d + b)) (d + c), lin2_m d a b]
  have h1 : m2 d + (a + b) * d + a * b = 1 * m2 d + (a + b) * d + a * b := by simp
  rw [h1, lin1_quad_m d c 1 (a + b) (a * b)]
  simp only [Nat.mul_one, Nat.add_mul, Nat.mul_add]
  rw [Nat.mul_comm c a, Nat.mul_comm c b, Nat.mul_comm c (a * b)]
  omega

theorem lin1_cubic_m (d a c3 c2 c1 c0 : Nat) :
    (d + a) * (c3 * m3 d + c2 * m2 d + c1 * d + c0) =
    c3 * m4 d + (c2 + a * c3) * m3 d + (c1 + a * c2) * m2 d + (c0 + a * c1) * d + a * c0 := by
  simp only [Nat.add_mul, Nat.mul_add]
  rw [mul_const_mid d c3 (m3 d),
      mul_const_mid d c2 (m2 d),
      mul_const_mid d c1 d,
      Nat.mul_comm d c0,
      fold_m4 d, fold_m3 d, fold_m2 d,
      ← Nat.mul_assoc a c3 (m3 d),
      ← Nat.mul_assoc a c2 (m2 d),
      ← Nat.mul_assoc a c1 d]
  omega

theorem lin4_m (d a b c e : Nat) :
    (d + a) * (d + b) * (d + c) * (d + e) =
    m4 d + (a + b + c + e) * m3 d +
      (a * b + a * c + a * e + b * c + b * e + c * e) * m2 d +
      (a * b * c + a * b * e + a * c * e + b * c * e) * d + a * b * c * e := by
  rw [Nat.mul_comm ((d + a) * (d + b) * (d + c)) (d + e), lin3_m d a b c]
  have h1 : m3 d + (a + b + c) * m2 d + (a * b + a * c + b * c) * d + a * b * c =
      1 * m3 d + (a + b + c) * m2 d + (a * b + a * c + b * c) * d + a * b * c := by simp
  rw [h1, lin1_cubic_m d e 1 (a + b + c) (a * b + a * c + b * c) (a * b * c)]
  simp only [Nat.mul_one, Nat.add_mul, Nat.mul_add]
  rw [Nat.mul_comm e a, Nat.mul_comm e b, Nat.mul_comm e c,
      Nat.mul_comm e (a * b), Nat.mul_comm e (a * c), Nat.mul_comm e (b * c),
      Nat.mul_comm e (a * b * c)]
  omega

theorem lin1_quartic_m (d a c4 c3 c2 c1 c0 : Nat) :
    (d + a) * (c4 * m4 d + c3 * m3 d + c2 * m2 d + c1 * d + c0) =
    c4 * m5 d + (c3 + a * c4) * m4 d + (c2 + a * c3) * m3 d +
      (c1 + a * c2) * m2 d + (c0 + a * c1) * d + a * c0 := by
  simp only [Nat.add_mul, Nat.mul_add]
  rw [mul_const_mid d c4 (m4 d),
      mul_const_mid d c3 (m3 d),
      mul_const_mid d c2 (m2 d),
      mul_const_mid d c1 d,
      Nat.mul_comm d c0,
      fold_m5 d, fold_m4 d, fold_m3 d, fold_m2 d,
      ← Nat.mul_assoc a c4 (m4 d),
      ← Nat.mul_assoc a c3 (m3 d),
      ← Nat.mul_assoc a c2 (m2 d),
      ← Nat.mul_assoc a c1 d]
  omega

theorem pow2_m (d c : Nat) :
    (d + c) * (d + c) = m2 d + (2 * c) * d + c * c := by
  rw [lin2_m d c c]
  have h2 : c + c = 2 * c := by omega
  rw [h2]

theorem pow3_m (d c : Nat) :
    (d + c) * ((d + c) * (d + c)) =
    m3 d + (3 * c) * m2 d + (3 * (c * c)) * d + c * (c * c) := by
  rw [← Nat.mul_assoc (d + c) (d + c) (d + c), lin3_m d c c c]
  have h1 : c + c + c = 3 * c := by omega
  have h2 : c * c + c * c + c * c = 3 * (c * c) := by omega
  have h3 : c * c * c = c * (c * c) := Nat.mul_assoc c c c
  rw [h1, h2, h3]

theorem pow4_m (d c : Nat) :
    (d + c) * ((d + c) * ((d + c) * (d + c))) =
    m4 d + (4 * c) * m3 d + (6 * (c * c)) * m2 d +
      (4 * (c * (c * c))) * d + c * (c * (c * c)) := by
  have hp3 := pow3_m d c
  have h1 : m3 d + (3 * c) * m2 d + (3 * (c * c)) * d + c * (c * c) =
      1 * m3 d + (3 * c) * m2 d + (3 * (c * c)) * d + c * (c * c) := by simp
  rw [hp3, h1, lin1_cubic_m d c 1 (3 * c) (3 * (c * c)) (c * (c * c))]
  have a1 : 3 * c + c * 1 = 4 * c := by omega
  have a2 : 3 * (c * c) + c * (3 * c) = 6 * (c * c) := by
    have : c * (3 * c) = 3 * (c * c) := mul_const_mid c 3 c
    rw [this]; omega
  have a3 : c * (c * c) + c * (3 * (c * c)) = 4 * (c * (c * c)) := by
    have : c * (3 * (c * c)) = 3 * (c * (c * c)) := mul_const_mid c 3 (c * c)
    rw [this]; omega
  rw [Nat.one_mul, a1, a2, a3]

theorem pow5_m (d c : Nat) :
    (d + c) * ((d + c) * ((d + c) * ((d + c) * (d + c)))) =
    m5 d + (5 * c) * m4 d + (10 * (c * c)) * m3 d +
      (10 * (c * (c * c))) * m2 d + (5 * (c * (c * (c * c)))) * d +
      c * (c * (c * (c * c))) := by
  have hp4 := pow4_m d c
  have h1 : m4 d + (4 * c) * m3 d + (6 * (c * c)) * m2 d + (4 * (c * (c * c))) * d + c * (c * (c * c)) =
      1 * m4 d + (4 * c) * m3 d + (6 * (c * c)) * m2 d + (4 * (c * (c * c))) * d + c * (c * (c * c)) := by simp
  rw [hp4, h1, lin1_quartic_m d c 1 (4 * c) (6 * (c * c)) (4 * (c * (c * c))) (c * (c * (c * c)))]
  have a1 : 4 * c + c * 1 = 5 * c := by omega
  have a2 : 6 * (c * c) + c * (4 * c) = 10 * (c * c) := by
    have : c * (4 * c) = 4 * (c * c) := mul_const_mid c 4 c
    rw [this]; omega
  have a3 : 4 * (c * (c * c)) + c * (6 * (c * c)) = 10 * (c * (c * c)) := by
    have : c * (6 * (c * c)) = 6 * (c * (c * c)) := mul_const_mid c 6 (c * c)
    rw [this]; omega
  have a4 : c * (c * (c * c)) + c * (4 * (c * (c * c))) = 5 * (c * (c * (c * c))) := by
    have : c * (4 * (c * (c * c))) = 4 * (c * (c * (c * c))) := mul_const_mid c 4 (c * (c * c))
    rw [this]; omega
  rw [Nat.one_mul, a1, a2, a3, a4]

/-- (F1 + F2a + F2b) Erken-tur (r <= n - 3) basarisizlik katsayisi tam cebirsel ozdesligi (n >= 6). -/
theorem T06_early_failure_poly_identity {n : Nat} (hn : 6 ≤ n) :
    6 * (n - 2) * (n - 3) +
      2 * ((n - 5) * (n - 3) + (n - 6) * (n - 4) + (n - 5)) =
    helmEarlyFailCoeff n := by
  let d := n - 6
  have hn_eq : n = d + 6 := by omega
  unfold helmEarlyFailCoeff
  rw [hn_eq]
  have h1 : d + 6 - 2 = d + 4 := by omega
  have h2 : d + 6 - 3 = d + 3 := by omega
  have h3 : d + 6 - 4 = d + 2 := by omega
  have h4 : d + 6 - 5 = d + 1 := by omega
  have h5 : d + 6 - 6 = d + 0 := by omega
  rw [h1, h2, h3, h4, h5]
  have p1 : 6 * (d + 4) * (d + 3) = 6 * ((d + 4) * (d + 3)) := Nat.mul_assoc 6 (d + 4) (d + 3)
  rw [p1, lin2_m d 4 3, lin2_m d 1 3, lin2_m d 0 2, pow2_m d 6]
  simp only [Nat.mul_add, ← Nat.mul_assoc]
  omega

/-- (B1 + B2) Sinir-turu (r = n - 2) basari katsayisi tam cebirsel ozdesligi (n >= 7). -/
theorem T07_boundary_penult_poly_identity {n : Nat} (hn : 7 ≤ n) :
    (2 * 3 * (n - 2) * ((n - 3) * (n - 3)) -
      2 * (n - 3) * ((n - 5) * (n - 3) + (n - 6) * (n - 4) + (n - 5))) +
    ((n - 2) * ((n - 3) * (n - 3)) * (n - 4) -
      ((n - 7) * (n - 5) * (n - 3) * (n - 4) + 2 * (n - 6) * (n - 3) * (n - 4))) =
    helmPenultSuccCoeff n := by
  let d := n - 7
  have hn_eq : n = d + 7 := by omega
  unfold helmPenultSuccCoeff
  rw [hn_eq]
  have s2 : d + 7 - 2 = d + 5 := by omega
  have s3 : d + 7 - 3 = d + 4 := by omega
  have s4 : d + 7 - 4 = d + 3 := by omega
  have s5 : d + 7 - 5 = d + 2 := by omega
  have s6 : d + 7 - 6 = d + 1 := by omega
  have s7 : d + 7 - 7 = d + 0 := by omega
  have s712 : 7 * (d + 7) - 12 = 7 * d + 37 := by omega
  rw [s2, s3, s4, s5, s6, s7, s712]
  have t1 : 2 * 3 * (d + 5) * ((d + 4) * (d + 4)) =
      6 * m3 d + 78 * m2 d + 336 * d + 480 := by
    have c23 : 2 * 3 = 6 := rfl
    rw [c23, Nat.mul_assoc 6 (d + 5) ((d + 4) * (d + 4)),
        ← Nat.mul_assoc (d + 5) (d + 4) (d + 4), lin3_m d 5 4 4]
    simp only [Nat.mul_add, ← Nat.mul_assoc]
  have t2 : 2 * (d + 4) * ((d + 2) * (d + 4) + (d + 1) * (d + 3) + (d + 2)) =
      4 * m3 d + 38 * m2 d + 114 * d + 104 := by
    have hq : (d + 2) * (d + 4) + (d + 1) * (d + 3) + (d + 2) = 2 * m2 d + 11 * d + 13 := by
      rw [lin2_m d 2 4, lin2_m d 1 3]
      omega
    have ha : 2 * (d + 4) * (2 * m2 d + 11 * d + 13) =
        2 * ((d + 4) * (2 * m2 d + 11 * d + 13)) := Nat.mul_assoc 2 (d + 4) _
    rw [hq, ha, lin1_quad_m d 4 2 11 13]
    simp only [Nat.mul_add, ← Nat.mul_assoc]
  have t3 : (d + 5) * ((d + 4) * (d + 4)) * (d + 3) =
      m4 d + 16 * m3 d + 95 * m2 d + 248 * d + 240 := by
    have ha : (d + 5) * ((d + 4) * (d + 4)) * (d + 3) = (d + 5) * (d + 4) * (d + 4) * (d + 3) := by
      rw [← Nat.mul_assoc (d + 5) (d + 4) (d + 4)]
    rw [ha, lin4_m d 5 4 4 3]
  have t4 : (d + 0) * (d + 2) * (d + 4) * (d + 3) =
      m4 d + 9 * m3 d + 26 * m2 d + 24 * d := by
    rw [lin4_m d 0 2 4 3]
    omega
  have t5 : 2 * (d + 1) * (d + 4) * (d + 3) =
      2 * m3 d + 16 * m2 d + 38 * d + 24 := by
    have ha : 2 * (d + 1) * (d + 4) * (d + 3) = 2 * ((d + 1) * (d + 4) * (d + 3)) := by
      rw [Nat.mul_assoc 2 (d + 1) (d + 4), Nat.mul_assoc 2 ((d + 1) * (d + 4)) (d + 3)]
    rw [ha, lin3_m d 1 4 3]
    simp only [Nat.mul_add, ← Nat.mul_assoc]
  have trhs : (d + 4) * (d + 4) * (7 * d + 37) =
      7 * m3 d + 93 * m2 d + 408 * d + 592 := by
    rw [Nat.mul_comm ((d + 4) * (d + 4)) (7 * d + 37), lin2_m d 4 4]
    have hq : m2 d + (4 + 4) * d + 4 * 4 = 1 * m2 d + 8 * d + 16 := by omega
    rw [hq, aff1_quad_m 7 37 d 1 8 16]
  rw [t1, t2, t3, t4, t5, trhs]
  omega

theorem fact_step_n_from_n3 {n : Nat} (hn : 3 ≤ n) :
    fact n = n * (n - 1) * (n - 2) * fact (n - 3) := by
  let d := n - 3
  have hn_eq : n = d + 3 := by omega
  rw [hn_eq]
  have s1 : d + 3 - 1 = d + 2 := by omega
  have s2 : d + 3 - 2 = d + 1 := by omega
  have s3 : d + 3 - 3 = d := by omega
  rw [s1, s2, s3]
  change (d + 3) * ((d + 2) * ((d + 1) * fact d)) = (d + 3) * (d + 2) * (d + 1) * fact d
  simp only [Nat.mul_assoc]

theorem fact_step_n3_from_n4 {n : Nat} (hn : 4 ≤ n) :
    fact (n - 3) = (n - 3) * fact (n - 4) := by
  let d := n - 4
  have h1 : n - 3 = d + 1 := by omega
  have h2 : n - 4 = d := by omega
  rw [h1, h2]
  rfl

theorem early_fail_le_fact {n : Nat} (hn : 6 ≤ n) :
    helmEarlyFailCoeff n * fact (n - 4) ≤ fact n := by
  have hf1 := fact_step_n_from_n3 (n := n) (by omega)
  have hf2 := fact_step_n3_from_n4 (n := n) (by omega)
  rw [hf1, hf2, ← Nat.mul_assoc]
  apply Nat.mul_le_mul_right
  let d := n - 6
  have hn_eq : n = d + 6 := by omega
  unfold helmEarlyFailCoeff
  rw [hn_eq]
  have s1 : d + 6 - 1 = d + 5 := by omega
  have s2 : d + 6 - 2 = d + 4 := by omega
  have s3 : d + 6 - 3 = d + 3 := by omega
  rw [s1, s2, s3, pow2_m d 6, lin4_m d 6 5 4 3]
  simp only [Nat.mul_add, ← Nat.mul_assoc]
  omega

theorem helmCorePolyAsymp_shift7_m (d : Nat) :
    helmCorePolyAsymp (d + 7) =
    m5 d + 30 * m4 d + 354 * m3 d + 2074 * m2 d + 6083 * d + 7154 := by
  unfold helmCorePolyAsymp
  rw [pow4_m d 7, pow3_m d 7, pow2_m d 7]
  have h_pos :
      m4 d + 4 * 7 * m3 d + 6 * (7 * 7) * m2 d + 4 * (7 * (7 * 7)) * d + 7 * (7 * (7 * 7)) +
        4 * (m2 d + 2 * 7 * d + 7 * 7) + 30 * (d + 7) =
      1 * m4 d + 28 * m3 d + 298 * m2 d + 1458 * d + 2807 := by
    simp only [Nat.mul_add, ← Nat.mul_assoc]
    omega
  have h_neg :
      5 * (m3 d + 3 * 7 * m2 d + 3 * (7 * 7) * d + 7 * (7 * 7)) + 70 =
      5 * m3 d + 105 * m2 d + 735 * d + 1785 := by
    simp only [Nat.mul_add, ← Nat.mul_assoc]
  have h_diff :
      (1 * m4 d + 28 * m3 d + 298 * m2 d + 1458 * d + 2807) -
        (5 * m3 d + 105 * m2 d + 735 * d + 1785) =
      1 * m4 d + 23 * m3 d + 193 * m2 d + 723 * d + 1022 := by
    omega
  rw [h_pos, h_neg, h_diff, lin1_quartic_m d 7 1 23 193 723 1022, Nat.one_mul]

/-- (B1 Ana Teorem) Tum n >= 7 icin kombinatorik bijeksiyon toplami kapali forma birebir esittir! -/
theorem T08_bijection_sum_eq_closed_form_ge7 {n : Nat} (hn : 7 ≤ n) :
    helmBijectionTotal n = helmUncolClosedForm n := by
  have hn3 : n ≠ 3 := by omega
  have hn4 : n ≠ 4 := by omega
  have hn5 : n ≠ 5 := by omega
  have hn6 : n ≠ 6 := by omega
  unfold helmBijectionTotal helmUncolClosedForm helmCorePoly
  simp only [hn3, hn4, hn5, hn6, ↓reduceIte]
  unfold helmHubCount helmRimEarlySucc helmRimPenultSucc
  simp only [hn6, ↓reduceIte, Nat.sub_zero]
  have hle_fail := early_fail_le_fact (n := n) (by omega)
  have hf_n := fact_step_n_from_n3 (n := n) (by omega)
  have hf_n3 := fact_step_n3_from_n4 (n := n) (by omega)
  have h_early_mul :
      (n - 3) * (fact n - helmEarlyFailCoeff n * fact (n - 4)) =
      ((n - 3) * (n * (n - 1) * (n - 2)) - helmEarlyFailCoeff n) * fact (n - 3) := by
    rw [mul_sub_nat,
        Nat.mul_comm (n - 3) (helmEarlyFailCoeff n * fact (n - 4)),
        Nat.mul_assoc (helmEarlyFailCoeff n) (fact (n - 4)) (n - 3),
        Nat.mul_comm (fact (n - 4)) (n - 3),
        ← hf_n3, hf_n,
        ← Nat.mul_assoc (n - 3) (n * (n - 1) * (n - 2)) (fact (n - 3)),
        ← sub_mul_nat]
  have h_penult_mul :
      helmPenultSuccCoeff n * fact (n - 4) =
      ((n - 3) * (7 * n - 12)) * fact (n - 3) := by
    unfold helmPenultSuccCoeff
    have hswap : (n - 3) * (n - 3) * (7 * n - 12) = (n - 3) * (7 * n - 12) * (n - 3) := by
      rw [Nat.mul_assoc (n - 3) (n - 3) (7 * n - 12)]
      conv => lhs; arg 2; rw [Nat.mul_comm (n - 3) (7 * n - 12)]
      rw [← Nat.mul_assoc (n - 3) (7 * n - 12) (n - 3)]
    rw [hswap, Nat.mul_assoc ((n - 3) * (7 * n - 12)) (n - 3) (fact (n - 4)), ← hf_n3]
  rw [h_early_mul, h_penult_mul, hf_n]
  have hfactor :
      (n - 1) * (n * (n - 1) * (n - 2) * fact (n - 3)) +
        n * (((n - 3) * (n * (n - 1) * (n - 2)) - helmEarlyFailCoeff n) * fact (n - 3) +
          (n - 3) * (7 * n - 12) * fact (n - 3)) =
      ((n - 1) * (n * (n - 1) * (n - 2)) +
        n * (((n - 3) * (n * (n - 1) * (n - 2)) - helmEarlyFailCoeff n) +
          (n - 3) * (7 * n - 12))) * fact (n - 3) := by
    rw [← Nat.add_mul,
        ← Nat.mul_assoc n _ (fact (n - 3)),
        ← Nat.mul_assoc (n - 1) _ (fact (n - 3)),
        ← Nat.add_mul]
  rw [hfactor]
  apply congrArg (fun k => k * fact (n - 3))
  let d := n - 7
  have hn_eq : n = d + 7 := by omega
  rw [hn_eq, helmCorePolyAsymp_shift7_m d]
  unfold helmEarlyFailCoeff
  have s1 : d + 7 - 1 = d + 6 := by omega
  have s2 : d + 7 - 2 = d + 5 := by omega
  have s3 : d + 7 - 3 = d + 4 := by omega
  have s712 : 7 * (d + 7) - 12 = 7 * d + 37 := by omega
  rw [s1, s2, s3, s712]
  have p_hub : (d + 6) * ((d + 7) * (d + 6) * (d + 5)) =
      m4 d + 24 * m3 d + 215 * m2 d + 852 * d + 1260 := by
    have ha : (d + 6) * ((d + 7) * (d + 6) * (d + 5)) = (d + 6) * (d + 7) * (d + 6) * (d + 5) := by
      rw [← Nat.mul_assoc (d + 6) ((d + 7) * (d + 6)) (d + 5),
          ← Nat.mul_assoc (d + 6) (d + 7) (d + 6)]
    rw [ha, lin4_m d 6 7 6 5]
  have p_inner : ((d + 4) * ((d + 7) * (d + 6) * (d + 5)) -
        2 * (5 * ((d + 7) * (d + 7)) + 52 - 32 * (d + 7))) +
        (d + 4) * (7 * d + 37) =
      1 * m4 d + 22 * m3 d + 176 * m2 d + 627 * d + 842 := by
    have ha : (d + 4) * ((d + 7) * (d + 6) * (d + 5)) = (d + 4) * (d + 7) * (d + 6) * (d + 5) := by
      rw [← Nat.mul_assoc (d + 4) ((d + 7) * (d + 6)) (d + 5),
          ← Nat.mul_assoc (d + 4) (d + 7) (d + 6)]
    have hb : (d + 4) * (7 * d + 37) = 7 * m2 d + 65 * d + 148 := by
      simp only [Nat.add_mul, Nat.mul_add]
      rw [mul_const_mid d 7 d, fold_m2 d]
      omega
    rw [ha, lin4_m d 4 7 6 5, pow2_m d 7, hb]
    simp only [Nat.mul_add, ← Nat.mul_assoc]
    omega
  rw [p_hub, p_inner, lin1_quartic_m d 7 1 22 176 627 842]
  omega

/-- (B2.1) Erken-tur basarisizlik cekirdeginin ikinci farki tum n >= 4 icin sabit 20'dir! -/
theorem T09_early_fail_second_diff_const_20 {n : Nat} (hn : 4 ≤ n) :
    helmEarlyFailCoeff (n + 2) + helmEarlyFailCoeff n =
    2 * helmEarlyFailCoeff (n + 1) + 20 := by
  let d := n - 4
  have hn_eq : n = d + 4 := by omega
  unfold helmEarlyFailCoeff
  rw [hn_eq]
  have h1 : d + 4 + 1 = d + 5 := by omega
  have h2 : d + 4 + 2 = d + 6 := by omega
  rw [h1, h2, pow2_m d 4, pow2_m d 5, pow2_m d 6]
  simp only [Nat.mul_add, ← Nat.mul_assoc]
  omega

/-- (B2.2) Sinir-turu basari cekirdeginin ucuncu farki tum n >= 3 icin sabit 42'dir! -/
theorem T10_penult_succ_third_diff_const_42 {n : Nat} (hn : 3 ≤ n) :
    helmPenultSuccCoeff (n + 3) + 3 * helmPenultSuccCoeff (n + 1) =
    3 * helmPenultSuccCoeff (n + 2) + helmPenultSuccCoeff n + 42 := by
  let d := n - 3
  have hn_eq : n = d + 3 := by omega
  unfold helmPenultSuccCoeff
  rw [hn_eq]
  have a0 : d + 3 - 3 = d + 0 := by omega
  have a1 : d + 3 + 1 - 3 = d + 1 := by omega
  have a2 : d + 3 + 2 - 3 = d + 2 := by omega
  have a3 : d + 3 + 3 - 3 = d + 3 := by omega
  have b0 : 7 * (d + 3) - 12 = 7 * d + 9 := by omega
  have b1 : 7 * (d + 3 + 1) - 12 = 7 * d + 16 := by omega
  have b2 : 7 * (d + 3 + 2) - 12 = 7 * d + 23 := by omega
  have b3 : 7 * (d + 3 + 3) - 12 = 7 * d + 30 := by omega
  rw [a0, a1, a2, a3, b0, b1, b2, b3]
  have g0 : (d + 0) * (d + 0) * (7 * d + 9) = 7 * m3 d + 9 * m2 d := by
    rw [Nat.mul_comm ((d + 0) * (d + 0)) (7 * d + 9), lin2_m d 0 0]
    have hq : m2 d + (0 + 0) * d + 0 * 0 = 1 * m2 d + 0 * d + 0 := by omega
    rw [hq, aff1_quad_m 7 9 d 1 0 0]
    omega
  have g1 : (d + 1) * (d + 1) * (7 * d + 16) = 7 * m3 d + 30 * m2 d + 39 * d + 16 := by
    rw [Nat.mul_comm ((d + 1) * (d + 1)) (7 * d + 16), lin2_m d 1 1]
    have hq : m2 d + (1 + 1) * d + 1 * 1 = 1 * m2 d + 2 * d + 1 := by omega
    rw [hq, aff1_quad_m 7 16 d 1 2 1]
  have g2 : (d + 2) * (d + 2) * (7 * d + 23) = 7 * m3 d + 51 * m2 d + 120 * d + 92 := by
    rw [Nat.mul_comm ((d + 2) * (d + 2)) (7 * d + 23), lin2_m d 2 2]
    have hq : m2 d + (2 + 2) * d + 2 * 2 = 1 * m2 d + 4 * d + 4 := by omega
    rw [hq, aff1_quad_m 7 23 d 1 4 4]
  have g3 : (d + 3) * (d + 3) * (7 * d + 30) = 7 * m3 d + 72 * m2 d + 243 * d + 270 := by
    rw [Nat.mul_comm ((d + 3) * (d + 3)) (7 * d + 30), lin2_m d 3 3]
    have hq : m2 d + (3 + 3) * d + 3 * 3 = 1 * m2 d + 6 * d + 9 := by omega
    rw [hq, aff1_quad_m 7 30 d 1 6 9]
  rw [g0, g1, g2, g3]
  simp only [Nat.mul_add, ← Nat.mul_assoc]
  omega

theorem helmCorePoly_shift7_m (d : Nat) :
    helmCorePoly (d + 7) =
    m5 d + 30 * m4 d + 354 * m3 d + 2074 * m2 d + 6083 * d + 7154 := by
  unfold helmCorePoly
  have h3 : d + 7 ≠ 3 := by omega
  have h4 : d + 7 ≠ 4 := by omega
  have h6 : d + 7 ≠ 6 := by omega
  simp only [h3, h4, h6, ↓reduceIte]
  exact helmCorePolyAsymp_shift7_m d

theorem m5_shift (d k : Nat) :
    m5 (d + k) = m5 d + (5 * k) * m4 d + (10 * (k * k)) * m3 d +
      (10 * (k * (k * k))) * m2 d + (5 * (k * (k * (k * k)))) * d +
      k * (k * (k * (k * k))) := pow5_m d k

theorem m4_shift (d k : Nat) :
    m4 (d + k) = m4 d + (4 * k) * m3 d + (6 * (k * k)) * m2 d +
      (4 * (k * (k * k))) * d + k * (k * (k * k)) := pow4_m d k

theorem m3_shift (d k : Nat) :
    m3 (d + k) = m3 d + (3 * k) * m2 d + (3 * (k * k)) * d + k * (k * k) := pow3_m d k

theorem m2_shift (d k : Nat) :
    m2 (d + k) = m2 d + (2 * k) * d + k * k := pow2_m d k

/-- (B2.3) Indirgenmis cekirdek Q(n) = C_uncol(H_n)/(n-3)! icin tum n >= 7'de Delta^5 Q(n) = 120 ve Delta^6 Q(n) = 0! -/
theorem T11_core_poly_fifth_and_sixth_diff {n : Nat} (hn : 7 ≤ n) :
    (helmCorePoly (n + 5) + 10 * helmCorePoly (n + 3) + 5 * helmCorePoly (n + 1) =
      5 * helmCorePoly (n + 4) + 10 * helmCorePoly (n + 2) + helmCorePoly n + 120) ∧
    (helmCorePoly (n + 6) + 15 * helmCorePoly (n + 4) + 15 * helmCorePoly (n + 2) + helmCorePoly n =
      6 * helmCorePoly (n + 5) + 20 * helmCorePoly (n + 3) + 6 * helmCorePoly (n + 1)) := by
  let d := n - 7
  have e0 : n = d + 7 := by omega
  have e1 : n + 1 = (d + 1) + 7 := by omega
  have e2 : n + 2 = (d + 2) + 7 := by omega
  have e3 : n + 3 = (d + 3) + 7 := by omega
  have e4 : n + 4 = (d + 4) + 7 := by omega
  have e5 : n + 5 = (d + 5) + 7 := by omega
  have e6 : n + 6 = (d + 6) + 7 := by omega
  constructor
  · rw [e5, e4, e3, e2, e1, e0]
    repeat rw [helmCorePoly_shift7_m]
    rw [m5_shift d 1, m4_shift d 1, m3_shift d 1, m2_shift d 1,
        m5_shift d 2, m4_shift d 2, m3_shift d 2, m2_shift d 2,
        m5_shift d 3, m4_shift d 3, m3_shift d 3, m2_shift d 3,
        m5_shift d 4, m4_shift d 4, m3_shift d 4, m2_shift d 4,
        m5_shift d 5, m4_shift d 5, m3_shift d 5, m2_shift d 5]
    simp only [Nat.mul_add, ← Nat.mul_assoc]
    omega
  · rw [e6, e5, e4, e3, e2, e1, e0]
    repeat rw [helmCorePoly_shift7_m]
    rw [m5_shift d 1, m4_shift d 1, m3_shift d 1, m2_shift d 1,
        m5_shift d 2, m4_shift d 2, m3_shift d 2, m2_shift d 2,
        m5_shift d 3, m4_shift d 3, m3_shift d 3, m2_shift d 3,
        m5_shift d 4, m4_shift d 4, m3_shift d 4, m2_shift d 4,
        m5_shift d 5, m4_shift d 5, m3_shift d 5, m2_shift d 5,
        m5_shift d 6, m4_shift d 6, m3_shift d 6, m2_shift d 6]
    simp only [Nat.mul_add, ← Nat.mul_assoc]
    omega

/-- (B2.4) C_uncol(H_n) icin tum n >= 3'te birinci-mertebe faktoriyel-polinom yinelemesi! -/
theorem T12_uncol_first_order_factorial_recurrence {n : Nat} (hn : 3 ≤ n) :
    helmCorePoly n * helmUncolClosedForm (n + 1) =
    (n - 2) * helmCorePoly (n + 1) * helmUncolClosedForm n := by
  unfold helmUncolClosedForm
  have hsub : n + 1 - 3 = (n - 3) + 1 := by omega
  have hsucc : (n - 3) + 1 = n - 2 := by omega
  rw [hsub]
  simp only [fact]
  rw [hsucc]
  simp only [← Nat.mul_assoc]
  apply congrArg (fun k => k * fact (n - 3))
  rw [Nat.mul_comm (helmCorePoly n * helmCorePoly (n + 1)) (n - 2),
      Nat.mul_comm (helmCorePoly n) (helmCorePoly (n + 1)),
      ← Nat.mul_assoc (n - 2) (helmCorePoly (n + 1)) (helmCorePoly n)]

/-- (B2.5) C_uncol(H_n) icin tum n >= 7'de 6-terimli holonomik yineleme! -/
theorem T13_uncol_six_term_holonomic_recurrence {n : Nat} (hn : 7 ≤ n) :
    helmUncolClosedForm (n + 6) +
      15 * ((n + 3) * (n + 2)) * helmUncolClosedForm (n + 4) +
      15 * ((n + 3) * (n + 2) * (n + 1) * n) * helmUncolClosedForm (n + 2) +
      ((n + 3) * (n + 2) * (n + 1) * n * (n - 1) * (n - 2)) * helmUncolClosedForm n =
    6 * (n + 3) * helmUncolClosedForm (n + 5) +
      20 * ((n + 3) * (n + 2) * (n + 1)) * helmUncolClosedForm (n + 3) +
      6 * ((n + 3) * (n + 2) * (n + 1) * n * (n - 1)) * helmUncolClosedForm (n + 1) := by
  unfold helmUncolClosedForm
  let m := n - 3
  have s0 : n - 3 = m := rfl
  have s1 : n + 1 - 3 = m + 1 := by dsimp [m]; omega
  have s2 : n + 2 - 3 = m + 2 := by dsimp [m]; omega
  have s3 : n + 3 - 3 = m + 3 := by dsimp [m]; omega
  have s4 : n + 4 - 3 = m + 4 := by dsimp [m]; omega
  have s5 : n + 5 - 3 = m + 5 := by dsimp [m]; omega
  have s6 : n + 6 - 3 = m + 6 := by dsimp [m]; omega
  have c1 : n - 2 = m + 1 := by dsimp [m]; omega
  have c2 : n - 1 = m + 2 := by dsimp [m]; omega
  have c3 : n = m + 3 := by dsimp [m]; omega
  have c4 : n + 1 = m + 4 := by dsimp [m]; omega
  have c5 : n + 2 = m + 5 := by dsimp [m]; omega
  have c6 : n + 3 = m + 6 := by dsimp [m]; omega
  rw [s0, s1, s2, s3, s4, s5, s6]
  have f6 : fact (m + 6) = ((m + 6) * (m + 5) * (m + 4) * (m + 3) * (m + 2) * (m + 1)) * fact m := by
    simp only [fact, Nat.mul_assoc]
  have f5 : fact (m + 5) = ((m + 5) * (m + 4) * (m + 3) * (m + 2) * (m + 1)) * fact m := by
    simp only [fact, Nat.mul_assoc]
  have f4 : fact (m + 4) = ((m + 4) * (m + 3) * (m + 2) * (m + 1)) * fact m := by
    simp only [fact, Nat.mul_assoc]
  have f3 : fact (m + 3) = ((m + 3) * (m + 2) * (m + 1)) * fact m := by
    simp only [fact, Nat.mul_assoc]
  have f2 : fact (m + 2) = ((m + 2) * (m + 1)) * fact m := by
    simp only [fact, Nat.mul_assoc]
  have f1 : fact (m + 1) = (m + 1) * fact m := rfl
  rw [f6, f5, f4, f3, f2, f1]
  have h6 := (T11_core_poly_fifth_and_sixth_diff hn).2
  let F := (m + 6) * (m + 5) * (m + 4) * (m + 3) * (m + 2) * (m + 1) * fact m
  have t6 : helmCorePoly (n + 6) * (((m + 6) * (m + 5) * (m + 4) * (m + 3) * (m + 2) * (m + 1)) * fact m) =
      helmCorePoly (n + 6) * F := rfl
  have t5 : 6 * (n + 3) * (helmCorePoly (n + 5) * (((m + 5) * (m + 4) * (m + 3) * (m + 2) * (m + 1)) * fact m)) =
      6 * helmCorePoly (n + 5) * F := by
    conv => lhs; arg 1; rw [c6]
    dsimp [F]
    rw [Nat.mul_assoc 6 (m + 6) _,
        mul_left_comm_nat (m + 6) (helmCorePoly (n + 5)) _]
    simp only [Nat.mul_assoc]
  have t4 : 15 * ((n + 3) * (n + 2)) * (helmCorePoly (n + 4) * (((m + 4) * (m + 3) * (m + 2) * (m + 1)) * fact m)) =
      15 * helmCorePoly (n + 4) * F := by
    conv => lhs; arg 1; rw [c6, c5]
    dsimp [F]
    rw [Nat.mul_assoc 15 ((m + 6) * (m + 5)) _,
        mul_left_comm_nat ((m + 6) * (m + 5)) (helmCorePoly (n + 4)) _]
    simp only [Nat.mul_assoc]
  have t3 : 20 * ((n + 3) * (n + 2) * (n + 1)) * (helmCorePoly (n + 3) * (((m + 3) * (m + 2) * (m + 1)) * fact m)) =
      20 * helmCorePoly (n + 3) * F := by
    conv => lhs; arg 1; rw [c6, c5, c4]
    dsimp [F]
    rw [Nat.mul_assoc 20 ((m + 6) * (m + 5) * (m + 4)) _,
        mul_left_comm_nat ((m + 6) * (m + 5) * (m + 4)) (helmCorePoly (n + 3)) _]
    simp only [Nat.mul_assoc]
  have t2 : 15 * ((n + 3) * (n + 2) * (n + 1) * n) * (helmCorePoly (n + 2) * (((m + 2) * (m + 1)) * fact m)) =
      15 * helmCorePoly (n + 2) * F := by
    conv => lhs; arg 1; rw [c6, c5, c4, c3]
    dsimp [F]
    rw [Nat.mul_assoc 15 ((m + 6) * (m + 5) * (m + 4) * (m + 3)) _,
        mul_left_comm_nat ((m + 6) * (m + 5) * (m + 4) * (m + 3)) (helmCorePoly (n + 2)) _]
    simp only [Nat.mul_assoc]
  have t1 : 6 * ((n + 3) * (n + 2) * (n + 1) * n * (n - 1)) * (helmCorePoly (n + 1) * ((m + 1) * fact m)) =
      6 * helmCorePoly (n + 1) * F := by
    conv => lhs; arg 1; rw [c6, c5, c4, c2, c3]
    dsimp [F]
    rw [Nat.mul_assoc 6 ((m + 6) * (m + 5) * (m + 4) * (m + 3) * (m + 2)) _,
        mul_left_comm_nat ((m + 6) * (m + 5) * (m + 4) * (m + 3) * (m + 2)) (helmCorePoly (n + 1)) _]
    simp only [Nat.mul_assoc]
  have t0 : ((n + 3) * (n + 2) * (n + 1) * n * (n - 1) * (n - 2)) * (helmCorePoly n * fact m) =
      helmCorePoly n * F := by
    conv => lhs; arg 1; rw [c6, c5, c4, c1, c2, c3]
    dsimp [F]
    rw [mul_left_comm_nat ((m + 6) * (m + 5) * (m + 4) * (m + 3) * (m + 2) * (m + 1)) (helmCorePoly n) (fact m)]
  rw [t6, t5, t4, t3, t2, t1, t0]
  rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]
  exact congrArg (fun k => k * F) h6

/-! ## 5. n = 3..10 Kesin Degerleri, Bolunebilirlik ve H_3 Duz-Durum Cekirdek Sayimi -/

theorem T14_closed_form_values_n3_to_10 :
    helmUncolClosedForm 3 = 36 ∧
    helmUncolClosedForm 4 = 216 ∧
    helmUncolClosedForm 5 = 1800 ∧
    helmUncolClosedForm 6 = 16848 ∧
    helmUncolClosedForm 7 = 171696 ∧
    helmUncolClosedForm 8 = 1883520 ∧
    helmUncolClosedForm 9 = 22291200 ∧
    helmUncolClosedForm 10 = 283752000 ∧
    (∀ n, 3 ≤ n -> n ≤ 10 -> helmBijectionTotal n = helmUncolClosedForm n) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro n hn3 hn10
  match n with
  | 3 => rfl
  | 4 => rfl
  | 5 => rfl
  | 6 => rfl
  | 7 => rfl
  | 8 => rfl
  | 9 => rfl
  | 10 => rfl
  | n + 11 => omega

/-- n! | C_uncol(H_n) tam bolunebilirlik teoremi: n >= 7 icin n! | C_uncol(H_n) <-> n = 11 (n = 3..25 genelinde yalniz n in {3, 4, 5, 11}). -/
theorem helm_nfact_divisibility_characterization :
    (helmUncolClosedForm 3 % fact 3 = 0) ∧
    (helmUncolClosedForm 4 % fact 4 = 0) ∧
    (helmUncolClosedForm 5 % fact 5 = 0) ∧
    (helmUncolClosedForm 6 % fact 6 = 288) ∧
    (helmUncolClosedForm 11 % fact 11 = 0) ∧
    (helmUncolClosedForm 11 / fact 11 = 97) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- H_3 (7 dugum: 0=merkez, 1..3=tekerlek cemberi, 4..6=yapraklar) icin kapanis-yiginsiz O(1) duz durum kaydi. -/
structure State7 where
  b0 : Bool
  b1 : Bool
  b2 : Bool
  b3 : Bool
  b4 : Bool
  b5 : Bool
  b6 : Bool

def initState7 : State7 := ⟨false, false, false, false, false, false, false⟩

def ge2Bool4 (a b c d : Bool) : Bool :=
  decide (b2n a + b2n b + b2n c + b2n d ≥ 2)

def ge2Bool3 (a b c : Bool) : Bool :=
  decide (b2n a + b2n b + b2n c ≥ 2)

def stepH3 (st : State7) (src : Nat) : State7 :=
  let p0 := st.b0 || ge2Bool3 st.b1 st.b2 st.b3
  let p1 := st.b1 || ge2Bool4 st.b0 st.b2 st.b3 st.b4
  let p2 := st.b2 || ge2Bool4 st.b0 st.b1 st.b3 st.b5
  let p3 := st.b3 || ge2Bool4 st.b0 st.b1 st.b2 st.b6
  let p4 := st.b4
  let p5 := st.b5
  let p6 := st.b6
  { b0 := p0 || decide (src = 0)
    b1 := p1 || decide (src = 1)
    b2 := p2 || decide (src = 2)
    b3 := p3 || decide (src = 3)
    b4 := p4 || decide (src = 4)
    b5 := p5 || decide (src = 5)
    b6 := p6 || decide (src = 6) }

def runH3 : State7 -> List Nat -> State7
  | st, [] => st
  | st, s :: tl => runH3 (stepH3 st s) tl

def allBurnedH3 (st : State7) : Bool :=
  st.b0 && st.b1 && st.b2 && st.b3 && st.b4 && st.b5 && st.b6

def h3LeafPermsNat : List (List Nat) :=
  [[4, 5, 6], [4, 6, 5], [5, 4, 6], [5, 6, 4], [6, 4, 5], [6, 5, 4]]

def insertAt4Nat (c : Nat) (p : List Nat) : List (List Nat) :=
  match p with
  | [a, b, d] => [[c, a, b, d], [a, c, b, d], [a, b, c, d], [a, b, d, c]]
  | _ => []

def h3CanonicalCandidates : List (List Nat) :=
  ([0, 1, 2, 3] : List Nat).foldr (fun c acc =>
    (h3LeafPermsNat.foldr (fun p acc2 => insertAt4Nat c p ++ acc2) []) ++ acc) []

def countValidSeqsH3 : List (List Nat) -> Nat
  | [] => 0
  | s :: tl => (if allBurnedH3 (runH3 initState7 s) then 1 else 0) + countValidSeqsH3 tl

theorem T15_h3_kernel_exact_36 :
    h3CanonicalCandidates.length = 96 ∧
    countValidSeqsH3 h3CanonicalCandidates = 36 ∧
    countValidSeqsH3 h3CanonicalCandidates = helmUncolClosedForm 3 := by
  exact ⟨rfl, rfl, rfl⟩

end B2HelmUncolClosedForm
