/-
================================================================================
KONU-10-DISIPLINLERARASI-BILIM: Agaclarda Yayin Baskinlik Sayisi (Broadcast Domination)
Paket: KOMUTAN-DALGA-20261204-04-hortazork
Tarih: 2026-12-04
Derleyici Hedefi: Saf Lean 4.36.0 (Mathlib bagimliligi yok, sorry yok, ozel axiom yok)
================================================================================

NEYI KANITLAR:
1. `broadcast_le_radius`: Herhangi bir sonlu dugum kumesi `Fin n`, uzaklik fonksiyonu `d`,
   merkez dugum `c` ve `r >= 1` yaricapi icin, her `v` dugumunun `c`'ye uzakligi `<= r` ise,
   `c` merkezine `r` gucu yerlestiren tek yayincili yayin gecerli bir baskin yayindir ve
   toplam maliyeti tam olarak `r`'dir.
2. `broadcast_le_domination`: Herhangi bir baskin kume `D` (her `v` icin `D u = true` ve
   `d u v <= 1` saglayan bir `u` varsa) icin, `D` uzerinde `1` ve disinda `0` degerini alan
   yayin gecerli bir baskin yayindir ve maliyeti tam olarak `|D|` (`setCard D`)'dir.
3. `edge_addition_monotone`: Her `u, v` icin `d' u v <= d u v` saglaniyorsa (ornegin grafa
   yeni kenar eklenmesiyle uzakliklarin azalmasi/korunmasi), `d` metriginde gecerli olan
   her baskin yayin `d'` metriginde de gecerlidir (yayin baskinliginda Braess paradoksu yoktur).
4. `path_broadcast_lower_bound`: Evrensel tum `n : Nat` icin yol grafi `P_n` uzerinde
   (`|i - j|` uzakligiyla) her gecerli baskin yayinin maliyeti `(n + 2) / 3` (yani `ceil(n/3)`)
   degerinden buyuk veya esittir. Kanit sonlu durum taramasi (`decide`) degil, cift sayim
   (double counting) ve aralik kapsama (`<= 2*r + 1 <= 3*r`) ust sinirina dayanan tam
   evrensel bir ispatdir.
5. `path_broadcast_upper_bound`: Evrensel tum `n >= 1` icin `P_n` uzerinde maliyeti tam
   olarak `(n + 2) / 3` olan acik bir baskin yayin kurulumu (`u % 3 = 1` dugumlerine ve
   `n % 3 = 1` durumunda son sinir dugumune guc `1`). (4 ve 5 birlikte `gamma_b(P_n) = ceil(n/3)`
   esitligini tum `n >= 1` icin kanitlar.)
6. `path_non_radial_iff`: Evrensel tum `n >= 2` icin `(n + 2) / 3 < n / 2` (yani
   `gamma_b(P_n) < rad(P_n)`, yol grafinin radyal olmamasi) kosulunun tam olarak
   `n = 6` veya `n >= 8` ile esdeger oldugunun kaniti.
7. `subdivided_star_arbitrarily_large_advantage`: Evrensel tum `k >= 2` icin her bacagi
   uzunluk 2 olan `k` bacakli bolunmus yildiz agacinda `S(k, 2)` (`2k + 1` dugum):
   merkeze guc 2 koyarak maliyet = 2 olan gecerli bir baskin yayin vardir; buna karsin
   her standart baskin kume `D` her bacagin (orta veya yaprak) en az bir dugumunu icermek
   zorundadir, yani `|D| >= k` ve dolayisiyla `|D| - 2 >= k - 2` farki `k` ile sinirsiz buyur.

NEYI KANITLAMAZ:
- Genel graflarda veya genel agaclarda `gamma_b(T)` hesaplayan polinom zamanli bir algoritma
  (ornegin Dabney-Dean-Hedetniemi dinamik programlama algoritmasi) veya genel agaclar
  icin Herke-Mynhardt karakterizasyon teoremleri bu dosyada ispatlanmamistir.
- `d : Fin n -> Fin n -> Nat` uzaklik fonksiyonunun genel metrik aksiyomlari veya bir
  `SimpleGraph` en kisa yol uzakligindan turetilmesi soyut olarak varsayilmaz; 1-3 numarali
  teoremler herhangi bir uzaklik fonksiyonu icin gecerlidir, 4-7 numarali teoremler ise
  `P_n` ve `S(k, 2)` agaclarinin acik en kisa yol uzaklik fonksiyonlari (`pathDist`, `subStarDist`)
  uzerinde kanitlanir.
- `broadcast_le_radius` teoreminde `r >= 1` kosulu gerekir: tek dugumlu `K_1` grafi icin
  yaricap `0` iken, en az bir aktif yayinci (`f u >= 1`) kosulu geregi `gamma_b(K_1) = 1 > 0`.
- `path_non_radial_iff` icinde `rad(P_n) = n / 2` (yani `floor(n / 2)`) ifadesi `P_n`'nin
  bilinen yaricap formulu olarak alinir.
================================================================================
-/

namespace BroadcastDomination

/-- `Fin n` uzerinde dogal sayi toplami. -/
def finSum : {n : Nat} → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => finSum (fun i : Fin n => f i.castSucc) + f (Fin.last n)

/-- Bir boolean altkumenin eleman sayisi (`|D|`). -/
def setCard : {n : Nat} → (Fin n → Bool) → Nat
  | 0, _ => 0
  | n + 1, D => setCard (fun i : Fin n => D i.castSucc) + if D (Fin.last n) then 1 else 0

/-- Gecerli baskin yayin tanimi: her `v` dugumu icin `f u >= 1` ve `d u v <= f u` saglayan
    en az bir aktif yayinci `u` bulunmalidir. -/
def IsDominatingBroadcast {n : Nat} (d : Fin n → Fin n → Nat) (f : Fin n → Nat) : Prop :=
  ∀ v : Fin n, ∃ u : Fin n, 1 ≤ f u ∧ d u v ≤ f u

/-- Bir yayinin toplam maliyeti. -/
def broadcastCost {n : Nat} (f : Fin n → Nat) : Nat :=
  finSum f

/-- Standart baskin kume tanimi: her `v` dugumu icin `D u = true` ve `d u v <= 1` saglayan
    bir `u` dugumu vardir. -/
def IsDominatingSet {n : Nat} (d : Fin n → Fin n → Nat) (D : Fin n → Bool) : Prop :=
  ∀ v : Fin n, ∃ u : Fin n, D u = true ∧ d u v ≤ 1

/-! ### Yardimci Toplam Lemmalari -/

theorem finSum_zero : ∀ {n : Nat}, finSum (fun _ : Fin n => 0) = 0
  | 0 => rfl
  | n + 1 => by
    simp [finSum, finSum_zero (n := n)]

theorem finSum_const (n c : Nat) : finSum (fun _ : Fin n => c) = n * c := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    simp [finSum, ih, Nat.succ_mul]

theorem finSum_add {n : Nat} (f g : Fin n → Nat) :
    finSum (fun i => f i + g i) = finSum f + finSum g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum]
    rw [ih]
    omega

theorem finSum_mul_left {n : Nat} (c : Nat) (f : Fin n → Nat) :
    finSum (fun i => c * f i) = c * finSum f := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    simp only [finSum]
    rw [ih, Nat.mul_add]

theorem finSum_le_finSum {n : Nat} {f g : Fin n → Nat} (h : ∀ i : Fin n, f i ≤ g i) :
    finSum f ≤ finSum g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    simp only [finSum]
    exact Nat.add_le_add (ih (fun i => h i.castSucc)) (h (Fin.last n))

theorem finSum_comm {n m : Nat} (g : Fin n → Fin m → Nat) :
    finSum (fun i : Fin n => finSum (fun j : Fin m => g i j)) =
    finSum (fun j : Fin m => finSum (fun i : Fin n => g i j)) := by
  induction n with
  | zero =>
    simp [finSum, finSum_zero]
  | succ n ih =>
    simp only [finSum]
    rw [ih, finSum_add]

theorem finSum_single {n : Nat} (c : Fin n) (val : Nat) :
    finSum (fun u : Fin n => if u = c then val else 0) = val := by
  induction n with
  | zero => exact Fin.elim0 c
  | succ n ih =>
    simp only [finSum]
    by_cases hc : c = Fin.last n
    · subst hc
      have hzero : (fun i : Fin n => if i.castSucc = Fin.last n then val else 0) = (fun _ => 0) := by
        funext i
        have hne : i.castSucc ≠ Fin.last n := by
          intro h
          have := congrArg Fin.val h
          simp [Fin.val_castSucc, Fin.val_last] at this
          omega
        simp [hne]
      rw [hzero, finSum_zero]
      simp
    · have hlt : c.val < n := by
        have hle := c.isLt
        have hne : c.val ≠ n := by
          intro h
          apply hc
          exact Fin.ext h
        omega
      let c' : Fin n := ⟨c.val, hlt⟩
      have hc_eq : c'.castSucc = c := Fin.ext rfl
      have hcast : (fun i : Fin n => if i.castSucc = c then val else 0) =
                   (fun i : Fin n => if i = c' then val else 0) := by
        funext i
        have hiff : i.castSucc = c ↔ i = c' := by
          constructor
          · intro h
            apply Fin.ext
            have := congrArg Fin.val h
            simpa [Fin.val_castSucc, c'] using this
          · intro h
            subst h
            exact hc_eq
        simp [hiff]
      have hne_last : Fin.last n ≠ c := fun h => hc h.symm
      rw [hcast, ih c']
      simp [hne_last]

theorem finSum_indicator_eq_setCard {n : Nat} (D : Fin n → Bool) :
    finSum (fun u : Fin n => if D u then 1 else 0) = setCard D := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum, setCard]
    rw [ih]

theorem one_le_finSum_of_exists {n : Nat} (f : Fin n → Nat) (u : Fin n) (hu : 1 ≤ f u) :
    1 ≤ finSum f := by
  induction n with
  | zero => exact Fin.elim0 u
  | succ n ih =>
    simp only [finSum]
    by_cases h : u = Fin.last n
    · subst h
      omega
    · have hlt : u.val < n := by
        have := u.isLt
        have hne : u.val ≠ n := fun hv => h (Fin.ext hv)
        omega
      have hih := ih (fun i : Fin n => f i.castSucc) ⟨u.val, hlt⟩ hu
      omega

/-! ### Teorem 1: `broadcast_le_radius` -/

theorem broadcast_le_radius {n : Nat} (d : Fin n → Fin n → Nat) (c : Fin n) (r : Nat)
    (hr : 1 ≤ r) (hrad : ∀ v : Fin n, d c v ≤ r) :
    let f : Fin n → Nat := fun u => if u = c then r else 0
    IsDominatingBroadcast d f ∧ broadcastCost f = r := by
  intro f
  constructor
  · intro v
    refine ⟨c, ?_, ?_⟩
    · simpa [f] using hr
    · simpa [f] using hrad v
  · exact finSum_single c r

/-! ### Teorem 2: `broadcast_le_domination` -/

theorem broadcast_le_domination {n : Nat} (d : Fin n → Fin n → Nat) (D : Fin n → Bool)
    (hD : IsDominatingSet d D) :
    let f : Fin n → Nat := fun u => if D u then 1 else 0
    IsDominatingBroadcast d f ∧ broadcastCost f = setCard D := by
  intro f
  constructor
  · intro v
    obtain ⟨u, hDu, hduv⟩ := hD v
    refine ⟨u, ?_, ?_⟩
    · simp [f, hDu]
    · simpa [f, hDu] using hduv
  · exact finSum_indicator_eq_setCard D

/-! ### Teorem 3: `edge_addition_monotone` -/

theorem edge_addition_monotone {n : Nat} (d d' : Fin n → Fin n → Nat)
    (hle : ∀ u v : Fin n, d' u v ≤ d u v) (f : Fin n → Nat)
    (hf : IsDominatingBroadcast d f) :
    IsDominatingBroadcast d' f := by
  intro v
  obtain ⟨u, hfu, hduv⟩ := hf v
  exact ⟨u, hfu, Nat.le_trans (hle u v) hduv⟩

/-! ### Yol Grafi `P_n` ve Teorem 4-6 -/

/-- Yol grafi `P_n` uzerindeki en kisa yol uzakligi `|u - v|`. -/
def pathDist {n : Nat} (u v : Fin n) : Nat :=
  if u.val ≤ v.val then v.val - u.val else u.val - v.val

theorem finSum_interval_le (n L R : Nat) :
    finSum (fun v : Fin n => if L ≤ v.val ∧ v.val ≤ R then 1 else 0) ≤
    (if n ≤ R + 1 then n else R + 1) - L := by
  induction n with
  | zero =>
    simp [finSum]
  | succ n ih =>
    simp only [finSum, Fin.val_castSucc, Fin.val_last]
    by_cases h : L ≤ n ∧ n ≤ R
    · simp only [h, and_self, ite_true]
      split at ih <;> split <;> omega
    · simp only [h, ite_false]
      split at ih <;> split <;> omega

theorem path_single_coverage_le {n : Nat} (u : Fin n) (r : Nat) :
    finSum (fun v : Fin n => if 1 ≤ r ∧ pathDist u v ≤ r then 1 else 0) ≤ 3 * r := by
  by_cases hr : 1 ≤ r
  · have hstep : finSum (fun v : Fin n => if 1 ≤ r ∧ pathDist u v ≤ r then 1 else 0) ≤
        finSum (fun v : Fin n => if u.val - r ≤ v.val ∧ v.val ≤ u.val + r then 1 else 0) := by
      apply finSum_le_finSum
      intro v
      by_cases h : 1 ≤ r ∧ pathDist u v ≤ r
      · have hbounds : u.val - r ≤ v.val ∧ v.val ≤ u.val + r := by
          unfold pathDist at h
          split at h <;> omega
        simp [h, hbounds]
      · simp [h]
    have hint := finSum_interval_le n (u.val - r) (u.val + r)
    split at hint <;> omega
  · have hzero : (fun v : Fin n => if 1 ≤ r ∧ pathDist u v ≤ r then 1 else 0) = (fun _ => 0) := by
      funext v
      simp [hr]
    rw [hzero, finSum_zero]
    omega

/-! ### Teorem 4: `path_broadcast_lower_bound` -/

theorem path_broadcast_lower_bound (n : Nat) (f : Fin n → Nat)
    (hf : IsDominatingBroadcast pathDist f) :
    (n + 2) / 3 ≤ broadcastCost f := by
  have hcover : ∀ v : Fin n,
      1 ≤ finSum (fun u : Fin n => if 1 ≤ f u ∧ pathDist u v ≤ f u then 1 else 0) := by
    intro v
    obtain ⟨u, hfu, hduv⟩ := hf v
    apply one_le_finSum_of_exists _ u
    simp [hfu, hduv]
  have hsum1 : n ≤ finSum (fun v : Fin n =>
      finSum (fun u : Fin n => if 1 ≤ f u ∧ pathDist u v ≤ f u then 1 else 0)) := by
    have hle := finSum_le_finSum hcover
    rw [finSum_const] at hle
    omega
  have hsum2 : finSum (fun v : Fin n =>
      finSum (fun u : Fin n => if 1 ≤ f u ∧ pathDist u v ≤ f u then 1 else 0)) ≤
      3 * broadcastCost f := by
    rw [finSum_comm]
    have hle := finSum_le_finSum (fun u : Fin n => path_single_coverage_le u (f u))
    rw [finSum_mul_left] at hle
    exact hle
  have hmain : n ≤ 3 * broadcastCost f := Nat.le_trans hsum1 hsum2
  omega

/-! ### Teorem 5: `path_broadcast_upper_bound` -/

theorem finSum_mod3_eq_one (k : Nat) :
    finSum (fun u : Fin k => if u.val % 3 = 1 then 1 else 0) = (k + 1) / 3 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [finSum, Fin.val_castSucc, Fin.val_last]
    rw [ih]
    by_cases h : k % 3 = 1
    · simp [h]; omega
    · simp [h]; omega

theorem path_broadcast_upper_bound (n : Nat) (hn : 1 ≤ n) :
    ∃ f : Fin n → Nat, IsDominatingBroadcast pathDist f ∧ broadcastCost f = (n + 2) / 3 := by
  let f : Fin n → Nat := fun u => if u.val % 3 = 1 ∨ (n % 3 = 1 ∧ u.val + 1 = n) then 1 else 0
  refine ⟨f, ?_, ?_⟩
  · intro v
    have hlt := v.isLt
    by_cases h1 : v.val % 3 = 1
    · refine ⟨v, ?_, ?_⟩
      · simp [f, h1]
      · simp [f, h1, pathDist]
    · by_cases h2 : v.val % 3 = 2
      · have hprev_lt : v.val - 1 < n := by omega
        let u : Fin n := ⟨v.val - 1, hprev_lt⟩
        have hu1 : u.val % 3 = 1 := by simp [u]; omega
        refine ⟨u, ?_, ?_⟩
        · simp [f, hu1]
        · simp only [f, hu1, true_or, ite_true, pathDist, u]
          split <;> omega
      · by_cases hlast : v.val + 1 = n
        · have hn1 : n % 3 = 1 := by omega
          refine ⟨v, ?_, ?_⟩
          · simp [f, hn1, hlast]
          · simp [f, hn1, hlast, pathDist]
        · have hnext_lt : v.val + 1 < n := by omega
          let u : Fin n := ⟨v.val + 1, hnext_lt⟩
          have hu1 : u.val % 3 = 1 := by simp [u]; omega
          refine ⟨u, ?_, ?_⟩
          · simp [f, hu1]
          · simp only [f, hu1, true_or, ite_true, pathDist, u]
            split <;> omega
  · unfold broadcastCost
    by_cases hn1 : n % 3 = 1
    · let lastV : Fin n := ⟨n - 1, by omega⟩
      have hsplit : f = (fun u : Fin n =>
          (if u.val % 3 = 1 then 1 else 0) + (if u = lastV then 1 else 0)) := by
        funext u
        have hlt := u.isLt
        have heq_iff : u.val + 1 = n ↔ u = lastV := by
          constructor
          · intro h
            apply Fin.ext
            simp [lastV]
            omega
          · intro h
            subst h
            simp [lastV]
            omega
        by_cases hu1 : u.val % 3 = 1
        · have hne : u ≠ lastV := by
            intro h
            have := heq_iff.mpr h
            omega
          simp [f, hu1, hne]
        · by_cases hul : u = lastV
          · have hlast : u.val + 1 = n := heq_iff.mpr hul
            have hite : (if u = lastV then 1 else 0) = 1 := by simp [hul]
            rw [hite]
            simp [f, hu1, hlast, hn1]
          · have hnlast : u.val + 1 ≠ n := fun h => hul (heq_iff.mp h)
            have hite : (if u = lastV then 1 else 0) = 0 := by simp [hul]
            rw [hite]
            simp [f, hu1, hnlast, hn1]
      rw [hsplit, finSum_add, finSum_mod3_eq_one, finSum_single]
      omega
    · have hsimp : f = (fun u : Fin n => if u.val % 3 = 1 then 1 else 0) := by
        funext u
        simp [f, hn1]
      rw [hsimp, finSum_mod3_eq_one]
      omega

/-! ### Teorem 6: `path_non_radial_iff` -/

theorem path_non_radial_iff (n : Nat) (hn : 2 ≤ n) :
    (n + 2) / 3 < n / 2 ↔ n = 6 ∨ 8 ≤ n := by
  omega

/-! ### Teorem 7: `subdivided_star_arbitrarily_large_advantage` -/

/-- Bolunmus yildiz agaci `S(k, 2)` (`2k + 1` dugum) uzerinde merkeze uzaklik:
    merkez `0` -> 0, orta dugumler `2i + 1` -> 1, yapraklar `2i + 2` -> 2. -/
def subStarCenterDist (x : Nat) : Nat :=
  if x = 0 then 0 else if x % 2 = 1 then 1 else 2

/-- Bolunmus yildiz agaci `S(k, 2)` uzerindeki kesin en kisa yol uzakligi. -/
def subStarDist (k : Nat) (u v : Fin (2 * k + 1)) : Nat :=
  if u = v then 0
  else if u.val = 0 then subStarCenterDist v.val
  else if v.val = 0 then subStarCenterDist u.val
  else if (u.val - 1) / 2 = (v.val - 1) / 2 then 1
  else subStarCenterDist u.val + subStarCenterDist v.val

theorem setCard_subStar_decomp (k : Nat) (D : Fin (2 * k + 1) → Bool) :
    setCard D =
      (if D ⟨0, by omega⟩ then 1 else 0) +
      finSum (fun i : Fin k =>
        (if D ⟨2 * i.val + 1, by omega⟩ then 1 else 0) +
        (if D ⟨2 * i.val + 2, by omega⟩ then 1 else 0)) := by
  induction k with
  | zero =>
    simp [setCard, finSum, Fin.last]
  | succ k ih =>
    let Dprev : Fin (2 * k + 1) → Bool := fun j => D ⟨j.val, by omega⟩
    have hih := ih Dprev
    have hstep : setCard D =
        setCard Dprev +
        (if D ⟨2 * k + 1, by omega⟩ then 1 else 0) +
        (if D ⟨2 * k + 2, by omega⟩ then 1 else 0) := rfl
    rw [hstep, hih]
    simp only [finSum, Fin.val_castSucc, Fin.val_last, Dprev]
    omega

theorem subdivided_star_arbitrarily_large_advantage (k : Nat) (hk : 2 ≤ k) :
    (∃ f : Fin (2 * k + 1) → Nat,
      IsDominatingBroadcast (subStarDist k) f ∧ broadcastCost f = 2) ∧
    (∀ D : Fin (2 * k + 1) → Bool,
      IsDominatingSet (subStarDist k) D →
      k ≤ setCard D ∧ k - 2 ≤ setCard D - 2) := by
  constructor
  · let c : Fin (2 * k + 1) := ⟨0, by omega⟩
    have hrad : ∀ v : Fin (2 * k + 1), subStarDist k c v ≤ 2 := by
      intro v
      unfold subStarDist subStarCenterDist
      split
      · omega
      · simp [c]
        split
        · omega
        · split <;> omega
    have hbr := broadcast_le_radius (subStarDist k) c 2 (by omega) hrad
    exact ⟨fun u => if u = c then 2 else 0, hbr.1, hbr.2⟩
  · intro D hD
    have hleg : ∀ i : Fin k,
        1 ≤ (if D ⟨2 * i.val + 1, by omega⟩ then 1 else 0) +
            (if D ⟨2 * i.val + 2, by omega⟩ then 1 else 0) := by
      intro i
      let leaf : Fin (2 * k + 1) := ⟨2 * i.val + 2, by omega⟩
      obtain ⟨u, hDu, hdist⟩ := hD leaf
      by_cases heq : u = leaf
      · subst heq
        simp [leaf, hDu]
      · have hu0 : u.val ≠ 0 := by
          intro h0
          unfold subStarDist subStarCenterDist at hdist
          simp [heq, h0, leaf] at hdist
        have hsame_leg : (u.val - 1) / 2 = i.val := by
          match Nat.decEq ((u.val - 1) / 2) i.val with
          | isTrue h => exact h
          | isFalse hdiff =>
            exfalso
            unfold subStarDist subStarCenterDist at hdist
            have hleaf0 : leaf.val ≠ 0 := by simp [leaf]
            have hleg_ne : (u.val - 1) / 2 ≠ (leaf.val - 1) / 2 := by
              simp [leaf]
              omega
            simp [heq, hu0, hleaf0, hleg_ne] at hdist
            simp [leaf] at hdist
        have hu_mid : u = ⟨2 * i.val + 1, by omega⟩ := by
          apply Fin.ext
          dsimp
          have hne_val : u.val ≠ 2 * i.val + 2 := fun hv => heq (Fin.ext hv)
          omega
        rw [hu_mid] at hDu
        simp [hDu]
    have hsum : k ≤ finSum (fun i : Fin k =>
        (if D ⟨2 * i.val + 1, by omega⟩ then 1 else 0) +
        (if D ⟨2 * i.val + 2, by omega⟩ then 1 else 0)) := by
      have hle := finSum_le_finSum hleg
      rw [finSum_const] at hle
      omega
    have hdecomp := setCard_subStar_decomp k D
    omega

end BroadcastDomination

#print axioms BroadcastDomination.broadcast_le_radius
#print axioms BroadcastDomination.broadcast_le_domination
#print axioms BroadcastDomination.edge_addition_monotone
#print axioms BroadcastDomination.path_broadcast_lower_bound
#print axioms BroadcastDomination.path_broadcast_upper_bound
#print axioms BroadcastDomination.path_non_radial_iff
#print axioms BroadcastDomination.subdivided_star_arbitrarily_large_advantage
