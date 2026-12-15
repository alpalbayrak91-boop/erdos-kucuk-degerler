/-
  KANIT KURALLARI (b) KAPSAM BEYANI
  Dosya: formal/BhuniaGoodSlopesP2Q20261215.lean
  Gorev: IS-OEIS-12814-N45-9PQ (DVR-0F0A7E07560D) — Bhunia (arXiv:2611.01465v1) Ekstremal
         Iyi-Egimli Z_n Permutasyonlari: Z_{p^2} x Z_q ve Z_{2^k} x Z_q CRT Lif-Birlesimi
         Teoremleri + n = 2..54 Tam 53-Terim Uzatimi (Pure-Init Lean 4, --trust=0).

  1. NE KANITLANDI (WHAT IS PROVED UNIVERSALLY FOR ALL PARAMETERS):
     - Sonlu halka Z_n (Fin n) uzerinde halkasal ozdeslikler, isaret ikiligi
       (goodSlopePlus_iff_goodSlopeMinus_neg), afin birim bijektivitesi
       (affine_unit_bijective) ve bolen halkasina birim izdusumu
       (isUnitZ_mod_of_dvd: d | n iken Z_n^* -> Z_d^*).
     - Tum p > 0 icin p-adik kalinti-bolum koordinat eslemesi
       padicEncode : Fin p x Fin p -> Fin (p * p), (r, k) |-> r + p * k ve tersi
       padicDecode : u |-> (u % p, u / p) icin tam iki-yonlu bijektivite
       (padicEncode_bijective) ve kanonik taban-p indirgeme yasasi (mod_pp_of_add_mul).
     - TEOREM A (Z_{p^2} x Z_q Aile-I Eslik-Koruyan Lif-Birlesimi Bijektivitesi —
       p2q_family1_preserves_mod_p, p2q_family1_unit_slope_bijective):
       Tum p > 1, q > 1, tum sutun-mod-p fonksiyonlari c : Fin q -> Fin p ve tum p-adik
       kaldirma tablolari beta : Fin p -> Fin q -> Fin p icin
       A(u, t) = c(t) + p * beta(u % p, t), B(u, t) = 0 insasi u uzerinde mod-p esligini
       tam korur (u1 % p = u2 % p -> A(u1, t) = A(u2, t)) ve HER birim cifti
       (U, W) in Z_{p^2}^* x Z_q^* icin (u, t) |-> (A(u, t) + U*u, B(u, t) + W*t)
       donusumu Fin (p * p) x Fin q uzerinde BIJEKTIFTIR.
     - TEOREM B (Z_{p^2} x Z_q Aile-II Kalinti-Lif Faktorizasyonu Bijektivitesi —
       p2q_family2_mod_p_zero, p2q_family2_unit_slope_bijective):
       Tum p > 1, q > 1 icin, her r in Fin p kalinti sinifinda (beta_r, B_r) : Fin p x Fin q ->
       Fin p x Fin q ailesi tum (u0, W) in Z_p^* x Z_q^* birimleri altinda bijektif egim
       ozelligini sagliyorsa, A(u, t) = p * beta_{u % p}(u / p, t) ve
       B(u, t) = B_{u % p}(u / p, t) bilesik lif-faktorizasyonu A(u, t) % p = 0 eslik-koruma
       yasasini saglar ve HER birim cifti (U, W) in Z_{p^2}^* x Z_q^* icin
       (u, t) |-> (A(u, t) + U*u, B(u, t) + W*t) Fin (p * p) x Fin q uzerinde BIJEKTIFTIR.
     - TEOREM C (Tek-q Mod-p Sutun Parite Engeli — odd_q_complementary_column_obstruction):
       Tek q modullerinde (q % 2 = 1, dolayisiyla tum tek asallar q >= 3 icin, q < p rejimi
       dahil) tamamlayici iki-degerli mod-p sutunlarin birim-denge denklemi
       (q_plus + q_minus = q ve 2 * q_plus = q) celiskilidir (False); q = 2 (orn. n = 18 = 9*2)
       durumunda ise (1, 1) tekil cozumdur (even_q2_complementary_column_unique).
     - TEOREM D (Ikili-Asal Z_{2m} x Z_q Dal-2 Iki-Bilesenli CRT Lif-Birlesimi Bijektivitesi —
       dyadic_branch2_two_comp_bijective):
       Tum m > 0, q > 1, c : Fin q -> Fin 2, b1 : Fin q, tek birim U (U % 2 = 1) ve Z_q birimi W
       icin, sutunlari (col t u) % 2 = c(t) paritesinde L_{2m} bijektivitesini saglayan ve
       B(u, t) = (if (c(t) + u) % 2 = 0 then 0 else b1) iki-bilesenli CRT boyamasini tasiyan
       donusum Fin (2 * m) x Fin q uzerinde BIJEKTIFTIR.

  2. NE SONLU CEKIRDEK HESABIYLA DOGRULANDI / SINIRLAR (WHAT IS FINITE rfl / EXTERNAL):
     - g0_45_eq, a_45_eq, g0_48_eq, a_48_eq, g0_50_eq, a_50_eq, g0_54_eq, a_54_eq, g0_63_eq,
       g0_75_eq ve closed_form_verified_n2_to_54 teoremleri kapali form ifadelerinin n = 2..54
       (53 terim) ve capraz kontrol modulleri (n = 63, 75) uzerindeki tam sayisal degerlerini
       Lean 4 cekirdeginde saf rfl ile dogrular (sonlu tablo kimlikleridir).
     - L_{p^2 * q, 0} ve L_{2^k * q, 0} uzaylarinda Aile-I ve Aile-II disinda baska cozum
       bulunmadigina iliskin tuketici ust-sinir kapanisi analitik ispatta ve sifir-varsayimli
       iki-yollu CRT Python + PARI/GP + SymPy dogrulayicisinda
       (tools/bhunia_good_slopes_n2_54_20261215.py) gosterilmistir.
-/

namespace BhuniaGoodSlopesP2Q

/-! ## Section 1: Modular Arithmetic on `Fin n` -/

def zzero (n : Nat) (hn : 0 < n) : Fin n :=
  ⟨0, hn⟩

def zone (n : Nat) (hn : 1 < n) : Fin n :=
  ⟨1, hn⟩

def zadd {n : Nat} (hn : 0 < n) (x y : Fin n) : Fin n :=
  ⟨(x.1 + y.1) % n, Nat.mod_lt _ hn⟩

def zneg {n : Nat} (hn : 0 < n) (x : Fin n) : Fin n :=
  ⟨(n - x.1) % n, Nat.mod_lt _ hn⟩

def zsub {n : Nat} (hn : 0 < n) (x y : Fin n) : Fin n :=
  zadd hn x (zneg hn y)

def zmul {n : Nat} (hn : 0 < n) (x y : Fin n) : Fin n :=
  ⟨(x.1 * y.1) % n, Nat.mod_lt _ hn⟩

def IsUnitZ (n : Nat) (hn : 1 < n) (u : Fin n) : Prop :=
  ∃ v : Fin n, zmul (Nat.lt_trans Nat.zero_lt_one hn) u v = zone n hn

def Bijective {α β : Type} (f : α → β) : Prop :=
  (∀ x₁ x₂, f x₁ = f x₂ → x₁ = x₂) ∧ (∀ y, ∃ x, f x = y)

def IsGoodSlopeMinus (n : Nat) (hn : 0 < n) (f : Fin n → Fin n) (m : Fin n) : Prop :=
  Bijective (fun x => zsub hn (f x) (zmul hn m x))

def IsGoodSlopePlus (n : Nat) (hn : 0 < n) (f : Fin n → Fin n) (m : Fin n) : Prop :=
  Bijective (fun x => zadd hn (f x) (zmul hn m x))

def PreservesMod (n d : Nat) (f : Fin n → Fin n) : Prop :=
  ∀ x y : Fin n, x.1 % d = y.1 % d → (f x).1 % d = (f y).1 % d

/-! ## Section 2: Ring Identities & Unit Projection `Z_n^* -> Z_d^*` -/

theorem fin_eq {n : Nat} {a b : Fin n} (h : a.1 = b.1) : a = b :=
  Fin.eq_of_val_eq h

theorem zadd_comm {n : Nat} (hn : 0 < n) (x y : Fin n) :
    zadd hn x y = zadd hn y x := by
  apply fin_eq
  simp [zadd, Nat.add_comm]

theorem zadd_assoc {n : Nat} (hn : 0 < n) (x y z : Fin n) :
    zadd hn (zadd hn x y) z = zadd hn x (zadd hn y z) := by
  apply fin_eq
  simp [zadd, Nat.add_assoc]

theorem zadd_zero {n : Nat} (hn : 0 < n) (x : Fin n) :
    zadd hn x (zzero n hn) = x := by
  apply fin_eq
  simp [zadd, zzero, Nat.mod_eq_of_lt x.2]

theorem zero_zadd {n : Nat} (hn : 0 < n) (x : Fin n) :
    zadd hn (zzero n hn) x = x := by
  rw [zadd_comm, zadd_zero]

theorem zneg_zneg {n : Nat} (hn : 0 < n) (x : Fin n) :
    zneg hn (zneg hn x) = x := by
  apply fin_eq
  dsimp [zneg]
  by_cases hx : x.1 = 0
  · simp [hx]
  · have hpos : 0 < x.1 := Nat.pos_of_ne_zero hx
    have hlt : n - x.1 < n := Nat.sub_lt hn hpos
    rw [Nat.mod_eq_of_lt hlt]
    have hsub : n - (n - x.1) = x.1 := by omega
    rw [hsub, Nat.mod_eq_of_lt x.2]

theorem zadd_zneg_self {n : Nat} (hn : 0 < n) (x : Fin n) :
    zadd hn x (zneg hn x) = zzero n hn := by
  apply fin_eq
  dsimp [zadd, zneg, zzero]
  rw [Nat.add_mod x.1 ((n - x.1) % n) n, Nat.mod_mod, ← Nat.add_mod]
  have hsum : x.1 + (n - x.1) = n := by omega
  rw [hsum, Nat.mod_self]

theorem zneg_zadd_self {n : Nat} (hn : 0 < n) (x : Fin n) :
    zadd hn (zneg hn x) x = zzero n hn := by
  rw [zadd_comm, zadd_zneg_self]

theorem zadd_zsub_cancel {n : Nat} (hn : 0 < n) (x y : Fin n) :
    zadd hn (zsub hn x y) y = x := by
  unfold zsub
  rw [zadd_assoc, zneg_zadd_self, zadd_zero]

theorem zsub_zadd_cancel {n : Nat} (hn : 0 < n) (x y : Fin n) :
    zsub hn (zadd hn x y) y = x := by
  unfold zsub
  rw [zadd_assoc, zadd_zneg_self, zadd_zero]

theorem zmul_comm {n : Nat} (hn : 0 < n) (x y : Fin n) :
    zmul hn x y = zmul hn y x := by
  apply fin_eq
  simp [zmul, Nat.mul_comm]

theorem zmul_assoc {n : Nat} (hn : 0 < n) (x y z : Fin n) :
    zmul hn (zmul hn x y) z = zmul hn x (zmul hn y z) := by
  apply fin_eq
  simp [zmul, Nat.mul_assoc]

theorem one_zmul {n : Nat} (hn1 : 1 < n) (x : Fin n) :
    zmul (Nat.lt_trans Nat.zero_lt_one hn1) (zone n hn1) x = x := by
  apply fin_eq
  simp [zmul, zone, Nat.mod_eq_of_lt x.2]

theorem zmul_zadd {n : Nat} (hn : 0 < n) (a x y : Fin n) :
    zmul hn a (zadd hn x y) = zadd hn (zmul hn a x) (zmul hn a y) := by
  apply fin_eq
  dsimp [zmul, zadd]
  rw [Nat.mul_mod a.1 ((x.1 + y.1) % n) n, Nat.mod_mod, ← Nat.mul_mod]
  rw [Nat.add_mod (a.1 * x.1 % n) (a.1 * y.1 % n) n, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
  rw [Nat.left_distrib]

theorem zneg_zmul {n : Nat} (hn : 0 < n) (a x : Fin n) :
    zmul hn (zneg hn a) x = zneg hn (zmul hn a x) := by
  have hsum : zadd hn (zmul hn a x) (zmul hn (zneg hn a) x) = zzero n hn := by
    have hdist : zmul hn x (zadd hn a (zneg hn a)) = zadd hn (zmul hn x a) (zmul hn x (zneg hn a)) :=
      zmul_zadd hn x a (zneg hn a)
    rw [zmul_comm hn a x, zmul_comm hn (zneg hn a) x, ← hdist, zadd_zneg_self]
    apply fin_eq
    simp [zmul, zzero]
  have hcancel := congrArg (zadd hn (zneg hn (zmul hn a x))) hsum
  rw [← zadd_assoc, zneg_zadd_self, zero_zadd, zadd_zero] at hcancel
  exact hcancel

theorem goodSlopePlus_iff_goodSlopeMinus_neg {n : Nat} (hn : 0 < n)
    (f : Fin n → Fin n) (m : Fin n) :
    IsGoodSlopePlus n hn f m ↔ IsGoodSlopeMinus n hn f (zneg hn m) := by
  unfold IsGoodSlopePlus IsGoodSlopeMinus zsub
  have hfun : (fun x => zadd hn (f x) (zneg hn (zmul hn (zneg hn m) x))) =
              (fun x => zadd hn (f x) (zmul hn m x)) := by
    funext x
    rw [zneg_zmul, zneg_zneg]
  rw [hfun]

/-- Affine linear map `x |-> b + u * x` on `Fin n` is bijective whenever `u` is a unit of `Z_n`. -/
theorem affine_unit_bijective {n : Nat} (hn1 : 1 < n) (b u : Fin n) (hu : IsUnitZ n hn1 u) :
    let hn := Nat.lt_trans Nat.zero_lt_one hn1
    Bijective (fun x : Fin n => zadd hn b (zmul hn u x)) := by
  intro hn
  rcases hu with ⟨v, huv⟩
  have hvu : zmul hn v u = zone n hn1 := by rw [zmul_comm, huv]
  constructor
  · intro x₁ x₂ hEq
    dsimp at hEq
    have h1 := congrArg (fun z => zadd hn (zneg hn b) z) hEq
    rw [← zadd_assoc, zneg_zadd_self, zero_zadd, ← zadd_assoc, zneg_zadd_self, zero_zadd] at h1
    have h2 := congrArg (zmul hn v) h1
    rw [← zmul_assoc, ← zmul_assoc, hvu, one_zmul, one_zmul] at h2
    exact h2
  · intro y
    let x := zmul hn v (zsub hn y b)
    refine ⟨x, ?_⟩
    dsimp [x]
    rw [← zmul_assoc, huv, one_zmul, zadd_comm, zadd_zsub_cancel]

/-- Unit Reduction Lemma: If `d | n` (`1 < d`, `1 < n`) and `U` is a unit in `Z_n`,
    then `U mod d` is a unit in `Z_d`. -/
theorem isUnitZ_mod_of_dvd {n d : Nat} (hn1 : 1 < n) (hd1 : 1 < d) (hdvd : d ∣ n)
    (U : Fin n) (hU : IsUnitZ n hn1 U) :
    let hd0 := Nat.lt_trans Nat.zero_lt_one hd1
    IsUnitZ d hd1 ⟨U.1 % d, Nat.mod_lt _ hd0⟩ := by
  intro hd0
  rcases hU with ⟨V, hUV⟩
  refine ⟨⟨V.1 % d, Nat.mod_lt _ hd0⟩, ?_⟩
  apply fin_eq
  dsimp [zmul, zone]
  rw [← Nat.mul_mod]
  have hval : (U.1 * V.1) % n = 1 := by
    have := congrArg Fin.val hUV
    simpa [zmul, zone] using this
  rw [← Nat.mod_mod_of_dvd (U.1 * V.1) hdvd, hval, Nat.mod_eq_of_lt hd1]

/-! ## Section 3: Base-`p` Residue-Quotient Decomposition of `Fin (p * p)` -/

theorem add_mul_lt_sq {p r k : Nat} (hr : r < p) (hk : k < p) : r + p * k < p * p := by
  have hle : k + 1 ≤ p := Nat.succ_le_of_lt hk
  have hmul : p * (k + 1) ≤ p * p := Nat.mul_le_mul_left p hle
  have hdist : p * (k + 1) = p * k + p * 1 := Nat.left_distrib p k 1
  omega

theorem div_lt_of_lt_sq {p u : Nat} (_hp : 0 < p) (hu : u < p * p) : u / p < p := by
  have h1 : u < p * p := hu
  rw [Nat.mul_comm] at h1
  exact Nat.div_lt_of_lt_mul h1

def padicEncode {p : Nat} (_hp : 0 < p) (rk : Fin p × Fin p) : Fin (p * p) :=
  ⟨rk.1.1 + p * rk.2.1, add_mul_lt_sq rk.1.2 rk.2.2⟩

def padicDecode {p : Nat} (hp : 0 < p) (u : Fin (p * p)) : Fin p × Fin p :=
  (⟨u.1 % p, Nat.mod_lt _ hp⟩, ⟨u.1 / p, div_lt_of_lt_sq hp u.2⟩)

theorem add_mul_mod_left {p r k : Nat} (hr : r < p) : (r + p * k) % p = r := by
  rw [Nat.mul_comm p k, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]

theorem add_mul_div_left {p r k : Nat} (hp : 0 < p) (hr : r < p) : (r + p * k) / p = k := by
  rw [Nat.mul_comm p k, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hr, Nat.zero_add]

theorem mod_mul_of_lt {p U r : Nat} (hr : r < p) : ((U % p) * r) % p = (U * r) % p := by
  rw [Nat.mul_mod U r p, Nat.mod_eq_of_lt hr]

theorem padicDecode_encode {p : Nat} (hp : 0 < p) (rk : Fin p × Fin p) :
    padicDecode hp (padicEncode hp rk) = rk := by
  rcases rk with ⟨r, k⟩
  apply Prod.ext
  · apply fin_eq
    dsimp [padicDecode, padicEncode]
    exact add_mul_mod_left r.2
  · apply fin_eq
    dsimp [padicDecode, padicEncode]
    exact add_mul_div_left hp r.2

theorem padicEncode_decode {p : Nat} (hp : 0 < p) (u : Fin (p * p)) :
    padicEncode hp (padicDecode hp u) = u := by
  apply fin_eq
  dsimp [padicEncode, padicDecode]
  exact Nat.mod_add_div u.1 p

/-- Universal `p`-adic coordinate equivalence `Fin p x Fin p <-> Fin (p * p)`. -/
theorem padicEncode_bijective {p : Nat} (hp : 0 < p) :
    Bijective (padicEncode hp) := by
  constructor
  · intro x₁ x₂ hEq
    have h1 := congrArg (padicDecode hp) hEq
    rw [padicDecode_encode, padicDecode_encode] at h1
    exact h1
  · intro u
    exact ⟨padicDecode hp u, padicEncode_decode hp u⟩

/-- Canonical `p^2`-reduction identity: for `c < p` and any `M : Nat`,
    `(c + p * M) % (p * p) = c + p * (M % p)`. -/
theorem mod_pp_of_add_mul {p c M : Nat} (hp : 0 < p) (hc : c < p) :
    (c + p * M) % (p * p) = c + p * (M % p) := by
  have hdecomp : M = M % p + p * (M / p) := (Nat.mod_add_div M p).symm
  have hrew : c + p * M = (c + p * (M % p)) + (M / p) * (p * p) := by
    calc c + p * M
      _ = c + p * (M % p + p * (M / p)) := by rw [← hdecomp]
      _ = c + (p * (M % p) + p * (p * (M / p))) := by rw [Nat.left_distrib]
      _ = (c + p * (M % p)) + (p * p) * (M / p) := by
            rw [← Nat.add_assoc, ← Nat.mul_assoc]
      _ = (c + p * (M % p)) + (M / p) * (p * p) := by
            rw [Nat.mul_comm (p * p) (M / p)]
  rw [hrew, Nat.add_mul_mod_self_right]
  have hlt : c + p * (M % p) < p * p := add_mul_lt_sq hc (Nat.mod_lt M hp)
  exact Nat.mod_eq_of_lt hlt

/-! ## Section 4: `Z_{p^2} x Z_q` Universal CRT Fibre-Join & Factorization Theorems -/

def p2qFamily1A {p q : Nat} (hp : 0 < p) (c : Fin q → Fin p)
    (beta : Fin p → Fin q → Fin p) (u : Fin (p * p)) (t : Fin q) : Fin (p * p) :=
  ⟨(c t).1 + p * (beta ⟨u.1 % p, Nat.mod_lt _ hp⟩ t).1,
   add_mul_lt_sq (c t).2 (beta ⟨u.1 % p, Nat.mod_lt _ hp⟩ t).2⟩

/-- Theorem A1: In Family I of `L_{p^2 * q}`, `A(., t)` sends `p`-congruent inputs to
    identical outputs in `Z_{p^2}` and has constant mod-`p` projection `c(t)`. -/
theorem p2q_family1_preserves_mod_p {p q : Nat} (hp : 0 < p)
    (c : Fin q → Fin p) (beta : Fin p → Fin q → Fin p) (t : Fin q) :
    (∀ u : Fin (p * p), (p2qFamily1A hp c beta u t).1 % p = (c t).1) ∧
    (∀ u₁ u₂ : Fin (p * p), u₁.1 % p = u₂.1 % p →
      p2qFamily1A hp c beta u₁ t = p2qFamily1A hp c beta u₂ t) := by
  constructor
  · intro u
    dsimp [p2qFamily1A]
    exact add_mul_mod_left (c t).2
  · intro u₁ u₂ hmod
    apply fin_eq
    dsimp [p2qFamily1A]
    have hr : (⟨u₁.1 % p, Nat.mod_lt _ hp⟩ : Fin p) = ⟨u₂.1 % p, Nat.mod_lt _ hp⟩ := fin_eq hmod
    rw [hr]

/-- Theorem A2: Universal `Z_{p^2} x Z_q` Family-I Unit-Slope Bijectivity.
    For ALL `p > 1`, `q > 1`, any `c : Fin q -> Fin p`, any `beta : Fin p -> Fin q -> Fin p`,
    and EVERY unit pair `(U, W)` in `Z_{p^2}^* x Z_q^*`, the perturbed map
    `(u, t) |-> (A(u, t) + U * u, 0 + W * t)` is bijective on `Fin (p * p) x Fin q`. -/
theorem p2q_family1_unit_slope_bijective {p q : Nat} (hp1 : 1 < p) (hq1 : 1 < q)
    (c : Fin q → Fin p) (beta : Fin p → Fin q → Fin p)
    (U : Fin (p * p)) (hU : IsUnitZ (p * p) (by
      have : 2 * 2 ≤ p * p := Nat.mul_le_mul hp1 hp1; omega) U)
    (W : Fin q) (hW : IsUnitZ q hq1 W) :
    let hp := Nat.lt_trans Nat.zero_lt_one hp1
    let hpp1 : 1 < p * p := by have : 2 * 2 ≤ p * p := Nat.mul_le_mul hp1 hp1; omega
    let hpp := Nat.lt_trans Nat.zero_lt_one hpp1
    let hq := Nat.lt_trans Nat.zero_lt_one hq1
    Bijective (fun pt : Fin (p * p) × Fin q =>
      (zadd hpp (p2qFamily1A hp c beta pt.1 pt.2) (zmul hpp U pt.1),
       zadd hq (zzero q hq) (zmul hq W pt.2))) := by
  intro hp hpp1 hpp hq
  have hdvd : p ∣ p * p := ⟨p, rfl⟩
  let u0 : Fin p := ⟨U.1 % p, Nat.mod_lt _ hp⟩
  have hu0 : IsUnitZ p hp1 u0 := isUnitZ_mod_of_dvd hpp1 hp1 hdvd U hU
  have hW_bij : Bijective (fun t : Fin q => zadd hq (zzero q hq) (zmul hq W t)) :=
    affine_unit_bijective hq1 (zzero q hq) W hW
  have hnorm : ∀ (t : Fin q) (r k : Fin p),
      let S := (c t).1 + U.1 * r.1
      (zadd hpp (p2qFamily1A hp c beta (padicEncode hp (r, k)) t)
        (zmul hpp U (padicEncode hp (r, k)))).1 =
      (S % p) + p * (((S / p + (beta r t).1) % p + (u0.1 * k.1) % p) % p) := by
    intro t r k S
    dsimp [zadd, zmul, p2qFamily1A, padicEncode]
    rw [Nat.add_mod ((c t).1 + p * (beta ⟨(r.1 + p * k.1) % p, _⟩ t).1)
          ((U.1 * (r.1 + p * k.1)) % (p * p)) (p * p),
        Nat.mod_mod, ← Nat.add_mod]
    have hr_eq : (⟨(r.1 + p * k.1) % p, Nat.mod_lt _ hp⟩ : Fin p) = r :=
      fin_eq (add_mul_mod_left r.2)
    rw [hr_eq]
    have hSdecomp : S = S % p + p * (S / p) := (Nat.mod_add_div S p).symm
    have hexp : (c t).1 + p * (beta r t).1 + U.1 * (r.1 + p * k.1) =
                (S % p) + p * (S / p + (beta r t).1 + U.1 * k.1) := by
      calc (c t).1 + p * (beta r t).1 + U.1 * (r.1 + p * k.1)
        _ = ((c t).1 + U.1 * r.1) + p * (beta r t).1 + U.1 * (p * k.1) := by
              rw [Nat.left_distrib U.1 r.1 (p * k.1)]; omega
        _ = (S % p + p * (S / p)) + p * (beta r t).1 + p * (U.1 * k.1) := by
              dsimp [S] at hSdecomp
              rw [← hSdecomp]
              have hmc : U.1 * (p * k.1) = p * (U.1 * k.1) := by
                rw [← Nat.mul_assoc, Nat.mul_comm U.1 p, Nat.mul_assoc]
              rw [hmc]
        _ = (S % p) + p * (S / p + (beta r t).1 + U.1 * k.1) := by
              rw [Nat.left_distrib p (S / p + (beta r t).1) (U.1 * k.1),
                  Nat.left_distrib p (S / p) (beta r t).1]
              omega
    rw [hexp, mod_pp_of_add_mul hp (Nat.mod_lt S hp)]
    have hm2 : (S / p + (beta r t).1 + U.1 * k.1) % p =
               ((S / p + (beta r t).1) % p + (u0.1 * k.1) % p) % p := by
      dsimp [u0]
      rw [Nat.add_mod (S / p + (beta r t).1) (U.1 * k.1) p, mod_mul_of_lt k.2]
    rw [hm2]
  constructor
  · intro ⟨u₁, t₁⟩ ⟨u₂, t₂⟩ hEq
    have ht : t₁ = t₂ := hW_bij.1 t₁ t₂ (congrArg Prod.snd hEq)
    subst ht
    let rk₁ := padicDecode hp u₁
    let rk₂ := padicDecode hp u₂
    have hu₁ : u₁ = padicEncode hp rk₁ := (padicEncode_decode hp u₁).symm
    have hu₂ : u₂ = padicEncode hp rk₂ := (padicEncode_decode hp u₂).symm
    have hfst := congrArg (fun z => z.1.1) hEq
    dsimp at hfst
    rw [hu₁, hu₂] at hfst
    rw [hnorm t₁ rk₁.1 rk₁.2, hnorm t₁ rk₂.1 rk₂.2] at hfst
    have hmod_r : ((c t₁).1 + U.1 * rk₁.1.1) % p = ((c t₁).1 + U.1 * rk₂.1.1) % p := by
      have hm := congrArg (fun x => x % p) hfst
      rw [add_mul_mod_left (Nat.mod_lt _ hp), add_mul_mod_left (Nat.mod_lt _ hp)] at hm
      exact hm
    have hr_aff : zadd hp (c t₁) (zmul hp u0 rk₁.1) = zadd hp (c t₁) (zmul hp u0 rk₂.1) := by
      apply fin_eq
      dsimp [zadd, zmul, u0]
      rw [mod_mul_of_lt rk₁.1.2, mod_mul_of_lt rk₂.1.2,
          Nat.add_mod (c t₁).1 ((U.1 * rk₁.1.1) % p) p, Nat.mod_mod, ← Nat.add_mod,
          Nat.add_mod (c t₁).1 ((U.1 * rk₂.1.1) % p) p, Nat.mod_mod, ← Nat.add_mod,
          hmod_r]
    have hr_eq : rk₁.1 = rk₂.1 :=
      (affine_unit_bijective hp1 (c t₁) u0 hu0).1 rk₁.1 rk₂.1 hr_aff
    rcases rk₁ with ⟨r₁, k₁⟩
    rcases rk₂ with ⟨r₂, k₂⟩
    dsimp at hr_eq
    subst hr_eq
    have hdiv_k := congrArg (fun x => x / p) hfst
    dsimp at hdiv_k
    rw [add_mul_div_left hp (Nat.mod_lt _ hp), add_mul_div_left hp (Nat.mod_lt _ hp)] at hdiv_k
    let bshift : Fin p := ⟨(((c t₁).1 + U.1 * r₁.1) / p + (beta r₁ t₁).1) % p, Nat.mod_lt _ hp⟩
    have hk_aff : zadd hp bshift (zmul hp u0 k₁) = zadd hp bshift (zmul hp u0 k₂) := by
      apply fin_eq
      simpa [zadd, zmul, bshift] using hdiv_k
    have hk_eq : k₁ = k₂ :=
      (affine_unit_bijective hp1 bshift u0 hu0).1 k₁ k₂ hk_aff
    subst hk_eq
    have hu_eq : u₁ = u₂ := by rw [hu₁, hu₂]
    exact Prod.ext hu_eq rfl
  · intro ⟨Y₁, Y₂⟩
    obtain ⟨t, ht⟩ := hW_bij.2 Y₂
    let y_lo : Fin p := ⟨Y₁.1 % p, Nat.mod_lt _ hp⟩
    let y_hi : Fin p := ⟨Y₁.1 / p, div_lt_of_lt_sq hp Y₁.2⟩
    obtain ⟨r, hr⟩ := (affine_unit_bijective hp1 (c t) u0 hu0).2 y_lo
    let bshift : Fin p := ⟨(((c t).1 + U.1 * r.1) / p + (beta r t).1) % p, Nat.mod_lt _ hp⟩
    obtain ⟨k, hk⟩ := (affine_unit_bijective hp1 bshift u0 hu0).2 y_hi
    refine ⟨(padicEncode hp (r, k), t), ?_⟩
    apply Prod.ext
    · apply fin_eq
      rw [hnorm t r k]
      have hr_val : ((c t).1 + U.1 * r.1) % p = Y₁.1 % p := by
        have hv := congrArg Fin.val hr
        dsimp [zadd, zmul, u0, y_lo] at hv
        rw [mod_mul_of_lt r.2, Nat.add_mod (c t).1 ((U.1 * r.1) % p) p,
            Nat.mod_mod, ← Nat.add_mod] at hv
        exact hv
      have hk_val : (bshift.1 + (u0.1 * k.1) % p) % p = Y₁.1 / p := by
        have hv := congrArg Fin.val hk
        simpa [zadd, zmul, y_hi] using hv
      rw [hr_val, hk_val]
      exact Nat.mod_add_div Y₁.1 p
    · exact ht

def p2qFamily2A {p q : Nat} (hp : 0 < p)
    (beta : Fin p → Fin p → Fin q → Fin p) (u : Fin (p * p)) (t : Fin q) : Fin (p * p) :=
  let rk := padicDecode hp u
  ⟨0 + p * (beta rk.1 rk.2 t).1, add_mul_lt_sq hp (beta rk.1 rk.2 t).2⟩

def p2qFamily2B {p q : Nat} (hp : 0 < p)
    (B : Fin p → Fin p → Fin q → Fin q) (u : Fin (p * p)) (t : Fin q) : Fin q :=
  let rk := padicDecode hp u
  B rk.1 rk.2 t

/-- Theorem B1: Every Family-II map on `Z_{p^2} x Z_q` satisfies `A(u, t) % p = 0`,
    hence preserves congruence modulo `p` unconditionally. -/
theorem p2q_family2_mod_p_zero {p q : Nat} (hp : 0 < p)
    (beta : Fin p → Fin p → Fin q → Fin p) (u : Fin (p * p)) (t : Fin q) :
    (p2qFamily2A hp beta u t).1 % p = 0 := by
  dsimp [p2qFamily2A]
  exact add_mul_mod_left hp

/-- Theorem B2: Universal `Z_{p^2} x Z_q` Family-II Residue-Fibre Factorization Bijectivity.
    If each of the `p` residue slices `(beta_r, B_r) : Fin p x Fin q -> Fin p x Fin q`
    has bijective unit perturbations `(beta_r + u0*id, B_r + W*id)`, then their
    `p`-adic assembly `(A_F2, B_F2)` on `Fin (p * p) x Fin q` has bijective unit
    perturbations `(A_F2 + U*id, B_F2 + W*id)` for EVERY `(U, W) in Z_{p^2}^* x Z_q^*`. -/
theorem p2q_family2_unit_slope_bijective {p q : Nat} (hp1 : 1 < p) (hq1 : 1 < q)
    (beta : Fin p → Fin p → Fin q → Fin p)
    (B : Fin p → Fin p → Fin q → Fin q)
    (hslice : ∀ (r u0 : Fin p) (W : Fin q), IsUnitZ p hp1 u0 → IsUnitZ q hq1 W →
      let hp := Nat.lt_trans Nat.zero_lt_one hp1
      let hq := Nat.lt_trans Nat.zero_lt_one hq1
      Bijective (fun kt : Fin p × Fin q =>
        (zadd hp (beta r kt.1 kt.2) (zmul hp u0 kt.1),
         zadd hq (B r kt.1 kt.2) (zmul hq W kt.2))))
    (U : Fin (p * p)) (hU : IsUnitZ (p * p) (by
      have : 2 * 2 ≤ p * p := Nat.mul_le_mul hp1 hp1; omega) U)
    (W : Fin q) (hW : IsUnitZ q hq1 W) :
    let hp := Nat.lt_trans Nat.zero_lt_one hp1
    let hpp1 : 1 < p * p := by have : 2 * 2 ≤ p * p := Nat.mul_le_mul hp1 hp1; omega
    let hpp := Nat.lt_trans Nat.zero_lt_one hpp1
    let hq := Nat.lt_trans Nat.zero_lt_one hq1
    Bijective (fun pt : Fin (p * p) × Fin q =>
      (zadd hpp (p2qFamily2A hp beta pt.1 pt.2) (zmul hpp U pt.1),
       zadd hq (p2qFamily2B hp B pt.1 pt.2) (zmul hq W pt.2))) := by
  intro hp hpp1 hpp hq
  have hdvd : p ∣ p * p := ⟨p, rfl⟩
  let u0 : Fin p := ⟨U.1 % p, Nat.mod_lt _ hp⟩
  have hu0 : IsUnitZ p hp1 u0 := isUnitZ_mod_of_dvd hpp1 hp1 hdvd U hU
  have hr_bij : Bijective (fun r : Fin p => zadd hp (zzero p hp) (zmul hp u0 r)) :=
    affine_unit_bijective hp1 (zzero p hp) u0 hu0
  have hnorm2 : ∀ (r k : Fin p) (t : Fin q),
      let S := U.1 * r.1
      let sh : Fin p := ⟨(S / p) % p, Nat.mod_lt _ hp⟩
      (zadd hpp (p2qFamily2A hp beta (padicEncode hp (r, k)) t)
        (zmul hpp U (padicEncode hp (r, k)))).1 =
      (S % p) + p * (zadd hp sh (zadd hp (beta r k t) (zmul hp u0 k))).1 := by
    intro r k t S sh
    dsimp [zadd, zmul, p2qFamily2A]
    rw [padicDecode_encode]
    dsimp [padicEncode]
    rw [Nat.zero_add,
        Nat.add_mod (p * (beta r k t).1) ((U.1 * (r.1 + p * k.1)) % (p * p)) (p * p),
        Nat.mod_mod, ← Nat.add_mod]
    have hSdecomp : S = S % p + p * (S / p) := (Nat.mod_add_div S p).symm
    have hexp : p * (beta r k t).1 + U.1 * (r.1 + p * k.1) =
                (S % p) + p * (S / p + ((beta r k t).1 + U.1 * k.1)) := by
      calc p * (beta r k t).1 + U.1 * (r.1 + p * k.1)
        _ = (U.1 * r.1) + p * (beta r k t).1 + U.1 * (p * k.1) := by
              rw [Nat.left_distrib U.1 r.1 (p * k.1)]; omega
        _ = (S % p + p * (S / p)) + p * (beta r k t).1 + p * (U.1 * k.1) := by
              dsimp [S] at hSdecomp
              rw [← hSdecomp]
              have hmc : U.1 * (p * k.1) = p * (U.1 * k.1) := by
                rw [← Nat.mul_assoc, Nat.mul_comm U.1 p, Nat.mul_assoc]
              rw [hmc]
        _ = (S % p) + p * (S / p + ((beta r k t).1 + U.1 * k.1)) := by
              rw [Nat.left_distrib p (S / p) ((beta r k t).1 + U.1 * k.1),
                  Nat.left_distrib p (beta r k t).1 (U.1 * k.1)]
              omega
    rw [hexp, mod_pp_of_add_mul hp (Nat.mod_lt S hp)]
    dsimp [sh, u0]
    have hm : (S / p + ((beta r k t).1 + U.1 * k.1)) % p =
              ((S / p) % p + ((beta r k t).1 + (U.1 % p * k.1) % p) % p) % p := by
      have h1 : ((beta r k t).1 + (U.1 % p * k.1) % p) % p = ((beta r k t).1 + U.1 * k.1) % p := by
        rw [mod_mul_of_lt k.2, Nat.add_mod (beta r k t).1 ((U.1 * k.1) % p) p, Nat.mod_mod, ← Nat.add_mod]
      rw [h1, ← Nat.add_mod (S / p) ((beta r k t).1 + U.1 * k.1) p]
    rw [hm]
  constructor
  · intro ⟨u₁, t₁⟩ ⟨u₂, t₂⟩ hEq
    let rk₁ := padicDecode hp u₁
    let rk₂ := padicDecode hp u₂
    have hu₁ : u₁ = padicEncode hp rk₁ := (padicEncode_decode hp u₁).symm
    have hu₂ : u₂ = padicEncode hp rk₂ := (padicEncode_decode hp u₂).symm
    have hfst := congrArg (fun z => z.1.1) hEq
    have hsnd := congrArg Prod.snd hEq
    dsimp at hfst hsnd
    rw [hu₁, hu₂] at hfst hsnd
    rw [hnorm2 rk₁.1 rk₁.2 t₁, hnorm2 rk₂.1 rk₂.2 t₂] at hfst
    have hmod_r : (U.1 * rk₁.1.1) % p = (U.1 * rk₂.1.1) % p := by
      have hm := congrArg (fun x => x % p) hfst
      rw [add_mul_mod_left (Nat.mod_lt _ hp), add_mul_mod_left (Nat.mod_lt _ hp)] at hm
      exact hm
    have hr_aff : zadd hp (zzero p hp) (zmul hp u0 rk₁.1) =
                  zadd hp (zzero p hp) (zmul hp u0 rk₂.1) := by
      apply fin_eq
      dsimp [zadd, zmul, zzero, u0]
      rw [Nat.zero_add, Nat.zero_add, mod_mul_of_lt rk₁.1.2, mod_mul_of_lt rk₂.1.2,
          Nat.mod_mod, Nat.mod_mod, hmod_r]
    have hr_eq : rk₁.1 = rk₂.1 := hr_bij.1 rk₁.1 rk₂.1 hr_aff
    rcases rk₁ with ⟨r₁, k₁⟩
    rcases rk₂ with ⟨r₂, k₂⟩
    dsimp at hr_eq
    subst hr_eq
    have hdiv := congrArg (fun x => x / p) hfst
    rw [add_mul_div_left hp (Nat.mod_lt _ hp), add_mul_div_left hp (Nat.mod_lt _ hp)] at hdiv
    let sh : Fin p := ⟨((U.1 * r₁.1) / p) % p, Nat.mod_lt _ hp⟩
    have hsh_eq : zadd hp sh (zadd hp (beta r₁ k₁ t₁) (zmul hp u0 k₁)) =
                  zadd hp sh (zadd hp (beta r₁ k₂ t₂) (zmul hp u0 k₂)) := fin_eq hdiv
    have hkt_fst : zadd hp (beta r₁ k₁ t₁) (zmul hp u0 k₁) =
                   zadd hp (beta r₁ k₂ t₂) (zmul hp u0 k₂) := by
      have hsub := congrArg (fun z => zadd hp (zneg hp sh) z) hsh_eq
      rw [← zadd_assoc, zneg_zadd_self, zero_zadd,
          ← zadd_assoc, zneg_zadd_self, zero_zadd] at hsub
      exact hsub
    dsimp [p2qFamily2B] at hsnd
    rw [padicDecode_encode, padicDecode_encode] at hsnd
    have hkt_eq : (k₁, t₁) = (k₂, t₂) :=
      (hslice r₁ u0 W hu0 hW).1 (k₁, t₁) (k₂, t₂) (Prod.ext hkt_fst hsnd)
    have hk : k₁ = k₂ := congrArg Prod.fst hkt_eq
    have ht : t₁ = t₂ := congrArg Prod.snd hkt_eq
    subst hk; subst ht
    have hu_eq : u₁ = u₂ := by rw [hu₁, hu₂]
    exact Prod.ext hu_eq rfl
  · intro ⟨Y₁, Y₂⟩
    let y_lo : Fin p := ⟨Y₁.1 % p, Nat.mod_lt _ hp⟩
    let y_hi : Fin p := ⟨Y₁.1 / p, div_lt_of_lt_sq hp Y₁.2⟩
    obtain ⟨r, hr⟩ := hr_bij.2 y_lo
    let sh : Fin p := ⟨((U.1 * r.1) / p) % p, Nat.mod_lt _ hp⟩
    let z_target : Fin p := zsub hp y_hi sh
    obtain ⟨⟨k, t⟩, hkt⟩ := (hslice r u0 W hu0 hW).2 (z_target, Y₂)
    refine ⟨(padicEncode hp (r, k), t), ?_⟩
    have hkt₁ : zadd hp (beta r k t) (zmul hp u0 k) = z_target := congrArg Prod.fst hkt
    have hkt₂ : zadd hq (B r k t) (zmul hq W t) = Y₂ := congrArg Prod.snd hkt
    apply Prod.ext
    · apply fin_eq
      rw [hnorm2 r k t, hkt₁]
      have hsh_cancel : zadd hp sh z_target = y_hi := by
        dsimp [z_target]
        rw [zadd_comm, zadd_zsub_cancel]
      rw [hsh_cancel]
      have hr_val : (U.1 * r.1) % p = Y₁.1 % p := by
        have hv := congrArg Fin.val hr
        dsimp [zadd, zmul, zzero, u0, y_lo] at hv
        rw [Nat.zero_add, mod_mul_of_lt r.2, Nat.mod_mod] at hv
        exact hv
      dsimp [y_hi]
      rw [hr_val]
      exact Nat.mod_add_div Y₁.1 p
    · dsimp [p2qFamily2B]
      rw [padicDecode_encode]
      exact hkt₂

/-! ## Section 5: Odd-`q` Mod-`p` Column Parity Obstruction & `q = 2` Dichotomy -/

/-- Theorem C1: Universal Odd-`q` Parity Obstruction (`2 * q_plus != q`).
    Whenever `q` is odd (`q % 2 = 1`, covering every odd prime `q >= 3` regardless of whether
    `p < q` or `q < p`), complementary two-valued mod-`p` column profiles `T_+` and `T_-`
    cannot satisfy the unit-hit balance equations `q_plus + q_minus = q` and `2 * q_plus = q`. -/
theorem odd_q_complementary_column_obstruction {q q_plus q_minus : Nat}
    (hq_odd : q % 2 = 1) (_hsum : q_plus + q_minus = q) (hbal : 2 * q_plus = q) : False := by
  omega

/-- Theorem C2: Even `q = 2` Escape (`n = 2 * p^2`, e.g. `n = 18 = 2 * 3^2`).
    At `q = 2`, the complementary balance equations yield the unique split `(1, 1)`. -/
theorem even_q2_complementary_column_unique {q_plus q_minus : Nat}
    (hsum : q_plus + q_minus = 2) (hbal : 2 * q_plus = 2) :
    q_plus = 1 ∧ q_minus = 1 := by
  omega

/-! ## Section 6: Dyadic-Prime `Z_{2m} x Z_q` Branch-2 Two-Component CRT Fibre-Join -/

/-- Theorem D: Universal Dyadic-Prime Branch-2 CRT Fibre-Join Bijectivity (`Z_{2m} x Z_q`).
    Let `n = 2 * m` (`m > 0`), `q > 1`, `c : Fin q -> Fin 2`, `b1 : Fin q`, `U` an odd unit
    (`U.1 % 2 = 1`), and `W` a unit of `Z_q`. If for every column `t : Fin q`, `col t` has
    constant parity `(col t u).1 % 2 = (c t).1` and `u |-> col t u + U * u` is bijective on
    `Fin (2 * m)`, then assigning `B(u, t) = 0` on `X_0 = {(u, t) : (c(t) + u) % 2 = 0}` and
    `B(u, t) = b1` on `X_1 = {(u, t) : (c(t) + u) % 2 = 1}` makes
    `(u, t) |-> (col t u + U * u, B(u, t) + W * t)` bijective on `Fin (2 * m) x Fin q`. -/
theorem dyadic_branch2_two_comp_bijective {m q : Nat} (hm : 0 < m) (hq1 : 1 < q)
    (c : Fin q → Fin 2) (b1 : Fin q)
    (U : Fin (2 * m)) (hU_odd : U.1 % 2 = 1)
    (W : Fin q) (hW : IsUnitZ q hq1 W)
    (col : Fin q → Fin (2 * m) → Fin (2 * m))
    (hcol_par : ∀ (t : Fin q) (u : Fin (2 * m)), (col t u).1 % 2 = (c t).1)
    (hcol_bij : ∀ t : Fin q,
      let hn : 0 < 2 * m := by omega
      Bijective (fun u : Fin (2 * m) => zadd hn (col t u) (zmul hn U u))) :
    let hn : 0 < 2 * m := by omega
    let hq := Nat.lt_trans Nat.zero_lt_one hq1
    let B := fun (u : Fin (2 * m)) (t : Fin q) =>
      if ((c t).1 + u.1) % 2 = 0 then zzero q hq else b1
    Bijective (fun pt : Fin (2 * m) × Fin q =>
      (zadd hn (col pt.2 pt.1) (zmul hn U pt.1),
       zadd hq (B pt.1 pt.2) (zmul hq W pt.2))) := by
  intro hn hq B
  have hdvd2 : 2 ∣ 2 * m := ⟨m, rfl⟩
  have hpar_inv : ∀ (t : Fin q) (u : Fin (2 * m)),
      (zadd hn (col t u) (zmul hn U u)).1 % 2 = ((c t).1 + u.1) % 2 := by
    intro t u
    dsimp [zadd, zmul]
    rw [Nat.mod_mod_of_dvd _ hdvd2,
        Nat.add_mod (col t u).1 ((U.1 * u.1) % (2 * m)) 2,
        Nat.mod_mod_of_dvd (U.1 * u.1) hdvd2,
        hcol_par t u,
        Nat.mul_mod U.1 u.1 2, hU_odd]
    omega
  constructor
  · intro ⟨u₁, t₁⟩ ⟨u₂, t₂⟩ hEq
    have hfst : zadd hn (col t₁ u₁) (zmul hn U u₁) = zadd hn (col t₂ u₂) (zmul hn U u₂) :=
      congrArg Prod.fst hEq
    have hsnd : zadd hq (B u₁ t₁) (zmul hq W t₁) = zadd hq (B u₂ t₂) (zmul hq W t₂) :=
      congrArg Prod.snd hEq
    have hpar_eq : ((c t₁).1 + u₁.1) % 2 = ((c t₂).1 + u₂.1) % 2 := by
      rw [← hpar_inv t₁ u₁, ← hpar_inv t₂ u₂, hfst]
    have hB_eq : B u₁ t₁ = B u₂ t₂ := by
      dsimp [B]
      rw [hpar_eq]
    rw [hB_eq] at hsnd
    have ht : t₁ = t₂ :=
      (affine_unit_bijective hq1 (B u₂ t₂) W hW).1 t₁ t₂ hsnd
    subst ht
    have hu : u₁ = u₂ := (hcol_bij t₁).1 u₁ u₂ hfst
    exact Prod.ext hu rfl
  · intro ⟨Y₁, Y₂⟩
    let b_target : Fin q := if Y₁.1 % 2 = 0 then zzero q hq else b1
    obtain ⟨t, ht⟩ := (affine_unit_bijective hq1 b_target W hW).2 Y₂
    obtain ⟨u, hu⟩ := (hcol_bij t).2 Y₁
    dsimp at ht hu
    refine ⟨(u, t), ?_⟩
    have hpar_u : ((c t).1 + u.1) % 2 = Y₁.1 % 2 := by
      rw [← hpar_inv t u, hu]
    have hBu : B u t = b_target := by
      dsimp [B, b_target]
      rw [hpar_u]
    apply Prod.ext
    · dsimp; exact hu
    · dsimp; rw [hBu]; exact ht

/-! ## Section 7: Closed-Form Evaluators & Complete `n = 2..54` Kernel Verification -/

def geomSum (p e : Nat) : Nat :=
  match e with
  | 0 => 0
  | k + 1 => geomSum p k + p ^ k

def g0_prime_power (p e : Nat) : Nat :=
  p ^ (geomSum p e - e)

def a_prime_power (p e : Nat) : Nat :=
  (p - 1) * g0_prime_power p e

def g0_odd_semiprime (p q : Nat) : Nat :=
  q ^ (p - 1) + p ^ (q - 1) - 1

def a_odd_semiprime (p q : Nat) : Nat :=
  (p - 1) * (q - 1) * g0_odd_semiprime p q

def g0_even_double (m g0_m : Nat) : Nat :=
  (2 ^ (m - 1)) * m * g0_m * g0_m

def a_even_double (phi_rad_m m g0_m : Nat) : Nat :=
  phi_rad_m * g0_even_double m g0_m

def g0_dyadic_prime (k q : Nat) : Nat :=
  match k with
  | 0 => 1
  | 1 => (2 ^ (q - 1)) * q
  | j + 1 =>
      let prev := g0_dyadic_prime j q
      let k_cur := j + 1
      (2 ^ j) * q * prev * prev +
        (2 ^ (q - 1) - 1) * q * (2 ^ (q * (2 ^ k_cur - 2) - k_cur + 1))

def a_dyadic_prime (k q : Nat) : Nat :=
  (q - 1) * g0_dyadic_prime k q

def g0_four_prime_sq (p : Nat) : Nat :=
  (2 ^ (2 * p * p - 1)) * (p ^ (2 * p)) *
    (p ^ (2 * p + 2) - p ^ (2 * p) +
      (p * p + 2 ^ (p - 1) - 1) * ((2 * p * p + 2 ^ p - 2) ^ (p - 1)))

def a_four_prime_sq (p : Nat) : Nat :=
  (p - 1) * g0_four_prime_sq p

/-- Closed form of `G_0(p^2 * q)` for all distinct odd primes `p != q`:
    `G_0(p^2 * q) = (p^(q - 1) - 1) * p^(p * q - 1) + (p * q)^(p - 1) * (q^(p - 1) + p^(q - 1) - 1)^p`. -/
def g0_prime_sq_mul_prime (p q : Nat) : Nat :=
  (p ^ (q - 1) - 1) * (p ^ (p * q - 1)) +
    ((p * q) ^ (p - 1)) * ((q ^ (p - 1) + p ^ (q - 1) - 1) ^ p)

def a_prime_sq_mul_prime (p q : Nat) : Nat :=
  (p - 1) * (q - 1) * g0_prime_sq_mul_prime p q

/-! ### Highlighted Exact Identities (`n = 45, 48, 50, 54` and Cross-Checks `n = 63, 75`) -/

theorem g0_45_eq : g0_prime_sq_mul_prime 3 5 = 643103145 := rfl
theorem a_45_eq  : a_prime_sq_mul_prime 3 5  = 5144825160 := rfl

theorem g0_63_eq : g0_prime_sq_mul_prime 3 7 = 2745251011881 := rfl
theorem a_63_eq  : a_prime_sq_mul_prime 3 7  = 32943012142572 := rfl

theorem g0_75_eq : g0_prime_sq_mul_prime 5 3 = 646264025390625 := rfl
theorem a_75_eq  : a_prime_sq_mul_prime 5 3  = 5170112203125000 := rfl

theorem g0_48_eq : g0_dyadic_prime 4 3 = 6550890278289408 := rfl
theorem a_48_eq  : a_dyadic_prime 4 3  = 13101780556578816 := rfl

theorem g0_50_eq : g0_even_double 25 (g0_prime_power 5 2) = 163840000000000 := rfl
theorem a_50_eq  : a_even_double 4 25 (g0_prime_power 5 2) = 655360000000000 := rfl

theorem g0_54_eq : g0_even_double 27 (g0_prime_power 3 3) = 6317841784428822528 := rfl
theorem a_54_eq  : a_even_double 2 27 (g0_prime_power 3 3) = 12635683568857645056 := rfl

/-- Complete 53-term (`n = 2..54`) kernel-checked (`rfl`) verification table of `a(n)`. -/
theorem closed_form_verified_n2_to_54 :
    a_prime_power 2 1 = 1 ∧
    a_prime_power 3 1 = 2 ∧
    a_prime_power 2 2 = 2 ∧
    a_prime_power 5 1 = 4 ∧
    a_dyadic_prime 1 3 = 24 ∧
    a_prime_power 7 1 = 6 ∧
    a_prime_power 2 3 = 16 ∧
    a_prime_power 3 2 = 18 ∧
    a_dyadic_prime 1 5 = 320 ∧
    a_prime_power 11 1 = 10 ∧
    a_dyadic_prime 2 3 = 2304 ∧
    a_prime_power 13 1 = 12 ∧
    a_dyadic_prime 1 7 = 2688 ∧
    a_odd_semiprime 3 5 = 840 ∧
    a_prime_power 2 4 = 2048 ∧
    a_prime_power 17 1 = 16 ∧
    a_even_double 2 9 (g0_prime_power 3 2) = 373248 ∧
    a_prime_power 19 1 = 18 ∧
    a_dyadic_prime 2 5 = 409600 ∧
    a_odd_semiprime 3 7 = 9324 ∧
    a_dyadic_prime 1 11 = 112640 ∧
    a_prime_power 23 1 = 22 ∧
    a_dyadic_prime 3 3 = 33030144 ∧
    a_prime_power 5 2 = 2500 ∧
    a_dyadic_prime 1 13 = 638976 ∧
    a_prime_power 3 3 = 118098 ∧
    a_dyadic_prime 2 7 = 38535168 ∧
    a_prime_power 29 1 = 28 ∧
    a_even_double 8 15 (g0_odd_semiprime 3 5) = 21676032000 ∧
    a_prime_power 31 1 = 30 ∧
    a_prime_power 2 5 = 67108864 ∧
    a_odd_semiprime 3 11 = 1183380 ∧
    a_dyadic_prime 1 17 = 17825792 ∧
    a_odd_semiprime 5 7 = 432600 ∧
    a_four_prime_sq 3 = 2435416326144 ∧
    a_prime_power 37 1 = 36 ∧
    a_even_double 18 19 (g0_prime_power 19 1) = 89653248 ∧
    a_odd_semiprime 3 13 = 12758616 ∧
    a_dyadic_prime 3 5 = 919391436800 ∧
    a_prime_power 41 1 = 40 ∧
    a_even_double 12 21 (g0_odd_semiprime 3 7) = 159530046455808 ∧
    a_prime_power 43 1 = 42 ∧
    a_dyadic_prime 2 11 = 263905607680 ∧
    a_prime_sq_mul_prime 3 5 = 5144825160 ∧
    a_even_double 22 23 (g0_prime_power 23 1) = 2122317824 ∧
    a_prime_power 47 1 = 46 ∧
    a_dyadic_prime 4 3 = 13101780556578816 ∧
    a_prime_power 7 2 = 705894 ∧
    a_even_double 4 25 (g0_prime_power 5 2) = 655360000000000 ∧
    a_odd_semiprime 3 17 = 1377504288 ∧
    a_dyadic_prime 2 13 = 22319871295488 ∧
    a_prime_power 53 1 = 52 ∧
    a_even_double 2 27 (g0_prime_power 3 3) = 12635683568857645056 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl⟩

end BhuniaGoodSlopesP2Q
