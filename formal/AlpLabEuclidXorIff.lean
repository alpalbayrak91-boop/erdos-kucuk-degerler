/-
  Dosya: formal/AlpLabEuclidXorIff.lean
  Derleme hedefi: lean --trust=0 -DwarningAsError=true
  Bagimlilik: Yalniz Lean 4 Init (0 Mathlib, tam kanit, 0 dis aksiyom)
  Kapsam: Sabit genislikli F_2 bit vektorleri (`BitVecF`) uzerinde Bool XOR ve
  1-bit kaydirmali-XOR (`shiftXor` / `prefixXor`) bijeksiyon ve stabilizasyon
  teklik teoremleri. Oklid ritmi (`euclidBit`) derin cokme tekligi bu dosyada
  degil, `formal/EuclideanXorStabilizationUniqueness.lean` icinde ispatlanir.
-/

set_option warningAsError true

namespace AlpLab.EuclidXor

/-- Sabit genislikli F_2 bit vektoru ailesi (indeksli derleyici uyarisi uretmez). -/
def BitVecF : Nat → Type
  | 0          => Unit
  | Nat.succ n => Bool × BitVecF n

/-- Sifir vektoru. -/
def zeroVec : (n : Nat) → BitVecF n
  | 0          => ()
  | Nat.succ n => (false, zeroVec n)

/-- Cekirdek Bool XOR islemi. -/
def bxor (a b : Bool) : Bool :=
  match a, b with
  | false, false => false
  | false, true  => true
  | true,  false => true
  | true,  true  => false

theorem bxor_self (a : Bool) : bxor a a = false := by
  cases a <;> rfl

theorem bxor_false_right (a : Bool) : bxor a false = a := by
  cases a <;> rfl

theorem bxor_false_left (a : Bool) : bxor false a = a := by
  cases a <;> rfl

theorem bxor_comm (a b : Bool) : bxor a b = bxor b a := by
  cases a <;> cases b <;> rfl

theorem bxor_assoc (a b c : Bool) : bxor (bxor a b) c = bxor a (bxor b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem bxor_cancel_left (a b : Bool) : bxor a (bxor a b) = b := by
  cases a <;> cases b <;> rfl

theorem bxor_cancel_right (a b : Bool) : bxor (bxor a b) b = a := by
  cases a <;> cases b <;> rfl

theorem bxor_eq_iff (a b c : Bool) : bxor a b = c ↔ b = bxor a c :=
  Iff.intro
    (fun h => Eq.trans (Eq.symm (bxor_cancel_left a b)) (congrArg (bxor a) h))
    (fun h => Eq.trans (congrArg (bxor a) h) (bxor_cancel_left a c))

/-- Carpim tipi esitlik yardimcilari (0 aksiyom, saf Eq.rec). -/
theorem pair_eq {α β : Type} {a₁ a₂ : α} {b₁ b₂ : β}
    (ha : a₁ = a₂) (hb : b₁ = b₂) : (a₁, b₁) = (a₂, b₂) := by
  cases ha
  cases hb
  rfl

theorem pair_fst_eq {α β : Type} {a₁ a₂ : α} {b₁ b₂ : β}
    (h : (a₁, b₁) = (a₂, b₂)) : a₁ = a₂ :=
  congrArg Prod.fst h

theorem pair_snd_eq {α β : Type} {a₁ a₂ : α} {b₁ b₂ : β}
    (h : (a₁, b₁) = (a₂, b₂)) : b₁ = b₂ :=
  congrArg Prod.snd h

/-- Bilesen-bazli F_2^n XOR operatoru. -/
def xorVec : (n : Nat) → BitVecF n → BitVecF n → BitVecF n
  | 0,          (),      ()      => ()
  | Nat.succ m, (a, xs), (b, ys) => (bxor a b, xorVec m xs ys)

theorem xorVec_self : (n : Nat) → (x : BitVecF n) → xorVec n x x = zeroVec n
  | 0,          ()      => rfl
  | Nat.succ m, (a, xs) => pair_eq (bxor_self a) (xorVec_self m xs)

theorem xorVec_zero_right : (n : Nat) → (x : BitVecF n) → xorVec n x (zeroVec n) = x
  | 0,          ()      => rfl
  | Nat.succ m, (a, xs) => pair_eq (bxor_false_right a) (xorVec_zero_right m xs)

theorem xorVec_zero_left : (n : Nat) → (x : BitVecF n) → xorVec n (zeroVec n) x = x
  | 0,          ()      => rfl
  | Nat.succ m, (a, xs) => pair_eq (bxor_false_left a) (xorVec_zero_left m xs)

theorem xorVec_comm : (n : Nat) → (x y : BitVecF n) → xorVec n x y = xorVec n y x
  | 0,          (),      ()      => rfl
  | Nat.succ m, (a, xs), (b, ys) => pair_eq (bxor_comm a b) (xorVec_comm m xs ys)

theorem xorVec_assoc : (n : Nat) → (x y z : BitVecF n) →
    xorVec n (xorVec n x y) z = xorVec n x (xorVec n y z)
  | 0,          (),      (),      ()      => rfl
  | Nat.succ m, (a, xs), (b, ys), (c, zs) =>
      pair_eq (bxor_assoc a b c) (xorVec_assoc m xs ys zs)

/-- Cift yonlu (↔) XOR tanik tekligi: x ⊕ y = z ↔ y = x ⊕ z. -/
theorem xorVec_eq_iff : (n : Nat) → (x y z : BitVecF n) →
    (xorVec n x y = z ↔ y = xorVec n x z)
  | 0, (), (), () => Iff.intro (fun _ => rfl) (fun _ => rfl)
  | Nat.succ m, (a, xs), (b, ys), (c, zs) =>
      Iff.intro
        (fun h =>
          let h1 : bxor a b = c := pair_fst_eq h
          let h2 : xorVec m xs ys = zs := pair_snd_eq h
          pair_eq ((bxor_eq_iff a b c).mp h1) ((xorVec_eq_iff m xs ys zs).mp h2))
        (fun h =>
          let h1 : b = bxor a c := pair_fst_eq h
          let h2 : ys = xorVec m xs zs := pair_snd_eq h
          pair_eq ((bxor_eq_iff a b c).mpr h1) ((xorVec_eq_iff m xs ys zs).mpr h2))

/-- Cift yonlu (↔) XOR sabit-nokta stabilizasyon tekligi: x ⊕ r = x ↔ r = 0. -/
theorem xorVec_stabilizes_iff (n : Nat) (x r : BitVecF n) :
    xorVec n x r = x ↔ r = zeroVec n :=
  Iff.intro
    (fun h => Eq.trans ((xorVec_eq_iff n x r x).mp h) (xorVec_self n x))
    (fun h => (xorVec_eq_iff n x r x).mpr (Eq.trans h (Eq.symm (xorVec_self n x))))

/-- Giris tasimali 1-bit kaydirma ve kaydirmali-XOR (Gray/ucgensel F_2 operatoru). -/
def shiftRight1 : (n : Nat) → Bool → BitVecF n → BitVecF n
  | 0,          _,   ()      => ()
  | Nat.succ m, cin, (a, xs) => (cin, shiftRight1 m a xs)

def shiftXor (n : Nat) (cin : Bool) (x : BitVecF n) : BitVecF n :=
  xorVec n x (shiftRight1 n cin x)

/-- Onek-XOR (prefix-XOR) ters operatoru. -/
def prefixXor : (n : Nat) → Bool → BitVecF n → BitVecF n
  | 0,          _,   ()      => ()
  | Nat.succ m, cin, (b, ys) =>
      (bxor b cin, prefixXor m (bxor b cin) ys)

theorem prefixXor_congr_cin (m : Nat) {c₁ c₂ : Bool} (hc : c₁ = c₂) (y : BitVecF m) :
    prefixXor m c₁ y = prefixXor m c₂ y := by
  cases hc
  rfl

theorem prefixXor_shiftXor : (n : Nat) → (cin : Bool) → (x : BitVecF n) →
    prefixXor n cin (shiftXor n cin x) = x
  | 0,          _,   ()      => rfl
  | Nat.succ m, cin, (a, xs) =>
      pair_eq
        (bxor_cancel_right a cin)
        (Eq.trans
          (prefixXor_congr_cin m (bxor_cancel_right a cin) (shiftXor m a xs))
          (prefixXor_shiftXor m a xs))

theorem shiftXor_prefixXor : (n : Nat) → (cin : Bool) → (y : BitVecF n) →
    shiftXor n cin (prefixXor n cin y) = y
  | 0,          _,   ()      => rfl
  | Nat.succ m, cin, (b, ys) =>
      pair_eq
        (bxor_cancel_right b cin)
        (shiftXor_prefixXor m (bxor b cin) ys)

/-- Cift yonlu (↔) kaydirmali-XOR bijeksiyon ve ters-goruntu tekligi. -/
theorem shiftXor_eq_iff (n : Nat) (cin : Bool) (x y : BitVecF n) :
    shiftXor n cin x = y ↔ x = prefixXor n cin y :=
  Iff.intro
    (fun h =>
      Eq.symm
        (Eq.trans
          (congrArg (prefixXor n cin) (Eq.symm h))
          (prefixXor_shiftXor n cin x)))
    (fun h =>
      Eq.trans
        (congrArg (shiftXor n cin) h)
        (shiftXor_prefixXor n cin y))

theorem prefixXor_zero : (n : Nat) → prefixXor n false (zeroVec n) = zeroVec n
  | 0          => rfl
  | Nat.succ m => pair_eq rfl (prefixXor_zero m)

/-- Cift yonlu (↔) sifir-tasimali kaydirmali-XOR stabilizasyon tekligi: x ⊕ (x >> 1) = 0 ↔ x = 0. -/
theorem shiftXor_eq_zero_iff (n : Nat) (x : BitVecF n) :
    shiftXor n false x = zeroVec n ↔ x = zeroVec n :=
  Iff.intro
    (fun h => Eq.trans ((shiftXor_eq_iff n false x (zeroVec n)).mp h) (prefixXor_zero n))
    (fun h =>
      (shiftXor_eq_iff n false x (zeroVec n)).mpr
        (Eq.trans h (Eq.symm (prefixXor_zero n))))

end AlpLab.EuclidXor

#print axioms AlpLab.EuclidXor.xorVec_eq_iff
#print axioms AlpLab.EuclidXor.xorVec_stabilizes_iff
#print axioms AlpLab.EuclidXor.shiftXor_eq_iff
#print axioms AlpLab.EuclidXor.shiftXor_eq_zero_iff
