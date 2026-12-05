prelude

/-!
# Lean4MetaAuditPreludeSample
Konu: KONU-3-LEAN4-META-DENETIM | Paket: STRAT-042AB1635D
Sifir-import (`prelude`) cekirdek modulu: `lean4checker --fresh` bos cekirdek
ortaminda hizli yeniden oynatma (<1 sn) dogrulamasi icin tanimlanmistir.
-/

inductive K3Nat : Type where
  | zero : K3Nat
  | succ : K3Nat → K3Nat

inductive K3Eq {α : Sort u} : α → α → Prop where
  | refl (a : α) : K3Eq a a

noncomputable def K3Nat.add (a b : K3Nat) : K3Nat :=
  K3Nat.rec (motive := fun _ => K3Nat) a (fun _ acc => K3Nat.succ acc) b

theorem k3_add_zero (a : K3Nat) : K3Eq (K3Nat.add a K3Nat.zero) a :=
  K3Eq.refl a

theorem k3_four_witness :
    K3Eq
      (K3Nat.add (K3Nat.succ (K3Nat.succ K3Nat.zero)) (K3Nat.succ (K3Nat.succ K3Nat.zero)))
      (K3Nat.succ (K3Nat.succ (K3Nat.succ (K3Nat.succ K3Nat.zero)))) :=
  K3Eq.refl _
