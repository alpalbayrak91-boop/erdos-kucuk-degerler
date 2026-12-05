/-!
# Lean4MetaAuditPureInitSample
Konu: KONU-3-LEAN4-META-DENETIM | Paket: STRAT-042AB1635D
@genel_kanit: nat_add_comm_pure, nat_mul_add_pure, witness_domain_ge_four_sub_two

KANITLANAN (DOGRULANAN KAPSAM):
- `nat_add_comm_pure` ve `nat_mul_add_pure` saf Init (Mathlib ve Lean.Meta bagimsiz) ortamda
  tum dogal sayilar icin kosulsuz ve sorryAx olmadan kanitlanmistir.
- `witness_domain_ge_four_sub_two` yalniz n >= 4 tanik alani uzerinde evrensel aritmetik alt siniri
  (n - 2 >= 2) kanitlar; n = 3 icin hicbir Delta = -2 iddiasi icermez.

KANITLANMAYAN (KAPSAM DISI VE SINIRLILIKLAR):
- Bu dosya `lean4_meta_audit_gate.py --lean4checker-module` ve `lean4checker --fresh` canli
  `.olean` yeniden oynatma dogrulamasi icin saf-Init hedef ornegidir; yeni bir acik sani cozumu
  iddiasi tasimaz.
-/

set_option autoImplicit false

namespace AlpLab.MetaAuditPureInitSample

theorem nat_add_comm_pure (a b : Nat) : a + b = b + a :=
  Nat.add_comm a b

theorem nat_mul_add_pure (a b c : Nat) : a * (b + c) = a * b + a * c :=
  Nat.mul_add a b c

theorem witness_domain_ge_four_sub_two (n : Nat) (h : 4 ≤ n) : 2 ≤ n - 2 := by
  omega

end AlpLab.MetaAuditPureInitSample
