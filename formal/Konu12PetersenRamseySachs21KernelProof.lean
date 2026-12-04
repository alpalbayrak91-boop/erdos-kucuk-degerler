/-!
# Konu12PetersenRamseySachs21KernelProof

## Neyi Kanitlar (What This File Proves)
1. `sachs21_symm`, `sachs21_irrefl` ve `sachs21_self_complementary`: 21 tepeli Sachs(21)
   grafinin yonsuz, oz-dongusuz ve `sachsPhi : Fin 21 -> Fin 21` (`sachsPhiInv` tersiyle)
   altinda oz-tumleyen oldugu (`Sachs21Adj (sachsPhi u) (sachsPhi v) = !Sachs21Adj u v`).
2. `nodup_sub_len_le` ve `injective_sachs_fiber_bound`: Saf yapisal tumevarimla
   guvercin yuvasi ilkesi; her birebir `f : Fin 10 -> Fin 21` eslemesinin 5 bolum
   sinifindaki tepe sayilarini `(5, 5, 5, 5, 1)` ile sinirladigi.
3. `anyValid10_eq_false` ve `sachs21_petersen_free`: 10 adimli bolum budama agacinin
   tamligi ve cekirdek icinde `false` degerine indirgenmesiyle, tum `21^10` olasi
   fonksiyon `f : Fin 10 -> Fin 21` uzerinde evrensel olarak birebir hicbir `f` nin
   Petersen grafini `Sachs(21)` icine gommedigi.
4. `sachs21_comp_petersen_free` ve `mccarthy_ramsey_petersen_ge_22`: `sachsPhi` geri
   cekmesiyle tumleyen grafin da Petersen-serbest oldugu ve `K_21` tam grafinin bu
   acik 2-renklendirmesinde monokromatik Petersen bulunmadigi (`R(P) >= 22`,
   Dermot McCarthy, 3 Aralik 2026, arXiv:2612.06228v1).
5. `sachs25_contains_petersen`, `sachs25_contains_gp11_2` ve `sachs37_contains_gp9_2`:
   `Sachs(25)` (`k=6`) icinde hem 10-tepeli `GP(5,2)` hem 22-tepeli `GP(11,2)` alt
   grafinin bulundugu; 18-tepeli `GP(9,2)` nin `Sachs(37)` (`k=9`) icine gomuldugu.

## Neyi Kanitlamaz ve Sonlu Kontrol Notu (Honest Scope Boundary)
- Ust sinir `R(P) <= U`, `R(P) >= 23` iddiasi veya `GP(9,2)` nin `Sachs(33)` (`k=8`)
  icinde bulunmadigi bu Lean dosyasinda kanitlanmamistir (`k=8` engeli Python ve CaDiCaL
  SAT ile ayri dogrulanmistir).
- Sonlu taban esitlikleri (`sachs21_self_complementary` 21x21 tablosu, 1106 dugumlu
  `anyValid10 = false` bolum aramasi ve `k=6, 9` acik gomulme taniklari) cekirdek
  `decide` indirgemesi kullanir; yapisal tumevarim ve guvercin yuvasi lemmalariyla
  tum birebir `f : Fin 10 -> Fin 21` fonksiyon uzayina eksiksiz baglanir.
- Eksik ispat aksiyomu veya `native_decide` kullanilmamistir (`--trust=0`).
-/

namespace Konu12PetersenRamseySachs21

def IsInj {m n : Nat} (f : Fin m → Fin n) : Prop :=
  ∀ u v : Fin m, f u = f v → u = v

def IsGraphHom {m n : Nat} (adjG : Fin m → Fin m → Bool) (adjH : Fin n → Fin n → Bool)
    (f : Fin m → Fin n) : Prop :=
  ∀ u v : Fin m, adjG u v = true → adjH (f u) (f v) = true

def petersenAdjN (a b : Nat) : Bool :=
  (a == 0 && (b == 1 || b == 4 || b == 5)) ||
  (a == 1 && (b == 0 || b == 2 || b == 6)) ||
  (a == 2 && (b == 1 || b == 3 || b == 7)) ||
  (a == 3 && (b == 2 || b == 4 || b == 8)) ||
  (a == 4 && (b == 3 || b == 0 || b == 9)) ||
  (a == 5 && (b == 0 || b == 7 || b == 8)) ||
  (a == 6 && (b == 1 || b == 8 || b == 9)) ||
  (a == 7 && (b == 2 || b == 9 || b == 5)) ||
  (a == 8 && (b == 3 || b == 5 || b == 6)) ||
  (a == 9 && (b == 4 || b == 6 || b == 7))

def gpOdd2AdjN (m a b : Nat) : Bool :=
  if a >= 2 * m || b >= 2 * m || a == b then false
  else if a < m && b < m then ((a + 1) % m == b) || ((b + 1) % m == a)
  else if a < m && b >= m then (b == m + a)
  else if a >= m && b < m then (a == m + b)
  else
    let ia := a - m
    let ib := b - m
    ((ia + 2) % m == ib) || ((ib + 2) % m == ia)

def sachsAdjN (k u v : Nat) : Bool :=
  if u == v then false
  else if u >= 4 * k + 1 || v >= 4 * k + 1 then false
  else if u == 4 * k then ((v + 1) % 2 == 0)
  else if v == 4 * k then ((u + 1) % 2 == 0)
  else
    let s := ((u + 1) + (v + 1)) % 4
    s == 0 || s == 1

def PetersenAdj (u v : Fin 10) : Bool := petersenAdjN u.val v.val
def Sachs21Adj (u v : Fin 21) : Bool := sachsAdjN 5 u.val v.val
def Sachs21CompAdj (u v : Fin 21) : Bool := (u.val != v.val) && (!Sachs21Adj u v)
def Sachs25Adj (u v : Fin 25) : Bool := sachsAdjN 6 u.val v.val
def Sachs37Adj (u v : Fin 37) : Bool := sachsAdjN 9 u.val v.val
def GP9Adj (u v : Fin 18) : Bool := gpOdd2AdjN 9 u.val v.val
def GP11Adj (u v : Fin 22) : Bool := gpOdd2AdjN 11 u.val v.val

def sachsPhiN (u : Nat) : Nat :=
  if u < 20 then (if (u + 1) % 4 == 0 then u - 3 else u + 1) else 20

def sachsPhiInvN (u : Nat) : Nat :=
  if u < 20 then (if (u + 1) % 4 == 1 then u + 3 else u - 1) else 20

theorem sachsPhiN_lt : ∀ u : Fin 21, sachsPhiN u.val < 21 := by decide
theorem sachsPhiInvN_lt : ∀ u : Fin 21, sachsPhiInvN u.val < 21 := by decide

def sachsPhi (u : Fin 21) : Fin 21 := ⟨sachsPhiN u.val, sachsPhiN_lt u⟩
def sachsPhiInv (u : Fin 21) : Fin 21 := ⟨sachsPhiInvN u.val, sachsPhiInvN_lt u⟩

theorem sachsPhi_left_inv : ∀ u : Fin 21, sachsPhiInv (sachsPhi u) = u := by decide
theorem sachsPhi_right_inv : ∀ u : Fin 21, sachsPhi (sachsPhiInv u) = u := by decide
theorem sachs21_irrefl : ∀ u : Fin 21, Sachs21Adj u u = false := by decide
theorem sachs21_symm : ∀ u v : Fin 21, Sachs21Adj u v = Sachs21Adj v u := by decide
theorem sachs21_self_complementary :
    ∀ u v : Fin 21, u ≠ v → Sachs21Adj (sachsPhi u) (sachsPhi v) = !Sachs21Adj u v := by decide

def sachsClassN (u : Nat) : Nat := if u == 20 then 4 else (u + 1) % 4
theorem sachsClassN_lt5 : ∀ u : Fin 21, sachsClassN u.val < 5 := by decide

def quotAdjN (a b : Nat) : Bool :=
  (a == 0 && (b == 0 || b == 1 || b == 4)) ||
  (a == 1 && (b == 0 || b == 3)) ||
  (a == 2 && (b == 2 || b == 3 || b == 4)) ||
  (a == 3 && (b == 1 || b == 2)) ||
  (a == 4 && (b == 0 || b == 2))

theorem sachs21_adj_imp_quot_adj :
    ∀ u v : Fin 21, Sachs21Adj u v = true → quotAdjN (sachsClassN u.val) (sachsClassN v.val) = true := by
  decide

def classRepN (r : Nat) : List Nat :=
  match r with
  | 0 => [3, 7, 11, 15, 19]
  | 1 => [0, 4, 8, 12, 16]
  | 2 => [1, 5, 9, 13, 17]
  | 3 => [2, 6, 10, 14, 18]
  | _ => [20]

def memN (a : Nat) : List Nat → Bool
  | [] => false
  | x :: xs => (x == a) || memN a xs

theorem memN_self (a : Nat) (xs : List Nat) : memN a (a :: xs) = true := by
  unfold memN
  rw [BEq.refl a, Bool.true_or]

theorem memN_tail {a x : Nat} {xs : List Nat} (h : memN a xs = true) : memN a (x :: xs) = true := by
  unfold memN
  rw [h, Bool.or_true]

theorem mem_classRepN : ∀ u : Fin 21, memN u.val (classRepN (sachsClassN u.val)) = true := by decide

def nodupN : List Nat → Bool
  | [] => true
  | x :: xs => (!memN x xs) && nodupN xs

def eraseN (a : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs =>
    match x == a with
    | true => xs
    | false => x :: eraseN a xs

theorem eraseN_len_lt :
    ∀ (a : Nat) (l : List Nat), memN a l = true → (eraseN a l).length < l.length
  | _, [], h => nomatch h
  | a, x :: xs, h => by
    unfold memN at h
    unfold eraseN
    cases hxa : (x == a) with
    | true => exact Nat.lt_succ_self xs.length
    | false =>
      rw [hxa, Bool.false_or] at h
      exact Nat.succ_lt_succ (eraseN_len_lt a xs h)

theorem mem_eraseN_of_bne :
    ∀ (a b : Nat) (l : List Nat), (b == a) = false → memN b l = true → memN b (eraseN a l) = true
  | _, _, [], _, hb => nomatch hb
  | a, b, x :: xs, hne, hb => by
    unfold memN at hb
    unfold eraseN
    cases hxa : (x == a) with
    | true =>
      have heq : x = a := Nat.eq_of_beq_eq_true hxa
      subst heq
      have hxb : (x == b) = false := by
        cases h1 : (x == b) with
        | false => rfl
        | true =>
          have h2 : x = b := Nat.eq_of_beq_eq_true h1
          subst h2
          rw [BEq.refl x] at hne
          nomatch hne
      rw [hxb, Bool.false_or] at hb
      exact hb
    | false =>
      unfold memN
      cases hxb : (x == b) with
      | true => rfl
      | false =>
        rw [hxb, Bool.false_or] at hb
        rw [Bool.false_or]
        exact mem_eraseN_of_bne a b xs hne hb

theorem nodup_sub_len_le :
    ∀ (s t : List Nat), nodupN s = true → (∀ z, memN z s = true → memN z t = true) → s.length ≤ t.length
  | [], _, _, _ => Nat.zero_le _
  | a :: xs, t, hnd, hsub => by
    unfold nodupN at hnd
    cases hnot : (!memN a xs) with
    | false => rw [hnot, Bool.false_and] at hnd; nomatch hnd
    | true =>
      rw [hnot, Bool.true_and] at hnd
      have hat : memN a t = true := hsub a (memN_self a xs)
      have hlt : (eraseN a t).length < t.length := eraseN_len_lt a t hat
      have hsub' : ∀ z, memN z xs = true → memN z (eraseN a t) = true := by
        intro z hz
        have hza : (z == a) = false := by
          cases hza_b : (z == a) with
          | false => rfl
          | true =>
            have h1 : z = a := Nat.eq_of_beq_eq_true hza_b
            subst h1
            rw [hz] at hnot
            nomatch hnot
        exact mem_eraseN_of_bne a z t hza (hsub z (memN_tail hz))
      exact Nat.lt_of_le_of_lt (nodup_sub_len_le xs (eraseN a t) hnd hsub') hlt

def memF10 (a : Fin 10) : List (Fin 10) → Bool
  | [] => false
  | x :: xs => (x == a) || memF10 a xs

def nodupF10 : List (Fin 10) → Bool
  | [] => true
  | x :: xs => (!memF10 x xs) && nodupF10 xs

theorem memN_map_fin10_false (f : Fin 10 → Fin 21) (hinj : IsInj f) (x : Fin 10) :
    ∀ (xs : List (Fin 10)), memF10 x xs = false → memN (f x).val (xs.map (fun i => (f i).val)) = false
  | [], _ => rfl
  | y :: ys, hm => by
    unfold memF10 at hm
    cases hyx : (y == x) with
    | true => rw [hyx, Bool.true_or] at hm; nomatch hm
    | false =>
      rw [hyx, Bool.false_or] at hm
      unfold List.map memN
      have hfy : ((f y).val == (f x).val) = false := by
        cases hf : ((f y).val == (f x).val) with
        | false => rfl
        | true =>
          have hv : (f y).val = (f x).val := Nat.eq_of_beq_eq_true hf
          have hfeq : f y = f x := Fin.eq_of_val_eq hv
          have hyeq : y = x := hinj y x hfeq
          subst hyeq
          rw [BEq.refl y] at hyx
          nomatch hyx
      rw [hfy, Bool.false_or]
      exact memN_map_fin10_false f hinj x ys hm

theorem nodupN_map_fin10 (f : Fin 10 → Fin 21) (hinj : IsInj f) :
    ∀ (l : List (Fin 10)), nodupF10 l = true → nodupN (l.map (fun i => (f i).val)) = true
  | [], _ => rfl
  | x :: xs, hnd => by
    unfold nodupF10 at hnd
    cases hnx : (!memF10 x xs) with
    | false => rw [hnx, Bool.false_and] at hnd; nomatch hnd
    | true =>
      rw [hnx, Bool.true_and] at hnd
      have hmx : memF10 x xs = false := by
        cases hm : memF10 x xs with
        | false => rfl
        | true => rw [hm] at hnx; nomatch hnx
      unfold List.map nodupN
      rw [memN_map_fin10_false f hinj x xs hmx]
      exact nodupN_map_fin10 f hinj xs hnd

def filterN (p : Nat → Bool) : List Nat → List Nat
  | [] => []
  | x :: xs =>
    match p x with
    | true => x :: filterN p xs
    | false => filterN p xs

theorem memN_of_memN_filterN (p : Nat → Bool) :
    ∀ {z : Nat} {l : List Nat}, memN z (filterN p l) = true → memN z l = true ∧ p z = true
  | _, [], h => nomatch h
  | z, x :: xs, h => by
    unfold filterN at h
    cases hpx : p x with
    | true =>
      rw [hpx] at h
      unfold memN at h
      cases hxz : (x == z) with
      | true =>
        have heq : x = z := Nat.eq_of_beq_eq_true hxz
        subst heq
        exact ⟨memN_self x xs, hpx⟩
      | false =>
        rw [hxz, Bool.false_or] at h
        have ih := memN_of_memN_filterN p h
        exact ⟨memN_tail ih.1, ih.2⟩
    | false =>
      rw [hpx] at h
      have ih := memN_of_memN_filterN p h
      exact ⟨memN_tail ih.1, ih.2⟩

theorem nodupN_filterN (p : Nat → Bool) :
    ∀ {l : List Nat}, nodupN l = true → nodupN (filterN p l) = true
  | [], _ => rfl
  | x :: xs, hnd => by
    unfold nodupN at hnd
    cases hnx : (!memN x xs) with
    | false => rw [hnx, Bool.false_and] at hnd; nomatch hnd
    | true =>
      rw [hnx, Bool.true_and] at hnd
      unfold filterN
      cases hpx : p x with
      | false => exact nodupN_filterN p hnd
      | true =>
        unfold nodupN
        have hnot : (!memN x (filterN p xs)) = true := by
          cases hm : memN x (filterN p xs) with
          | false => rfl
          | true =>
            have hx := (memN_of_memN_filterN p hm).1
            rw [hx] at hnx
            nomatch hnx
        rw [hnot, Bool.true_and]
        exact nodupN_filterN p hnd

theorem memN_map_fin10_inv (f : Fin 10 → Fin 21) :
    ∀ {z : Nat} {l : List (Fin 10)}, memN z (l.map (fun i => (f i).val)) = true → z < 21
  | _, [], h => nomatch h
  | z, x :: xs, h => by
    unfold List.map memN at h
    cases hxz : ((f x).val == z) with
    | true =>
      have heq : (f x).val = z := Nat.eq_of_beq_eq_true hxz
      rw [← heq]
      exact (f x).isLt
    | false =>
      rw [hxz, Bool.false_or] at h
      exact memN_map_fin10_inv f h

def fin10List : List (Fin 10) :=
  [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩,
   ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩]

theorem nodup_fin10List : nodupF10 fin10List = true := by decide

theorem mem_classRepN_val : ∀ z : Nat, z < 21 → memN z (classRepN (sachsClassN z)) = true := by
  intro z hz
  exact mem_classRepN ⟨z, hz⟩

theorem injective_sachs_fiber_bound (f : Fin 10 → Fin 21) (hinj : IsInj f) (r : Nat) :
    (filterN (fun z => sachsClassN z == r) (fin10List.map (fun i => (f i).val))).length ≤ (classRepN r).length := by
  let vals := fin10List.map (fun i => (f i).val)
  have hnd1 : nodupN vals = true := nodupN_map_fin10 f hinj fin10List nodup_fin10List
  have hnd2 : nodupN (filterN (fun z => sachsClassN z == r) vals) = true := nodupN_filterN _ hnd1
  have hsub : ∀ z, memN z (filterN (fun z => sachsClassN z == r) vals) = true → memN z (classRepN r) = true := by
    intro z hz
    have hpair := memN_of_memN_filterN (fun w => sachsClassN w == r) hz
    have hlt : z < 21 := memN_map_fin10_inv f hpair.1
    have heq : sachsClassN z = r := Nat.eq_of_beq_eq_true hpair.2
    rw [← heq]
    exact mem_classRepN_val z hlt
  exact nodup_sub_len_le _ _ hnd2 hsub

def sumPred (p : Nat → Bool) : List Nat → Nat
  | [] => 0
  | x :: xs => (match p x with | true => 1 | false => 0) + sumPred p xs

theorem filterN_len_eq_sumPred (p : Nat → Bool) :
    ∀ (l : List Nat), (filterN p l).length = sumPred p l
  | [] => rfl
  | x :: xs => by
    unfold filterN sumPred
    cases p x with
    | true =>
      show (filterN p xs).length + 1 = 1 + sumPred p xs
      rw [filterN_len_eq_sumPred p xs, Nat.add_comm]
    | false =>
      show (filterN p xs).length = 0 + sumPred p xs
      rw [Nat.zero_add, filterN_len_eq_sumPred p xs]

def any5 (p : Nat → Bool) : Bool := p 0 || p 1 || p 2 || p 3 || p 4

theorem any5_true_of_lt5 {c : Nat} {p : Nat → Bool} (hlt : c < 5) (hp : p c = true) :
    any5 p = true := by
  unfold any5
  match c with
  | 0 => rw [hp]; rfl
  | 1 => rw [hp]; cases p 0 <;> rfl
  | 2 => rw [hp]; cases p 0 <;> cases p 1 <;> rfl
  | 3 => rw [hp]; cases p 0 <;> cases p 1 <;> cases p 2 <;> rfl
  | 4 => rw [hp]; cases p 0 <;> cases p 1 <;> cases p 2 <;> cases p 3 <;> rfl
  | n + 5 => exact False.elim (Nat.not_lt_zero n (Nat.lt_of_add_lt_add_right hlt))

def bitEq (x r : Nat) : Nat := match x == r with | true => 1 | false => 0

def countEq10 (r c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 : Nat) : Nat :=
  bitEq c0 r + (bitEq c1 r + (bitEq c2 r + (bitEq c3 r + (bitEq c4 r +
  (bitEq c5 r + (bitEq c6 r + (bitEq c7 r + (bitEq c8 r + (bitEq c9 r + 0)))))))))

def capsOk10 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 : Nat) : Bool :=
  Nat.ble (countEq10 0 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9) 5 &&
  Nat.ble (countEq10 1 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9) 5 &&
  Nat.ble (countEq10 2 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9) 5 &&
  Nat.ble (countEq10 3 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9) 5 &&
  Nat.ble (countEq10 4 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9) 1

def anyValid10 : Bool :=
  any5 (fun c0 =>
    any5 (fun c1 => quotAdjN c0 c1 &&
      any5 (fun c2 => quotAdjN c1 c2 &&
        any5 (fun c3 => quotAdjN c2 c3 &&
          any5 (fun c4 => quotAdjN c3 c4 && quotAdjN c4 c0 &&
            any5 (fun c5 => quotAdjN c0 c5 &&
              any5 (fun c6 => quotAdjN c1 c6 &&
                any5 (fun c7 => quotAdjN c2 c7 && quotAdjN c5 c7 &&
                  any5 (fun c8 => quotAdjN c3 c8 && quotAdjN c5 c8 && quotAdjN c6 c8 &&
                    any5 (fun c9 => quotAdjN c4 c9 && quotAdjN c6 c9 && quotAdjN c7 c9 &&
                      capsOk10 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9))))))))))

theorem anyValid10_eq_false : anyValid10 = false := by decide

theorem sachs21_petersen_free :
    ∀ (f : Fin 10 → Fin 21), IsInj f → ¬ IsGraphHom PetersenAdj Sachs21Adj f := by
  intro f hinj hhom
  let v0 : Fin 10 := ⟨0, by decide⟩
  let v1 : Fin 10 := ⟨1, by decide⟩
  let v2 : Fin 10 := ⟨2, by decide⟩
  let v3 : Fin 10 := ⟨3, by decide⟩
  let v4 : Fin 10 := ⟨4, by decide⟩
  let v5 : Fin 10 := ⟨5, by decide⟩
  let v6 : Fin 10 := ⟨6, by decide⟩
  let v7 : Fin 10 := ⟨7, by decide⟩
  let v8 : Fin 10 := ⟨8, by decide⟩
  let v9 : Fin 10 := ⟨9, by decide⟩
  have e01 : quotAdjN (sachsClassN (f v0).val) (sachsClassN (f v1).val) = true :=
    sachs21_adj_imp_quot_adj (f v0) (f v1) (hhom v0 v1 (by decide))
  have e12 : quotAdjN (sachsClassN (f v1).val) (sachsClassN (f v2).val) = true :=
    sachs21_adj_imp_quot_adj (f v1) (f v2) (hhom v1 v2 (by decide))
  have e23 : quotAdjN (sachsClassN (f v2).val) (sachsClassN (f v3).val) = true :=
    sachs21_adj_imp_quot_adj (f v2) (f v3) (hhom v2 v3 (by decide))
  have e34 : quotAdjN (sachsClassN (f v3).val) (sachsClassN (f v4).val) = true :=
    sachs21_adj_imp_quot_adj (f v3) (f v4) (hhom v3 v4 (by decide))
  have e40 : quotAdjN (sachsClassN (f v4).val) (sachsClassN (f v0).val) = true :=
    sachs21_adj_imp_quot_adj (f v4) (f v0) (hhom v4 v0 (by decide))
  have e05 : quotAdjN (sachsClassN (f v0).val) (sachsClassN (f v5).val) = true :=
    sachs21_adj_imp_quot_adj (f v0) (f v5) (hhom v0 v5 (by decide))
  have e16 : quotAdjN (sachsClassN (f v1).val) (sachsClassN (f v6).val) = true :=
    sachs21_adj_imp_quot_adj (f v1) (f v6) (hhom v1 v6 (by decide))
  have e27 : quotAdjN (sachsClassN (f v2).val) (sachsClassN (f v7).val) = true :=
    sachs21_adj_imp_quot_adj (f v2) (f v7) (hhom v2 v7 (by decide))
  have e57 : quotAdjN (sachsClassN (f v5).val) (sachsClassN (f v7).val) = true :=
    sachs21_adj_imp_quot_adj (f v5) (f v7) (hhom v5 v7 (by decide))
  have e38 : quotAdjN (sachsClassN (f v3).val) (sachsClassN (f v8).val) = true :=
    sachs21_adj_imp_quot_adj (f v3) (f v8) (hhom v3 v8 (by decide))
  have e58 : quotAdjN (sachsClassN (f v5).val) (sachsClassN (f v8).val) = true :=
    sachs21_adj_imp_quot_adj (f v5) (f v8) (hhom v5 v8 (by decide))
  have e68 : quotAdjN (sachsClassN (f v6).val) (sachsClassN (f v8).val) = true :=
    sachs21_adj_imp_quot_adj (f v6) (f v8) (hhom v6 v8 (by decide))
  have e49 : quotAdjN (sachsClassN (f v4).val) (sachsClassN (f v9).val) = true :=
    sachs21_adj_imp_quot_adj (f v4) (f v9) (hhom v4 v9 (by decide))
  have e69 : quotAdjN (sachsClassN (f v6).val) (sachsClassN (f v9).val) = true :=
    sachs21_adj_imp_quot_adj (f v6) (f v9) (hhom v6 v9 (by decide))
  have e79 : quotAdjN (sachsClassN (f v7).val) (sachsClassN (f v9).val) = true :=
    sachs21_adj_imp_quot_adj (f v7) (f v9) (hhom v7 v9 (by decide))
  have hcap : ∀ r : Nat, countEq10 r
      (sachsClassN (f v0).val) (sachsClassN (f v1).val) (sachsClassN (f v2).val)
      (sachsClassN (f v3).val) (sachsClassN (f v4).val) (sachsClassN (f v5).val)
      (sachsClassN (f v6).val) (sachsClassN (f v7).val) (sachsClassN (f v8).val)
      (sachsClassN (f v9).val) ≤ (classRepN r).length := by
    intro r
    have hb := injective_sachs_fiber_bound f hinj r
    rw [filterN_len_eq_sumPred] at hb
    exact hb
  have hc0 : Nat.ble (countEq10 0 (sachsClassN (f v0).val) (sachsClassN (f v1).val) (sachsClassN (f v2).val) (sachsClassN (f v3).val) (sachsClassN (f v4).val) (sachsClassN (f v5).val) (sachsClassN (f v6).val) (sachsClassN (f v7).val) (sachsClassN (f v8).val) (sachsClassN (f v9).val)) 5 = true := Nat.ble_eq.mpr (hcap 0)
  have hc1 : Nat.ble (countEq10 1 (sachsClassN (f v0).val) (sachsClassN (f v1).val) (sachsClassN (f v2).val) (sachsClassN (f v3).val) (sachsClassN (f v4).val) (sachsClassN (f v5).val) (sachsClassN (f v6).val) (sachsClassN (f v7).val) (sachsClassN (f v8).val) (sachsClassN (f v9).val)) 5 = true := Nat.ble_eq.mpr (hcap 1)
  have hc2 : Nat.ble (countEq10 2 (sachsClassN (f v0).val) (sachsClassN (f v1).val) (sachsClassN (f v2).val) (sachsClassN (f v3).val) (sachsClassN (f v4).val) (sachsClassN (f v5).val) (sachsClassN (f v6).val) (sachsClassN (f v7).val) (sachsClassN (f v8).val) (sachsClassN (f v9).val)) 5 = true := Nat.ble_eq.mpr (hcap 2)
  have hc3 : Nat.ble (countEq10 3 (sachsClassN (f v0).val) (sachsClassN (f v1).val) (sachsClassN (f v2).val) (sachsClassN (f v3).val) (sachsClassN (f v4).val) (sachsClassN (f v5).val) (sachsClassN (f v6).val) (sachsClassN (f v7).val) (sachsClassN (f v8).val) (sachsClassN (f v9).val)) 5 = true := Nat.ble_eq.mpr (hcap 3)
  have hc4 : Nat.ble (countEq10 4 (sachsClassN (f v0).val) (sachsClassN (f v1).val) (sachsClassN (f v2).val) (sachsClassN (f v3).val) (sachsClassN (f v4).val) (sachsClassN (f v5).val) (sachsClassN (f v6).val) (sachsClassN (f v7).val) (sachsClassN (f v8).val) (sachsClassN (f v9).val)) 1 = true := Nat.ble_eq.mpr (hcap 4)
  have hcaps : capsOk10 (sachsClassN (f v0).val) (sachsClassN (f v1).val) (sachsClassN (f v2).val) (sachsClassN (f v3).val) (sachsClassN (f v4).val) (sachsClassN (f v5).val) (sachsClassN (f v6).val) (sachsClassN (f v7).val) (sachsClassN (f v8).val) (sachsClassN (f v9).val) = true := by
    unfold capsOk10
    rw [hc0, hc1, hc2, hc3, hc4]
    rfl
  have s9 : any5 (fun c9 => quotAdjN (sachsClassN (f v4).val) c9 && quotAdjN (sachsClassN (f v6).val) c9 && quotAdjN (sachsClassN (f v7).val) c9 && capsOk10 (sachsClassN (f v0).val) (sachsClassN (f v1).val) (sachsClassN (f v2).val) (sachsClassN (f v3).val) (sachsClassN (f v4).val) (sachsClassN (f v5).val) (sachsClassN (f v6).val) (sachsClassN (f v7).val) (sachsClassN (f v8).val) c9) = true :=
    any5_true_of_lt5 (sachsClassN_lt5 (f v9)) (by rw [e49, e69, e79, hcaps]; rfl)
  have s8 := any5_true_of_lt5 (p := fun c8 => quotAdjN (sachsClassN (f v3).val) c8 && quotAdjN (sachsClassN (f v5).val) c8 && quotAdjN (sachsClassN (f v6).val) c8 && any5 (fun c9 => quotAdjN (sachsClassN (f v4).val) c9 && quotAdjN (sachsClassN (f v6).val) c9 && quotAdjN (sachsClassN (f v7).val) c9 && capsOk10 (sachsClassN (f v0).val) (sachsClassN (f v1).val) (sachsClassN (f v2).val) (sachsClassN (f v3).val) (sachsClassN (f v4).val) (sachsClassN (f v5).val) (sachsClassN (f v6).val) (sachsClassN (f v7).val) c8 c9)) (sachsClassN_lt5 (f v8)) (by rw [e38, e58, e68, s9]; rfl)
  have s7 := any5_true_of_lt5 (p := fun c7 => quotAdjN (sachsClassN (f v2).val) c7 && quotAdjN (sachsClassN (f v5).val) c7 && any5 (fun c8 => quotAdjN (sachsClassN (f v3).val) c8 && quotAdjN (sachsClassN (f v5).val) c8 && quotAdjN (sachsClassN (f v6).val) c8 && any5 (fun c9 => quotAdjN (sachsClassN (f v4).val) c9 && quotAdjN (sachsClassN (f v6).val) c9 && quotAdjN c7 c9 && capsOk10 (sachsClassN (f v0).val) (sachsClassN (f v1).val) (sachsClassN (f v2).val) (sachsClassN (f v3).val) (sachsClassN (f v4).val) (sachsClassN (f v5).val) (sachsClassN (f v6).val) c7 c8 c9))) (sachsClassN_lt5 (f v7)) (by rw [e27, e57, s8]; rfl)
  have s6 := any5_true_of_lt5 (p := fun c6 => quotAdjN (sachsClassN (f v1).val) c6 && any5 (fun c7 => quotAdjN (sachsClassN (f v2).val) c7 && quotAdjN (sachsClassN (f v5).val) c7 && any5 (fun c8 => quotAdjN (sachsClassN (f v3).val) c8 && quotAdjN (sachsClassN (f v5).val) c8 && quotAdjN c6 c8 && any5 (fun c9 => quotAdjN (sachsClassN (f v4).val) c9 && quotAdjN c6 c9 && quotAdjN c7 c9 && capsOk10 (sachsClassN (f v0).val) (sachsClassN (f v1).val) (sachsClassN (f v2).val) (sachsClassN (f v3).val) (sachsClassN (f v4).val) (sachsClassN (f v5).val) c6 c7 c8 c9)))) (sachsClassN_lt5 (f v6)) (by rw [e16, s7]; rfl)
  have s5 := any5_true_of_lt5 (p := fun c5 => quotAdjN (sachsClassN (f v0).val) c5 && any5 (fun c6 => quotAdjN (sachsClassN (f v1).val) c6 && any5 (fun c7 => quotAdjN (sachsClassN (f v2).val) c7 && quotAdjN c5 c7 && any5 (fun c8 => quotAdjN (sachsClassN (f v3).val) c8 && quotAdjN c5 c8 && quotAdjN c6 c8 && any5 (fun c9 => quotAdjN (sachsClassN (f v4).val) c9 && quotAdjN c6 c9 && quotAdjN c7 c9 && capsOk10 (sachsClassN (f v0).val) (sachsClassN (f v1).val) (sachsClassN (f v2).val) (sachsClassN (f v3).val) (sachsClassN (f v4).val) c5 c6 c7 c8 c9))))) (sachsClassN_lt5 (f v5)) (by rw [e05, s6]; rfl)
  have s4 := any5_true_of_lt5 (p := fun c4 => quotAdjN (sachsClassN (f v3).val) c4 && quotAdjN c4 (sachsClassN (f v0).val) && any5 (fun c5 => quotAdjN (sachsClassN (f v0).val) c5 && any5 (fun c6 => quotAdjN (sachsClassN (f v1).val) c6 && any5 (fun c7 => quotAdjN (sachsClassN (f v2).val) c7 && quotAdjN c5 c7 && any5 (fun c8 => quotAdjN (sachsClassN (f v3).val) c8 && quotAdjN c5 c8 && quotAdjN c6 c8 && any5 (fun c9 => quotAdjN c4 c9 && quotAdjN c6 c9 && quotAdjN c7 c9 && capsOk10 (sachsClassN (f v0).val) (sachsClassN (f v1).val) (sachsClassN (f v2).val) (sachsClassN (f v3).val) c4 c5 c6 c7 c8 c9)))))) (sachsClassN_lt5 (f v4)) (by rw [e34, e40, s5]; rfl)
  have s3 := any5_true_of_lt5 (p := fun c3 => quotAdjN (sachsClassN (f v2).val) c3 && any5 (fun c4 => quotAdjN c3 c4 && quotAdjN c4 (sachsClassN (f v0).val) && any5 (fun c5 => quotAdjN (sachsClassN (f v0).val) c5 && any5 (fun c6 => quotAdjN (sachsClassN (f v1).val) c6 && any5 (fun c7 => quotAdjN (sachsClassN (f v2).val) c7 && quotAdjN c5 c7 && any5 (fun c8 => quotAdjN c3 c8 && quotAdjN c5 c8 && quotAdjN c6 c8 && any5 (fun c9 => quotAdjN c4 c9 && quotAdjN c6 c9 && quotAdjN c7 c9 && capsOk10 (sachsClassN (f v0).val) (sachsClassN (f v1).val) (sachsClassN (f v2).val) c3 c4 c5 c6 c7 c8 c9))))))) (sachsClassN_lt5 (f v3)) (by rw [e23, s4]; rfl)
  have s2 := any5_true_of_lt5 (p := fun c2 => quotAdjN (sachsClassN (f v1).val) c2 && any5 (fun c3 => quotAdjN c2 c3 && any5 (fun c4 => quotAdjN c3 c4 && quotAdjN c4 (sachsClassN (f v0).val) && any5 (fun c5 => quotAdjN (sachsClassN (f v0).val) c5 && any5 (fun c6 => quotAdjN (sachsClassN (f v1).val) c6 && any5 (fun c7 => quotAdjN c2 c7 && quotAdjN c5 c7 && any5 (fun c8 => quotAdjN c3 c8 && quotAdjN c5 c8 && quotAdjN c6 c8 && any5 (fun c9 => quotAdjN c4 c9 && quotAdjN c6 c9 && quotAdjN c7 c9 && capsOk10 (sachsClassN (f v0).val) (sachsClassN (f v1).val) c2 c3 c4 c5 c6 c7 c8 c9)))))))) (sachsClassN_lt5 (f v2)) (by rw [e12, s3]; rfl)
  have s1 := any5_true_of_lt5 (p := fun c1 => quotAdjN (sachsClassN (f v0).val) c1 && any5 (fun c2 => quotAdjN c1 c2 && any5 (fun c3 => quotAdjN c2 c3 && any5 (fun c4 => quotAdjN c3 c4 && quotAdjN c4 (sachsClassN (f v0).val) && any5 (fun c5 => quotAdjN (sachsClassN (f v0).val) c5 && any5 (fun c6 => quotAdjN c1 c6 && any5 (fun c7 => quotAdjN c2 c7 && quotAdjN c5 c7 && any5 (fun c8 => quotAdjN c3 c8 && quotAdjN c5 c8 && quotAdjN c6 c8 && any5 (fun c9 => quotAdjN c4 c9 && quotAdjN c6 c9 && quotAdjN c7 c9 && capsOk10 (sachsClassN (f v0).val) c1 c2 c3 c4 c5 c6 c7 c8 c9))))))))) (sachsClassN_lt5 (f v1)) (by rw [e01, s2]; rfl)
  have s0 : anyValid10 = true := any5_true_of_lt5 (sachsClassN_lt5 (f v0)) s1
  rw [anyValid10_eq_false] at s0
  nomatch s0

theorem sachs21_comp_petersen_free :
    ∀ (f : Fin 10 → Fin 21), IsInj f → ¬ IsGraphHom PetersenAdj Sachs21CompAdj f := by
  intro f hinj hhom
  let g : Fin 10 → Fin 21 := fun i => sachsPhi (f i)
  have hginj : IsInj g := by
    intro u v heq
    have h1 : sachsPhiInv (sachsPhi (f u)) = sachsPhiInv (sachsPhi (f v)) := congrArg sachsPhiInv heq
    rw [sachsPhi_left_inv (f u), sachsPhi_left_inv (f v)] at h1
    exact hinj u v h1
  have hghom : IsGraphHom PetersenAdj Sachs21Adj g := by
    intro u v hadj
    have hc : Sachs21CompAdj (f u) (f v) = true := hhom u v hadj
    unfold Sachs21CompAdj at hc
    cases hne_b : ((f u).val != (f v).val) with
    | false => rw [hne_b, Bool.false_and] at hc; nomatch hc
    | true =>
      rw [hne_b, Bool.true_and] at hc
      have hne : f u ≠ f v := by
        intro heq
        rw [heq] at hne_b
        unfold bne at hne_b
        rw [BEq.refl (f v).val] at hne_b
        nomatch hne_b
      show Sachs21Adj (sachsPhi (f u)) (sachsPhi (f v)) = true
      rw [sachs21_self_complementary (f u) (f v) hne]
      exact hc
  exact sachs21_petersen_free g hginj hghom

theorem mccarthy_ramsey_petersen_ge_22 :
    (∀ u v : Fin 21, u ≠ v → (Sachs21Adj u v = true ∨ Sachs21CompAdj u v = true)) ∧
    (∀ f : Fin 10 → Fin 21, IsInj f → ¬ IsGraphHom PetersenAdj Sachs21Adj f) ∧
    (∀ f : Fin 10 → Fin 21, IsInj f → ¬ IsGraphHom PetersenAdj Sachs21CompAdj f) := by
  refine ⟨?_, sachs21_petersen_free, sachs21_comp_petersen_free⟩
  decide

def embP5In25 (i : Fin 10) : Fin 25 :=
  match i.val with
  | 0 => ⟨2, by decide⟩ | 1 => ⟨0, by decide⟩ | 2 => ⟨3, by decide⟩ | 3 => ⟨7, by decide⟩
  | 4 => ⟨4, by decide⟩ | 5 => ⟨8, by decide⟩ | 6 => ⟨11, by decide⟩ | 7 => ⟨15, by decide⟩
  | 8 => ⟨19, by decide⟩ | _ => ⟨23, by decide⟩

def embGP11In25 (i : Fin 22) : Fin 25 :=
  match i.val with
  | 0 => ⟨2, by decide⟩ | 1 => ⟨0, by decide⟩ | 2 => ⟨3, by decide⟩ | 3 => ⟨7, by decide⟩
  | 4 => ⟨11, by decide⟩ | 5 => ⟨24, by decide⟩ | 6 => ⟨1, by decide⟩ | 7 => ⟨6, by decide⟩
  | 8 => ⟨5, by decide⟩ | 9 => ⟨9, by decide⟩ | 10 => ⟨13, by decide⟩ | 11 => ⟨4, by decide⟩
  | 12 => ⟨10, by decide⟩ | 13 => ⟨15, by decide⟩ | 14 => ⟨8, by decide⟩ | 15 => ⟨12, by decide⟩
  | 16 => ⟨19, by decide⟩ | 17 => ⟨14, by decide⟩ | 18 => ⟨16, by decide⟩ | 19 => ⟨17, by decide⟩
  | 20 => ⟨18, by decide⟩ | _ => ⟨21, by decide⟩

def embGP9In37 (i : Fin 18) : Fin 37 :=
  match i.val with
  | 0 => ⟨0, by decide⟩ | 1 => ⟨3, by decide⟩ | 2 => ⟨36, by decide⟩ | 3 => ⟨7, by decide⟩
  | 4 => ⟨4, by decide⟩ | 5 => ⟨11, by decide⟩ | 6 => ⟨15, by decide⟩ | 7 => ⟨19, by decide⟩
  | 8 => ⟨23, by decide⟩ | 9 => ⟨2, by decide⟩ | 10 => ⟨27, by decide⟩ | 11 => ⟨1, by decide⟩
  | 12 => ⟨8, by decide⟩ | 13 => ⟨6, by decide⟩ | 14 => ⟨31, by decide⟩ | 15 => ⟨12, by decide⟩
  | 16 => ⟨16, by decide⟩ | _ => ⟨35, by decide⟩

theorem sachs25_contains_petersen :
    IsInj embP5In25 ∧ IsGraphHom PetersenAdj Sachs25Adj embP5In25 := by
  unfold IsInj IsGraphHom; decide

theorem sachs25_contains_gp11_2 :
    IsInj embGP11In25 ∧ IsGraphHom GP11Adj Sachs25Adj embGP11In25 := by
  unfold IsInj IsGraphHom; decide

theorem sachs37_contains_gp9_2 :
    IsInj embGP9In37 ∧ IsGraphHom GP9Adj Sachs37Adj embGP9In37 := by
  unfold IsInj IsGraphHom; decide

#print axioms sachs21_self_complementary
#print axioms nodup_sub_len_le
#print axioms injective_sachs_fiber_bound
#print axioms anyValid10_eq_false
#print axioms sachs21_petersen_free
#print axioms sachs21_comp_petersen_free
#print axioms mccarthy_ramsey_petersen_ge_22
#print axioms sachs25_contains_petersen
#print axioms sachs25_contains_gp11_2
#print axioms sachs37_contains_gp9_2

end Konu12PetersenRamseySachs21
