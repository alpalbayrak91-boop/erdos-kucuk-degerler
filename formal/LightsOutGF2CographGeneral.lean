/-!
# GF(2) Lights-Out Operatoru (M = A + I) Icin Genel Lean 4.36.0 Teoremleri

## Ne Kanitlandi?
Bu dosya, sifir Mathlib bagimliligi (yalnizca `Init`) ile, her `n : Nat` ve her
`Adj : Fin n -> Fin n -> Bool` sonlu basit cizgesi uzerinde GF(2) Lights-Out
kapali komsuluk operatoru `closedNeigh Adj u v := (u == v) || Adj u v` ve
cekirdek kosulu `InLightsOutKer Adj x` icin asagidaki EVRENSEL (sonlu `decide`
veya `native_decide` kullanmayan, `sorry` icermeyen) teoremleri kanitlar:

1. **True-Twin Nullity Theorem (`true_twin_in_kernel`)**:
   Simetrik bir `Adj` cizgesinde `u != v` iken her `w : Fin n` icin
   `closedNeigh Adj u w = closedNeigh Adj v w` saglaniyorsa, iki-nokta indikator
   vektoru `fun w => (w == u) || (w == v)` GF(2) cekirdegindedir.
2. **Isolated Vertex Invariance (`isolated_vertex_invariance` ve `isolated_vertex_iff`)**:
   Bir `Adj` cizgesine izole bir tepe noktasi (`Fin.last n`) eklendiginde
   (`addIsolated Adj`), cekirdekteki her `x` vektoru izole tepede mutlaka
   `x (Fin.last n) = false` degerini alir ve eski tepe noktalarina kisitlamasi
   `fun j => x j.castSucc` eski cizgenin cekirdegindedir.
3. **Disjoint Union Kernel Decomposition (`disjoint_union_kernel_iff`)**:
   Iki cizgenin (`Adj1` uzerinde `Fin n` ve `Adj2` uzerinde `Fin m`) ayrik
   birlesiminde (`disjointUnion Adj1 Adj2`), bir vektorun cekirdekte olmasi,
   sol ve sag bilesenlere kisitlamalarinin ayri ayri cekirdekte olmasina denktir.
4. **Zero Vector Always in Kernel (`zero_in_kernel`)**:
   Sifir vektoru `fun _ => false`, her `n : Nat` ve her `Adj` icin cekirdektedir.

## Ne Kanitlanmadi?
- Keyfi cizgeler icin `ker(M)` boyutunun (nullity) veya join (`1`-dugumu)
  gecisinin tam bir Mathlib `LinearMap.ker` / `ZMod 2` formalizasyonu bu dosyada
  yer almamaktadir (cotree join gecisi Python'da iki bagimsiz yontemle dogrulandi).
- Sutner teoremi (`1 in im(A + I)`) bu dosyada kanitlanmadi.
- Sonsuz cizgeler kapsanmamistir.
-/

namespace LightsOutGF2

structure IsSimpleGraph {V : Type} (Adj : V -> V -> Bool) : Prop where
  symm : ∀ u v, Adj u v = Adj v u
  loopless : ∀ u, Adj u u = false

def closedNeigh {V : Type} [BEq V] (Adj : V -> V -> Bool) (u v : V) : Bool :=
  (u == v) || Adj u v

def rowXorSum {n : Nat} (Adj : Fin n -> Fin n -> Bool) (x : Fin n -> Bool) (i : Fin n) : Bool :=
  ((List.finRange n).map (fun j => closedNeigh Adj i j && x j)).foldl xor false

def InLightsOutKer {n : Nat} (Adj : Fin n -> Fin n -> Bool) (x : Fin n -> Bool) : Prop :=
  ∀ i : Fin n, rowXorSum Adj x i = false

private theorem bool_xor_false (a : Bool) : xor a false = a := by
  cases a <;> rfl

private theorem bool_false_xor (a : Bool) : xor false a = a := by
  cases a <;> rfl

private theorem bool_xor_self (a : Bool) : xor a a = false := by
  cases a <;> rfl

private theorem bool_xor_comm (a b : Bool) : xor a b = xor b a := by
  cases a <;> cases b <;> rfl

private theorem bool_xor_assoc (a b c : Bool) : xor (xor a b) c = xor a (xor b c) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem bool_and_xor_right (a b c : Bool) :
    (a && xor b c) = xor (a && b) (a && c) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem foldl_xor_init (l : List Bool) (b : Bool) :
    l.foldl xor b = xor b (l.foldl xor false) := by
  induction l generalizing b with
  | nil => simp
  | cons a t ih =>
      simp only [List.foldl_cons]
      rw [ih (xor b a), ih (xor false a), bool_false_xor, bool_xor_assoc]

private theorem foldl_xor_cons (a : Bool) (l : List Bool) :
    (a :: l).foldl xor false = xor a (l.foldl xor false) := by
  simp only [List.foldl_cons, bool_false_xor]
  exact foldl_xor_init l a

private theorem foldl_xor_append (l1 l2 : List Bool) :
    (l1 ++ l2).foldl xor false = xor (l1.foldl xor false) (l2.foldl xor false) := by
  induction l1 with
  | nil => simp
  | cons a t ih =>
      simp only [List.cons_append, foldl_xor_cons, ih, bool_xor_assoc]

private theorem foldl_xor_map_false {α : Type} (l : List α) (f : α -> Bool)
    (h : ∀ x, x ∈ l -> f x = false) :
    (l.map f).foldl xor false = false := by
  induction l with
  | nil => rfl
  | cons a t ih =>
      simp only [List.map_cons, foldl_xor_cons]
      rw [h a List.mem_cons_self, bool_false_xor]
      exact ih (fun x hx => h x (List.mem_cons_of_mem a hx))

private theorem foldl_xor_map_xor {α : Type} (l : List α) (f g : α -> Bool) :
    (l.map (fun x => xor (f x) (g x))).foldl xor false =
      xor ((l.map f).foldl xor false) ((l.map g).foldl xor false) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
      simp only [List.map_cons, foldl_xor_cons, ih]
      rw [bool_xor_assoc, ← bool_xor_assoc (g a), bool_xor_comm (g a),
        bool_xor_assoc, ← bool_xor_assoc]

private theorem foldl_xor_map_single {α : Type} (l : List α)
    (hnd : l.Nodup) (u : α) (hu : u ∈ l) (f : α -> Bool)
    (hzero : ∀ w, w ∈ l -> w ≠ u -> f w = false) :
    (l.map f).foldl xor false = f u := by
  induction l with
  | nil => cases hu
  | cons a t ih =>
      simp only [List.map_cons, foldl_xor_cons]
      have hnd_parts := List.nodup_cons.mp hnd
      have ha_notin : a ∉ t := hnd_parts.1
      have ht_nd : t.Nodup := hnd_parts.2
      cases hu with
      | head =>
          have htail : (t.map f).foldl xor false = false :=
            foldl_xor_map_false t f (fun w hw =>
              hzero w (List.mem_cons_of_mem u hw) (fun hwu => ha_notin (hwu ▸ hw)))
          rw [htail, bool_xor_false]
      | tail _ hu_t =>
          have hne : a ≠ u := fun hau => ha_notin (hau ▸ hu_t)
          rw [hzero a List.mem_cons_self hne, bool_false_xor]
          exact ih ht_nd hu_t (fun w hw hwu => hzero w (List.mem_cons_of_mem a hw) hwu)

private theorem closedNeigh_symm {V : Type} [BEq V] [LawfulBEq V]
    {Adj : V -> V -> Bool} (hSymm : ∀ u v, Adj u v = Adj v u) (u v : V) :
    closedNeigh Adj u v = closedNeigh Adj v u := by
  unfold closedNeigh
  have hbeq : (u == v) = (v == u) := by
    by_cases h : u = v
    · subst h; simp
    · have h1 : (u == v) = false := beq_false_of_ne h
      have h2 : (v == u) = false := beq_false_of_ne (Ne.symm h)
      rw [h1, h2]
  rw [hbeq, hSymm u v]

private theorem finRange_succ_eq_append (n : Nat) :
    List.finRange (n + 1) = (List.finRange n).map Fin.castSucc ++ [Fin.last n] := by
  exact List.finRange_succ_last

private theorem finRange_add_eq_append (n m : Nat) :
    List.finRange (n + m) =
      (List.finRange n).map (Fin.castAdd m) ++ (List.finRange m).map (Fin.natAdd n) := by
  induction m with
  | zero =>
      simp only [Nat.add_zero, List.finRange_zero, List.map_nil, List.append_nil]
      have hcast : (Fin.castAdd 0 : Fin n -> Fin n) = id := by
        funext i; apply Fin.ext; rfl
      rw [hcast, List.map_id]
  | succ m ih =>
      have hstep : List.finRange (n + (m + 1)) =
          (List.finRange (n + m)).map Fin.castSucc ++ [Fin.last (n + m)] :=
        finRange_succ_eq_append (n + m)
      rw [hstep, ih, List.map_append, List.map_map, List.map_map,
        finRange_succ_eq_append m, List.map_append, List.map_map,
        List.map_singleton, List.append_assoc]
      have hL : (Fin.castSucc ∘ Fin.castAdd m : Fin n -> Fin (n + (m + 1))) =
          Fin.castAdd (m + 1) := by
        funext i; apply Fin.ext; rfl
      have hR : (Fin.castSucc ∘ Fin.natAdd n : Fin m -> Fin (n + (m + 1))) =
          (Fin.natAdd n ∘ Fin.castSucc) := by
        funext j; apply Fin.ext; rfl
      have hLast : Fin.last (n + m) = Fin.natAdd n (Fin.last m) := by
        apply Fin.ext; rfl
      rw [hL, hR, hLast]

theorem zero_in_kernel {n : Nat} (Adj : Fin n -> Fin n -> Bool) :
    InLightsOutKer Adj (fun _ => false) := by
  intro i
  unfold rowXorSum
  exact foldl_xor_map_false (List.finRange n)
    (fun j => closedNeigh Adj i j && false)
    (fun j _ => by simp)

theorem true_twin_in_kernel {n : Nat} (Adj : Fin n -> Fin n -> Bool)
    (hSymm : ∀ a b, Adj a b = Adj b a)
    (u v : Fin n) (huv : (u != v) = true)
    (htwin : ∀ w : Fin n, closedNeigh Adj u w = closedNeigh Adj v w) :
    InLightsOutKer Adj (fun w => (w == u) || (w == v)) := by
  have hne : u ≠ v := by
    intro h; subst h; simp at huv
  intro i
  unfold rowXorSum
  have hpointwise :
      (fun j => closedNeigh Adj i j && ((j == u) || (j == v))) =
      (fun j => xor (closedNeigh Adj i j && (j == u)) (closedNeigh Adj i j && (j == v))) := by
    funext j
    have hor_xor : ((j == u) || (j == v)) = xor (j == u) (j == v) := by
      by_cases hju : j = u
      · subst hju
        have hjv : (j == v) = false := beq_false_of_ne hne
        simp [hjv]
      · have hju_f : (j == u) = false := beq_false_of_ne hju
        cases hjv : (j == v) <;> simp [hju_f]
    rw [hor_xor, bool_and_xor_right]
  rw [hpointwise, foldl_xor_map_xor]
  have hsum_u :
      ((List.finRange n).map (fun j => closedNeigh Adj i j && (j == u))).foldl xor false =
        closedNeigh Adj i u := by
    have h := foldl_xor_map_single (List.finRange n) (List.nodup_finRange n) u
      (List.mem_finRange u) (fun j => closedNeigh Adj i j && (j == u))
      (fun w _ hwu => by
        have hwf : (w == u) = false := beq_false_of_ne hwu
        simp [hwf])
    simpa using h
  have hsum_v :
      ((List.finRange n).map (fun j => closedNeigh Adj i j && (j == v))).foldl xor false =
        closedNeigh Adj i v := by
    have h := foldl_xor_map_single (List.finRange n) (List.nodup_finRange n) v
      (List.mem_finRange v) (fun j => closedNeigh Adj i j && (j == v))
      (fun w _ hwv => by
        have hwf : (w == v) = false := beq_false_of_ne hwv
        simp [hwf])
    simpa using h
  rw [hsum_u, hsum_v]
  have heq : closedNeigh Adj i u = closedNeigh Adj i v := by
    rw [closedNeigh_symm hSymm i u, htwin i, closedNeigh_symm hSymm v i]
  rw [heq, bool_xor_self]

def addIsolated {n : Nat} (Adj : Fin n -> Fin n -> Bool) (u v : Fin (n + 1)) : Bool :=
  if hu : u.val < n then
    if hv : v.val < n then
      Adj ⟨u.val, hu⟩ ⟨v.val, hv⟩
    else false
  else false

theorem addIsolated_isSimple {n : Nat} {Adj : Fin n -> Fin n -> Bool}
    (hG : IsSimpleGraph Adj) : IsSimpleGraph (addIsolated Adj) where
  symm u v := by
    unfold addIsolated
    by_cases hu : u.val < n <;> by_cases hv : v.val < n
    · simp only [hu, hv, dite_true]; exact hG.symm ⟨u.val, hu⟩ ⟨v.val, hv⟩
    · simp [hu, hv]
    · simp [hu, hv]
    · simp [hu, hv]
  loopless u := by
    unfold addIsolated
    by_cases hu : u.val < n
    · simp only [hu, dite_true]; exact hG.loopless ⟨u.val, hu⟩
    · simp [hu]

private theorem addIsolated_castSucc_castSucc {n : Nat} (Adj : Fin n -> Fin n -> Bool)
    (i j : Fin n) :
    closedNeigh (addIsolated Adj) i.castSucc j.castSucc = closedNeigh Adj i j := by
  unfold closedNeigh addIsolated
  have hi : i.castSucc.val < n := i.isLt
  have hj : j.castSucc.val < n := j.isLt
  simp only [hi, hj, dite_true]
  have hbeq : (i.castSucc == j.castSucc) = (i == j) := by
    by_cases h : i = j
    · subst h; simp
    · have h1 : (i.castSucc == j.castSucc) = false :=
        beq_false_of_ne (fun hcs => h (Fin.ext (congrArg (Fin.val : Fin (n + 1) -> Nat) hcs)))
      have h2 : (i == j) = false := beq_false_of_ne h
      rw [h1, h2]
  rw [hbeq]; rfl

private theorem addIsolated_castSucc_last {n : Nat} (Adj : Fin n -> Fin n -> Bool) (i : Fin n) :
    closedNeigh (addIsolated Adj) i.castSucc (Fin.last n) = false := by
  unfold closedNeigh addIsolated
  have hne : i.castSucc ≠ Fin.last n := by
    intro h
    have hv : i.val = n := congrArg (Fin.val : Fin (n + 1) -> Nat) h
    exact Nat.ne_of_lt i.isLt hv
  have hbeq : (i.castSucc == Fin.last n) = false := beq_false_of_ne hne
  simp [hbeq]

private theorem addIsolated_last_eq {n : Nat} (Adj : Fin n -> Fin n -> Bool) (w : Fin (n + 1)) :
    closedNeigh (addIsolated Adj) (Fin.last n) w = (Fin.last n == w) := by
  unfold closedNeigh addIsolated; simp

theorem isolated_vertex_iff {n : Nat} (Adj : Fin n -> Fin n -> Bool)
    (x : Fin (n + 1) -> Bool) :
    InLightsOutKer (addIsolated Adj) x ↔
      x (Fin.last n) = false ∧ InLightsOutKer Adj (fun j => x j.castSucc) := by
  have hlast_row : rowXorSum (addIsolated Adj) x (Fin.last n) = x (Fin.last n) := by
    unfold rowXorSum
    have h := foldl_xor_map_single (List.finRange (n + 1)) (List.nodup_finRange (n + 1))
      (Fin.last n) (List.mem_finRange (Fin.last n))
      (fun j => closedNeigh (addIsolated Adj) (Fin.last n) j && x j)
      (fun w _ hw => by
        rw [addIsolated_last_eq]
        have hbeq : (Fin.last n == w) = false := beq_false_of_ne (Ne.symm hw)
        simp [hbeq])
    rw [h, addIsolated_last_eq]; simp
  have hcast_row : ∀ i : Fin n,
      rowXorSum (addIsolated Adj) x i.castSucc = rowXorSum Adj (fun j => x j.castSucc) i := by
    intro i
    unfold rowXorSum
    rw [finRange_succ_eq_append n, List.map_append, foldl_xor_append, List.map_map,
      List.map_singleton, foldl_xor_cons, List.foldl_nil, bool_xor_false,
      addIsolated_castSucc_last]
    simp only [Bool.false_and, bool_xor_false]
    congr 1
    apply List.map_congr_left
    intro j _
    simp only [Function.comp_apply]
    rw [addIsolated_castSucc_castSucc]
  constructor
  · intro hker
    refine ⟨?_, ?_⟩
    · have h := hker (Fin.last n); rwa [hlast_row] at h
    · intro i; have h := hker i.castSucc; rwa [hcast_row i] at h
  · rintro ⟨hxlast, hker_old⟩ u
    by_cases hu : u.val < n
    · have hu_eq : u = Fin.castSucc ⟨u.val, hu⟩ := Fin.ext rfl
      rw [hu_eq, hcast_row ⟨u.val, hu⟩]; exact hker_old ⟨u.val, hu⟩
    · have hu_eq : u = Fin.last n := by apply Fin.ext; show u.val = n; omega
      rw [hu_eq, hlast_row]; exact hxlast

theorem isolated_vertex_invariance {n : Nat} (Adj : Fin n -> Fin n -> Bool)
    (x : Fin (n + 1) -> Bool)
    (hker : InLightsOutKer (addIsolated Adj) x) :
    x (Fin.last n) = false ∧ InLightsOutKer Adj (fun j => x j.castSucc) :=
  (isolated_vertex_iff Adj x).mp hker

def disjointUnion {n m : Nat}
    (Adj1 : Fin n -> Fin n -> Bool) (Adj2 : Fin m -> Fin m -> Bool)
    (u v : Fin (n + m)) : Bool :=
  if hu : u.val < n then
    if hv : v.val < n then Adj1 ⟨u.val, hu⟩ ⟨v.val, hv⟩ else false
  else
    if hv : v.val < n then false else Adj2 ⟨u.val - n, by omega⟩ ⟨v.val - n, by omega⟩

def restrictLeft {n m : Nat} (x : Fin (n + m) -> Bool) : Fin n -> Bool :=
  fun i => x (Fin.castAdd m i)

def restrictRight {n m : Nat} (x : Fin (n + m) -> Bool) : Fin m -> Bool :=
  fun j => x (Fin.natAdd n j)

theorem disjointUnion_isSimple {n m : Nat}
    {Adj1 : Fin n -> Fin n -> Bool} {Adj2 : Fin m -> Fin m -> Bool}
    (hG1 : IsSimpleGraph Adj1) (hG2 : IsSimpleGraph Adj2) :
    IsSimpleGraph (disjointUnion Adj1 Adj2) where
  symm u v := by
    unfold disjointUnion
    by_cases hu : u.val < n <;> by_cases hv : v.val < n
    · simp only [hu, hv, dite_true]; exact hG1.symm ⟨u.val, hu⟩ ⟨v.val, hv⟩
    · simp [hu, hv]
    · simp [hu, hv]
    · simp only [hu, hv, dite_false]; exact hG2.symm ⟨u.val - n, by omega⟩ ⟨v.val - n, by omega⟩
  loopless u := by
    unfold disjointUnion
    by_cases hu : u.val < n
    · simp only [hu, dite_true]; exact hG1.loopless ⟨u.val, hu⟩
    · simp only [hu, dite_false]; exact hG2.loopless ⟨u.val - n, by omega⟩

private theorem closedNeigh_disjointUnion_ll {n m : Nat}
    (Adj1 : Fin n -> Fin n -> Bool) (Adj2 : Fin m -> Fin m -> Bool)
    (i j : Fin n) :
    closedNeigh (disjointUnion Adj1 Adj2) (Fin.castAdd m i) (Fin.castAdd m j) =
      closedNeigh Adj1 i j := by
  unfold closedNeigh disjointUnion
  have hi : (Fin.castAdd m i).val < n := i.isLt
  have hj : (Fin.castAdd m j).val < n := j.isLt
  simp only [hi, hj, dite_true]
  have hbeq : (Fin.castAdd m i == Fin.castAdd m j) = (i == j) := by
    by_cases h : i = j
    · subst h; simp
    · have h1 : (Fin.castAdd m i == Fin.castAdd m j) = false :=
        beq_false_of_ne (fun hca => h (Fin.ext (congrArg (Fin.val : Fin (n + m) -> Nat) hca)))
      have h2 : (i == j) = false := beq_false_of_ne h
      rw [h1, h2]
  rw [hbeq]; rfl

private theorem closedNeigh_disjointUnion_lr {n m : Nat}
    (Adj1 : Fin n -> Fin n -> Bool) (Adj2 : Fin m -> Fin m -> Bool)
    (i : Fin n) (j : Fin m) :
    closedNeigh (disjointUnion Adj1 Adj2) (Fin.castAdd m i) (Fin.natAdd n j) = false := by
  unfold closedNeigh disjointUnion
  have hi : (Fin.castAdd m i).val < n := i.isLt
  have hj : ¬ (Fin.natAdd n j).val < n := by show ¬ (n + j.val < n); omega
  have hne : Fin.castAdd m i ≠ Fin.natAdd n j := by
    intro h; have hv : i.val = n + j.val := congrArg (Fin.val : Fin (n + m) -> Nat) h; omega
  have hbeq : (Fin.castAdd m i == Fin.natAdd n j) = false := beq_false_of_ne hne
  simp only [hbeq, hi, hj, dite_true, dite_false, Bool.false_or]

private theorem closedNeigh_disjointUnion_rl {n m : Nat}
    (Adj1 : Fin n -> Fin n -> Bool) (Adj2 : Fin m -> Fin m -> Bool)
    (i : Fin m) (j : Fin n) :
    closedNeigh (disjointUnion Adj1 Adj2) (Fin.natAdd n i) (Fin.castAdd m j) = false := by
  unfold closedNeigh disjointUnion
  have hi : ¬ (Fin.natAdd n i).val < n := by show ¬ (n + i.val < n); omega
  have hj : (Fin.castAdd m j).val < n := j.isLt
  have hne : Fin.natAdd n i ≠ Fin.castAdd m j := by
    intro h; have hv : n + i.val = j.val := congrArg (Fin.val : Fin (n + m) -> Nat) h; omega
  have hbeq : (Fin.natAdd n i == Fin.castAdd m j) = false := beq_false_of_ne hne
  simp only [hbeq, hi, hj, dite_true, dite_false, Bool.false_or]

private theorem closedNeigh_disjointUnion_rr {n m : Nat}
    (Adj1 : Fin n -> Fin n -> Bool) (Adj2 : Fin m -> Fin m -> Bool)
    (i j : Fin m) :
    closedNeigh (disjointUnion Adj1 Adj2) (Fin.natAdd n i) (Fin.natAdd n j) =
      closedNeigh Adj2 i j := by
  unfold closedNeigh disjointUnion
  have hi : ¬ (Fin.natAdd n i).val < n := by show ¬ (n + i.val < n); omega
  have hj : ¬ (Fin.natAdd n j).val < n := by show ¬ (n + j.val < n); omega
  simp only [hi, hj, dite_false]
  have hbeq : (Fin.natAdd n i == Fin.natAdd n j) = (i == j) := by
    by_cases h : i = j
    · subst h; simp
    · have h1 : (Fin.natAdd n i == Fin.natAdd n j) = false :=
        beq_false_of_ne (fun hna => h (Fin.ext (by
          have hv : n + i.val = n + j.val := congrArg (Fin.val : Fin (n + m) -> Nat) hna
          omega)))
      have h2 : (i == j) = false := beq_false_of_ne h
      rw [h1, h2]
  have hi_sub : (⟨(Fin.natAdd n i).val - n, by omega⟩ : Fin m) = i := by
    apply Fin.ext; show n + i.val - n = i.val; omega
  have hj_sub : (⟨(Fin.natAdd n j).val - n, by omega⟩ : Fin m) = j := by
    apply Fin.ext; show n + j.val - n = j.val; omega
  rw [hbeq, hi_sub, hj_sub]

theorem disjoint_union_kernel_iff {n m : Nat}
    (Adj1 : Fin n -> Fin n -> Bool) (Adj2 : Fin m -> Fin m -> Bool)
    (x : Fin (n + m) -> Bool) :
    InLightsOutKer (disjointUnion Adj1 Adj2) x ↔
      InLightsOutKer Adj1 (restrictLeft x) ∧ InLightsOutKer Adj2 (restrictRight x) := by
  have hleft_row : ∀ i : Fin n,
      rowXorSum (disjointUnion Adj1 Adj2) x (Fin.castAdd m i) =
        rowXorSum Adj1 (restrictLeft x) i := by
    intro i
    unfold rowXorSum restrictLeft
    rw [finRange_add_eq_append n m, List.map_append, foldl_xor_append,
      List.map_map, List.map_map]
    have hright_zero :
        ((List.finRange m).map
          ((fun j => closedNeigh (disjointUnion Adj1 Adj2) (Fin.castAdd m i) j && x j) ∘
            Fin.natAdd n)).foldl xor false = false :=
      foldl_xor_map_false (List.finRange m) _ (fun j _ => by
        simp only [Function.comp_apply]; rw [closedNeigh_disjointUnion_lr]; rfl)
    rw [hright_zero, bool_xor_false]
    congr 1
    apply List.map_congr_left
    intro j _
    simp only [Function.comp_apply]; rw [closedNeigh_disjointUnion_ll]
  have hright_row : ∀ i : Fin m,
      rowXorSum (disjointUnion Adj1 Adj2) x (Fin.natAdd n i) =
        rowXorSum Adj2 (restrictRight x) i := by
    intro i
    unfold rowXorSum restrictRight
    rw [finRange_add_eq_append n m, List.map_append, foldl_xor_append,
      List.map_map, List.map_map]
    have hleft_zero :
        ((List.finRange n).map
          ((fun j => closedNeigh (disjointUnion Adj1 Adj2) (Fin.natAdd n i) j && x j) ∘
            Fin.castAdd m)).foldl xor false = false :=
      foldl_xor_map_false (List.finRange n) _ (fun j _ => by
        simp only [Function.comp_apply]; rw [closedNeigh_disjointUnion_rl]; rfl)
    rw [hleft_zero, bool_false_xor]
    congr 1
    apply List.map_congr_left
    intro j _
    simp only [Function.comp_apply]; rw [closedNeigh_disjointUnion_rr]
  constructor
  · intro hker
    refine ⟨?_, ?_⟩
    · intro i; have h := hker (Fin.castAdd m i); rwa [hleft_row i] at h
    · intro j; have h := hker (Fin.natAdd n j); rwa [hright_row j] at h
  · rintro ⟨hker1, hker2⟩ u
    by_cases hu : u.val < n
    · have hu_eq : u = Fin.castAdd m ⟨u.val, hu⟩ := Fin.ext rfl
      rw [hu_eq, hleft_row ⟨u.val, hu⟩]; exact hker1 ⟨u.val, hu⟩
    · have hu_eq : u = Fin.natAdd n ⟨u.val - n, by omega⟩ := by
        apply Fin.ext; show u.val = n + (u.val - n); omega
      rw [hu_eq, hright_row ⟨u.val - n, by omega⟩]; exact hker2 ⟨u.val - n, by omega⟩

end LightsOutGF2

#print axioms LightsOutGF2.true_twin_in_kernel
#print axioms LightsOutGF2.isolated_vertex_invariance
#print axioms LightsOutGF2.isolated_vertex_iff
#print axioms LightsOutGF2.disjoint_union_kernel_iff
#print axioms LightsOutGF2.zero_in_kernel
