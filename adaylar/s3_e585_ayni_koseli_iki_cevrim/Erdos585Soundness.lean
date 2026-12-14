set_option warningAsError true

namespace Erdos585Soundness

/-- Basit yonsuz cizge yapisi (kendi kendine kenar yok, simetrik). -/
structure SimpleGraph (V : Type u) where
  adj : V → V → Bool
  symm : ∀ u v, adj u v = true → adj v u = true
  loopless : ∀ v, adj v v = false

/-- Alt cizge iliskisi: H'nin her kenari G'de de bulunur. -/
def IsSubgraph {V : Type u} (H G : SimpleGraph V) : Prop :=
  ∀ u v, H.adj u v = true → G.adj u v = true

/-- Bir 4-duzenli alt cizgede her secili kenar, sol ucunun secili olmasini gerektirir
    (x_e <= y_u MILP kesisinin esdegerligi). -/
theorem milp_edge_le_vertex_left {V : Type u} (H : SimpleGraph V) (S : V → Prop)
    (hsub : ∀ u v, H.adj u v = true → S u ∧ S v) {u v : V}
    (h : H.adj u v = true) : S u :=
  (hsub u v h).1

/-- Bir 4-duzenli alt cizgede her secili kenar, sag ucunun secili olmasini gerektirir
    (x_e <= y_v MILP kesisinin esdegerligi). -/
theorem milp_edge_le_vertex_right {V : Type u} (H : SimpleGraph V) (S : V → Prop)
    (hsub : ∀ u v, H.adj u v = true → S u ∧ S v) {u v : V}
    (h : H.adj u v = true) : S v :=
  (hsub u v h).2

/-- Yardimci: filtreleme altinda listede kosulu saglamayan bir oge varsa uzunluk kesin azalir. -/
private theorem length_filter_lt_of_mem_false {α : Type u} (p : α → Bool) :
    ∀ (l : List α) {x : α}, x ∈ l → p x = false → (l.filter p).length < l.length
  | [], _, hx, _ => nomatch hx
  | a :: as, x, hx, hpx => by
    cases hx with
    | head =>
      simp [List.filter, hpx]
      exact Nat.lt_succ_of_le (List.length_filter_le p as)
    | tail _ hmem =>
      have ih := length_filter_lt_of_mem_false p as hmem hpx
      cases hpa : p a with
      | false =>
        simp [List.filter, hpa]
        exact Nat.lt_trans ih (Nat.lt_succ_self _)
      | true =>
        simp [List.filter, hpa]
        exact ⟨x, hmem, hpx⟩

/-- Yardimci: noktasal olarak daha dar bir filtreleme uzunlugu artirmaz. -/
private theorem length_filter_le_of_imp {α : Type u} (p q : α → Bool)
    (himp : ∀ x, p x = true → q x = true) :
    ∀ (l : List α), (l.filter p).length ≤ (l.filter q).length
  | [] => Nat.le_refl 0
  | a :: as => by
    have ih := length_filter_le_of_imp p q himp as
    cases hpa : p a with
    | false =>
      cases hqa : q a with
      | false => simp [List.filter, hpa, hqa]; exact ih
      | true => simp [List.filter, hpa, hqa]; exact Nat.le_succ_of_le ih
    | true =>
      have hqa : q a = true := himp a hpa
      simp [List.filter, hpa, hqa]
      exact ih

/-- Bos olmayan basit 4-duzenli bir alt cizgenin en az 5 kosesi vardir
    (sum y_v >= 5 MILP kesisinin esdegerligi). -/
theorem milp_min_order_five {V : Type u} (H : SimpleGraph V) (S : List V)
    (hne : ∃ v, v ∈ S)
    (h4 : ∀ v, v ∈ S → (S.filter (H.adj v)).length = 4) :
    5 ≤ S.length := by
  rcases hne with ⟨v, hv⟩
  have hlt : (S.filter (H.adj v)).length < S.length :=
    length_filter_lt_of_mem_false (H.adj v) S hv (H.loopless v)
  have hdeg := h4 v hv
  omega

/-- Cevre cizgesinde derecesi <= 3 olan bir kose, S = U.filter inS ile secilen
    hicbir 4-duzenli alt cizgede yer alamaz (4-cekirdek indirgemesinin dogrulugu). -/
theorem deg_le_three_not_in_4reg {V : Type u} (G H : SimpleGraph V)
    (hle : IsSubgraph H G) (U : List V) (inS : V → Bool) (v : V)
    (hdegG : (U.filter (G.adj v)).length ≤ 3)
    (h4 : ∀ u, u ∈ U.filter inS → ((U.filter inS).filter (H.adj u)).length = 4) :
    v ∉ U.filter inS := by
  intro hv
  have hfilter : ((U.filter inS).filter (H.adj v)) = U.filter (fun w => H.adj v w && inS w) :=
    List.filter_filter
  have hle_len :
      (U.filter (fun w => H.adj v w && inS w)).length ≤ (U.filter (G.adj v)).length :=
    length_filter_le_of_imp (fun w => H.adj v w && inS w) (G.adj v) (fun w hw => by
      cases h1 : H.adj v w <;> cases h2 : inS w <;> simp [h1, h2] at hw
      exact hle v w h1) U
  have hv4 := h4 v hv
  rw [hfilter] at hv4
  omega

end Erdos585Soundness

#print axioms Erdos585Soundness.milp_edge_le_vertex_left
#print axioms Erdos585Soundness.milp_edge_le_vertex_right
#print axioms Erdos585Soundness.milp_min_order_five
#print axioms Erdos585Soundness.deg_le_three_not_in_4reg
