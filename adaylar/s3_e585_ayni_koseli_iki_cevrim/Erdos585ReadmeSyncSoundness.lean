set_option warningAsError true

namespace Erdos585ReadmeSync

/-- Sonlu basit çizge (n köşeli, yönsüz, ilmek-siz). -/
structure FinGraph (n : Nat) where
  adj : Fin n → Fin n → Bool
  symm : ∀ u v, adj u v = adj v u
  loopless : ∀ u, adj u u = false

/-- 0..n-1 arası tüm Fin n elemanlarının tekrarsız listesi. -/
def finList : (n : Nat) → List (Fin n)
  | 0 => []
  | n + 1 => (finList n).map Fin.castSucc ++ [Fin.last n]

theorem countP_le_of_imp {α : Type} (l : List α) (p q : α → Bool)
    (h : ∀ x, p x = true → q x = true) : l.countP p ≤ l.countP q := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a t ih =>
    simp only [List.countP_cons]
    cases hp : p a
    · cases hq : q a
      · exact ih
      · exact Nat.le_trans ih (Nat.le_succ _)
    · have hq : q a = true := h a hp
      rw [hq]
      exact Nat.succ_le_succ ih

theorem countP_congr {α : Type} (l : List α) (p q : α → Bool)
    (h : ∀ x, p x = q x) : l.countP p = l.countP q := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.countP_cons, h a, ih]

theorem countP_append {α : Type} (l₁ l₂ : List α) (p : α → Bool) :
    (l₁ ++ l₂).countP p = l₁.countP p + l₂.countP p := by
  induction l₁ with
  | nil => simp
  | cons a t ih =>
    simp only [List.cons_append, List.countP_cons, ih]
    cases p a <;> simp [Nat.add_assoc, Nat.add_comm]

theorem countP_map {α β : Type} (l : List α) (f : α → β) (p : β → Bool) :
    (l.map f).countP p = l.countP (fun x => p (f x)) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, List.countP_cons, ih]

/-- v köşesinin S kümesi içindeki komşu sayısı. -/
def degIn {n : Nat} (G : FinGraph n) (S : Fin n → Bool) (v : Fin n) : Nat :=
  (finList n).countP (fun u => S u && G.adj v u)

/-- v köşesinin çizgenin tamamındaki derecesi. -/
def degFull {n : Nat} (G : FinGraph n) (v : Fin n) : Nat :=
  (finList n).countP (fun u => G.adj v u)

/-- Bir FinGraph'ta 4-düzenli boş olmayan altçizge tanığı. -/
structure FourRegWitness {n : Nat} (G : FinGraph n) where
  S : Fin n → Bool
  H : FinGraph n
  nonempty : ∃ v, S v = true
  sub : ∀ u v, H.adj u v = true → G.adj u v = true
  deg4 : ∀ v, S v = true → degIn H S v = 4

/-- Erdős 585 özelliği: 4-düzenli altçizge içermeme. -/
def NoFourRegSub {n : Nat} (G : FinGraph n) : Prop :=
  ¬ Nonempty (FourRegWitness G)

/-- Teorem 1: Kenar altçizgesi monotonluğu (G₁ ⊆ G₂ ve G₂ 4-reg-free ise G₁ de 4-reg-free). -/
theorem subgraph_monotone_no4reg {n : Nat} (G₁ G₂ : FinGraph n)
    (hsub : ∀ u v, G₁.adj u v = true → G₂.adj u v = true)
    (hfree : NoFourRegSub G₂) : NoFourRegSub G₁ := by
  intro ⟨W⟩
  exact hfree ⟨{
    S := W.S
    H := W.H
    nonempty := W.nonempty
    sub := fun u v huv => hsub u v (W.sub u v huv)
    deg4 := W.deg4
  }⟩

/-- Yardımcı lemma: altçizgedeki S-içi derece, ana çizgedeki tam dereceden küçük-eşittir. -/
theorem degIn_le_degFull {n : Nat} (G : FinGraph n) (W : FourRegWitness G) (v : Fin n) :
    degIn W.H W.S v ≤ degFull G v := by
  apply countP_le_of_imp
  intro u hu
  cases hSu : W.S u <;> cases hHu : W.H.adj v u
  · simp [hSu, hHu] at hu
  · simp [hSu, hHu] at hu
  · simp [hSu, hHu] at hu
  · exact W.sub v u hHu

/-- Teorem 2: Tam derecesi <= 3 olan bir köşe hiçbir 4-düzenli altçizgede yer alamaz. -/
theorem low_deg_vertex_not_in_4reg {n : Nat} (G : FinGraph n) (W : FourRegWitness G)
    (v : Fin n) (hdeg : degFull G v ≤ 3) : W.S v = false := by
  cases hSv : W.S v with
  | false => rfl
  | true =>
    have h4 : degIn W.H W.S v = 4 := W.deg4 v hSv
    have hle : degIn W.H W.S v ≤ degFull G v := degIn_le_degFull G W v
    omega

/-- Bir çizgeye yeni bir son köşe (Fin.last n) ekleyip nbrs komşularına bağlama. -/
def extendGraph {n : Nat} (G : FinGraph n) (nbrs : Fin n → Bool) : FinGraph (n + 1) where
  adj u v :=
    if hu : u.val < n then
      if hv : v.val < n then G.adj ⟨u.val, hu⟩ ⟨v.val, hv⟩
      else nbrs ⟨u.val, hu⟩
    else
      if hv : v.val < n then nbrs ⟨v.val, hv⟩
      else false
  symm u v := by
    by_cases hu : u.val < n <;> by_cases hv : v.val < n
    · simp [hu, hv, G.symm]
    · simp [hu, hv]
    · simp [hu, hv]
    · simp [hu, hv]
  loopless u := by
    by_cases hu : u.val < n
    · simp [hu, G.loopless]
    · simp [hu]

theorem degFull_extend_last {n : Nat} (G : FinGraph n) (nbrs : Fin n → Bool) :
    degFull (extendGraph G nbrs) (Fin.last n) = (finList n).countP nbrs := by
  unfold degFull
  simp only [finList, countP_append, countP_map, List.countP_cons, List.countP_nil]
  have hlast : (extendGraph G nbrs).adj (Fin.last n) (Fin.last n) = false :=
    (extendGraph G nbrs).loopless (Fin.last n)
  have hzero : (0 + if false = true then 1 else 0) = 0 := rfl
  rw [hlast, hzero, Nat.add_zero]
  apply countP_congr
  intro x
  dsimp only [extendGraph]
  have hnot : ¬ (Fin.last n).val < n := by simp [Fin.val_last]
  have hlt : (Fin.castSucc x).val < n := x.isLt
  simp only [hnot, hlt, dite_false, dite_true]
  rfl

/-- FinGraph (n+1)'i ilk n köşeye kısıtlama. -/
def restrictGraph {n : Nat} (G' : FinGraph (n + 1)) : FinGraph n where
  adj u v := G'.adj (Fin.castSucc u) (Fin.castSucc v)
  symm u v := G'.symm (Fin.castSucc u) (Fin.castSucc v)
  loopless u := G'.loopless (Fin.castSucc u)

/-- Teorem 3 (Ana Derece-3 Genişletme Korunumu):
    G 4-düzenli altçizge içermiyorsa, mevcut köşelere en çok 3 kenarla bağlanan
    yeni bir köşe eklenmesiyle elde edilen extendGraph G nbrs de 4-düzenli altçizge içermez. -/
theorem deg3_extension_preserves_no4reg {n : Nat} (G : FinGraph n) (nbrs : Fin n → Bool)
    (hdeg : (finList n).countP nbrs ≤ 3)
    (hfree : NoFourRegSub G) : NoFourRegSub (extendGraph G nbrs) := by
  intro ⟨W⟩
  have hlast_deg : degFull (extendGraph G nbrs) (Fin.last n) ≤ 3 := by
    rw [degFull_extend_last]
    exact hdeg
  have hS_last : W.S (Fin.last n) = false :=
    low_deg_vertex_not_in_4reg (extendGraph G nbrs) W (Fin.last n) hlast_deg
  have hne : ∃ v : Fin n, W.S (Fin.castSucc v) = true := by
    rcases W.nonempty with ⟨w, hw⟩
    by_cases hlt : w.val < n
    · refine ⟨⟨w.val, hlt⟩, ?_⟩
      have heq : Fin.castSucc ⟨w.val, hlt⟩ = w := Fin.ext rfl
      rw [heq]
      exact hw
    · have heq : w = Fin.last n := by
        apply Fin.ext
        rw [Fin.val_last]
        have hle : w.val ≤ n := Nat.le_of_lt_succ w.isLt
        omega
      rw [heq, hS_last] at hw
      cases hw
  apply hfree
  refine ⟨{
    S := fun v => W.S (Fin.castSucc v)
    H := restrictGraph W.H
    nonempty := hne
    sub := fun u v huv => by
      have h1 : (extendGraph G nbrs).adj (Fin.castSucc u) (Fin.castSucc v) = true :=
        W.sub (Fin.castSucc u) (Fin.castSucc v) huv
      simp [extendGraph] at h1
      exact h1
    deg4 := fun v hv => by
      have h4 : degIn W.H W.S (Fin.castSucc v) = 4 := W.deg4 (Fin.castSucc v) hv
      unfold degIn at h4 ⊢
      simp only [finList, countP_append, countP_map, List.countP_cons, List.countP_nil] at h4
      rw [hS_last] at h4
      simp at h4
      exact h4
  }⟩

/-- Teorem 4: Köşe silme (kısıtlama) korunumu. -/
theorem vertex_deletion_preserves_no4reg {n : Nat} (G' : FinGraph (n + 1))
    (hfree : NoFourRegSub G') : NoFourRegSub (restrictGraph G') := by
  intro ⟨W⟩
  let S' : Fin (n + 1) → Bool := fun u =>
    if hu : u.val < n then W.S ⟨u.val, hu⟩ else false
  let H' : FinGraph (n + 1) := {
    adj := fun u v =>
      if hu : u.val < n then
        if hv : v.val < n then W.H.adj ⟨u.val, hu⟩ ⟨v.val, hv⟩ else false
      else false
    symm := fun u v => by
      by_cases hu : u.val < n <;> by_cases hv : v.val < n <;> simp [hu, hv, W.H.symm]
    loopless := fun u => by
      by_cases hu : u.val < n <;> simp [hu, W.H.loopless]
  }
  apply hfree
  refine ⟨{
    S := S'
    H := H'
    nonempty := by
      rcases W.nonempty with ⟨v, hv⟩
      refine ⟨Fin.castSucc v, ?_⟩
      simp [S', v.isLt, hv]
    sub := fun u v huv => by
      by_cases hu : u.val < n
      · by_cases hv : v.val < n
        · simp [H', hu, hv] at huv
          have hsub := W.sub ⟨u.val, hu⟩ ⟨v.val, hv⟩ huv
          have heq1 : Fin.castSucc ⟨u.val, hu⟩ = u := Fin.ext rfl
          have heq2 : Fin.castSucc ⟨v.val, hv⟩ = v := Fin.ext rfl
          simpa [restrictGraph, heq1, heq2] using hsub
        · simp [H', hu, hv] at huv
      · simp [H', hu] at huv
    deg4 := fun u hu' => by
      by_cases hu : u.val < n
      · have hv : W.S ⟨u.val, hu⟩ = true := by simpa [S', hu] using hu'
        have h4 := W.deg4 ⟨u.val, hu⟩ hv
        unfold degIn at h4 ⊢
        simp only [finList, countP_append, countP_map, List.countP_cons, List.countP_nil]
        have hnot : ¬ (Fin.last n).val < n := Nat.lt_irrefl n
        have hzero : (0 + if false = true then 1 else 0) = 0 := rfl
        simp only [S', hnot, dite_false, Bool.false_and]
        rw [hzero, Nat.add_zero]
        have heq :
            (finList n).countP
              (fun x => (if hx : (Fin.castSucc x).val < n then W.S ⟨(Fin.castSucc x).val, hx⟩ else false) && H'.adj u (Fin.castSucc x)) =
            (finList n).countP (fun x => W.S x && W.H.adj ⟨u.val, hu⟩ x) := by
          apply countP_congr
          intro x
          simp [H', hu, x.isLt]
        rw [heq]
        exact h4
      · simp [S', hu] at hu'
  }⟩

/-- Teorem 5: Tek-adım 4-çekirdek budama (k-core peeling) doğruluğu.
    Tam derecesi <= 3 olan tüm köşelere bağlı kenarları silmek, 4-düzenli altçizge
    yokluğunu hem korur hem yansıtır (tam eşdeğerlik). -/
def peelStep {n : Nat} (G : FinGraph n) : FinGraph n where
  adj u v := decide (4 ≤ degFull G u) && decide (4 ≤ degFull G v) && G.adj u v
  symm u v := by
    rw [G.symm u v]
    cases decide (4 ≤ degFull G u) <;> cases decide (4 ≤ degFull G v) <;> rfl
  loopless u := by
    rw [G.loopless u]
    simp

theorem peelStep_iff_no4reg {n : Nat} (G : FinGraph n) :
    NoFourRegSub G ↔ NoFourRegSub (peelStep G) := by
  constructor
  · intro hfree
    apply subgraph_monotone_no4reg (peelStep G) G
    · intro u v huv
      simp only [peelStep, Bool.and_eq_true] at huv
      exact huv.2
    · exact hfree
  · intro hpeel ⟨W⟩
    apply hpeel
    refine ⟨{
      S := W.S
      H := {
        adj := fun u v => W.S u && W.S v && W.H.adj u v
        symm := fun u v => by
          rw [W.H.symm u v]
          cases W.S u <;> cases W.S v <;> rfl
        loopless := fun u => by
          rw [W.H.loopless u]
          simp
      }
      nonempty := W.nonempty
      sub := fun u v huv => by
        simp only [Bool.and_eq_true] at huv
        have hSu : W.S u = true := huv.1.1
        have hSv : W.S v = true := huv.1.2
        have hHuv : W.H.adj u v = true := huv.2
        have hdu : 4 ≤ degFull G u := by
          have := degIn_le_degFull G W u
          rw [W.deg4 u hSu] at this
          exact this
        have hdv : 4 ≤ degFull G v := by
          have := degIn_le_degFull G W v
          rw [W.deg4 v hSv] at this
          exact this
        simp only [peelStep, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨hdu, hdv⟩, W.sub u v hHuv⟩
      deg4 := fun v hv => by
        have h4 := W.deg4 v hv
        unfold degIn at h4 ⊢
        rw [← h4]
        apply countP_congr
        intro u
        simp only [hv, Bool.true_and]
        cases W.S u <;> simp
    }⟩

/-- Teorem 6: Tanık tablosu monotonluk alt sınırı (a(n+1) >= a(n) + 3 => a(n0 + k) >= a(n0) + 3*k). -/
theorem table_step3_lower_bound (a : Nat → Nat) (n0 : Nat)
    (hstep : ∀ n, n0 ≤ n → a n + 3 ≤ a (n + 1)) :
    ∀ k, a n0 + 3 * k ≤ a (n0 + k) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : a (n0 + k) + 3 ≤ a (n0 + k + 1) := hstep (n0 + k) (Nat.le_add_right n0 k)
    have h2 : a n0 + 3 * (k + 1) = (a n0 + 3 * k) + 3 := by omega
    rw [h2, ← Nat.add_assoc]
    exact Nat.le_trans (Nat.add_le_add_right ih 3) h1

end Erdos585ReadmeSync

#print axioms Erdos585ReadmeSync.subgraph_monotone_no4reg
#print axioms Erdos585ReadmeSync.low_deg_vertex_not_in_4reg
#print axioms Erdos585ReadmeSync.deg3_extension_preserves_no4reg
#print axioms Erdos585ReadmeSync.vertex_deletion_preserves_no4reg
#print axioms Erdos585ReadmeSync.peelStep_iff_no4reg
#print axioms Erdos585ReadmeSync.table_step3_lower_bound
