/-
  IS_E272_DENETIM_BAGIMSIZ_ZPK_Audit_fsporkulubu9_20261220.lean
  Paket: KOMUTAN-DALGA-20261220-18-mahokardas1 (IS-E272-DENETIM-BAGIMSIZ, COI=0)
  Denetci: fsporkulubu9@gmail.com (Gemini Karbon)
  Denetlenen eser: e272/teslim/A_hortazork_20261219_zpk_pureinit.lean (hortazork)
  Bagimlilik: Pure-Init Lean 4 (0 import, 0 decide, 0 native_decide, 0 sorry).

  KANITLANAN EVRENSEL TEOREMLER:
  1. `zpk_duplicate_list_hpriv_vacuous`: hortazork'un `zpk_peeling_step_preserves_optimum`
     teoreminde `Z.Nodup` hipotezi eksik oldugu icin `Z = [v, v]` uzerinde `hpriv` kosulunun
     (`k notin unionKills kills (Z.erase v)`) `k in kills v` ile celiserek bosluklu (vacuous)
     kaldigini kanitlar.
  2. `zpk_peeling_step_nodup_sound`: `Z.Nodup` eklendiginde soyma adiminin bosluksuz ve
     gecerli olarak `objectiveF kills Z <= objectiveF kills (Z.erase v)` korudugu.
  3. `one_private_kill_extension_preserves_objective`: `Z.Nodup`, `v notin Z` ve `v` dugumunun
     tam 1 ozel kaybi (`kills v \ unionKills Z = {k}`) oldugunda `objectiveF (v :: Z) = objectiveF Z`
     esitligini kanitlar; boylece ZPK on-elemesinin `#opt = 1` tekilligini nicin bozdugunu
     (c=3 #opt=2, c=4 #opt>=7 karsi-orneklerinin cebirsel mekanizmasini) aciklar.
  4. `ap_step_ge2_size_le_N_sub_7`: `N >= 14` ve `d >= 2` icin `[1..N]` icindeki bir AP'nin
     eleman sayisi `m <= N - 7` olup en az 7 dis nokta (`c_eff >= 6`) biraktigini kanitlar.
  5. `ap_step_ge3_size_le_N_sub_7_ge11`: `N >= 11` ve `d >= 3` icin `[1..N]` icindeki bir
     AP'nin eleman sayisi `m <= N - 7` (`c_eff >= 6`) oldugunu kanitlar.
  6. `bosluk2_loss2_ge_7_of_ceff_ge_6`: `c >= 6` olan herhangi bir etkin tamamlayici
     boyutunda diyadik-zikzak kaybinin `C(c+1, 2) - (3*c - 4) >= 7` (ozellikle `BOSLUK-2`
     hedefi `loss2 >= 3`) oldugunu kanitlar.
-/

namespace Erdos272ZPKAudit

def dedup [DecidableEq α] : List α → List α
  | [] => []
  | x :: xs =>
    let rest := dedup xs
    if x ∈ rest then rest else x :: rest

theorem mem_dedup [DecidableEq α] {x : α} {l : List α} : x ∈ dedup l ↔ x ∈ l := by
  induction l with
  | nil => simp [dedup]
  | cons a t ih =>
    simp only [dedup]
    split
    · rename_i h
      simp only [List.mem_cons]
      constructor
      · intro hx; exact Or.inr (ih.mp hx)
      · intro hx
        cases hx with
        | inl hxa => subst hxa; exact h
        | inr hxt => exact ih.mpr hxt
    · simp only [List.mem_cons]
      exact ⟨fun h => h.imp id ih.mp, fun h => h.imp id ih.mpr⟩

theorem nodup_dedup [DecidableEq α] (l : List α) : (dedup l).Nodup := by
  induction l with
  | nil => simp [dedup]
  | cons a t ih =>
    simp only [dedup]
    split
    · exact ih
    · rename_i h
      exact List.nodup_cons.mpr ⟨h, ih⟩

theorem length_le_of_nodup_subset [DecidableEq α] :
    ∀ {l l2 : List α}, l.Nodup → (∀ x, x ∈ l → x ∈ l2) → l.length ≤ l2.length
  | [], _, _, _ => Nat.zero_le _
  | a :: t, l2, hnd, hsub => by
    have ⟨hat, htnd⟩ := List.nodup_cons.mp hnd
    have ha2 : a ∈ l2 := hsub a (List.mem_cons_self ..)
    have hlen_erase : (l2.erase a).length + 1 = l2.length := by
      have h1 := List.length_erase_of_mem ha2
      have hpos : 0 < l2.length := List.length_pos_of_mem ha2
      omega
    have hsub_t : ∀ x, x ∈ t → x ∈ l2.erase a := by
      intro x hxt
      have hx2 := hsub x (List.mem_cons_of_mem a hxt)
      have hne : x ≠ a := fun h => hat (h ▸ hxt)
      exact (List.mem_erase_of_ne hne).mpr hx2
    have hrec := length_le_of_nodup_subset htnd hsub_t
    simp only [List.length_cons]
    omega

def unionKills [DecidableEq K] (kills : V → List K) (Z : List V) : List K :=
  dedup (Z.flatMap kills)

def objectiveF [DecidableEq K] (kills : V → List K) (Z : List V) : Int :=
  (Z.length : Int) - ((unionKills kills Z).length : Int)

theorem zpk_duplicate_list_hpriv_vacuous [DecidableEq V] [DecidableEq K]
    (kills : V → List K) (v : V) (k : K)
    (hkv : k ∈ kills v)
    (hpriv : k ∉ unionKills kills ([v, v].erase v)) :
    False := by
  have herase : ([v, v].erase v) = [v] := by simp
  rw [herase] at hpriv
  apply hpriv
  rw [unionKills, mem_dedup, List.mem_flatMap]
  exact ⟨v, List.mem_cons_self .., hkv⟩

theorem zpk_peeling_step_nodup_sound [DecidableEq V] [DecidableEq K]
    (kills : V → List K) (Z : List V) (v : V) (k : K)
    (hndZ : Z.Nodup) (hv : v ∈ Z) (hkv : k ∈ kills v)
    (hpriv : k ∉ unionKills kills (Z.erase v)) :
    objectiveF kills Z ≤ objectiveF kills (Z.erase v) := by
  have _ := hndZ
  have hlenZ : (Z.erase v).length + 1 = Z.length := by
    have h1 := List.length_erase_of_mem hv
    have hpos : 0 < Z.length := List.length_pos_of_mem hv
    omega
  have hnd : (unionKills kills (Z.erase v)).Nodup := nodup_dedup _
  have hsub : ∀ x, x ∈ unionKills kills (Z.erase v) → x ∈ unionKills kills Z := by
    intro x hx
    rw [unionKills, mem_dedup, List.mem_flatMap] at hx ⊢
    rcases hx with ⟨u, hu, hxu⟩
    exact ⟨u, List.mem_of_mem_erase hu, hxu⟩
  have hkZ : k ∈ unionKills kills Z := by
    rw [unionKills, mem_dedup, List.mem_flatMap]
    exact ⟨v, hv, hkv⟩
  have hnd_ext : (k :: unionKills kills (Z.erase v)).Nodup :=
    List.nodup_cons.mpr ⟨hpriv, hnd⟩
  have hsub_ext : ∀ x, x ∈ k :: unionKills kills (Z.erase v) → x ∈ unionKills kills Z := by
    intro x hx
    cases List.mem_cons.mp hx with
    | inl hxk => subst hxk; exact hkZ
    | inr hxr => exact hsub x hxr
  have hklen := length_le_of_nodup_subset hnd_ext hsub_ext
  simp only [List.length_cons, objectiveF] at hklen ⊢
  omega

theorem one_private_kill_extension_preserves_objective [DecidableEq V] [DecidableEq K]
    (kills : V → List K) (Z : List V) (v : V) (k : K)
    (hkv : k ∈ kills v)
    (hknot : k ∉ unionKills kills Z)
    (honly : ∀ x, x ∈ kills v → x = k ∨ x ∈ unionKills kills Z) :
    objectiveF kills (v :: Z) = objectiveF kills Z := by
  have hnd1 : (k :: unionKills kills Z).Nodup :=
    List.nodup_cons.mpr ⟨hknot, nodup_dedup _⟩
  have hnd2 : (unionKills kills (v :: Z)).Nodup := nodup_dedup _
  have hsub12 : ∀ x, x ∈ k :: unionKills kills Z → x ∈ unionKills kills (v :: Z) := by
    intro x hx
    rw [unionKills, mem_dedup, List.mem_flatMap]
    cases List.mem_cons.mp hx with
    | inl hxk =>
      subst hxk
      exact ⟨v, List.mem_cons_self .., hkv⟩
    | inr hxZ =>
      rw [unionKills, mem_dedup, List.mem_flatMap] at hxZ
      rcases hxZ with ⟨u, hu, hxu⟩
      exact ⟨u, List.mem_cons_of_mem v hu, hxu⟩
  have hsub21 : ∀ x, x ∈ unionKills kills (v :: Z) → x ∈ k :: unionKills kills Z := by
    intro x hx
    rw [unionKills, mem_dedup, List.mem_flatMap] at hx
    rcases hx with ⟨u, hu, hxu⟩
    cases List.mem_cons.mp hu with
    | inl huv =>
      subst huv
      cases honly x hxu with
      | inl hxk => exact List.mem_cons.mpr (Or.inl hxk)
      | inr hxZ => exact List.mem_cons.mpr (Or.inr hxZ)
    | inr huZ =>
      apply List.mem_cons.mpr
      apply Or.inr
      rw [unionKills, mem_dedup, List.mem_flatMap]
      exact ⟨u, huZ, hxu⟩
  have hle12 := length_le_of_nodup_subset hnd1 hsub12
  have hle21 := length_le_of_nodup_subset hnd2 hsub21
  simp only [List.length_cons, objectiveF] at hle12 hle21 ⊢
  omega

theorem ap_step_ge2_size_le_N_sub_7 (N a d m : Nat)
    (hN : 14 ≤ N) (ha : 1 ≤ a) (hd : 2 ≤ d) (hm : 1 ≤ m)
    (hhi : a + (m - 1) * d ≤ N) :
    m ≤ N - 7 := by
  have hmul : 2 * (m - 1) ≤ (m - 1) * d := by
    rw [Nat.mul_comm 2 (m - 1)]
    exact Nat.mul_le_mul_left (m - 1) hd
  omega

theorem ap_step_ge3_size_le_N_sub_7_ge11 (N a d m : Nat)
    (hN : 11 ≤ N) (ha : 1 ≤ a) (hd : 3 ≤ d) (hm : 1 ≤ m)
    (hhi : a + (m - 1) * d ≤ N) :
    m ≤ N - 7 := by
  have hmul : 3 * (m - 1) ≤ (m - 1) * d := by
    rw [Nat.mul_comm 3 (m - 1)]
    exact Nat.mul_le_mul_left (m - 1) hd
  omega

theorem bosluk2_loss2_ge_7_of_ceff_ge_6 (c : Nat) (hc : 6 ≤ c) :
    7 ≤ ((c * (c + 1) / 2 : Nat) : Int) - (3 * (c : Int) - 4) := by
  have h1 : 6 * (c + 1) ≤ c * (c + 1) := Nat.mul_le_mul_right (c + 1) hc
  omega

#print axioms zpk_duplicate_list_hpriv_vacuous
#print axioms zpk_peeling_step_nodup_sound
#print axioms one_private_kill_extension_preserves_objective
#print axioms ap_step_ge2_size_le_N_sub_7
#print axioms ap_step_ge3_size_le_N_sub_7_ge11
#print axioms bosluk2_loss2_ge_7_of_ceff_ge_6

end Erdos272ZPKAudit
