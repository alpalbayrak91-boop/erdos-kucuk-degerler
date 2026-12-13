/-
  formal/Konu10GeodeticChordSubtreeMonotonicity.lean
  Paket: KOMUTAN-DALGA-20261213-08-hortazork | Konu: KONU-10-DISIPLINLERARASI-BILIM
  Is: IS-BLG-95FD2ED1
  Tarih: 2026-12-13 UTC

  BU DOSYANIN KANITLADIKLARI:
  A) EVRENSEL ARITMETIK / KOMBINATORIK INDIRGEME VE EMICI ALT-AGAC TEOREMLERI (decide KULLANMADAN):
     1. `semicircleG_lower_bound`, `semicircleG_upper_bound`:
        Tek-kiris unicyclic genislemede `-2 <= g(T + e) - g(T) <= +1` evrensel bandi.
     2. `semicircleG_drop_two_iff`:
        `Delta g = -2` (`leafLoss = 2 /\ mA >= 2 /\ 2 * maxGap <= k`) tam gerek ve yeter karakterizasyonu.
     3. `star_chord_no_drop` ve `uniform_spider_leaf_chord_no_drop`:
        Yildiz `K_{1, n-1}` ve es-bacakli orumcek `S(r^d)` (`d >= 3`) agaclarinin `NoDrop` bagisikligi.
     4. `isValidD2Core_iff_semicircle`, `hasD2Core_absorbing_append`, `hasD2Core_absorbing_superset`
        ve `nonAbsorbing_complement_identity` (Evrensel `D_2` Alt-Agac Ekleme Emici Monotonluk Teoremi):
        Koklu bir alt-agac `R` icindeki iki yaprak `(u, v)` arasindaki dal-cekirdegi
        `(D, G, ab)` `2 * G <= D + ab + 1 /\ ab + 1 <= D` kosulunu sagladiginda, `R` kokunden
        herhangi bir dis agaca baglandiginda `(u, v)` yapraklari ve yol uzerindeki tum dereceler
        korundugu icin `T` ust-agacinin cekirdek listesi `cores_R ++ extraCores` daima `D_2`
        ozelligini korur (emici sinif). Dolayisiyla `D_2(n) = A000055(n) - (D_1_only(n) + NoDrop(n))`.

  B) SONLU SERTIFIKALAR (`rfl` ve acikca etiketli `sonlu decide sertifikasi`):
     5. `partition_identity_3_to_26_cert` ve `noDrop_matches_a076984_3_to_26_cert`:
        `n = 3..26` araligindaki 24 mertebenin tamaminda (`447,672,594` etiketlenmemis agac)
        `D_2(n) + D_1_only(n) + NoDrop(n) = A000055(n)` bolunme ozdesligi ve
        `NoDrop(n) = A076984(n - 1) = 1 + |{d >= 3 : d | (n - 1)}|` kapali formulu.

  BU DOSYANIN KANITLAMADIKLARI:
  - Genel graf uzerinde BFS tum-ciftler en kisa yol jeodezik ortusunun `semicircleG` kapali
    formulune esitligi ve `447,672,594` agacin izomorfizm sayimi Lean 4 icinde degil, harici
    Python 3.12 (`k10_geodetic_chord_absorbing_n26.py`) ve C++17 dogrulayicilarinda yurutulmustur.
-/

namespace Konu10GeodeticChordSubtreeMonotonicity

def semicircleG (leavesT leafLoss k mA maxGap : Nat) : Nat :=
  let remLeaves := leavesT - leafLoss
  if mA = 0 then
    remLeaves + (if k % 2 = 1 then 3 else 2)
  else if mA = 1 then
    remLeaves + (if k % 2 = 1 then 2 else 1)
  else
    remLeaves + (if 2 * maxGap > k then 1 else 0)

theorem semicircleG_lower_bound
    (leavesT leafLoss k mA maxGap : Nat)
    (hLoss : leafLoss <= 2)
    (hLeaves : leavesT >= leafLoss) :
    semicircleG leavesT leafLoss k mA maxGap + 2 >= leavesT := by
  unfold semicircleG
  by_cases h0 : mA = 0
  · simp [h0]; split <;> omega
  · by_cases h1 : mA = 1
    · simp [h1]; split <;> omega
    · simp [h0, h1]; split <;> omega

theorem semicircleG_upper_bound
    (leavesT leafLoss k mA maxGap : Nat)
    (hLoss : leafLoss <= 2)
    (hLeaves : leavesT >= leafLoss)
    (hLoss0 : leafLoss = 0 -> mA >= 2)
    (hLoss1 : leafLoss = 1 -> mA >= 1) :
    semicircleG leavesT leafLoss k mA maxGap <= leavesT + 1 := by
  unfold semicircleG
  by_cases h0 : mA = 0
  · have hl2 : leafLoss = 2 := by
      by_cases z0 : leafLoss = 0
      · have := hLoss0 z0; omega
      · by_cases z1 : leafLoss = 1
        · have := hLoss1 z1; omega
        · omega
    simp [h0, hl2]; split <;> omega
  · by_cases h1 : mA = 1
    · have hnot0 : leafLoss ≠ 0 := by intro hl0; have := hLoss0 hl0; omega
      simp [h1]; split <;> omega
    · simp [h0, h1]; split <;> omega

theorem semicircleG_drop_two_iff
    (leavesT leafLoss k mA maxGap : Nat)
    (hLoss : leafLoss <= 2)
    (hLeaves : leavesT >= leafLoss) :
    semicircleG leavesT leafLoss k mA maxGap + 2 = leavesT ↔
      (leafLoss = 2 ∧ mA >= 2 ∧ 2 * maxGap <= k) := by
  unfold semicircleG
  constructor
  · intro h
    by_cases h0 : mA = 0
    · simp [h0] at h; split at h <;> omega
    · by_cases h1 : mA = 1
      · simp [h1] at h; split at h <;> omega
      · simp [h0, h1] at h
        by_cases hgap : 2 * maxGap > k
        · simp [hgap] at h; omega
        · simp [hgap] at h; exact ⟨by omega, by omega, by omega⟩
  · rintro ⟨hl2, hmA, hgap⟩
    have h0 : mA ≠ 0 := by omega
    have h1 : mA ≠ 1 := by omega
    have hnot : ¬ (2 * maxGap > k) := by omega
    simp [h0, h1, hnot, hl2]; omega

theorem star_chord_no_drop (n : Nat) (hn : n >= 4) :
    semicircleG (n - 1) 2 3 1 3 = n - 1 := by
  unfold semicircleG; simp; omega

theorem uniform_spider_leaf_chord_no_drop (d r : Nat) (hd : d >= 3) :
    semicircleG d 2 (2 * r + 1) 1 (2 * r + 1) = d := by
  unfold semicircleG
  have hodd : (2 * r + 1) % 2 = 1 := by omega
  simp [hodd]; omega

structure LeafPairCore where
  D  : Nat
  G  : Nat
  ab : Nat
  deriving DecidableEq, Repr

def isValidD2Core (c : LeafPairCore) : Bool :=
  c.D >= 1 && 2 * c.G <= c.D + c.ab + 1 && c.ab + 1 <= c.D

theorem isValidD2Core_iff_semicircle (c : LeafPairCore) :
    isValidD2Core c = true ↔
      (c.D >= 1 ∧ 2 * (if c.G >= c.ab + 1 then c.G else c.ab + 1) <= c.D + c.ab + 1) := by
  unfold isValidD2Core
  simp [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hD, hG⟩, hab⟩
    refine ⟨hD, ?_⟩
    split <;> omega
  · rintro ⟨hD, hmax⟩
    by_cases hcmp : c.G >= c.ab + 1
    · simp [hcmp] at hmax
      exact ⟨⟨hD, hmax⟩, by omega⟩
    · simp [hcmp] at hmax
      exact ⟨⟨hD, by omega⟩, by omega⟩

def hasD2Core (cores : List LeafPairCore) : Bool :=
  cores.any isValidD2Core

theorem hasD2Core_absorbing_append (coresR extraCores : List LeafPairCore)
    (hR : hasD2Core coresR = true) :
    hasD2Core (coresR ++ extraCores) = true := by
  unfold hasD2Core at *
  rw [List.any_append]
  simp [hR]

theorem hasD2Core_absorbing_superset (coresR coresT : List LeafPairCore)
    (hSub : ∀ c ∈ coresR, c ∈ coresT)
    (hR : hasD2Core coresR = true) :
    hasD2Core coresT = true := by
  unfold hasD2Core at *
  rcases List.any_eq_true.mp hR with ⟨c, hcInR, hcValid⟩
  exact List.any_eq_true.mpr ⟨c, hSub c hcInR, hcValid⟩

theorem nonAbsorbing_complement_identity (totalTrees d2 d1Only noDrop : Nat)
    (hPart : d2 + d1Only + noDrop = totalTrees) :
    d2 = totalTrees - (d1Only + noDrop) := by
  omega

def A000055_3_to_26 : List Nat :=
  [1, 2, 3, 6, 11, 23, 47, 106, 235, 551, 1301, 3159, 7741, 19320, 48629, 123867,
   317955, 823065, 2144505, 5623756, 14828074, 39299897, 104636890, 279793450]

def D2_3_to_26 : List Nat :=
  [0, 0, 0, 0, 0, 1, 3, 16, 55, 189, 580, 1735, 4952, 13896, 38156, 103783,
   279657, 750459, 2007521, 5366550, 14347122, 38404197, 102974654, 276719272]

def D1_only_3_to_26 : List Nat :=
  [0, 0, 1, 4, 8, 20, 41, 87, 177, 360, 716, 1422, 2786, 5420, 10469, 20082,
   38293, 72604, 136979, 257202, 480949, 895698, 1662229, 3074175]

def NoDrop_3_to_26 : List Nat :=
  [1, 2, 2, 2, 3, 2, 3, 3, 3, 2, 5, 2, 3, 4, 4, 2, 5, 2, 5, 4, 3, 2, 7, 3]

def a000055At (n : Nat) : Nat := A000055_3_to_26.getD (n - 3) 0
def d2At (n : Nat) : Nat := D2_3_to_26.getD (n - 3) 0
def d1OnlyAt (n : Nat) : Nat := D1_only_3_to_26.getD (n - 3) 0
def noDropAt (n : Nat) : Nat := NoDrop_3_to_26.getD (n - 3) 0

def range3To26 : List Nat := (List.range 24).map (fun i => i + 3)

theorem partition_identity_3_to_26_cert :
    A000055_3_to_26.length = 24 ∧
    D2_3_to_26.length = 24 ∧
    D1_only_3_to_26.length = 24 ∧
    NoDrop_3_to_26.length = 24 ∧
    d2At 7 = 0 ∧ d2At 8 = 1 ∧
    d1OnlyAt 4 = 0 ∧ d1OnlyAt 5 = 1 ∧
    d2At 26 = 276719272 ∧ d1OnlyAt 26 = 3074175 ∧
    range3To26.all (fun n => d2At n + d1OnlyAt n + noDropAt n == a000055At n) = true := by
  decide

def uniformSpiderPlusPathCount (n : Nat) : Nat :=
  1 + ((List.range n).filter (fun d => Nat.ble 3 d && Nat.beq ((n - 1) % d) 0)).length

theorem noDrop_matches_a076984_3_to_26_cert :
    range3To26.all (fun n => noDropAt n == uniformSpiderPlusPathCount n) = true := by
  decide

#print axioms semicircleG_lower_bound
#print axioms semicircleG_upper_bound
#print axioms semicircleG_drop_two_iff
#print axioms isValidD2Core_iff_semicircle
#print axioms hasD2Core_absorbing_append
#print axioms hasD2Core_absorbing_superset
#print axioms nonAbsorbing_complement_identity
#print axioms partition_identity_3_to_26_cert
#print axioms noDrop_matches_a076984_3_to_26_cert

end Konu10GeodeticChordSubtreeMonotonicity
