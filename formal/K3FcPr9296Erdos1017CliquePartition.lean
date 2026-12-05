/-!
  K3FcPr9296Erdos1017CliquePartition.lean
  Pure-Init Lean 4.36.0 (zero Mathlib imports, zero sorry).
  Related to google-deepmind/formal-conjectures PR #9296 / Issue #9007 (Erdos Problem #1017).

  PROVES (universally over all Nat and all valid clique-size lists):
  - turan_threshold_eq_bipartite: (n * n) / 4 = (n / 2) * ((n + 1) / 2)
  - four_mul_le_sq_add & bipartite_edge_bound: a * b <= (a + b)^2 / 4
  - turan_threshold_succ, turan_threshold_add_two, egp_vertex_step, egp_vertex_step_with_savings
  - clique_partition_edge_saving_add & clique_partition_count_eq
  - clique_partition_triangle_bound: c + 2 * t <= k when at least t triangles are used
  - mantel_excess_pos & turan_threshold_mono: 4 * k > n^2 -> k - n^2/4 >= 1

  DOES NOT PROVE:
  - Does not prove the full asymptotic formula f(n, k) = n^2 B(k/n^2) + o(n^2) of Plasma AI
    (linked via Palomar in PR #9296); formalizes the universal Turan/EGP/clique-saving layer in pure Init.
-/

namespace K3FcPr9296Erdos1017

def turanThreshold (n : Nat) : Nat :=
  (n * n) / 4

private theorem mul_two_mul_two (q : Nat) : (2 * q) * (2 * q) = 4 * (q * q) := by
  calc (2 * q) * (2 * q)
      = 2 * (q * (2 * q)) := Nat.mul_assoc 2 q (2 * q)
    _ = 2 * ((q * 2) * q) := by rw [← Nat.mul_assoc q 2 q]
    _ = 2 * ((2 * q) * q) := by rw [Nat.mul_comm q 2]
    _ = 2 * (2 * (q * q)) := by rw [Nat.mul_assoc 2 q q]
    _ = (2 * 2) * (q * q) := (Nat.mul_assoc 2 2 (q * q)).symm
    _ = 4 * (q * q) := rfl

theorem turan_threshold_eq_bipartite (n : Nat) :
    (n * n) / 4 = (n / 2) * ((n + 1) / 2) := by
  let q := n / 2
  have hmod : n % 2 = 0 ∨ n % 2 = 1 := by omega
  match hmod with
  | Or.inl h0 =>
    have hn : n = 2 * q := by omega
    have hq0 : n / 2 = q := rfl
    have hq1 : (n + 1) / 2 = q := by omega
    have hsq : n * n = 4 * (q * q) := by
      rw [hn]
      exact mul_two_mul_two q
    rw [hsq, hq0, hq1]
    omega
  | Or.inr h1 =>
    have hn : n = 2 * q + 1 := by omega
    have hqq : q * (q + 1) = q * q + q := by
      rw [Nat.mul_add, Nat.mul_one]
    have hsq : (2 * q + 1) * (2 * q + 1) = 4 * (q * (q + 1)) + 1 := by
      calc (2 * q + 1) * (2 * q + 1)
          = (2 * q) * (2 * q + 1) + 1 * (2 * q + 1) := Nat.add_mul (2 * q) 1 (2 * q + 1)
        _ = ((2 * q) * (2 * q) + (2 * q) * 1) + (2 * q + 1) := by
              rw [Nat.mul_add, Nat.one_mul]
        _ = (4 * (q * q) + 2 * q) + (2 * q + 1) := by
              rw [mul_two_mul_two q, Nat.mul_one]
        _ = 4 * (q * q) + 4 * q + 1 := by omega
        _ = 4 * (q * q + q) + 1 := by rw [← Nat.mul_add]
        _ = 4 * (q * (q + 1)) + 1 := by rw [← hqq]
    rw [hn, hsq]
    have hq0' : (2 * q + 1) / 2 = q := by omega
    have hq1' : (2 * q + 1 + 1) / 2 = q + 1 := by omega
    rw [hq0', hq1']
    omega

private theorem four_mul_le_sq_add_of_le {a b : Nat} (h : a ≤ b) :
    4 * (a * b) ≤ (a + b) * (a + b) := by
  let d := b - a
  have hb : b = a + d := by omega
  have hab : a + b = 2 * a + d := by omega
  have h2ad : (2 * a) * d = 2 * (a * d) := Nat.mul_assoc 2 a d
  have hd2a : d * (2 * a) = 2 * (a * d) := by
    rw [Nat.mul_comm d (2 * a), Nat.mul_assoc 2 a d]
  have hexp : (2 * a + d) * (2 * a + d) = 4 * (a * (a + d)) + d * d := by
    calc (2 * a + d) * (2 * a + d)
        = (2 * a) * (2 * a + d) + d * (2 * a + d) := Nat.add_mul (2 * a) d (2 * a + d)
      _ = ((2 * a) * (2 * a) + (2 * a) * d) + (d * (2 * a) + d * d) := by
            rw [Nat.mul_add, Nat.mul_add]
      _ = (4 * (a * a) + 2 * (a * d)) + (2 * (a * d) + d * d) := by
            rw [mul_two_mul_two a, h2ad, hd2a]
      _ = 4 * (a * a) + 4 * (a * d) + d * d := by omega
      _ = 4 * (a * a + a * d) + d * d := by rw [← Nat.mul_add]
      _ = 4 * (a * (a + d)) + d * d := by rw [← Nat.mul_add]
  rw [hab, hb, hexp]
  omega

theorem four_mul_le_sq_add (a b : Nat) : 4 * (a * b) ≤ (a + b) * (a + b) := by
  match Nat.le_total a b with
  | Or.inl h => exact four_mul_le_sq_add_of_le h
  | Or.inr h =>
    rw [Nat.mul_comm a b, Nat.add_comm a b]
    exact four_mul_le_sq_add_of_le h

theorem bipartite_edge_bound (a b : Nat) : a * b ≤ (a + b) * (a + b) / 4 := by
  have h := four_mul_le_sq_add a b
  omega

theorem turan_threshold_succ (n : Nat) :
    ((n + 1) * (n + 1)) / 4 = (n * n) / 4 + (n + 1) / 2 := by
  rw [turan_threshold_eq_bipartite (n + 1), turan_threshold_eq_bipartite n]
  have hstep : (n + 1 + 1) / 2 = n / 2 + 1 := by omega
  rw [hstep, Nat.mul_add, Nat.mul_one, Nat.mul_comm ((n + 1) / 2) (n / 2)]

theorem turan_threshold_add_two (n : Nat) :
    ((n + 2) * (n + 2)) / 4 = (n * n) / 4 + n + 1 := by
  have h1 := turan_threshold_succ (n + 1)
  change ((n + 2) * (n + 2)) / 4 = ((n + 1) * (n + 1)) / 4 + (n + 2) / 2 at h1
  have h2 := turan_threshold_succ n
  omega

theorem egp_vertex_step (n d : Nat) (hd : d ≤ (n + 1) / 2) :
    (n * n) / 4 + d ≤ ((n + 1) * (n + 1)) / 4 := by
  rw [turan_threshold_succ n]
  omega

theorem egp_vertex_step_with_savings (n d s : Nat) (h : d - s ≤ (n + 1) / 2) :
    (n * n) / 4 + (d - s) ≤ ((n + 1) * (n + 1)) / 4 := by
  rw [turan_threshold_succ n]
  omega

def cliqueEdges (s : Nat) : Nat :=
  s * (s - 1) / 2

def cliqueSaving (s : Nat) : Nat :=
  cliqueEdges s - 1

def totalEdges : List Nat -> Nat
  | [] => 0
  | s :: rest => cliqueEdges s + totalEdges rest

def totalSavings : List Nat -> Nat
  | [] => 0
  | s :: rest => cliqueSaving s + totalSavings rest

def countLargeCliques : List Nat -> Nat
  | [] => 0
  | s :: rest => (if s ≥ 3 then 1 else 0) + countLargeCliques rest

def countTriangles : List Nat -> Nat
  | [] => 0
  | s :: rest => (if s = 3 then 1 else 0) + countTriangles rest

def ValidPartition : List Nat -> Prop
  | [] => True
  | s :: rest => 2 ≤ s ∧ ValidPartition rest

theorem cliqueEdges_ge_one {s : Nat} (hs : 2 ≤ s) : 1 ≤ cliqueEdges s := by
  unfold cliqueEdges
  match s with
  | 0 => omega
  | 1 => omega
  | k + 2 =>
    have hsub : k + 2 - 1 = k + 1 := by omega
    rw [hsub]
    have h2 : (k + 2) * (k + 1) = k * (k + 1) + 2 * (k + 1) := Nat.add_mul k 2 (k + 1)
    omega

theorem cliqueSaving_ge_two_of_ge_three {s : Nat} (hs : 3 ≤ s) : 2 ≤ cliqueSaving s := by
  unfold cliqueSaving cliqueEdges
  match s with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | k + 3 =>
    have hsub : k + 3 - 1 = k + 2 := by omega
    rw [hsub]
    have h6 : (k + 3) * (k + 2) = k * (k + 2) + 3 * (k + 2) := Nat.add_mul k 3 (k + 2)
    omega

theorem clique_partition_edge_saving_add (cliques : List Nat) (hvalid : ValidPartition cliques) :
    cliques.length + totalSavings cliques = totalEdges cliques := by
  induction cliques with
  | nil => simp [totalSavings, totalEdges]
  | cons s rest ih =>
    have ⟨hs, hrest⟩ := hvalid
    have hge1 : 1 ≤ cliqueEdges s := cliqueEdges_ge_one hs
    have ih' := ih hrest
    simp only [List.length_cons, totalSavings, totalEdges, cliqueSaving]
    omega

theorem clique_partition_count_eq (cliques : List Nat) (hvalid : ValidPartition cliques) :
    cliques.length = totalEdges cliques - totalSavings cliques := by
  have h := clique_partition_edge_saving_add cliques hvalid
  omega

theorem two_mul_large_le_savings (cliques : List Nat) :
    2 * countLargeCliques cliques ≤ totalSavings cliques := by
  induction cliques with
  | nil => simp [countLargeCliques, totalSavings]
  | cons s rest ih =>
    simp only [countLargeCliques, totalSavings]
    split
    · rename_i h3
      have hsav : 2 ≤ cliqueSaving s := cliqueSaving_ge_two_of_ge_three h3
      omega
    · omega

theorem countTriangles_le_large (cliques : List Nat) :
    countTriangles cliques ≤ countLargeCliques cliques := by
  induction cliques with
  | nil => simp [countTriangles, countLargeCliques]
  | cons s rest ih =>
    simp only [countTriangles, countLargeCliques]
    split <;> split <;> omega

theorem clique_partition_triangle_bound (cliques : List Nat) (t : Nat)
    (hvalid : ValidPartition cliques) (ht : t ≤ countTriangles cliques) :
    cliques.length + 2 * t ≤ totalEdges cliques := by
  have h1 := clique_partition_edge_saving_add cliques hvalid
  have h2 := two_mul_large_le_savings cliques
  have h3 := countTriangles_le_large cliques
  omega

theorem mantel_excess_pos (n k : Nat) (hk : n * n < 4 * k) :
    1 ≤ k - turanThreshold n := by
  unfold turanThreshold
  omega

theorem turan_threshold_mono {a b : Nat} (h : a ≤ b) :
    turanThreshold a ≤ turanThreshold b := by
  unfold turanThreshold
  have hmul : a * a ≤ b * b := Nat.mul_le_mul h h
  omega

#print axioms turan_threshold_eq_bipartite
#print axioms bipartite_edge_bound
#print axioms turan_threshold_succ
#print axioms egp_vertex_step
#print axioms clique_partition_edge_saving_add
#print axioms clique_partition_triangle_bound
#print axioms mantel_excess_pos
#print axioms turan_threshold_mono

end K3FcPr9296Erdos1017
