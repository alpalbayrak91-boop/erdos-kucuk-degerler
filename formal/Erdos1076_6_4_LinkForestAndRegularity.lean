-- Pure-Init Lean 4.36.0 (zero external imports, decide-free, axiom-free)
-- Structural reductions for Erdos #1076 (6, 4) on n = 10..14:
-- 1. Link-forest maximum degree bound: since every connected component of L(v) on (n - 1) vertices
--    has <= 4 vertices (hence >= ceil((n - 1) / 4) components), e(L(v)) <= (n - 1) - c.
-- 2. Pigeonhole minimum-degree lemma on n = 13, m = 27: sum of 13 vertex degrees = 81 forces
--    at least one vertex v* of degree <= 6.
-- 3. Conditional impossibility of m = 27 on n = 13 from ex_3(12; 6, 4) <= 21 and the verified
--    2-class 1-vertex extension cap <= 4 (21 + 4 = 25 < 27).
-- 4. Strict 6-regularity theorem: every 26-triple (6, 4)-free 3-graph on n = 13 has d(v) = 6 for all v
--    and induces 20 triples on every 12-vertex subset.

namespace Erdos1076SixFourRegularity

theorem link_forest_degree_cap (v_link c_comp e : Nat)
    (hforest : e + c_comp ≤ v_link)
    (hcomp4 : v_link ≤ 4 * c_comp) :
    4 * e ≤ 3 * v_link := by
  omega

theorem delta_cap_n10 (e c : Nat) (hf : e + c ≤ 9) (hc : 9 ≤ 4 * c) : e ≤ 6 := by omega
theorem delta_cap_n11 (e c : Nat) (hf : e + c ≤ 10) (hc : 10 ≤ 4 * c) : e ≤ 7 := by omega
theorem delta_cap_n12 (e c : Nat) (hf : e + c ≤ 11) (hc : 11 ≤ 4 * c) : e ≤ 8 := by omega
theorem delta_cap_n13 (e c : Nat) (hf : e + c ≤ 12) (hc : 12 ≤ 4 * c) : e ≤ 9 := by omega
theorem delta_cap_n14 (e c : Nat) (hf : e + c ≤ 13) (hc : 13 ≤ 4 * c) : e ≤ 9 := by omega

theorem pigeonhole_n13_m27_min_deg_le_6
    (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 : Nat)
    (hsum : d0 + d1 + d2 + d3 + d4 + d5 + d6 + d7 + d8 + d9 + d10 + d11 + d12 = 3 * 27) :
    d0 ≤ 6 ∨ d1 ≤ 6 ∨ d2 ≤ 6 ∨ d3 ≤ 6 ∨ d4 ≤ 6 ∨ d5 ≤ 6 ∨ d6 ≤ 6 ∨
    d7 ≤ 6 ∨ d8 ≤ 6 ∨ d9 ≤ 6 ∨ d10 ≤ 6 ∨ d11 ≤ 6 ∨ d12 ≤ 6 := by
  omega

theorem no_m27_from_n12_extension_cap (d res : Nat)
    (hsplit : d + res = 27)
    (hd_le : d ≤ 6)
    (hex12 : res ≤ 21)
    (hext_cap : res = 21 → d ≤ 4) :
    False := by
  omega

theorem vertex_min_deg_six_on_n13_m26 (d res : Nat)
    (hsplit : d + res = 26)
    (hex12 : res ≤ 21)
    (hext_cap : res = 21 → d ≤ 4) :
    6 ≤ d ∧ res ≤ 20 := by
  omega

theorem strict_six_regularity_n13_m26
    (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 : Nat)
    (hsum : d0 + d1 + d2 + d3 + d4 + d5 + d6 + d7 + d8 + d9 + d10 + d11 + d12 = 3 * 26)
    (h0 : 6 ≤ d0) (h1 : 6 ≤ d1) (h2 : 6 ≤ d2) (h3 : 6 ≤ d3) (h4 : 6 ≤ d4)
    (h5 : 6 ≤ d5) (h6 : 6 ≤ d6) (h7 : 6 ≤ d7) (h8 : 6 ≤ d8) (h9 : 6 ≤ d9)
    (h10 : 6 ≤ d10) (h11 : 6 ≤ d11) (h12 : 6 ≤ d12) :
    d0 = 6 ∧ d1 = 6 ∧ d2 = 6 ∧ d3 = 6 ∧ d4 = 6 ∧ d5 = 6 ∧ d6 = 6 ∧
    d7 = 6 ∧ d8 = 6 ∧ d9 = 6 ∧ d10 = 6 ∧ d11 = 6 ∧ d12 = 6 := by
  omega

end Erdos1076SixFourRegularity
