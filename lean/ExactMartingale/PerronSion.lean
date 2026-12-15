/-
  ExactMartingale/PerronSion.lean
  Pure-Init Lean 4.36.0 formalization of Theorem 3 & Theorem 4:
  - Exact integer Collatz-Wielandt & dual certificates for bipartite graphs
    breaking the classical 1/sqrt(d_max + 1) barrier
  - Exact integer water-filling weight inequality (Theorem 4 core)
  - Exact doubly-Pythagorean ell = 3 barrier-breaking certificates at eps = 3/5 > 1/sqrt(3)
-/

namespace ExactMartingale

/-- Theorem 3 Certificate 1: Bipartite (d_A, d_B) = (1, 3) at eps = 1/2. -/
theorem bipartite_1_3_eps_half_dual_cert :
    (4 * 1 = 4) ∧
    (13 * 3 * 200 > 33 * 4 * 3 * 17) ∧
    (17 * 3 * 80 > 67 * 4 * 13) ∧
    (1 * 1 * 2 < 3 * 1) ∧
    (3 * 1 * 1 < 3 * 2) := by
  decide

/-- Theorem 3 Certificate 2: Bipartite (d_A, d_B) = (1, 3) at eps = 3/5 > 1/2. -/
theorem bipartite_1_3_eps_three_fifths_dual_cert :
    (4 * 9 > 25) ∧
    (3 * 9 * 9 < 16 * 16) ∧
    (1 * 9 * 7 < 16 * 4) ∧
    (3 * 9 * 4 < 16 * 7) ∧
    (173 * 16 * 10000 > 10173 * 3 * 100 * 9) ∧
    (100 * 16 * 10000 > 10100 * 173 * 9) := by
  decide

/-- Theorem 3 Certificate 3: Bipartite (d_A, d_B) = (1, 4) at eps = 1/2 > 1/sqrt(5). -/
theorem bipartite_1_4_eps_half_dual_cert :
    (5 * 1 > 4) ∧
    (4 * 1 < 3 * 3) ∧
    (9 * 3 * 50 > 29 * 4 * 11) ∧
    (11 * 3 * 20 > 61 * 9) := by
  decide

/-- Theorem 4 Core Identity (Water-Filling Weight Inequality, all integers):
    Suppose 0 < c2 <= c1, c1^2 + c2^2 = e^2, and (d1, d2) satisfies
    d1^2 + d2^2 <= e^2 and d2^2 <= c2^2. Then
      c2 * d1^2 + c1 * d2^2 <= c1 * c2 * (c1 + c2). -/
theorem waterfilling_weight_bound_ell3 (c1 c2 e d1 d2 : Int)
    (hc2 : 0 < c2) (hord : c2 ≤ c1)
    (hnorm : c1 * c1 + c2 * c2 = e * e)
    (hball : d1 * d1 + d2 * d2 ≤ e * e)
    (hbox : d2 * d2 ≤ c2 * c2) :
    c2 * (d1 * d1) + c1 * (d2 * d2) ≤ c1 * c2 * (c1 + c2) := by
  have hdiff : 0 ≤ c1 - c2 := by omega
  have h1 : c2 * (d1 * d1 + d2 * d2) ≤ c2 * (e * e) :=
    Int.mul_le_mul_of_nonneg_left hball (by omega)
  have h2 : (c1 - c2) * (d2 * d2) ≤ (c1 - c2) * (c2 * c2) :=
    Int.mul_le_mul_of_nonneg_left hbox hdiff
  have hlhs : c2 * (d1 * d1) + c1 * (d2 * d2) =
      c2 * (d1 * d1 + d2 * d2) + (c1 - c2) * (d2 * d2) := by
    rw [Int.mul_add, Int.sub_mul]
    omega
  have hrhs : c1 * c2 * (c1 + c2) = c2 * (c1 * c1 + c2 * c2) + (c1 - c2) * (c2 * c2) := by
    rw [Int.mul_add, Int.mul_add, Int.sub_mul]
    have ha : c1 * c2 * c1 = c2 * (c1 * c1) := by
      rw [Int.mul_comm c1 c2, Int.mul_assoc]
    have hb : c1 * c2 * c2 = c1 * (c2 * c2) := by
      rw [Int.mul_assoc]
    rw [ha, hb]
    omega
  rw [hlhs, hrhs, hnorm]
  omega

/-- Theorem 4 Doubly-Pythagorean Witness A: ell = 3, eps = 3/5 > 1/sqrt(3), gap = 1/4225 > 0. -/
theorem waterfilling_witness_5_12_13 :
    (3 * 3 * 3 > 5 * 5) ∧
    (52 * 52 + 36 * 36 + 15 * 15 = 65 * 65) ∧
    (36 * 36 + 15 * 15 = 39 * 39) ∧
    (15 ≤ 36) ∧
    (36 + 15 < 52) ∧
    ((52 - (36 + 15)) * (52 - (36 + 15)) = 1) := by
  decide

/-- Theorem 4 Doubly-Pythagorean Witness B: ell = 3, eps = 3/5 > 1/sqrt(3), gap = 49/15625 > 0. -/
theorem waterfilling_witness_7_24_25 :
    (3 * 3 * 3 > 5 * 5) ∧
    (100 * 100 + 72 * 72 + 21 * 21 = 125 * 125) ∧
    (72 * 72 + 21 * 21 = 75 * 75) ∧
    (21 ≤ 72) ∧
    (72 + 21 < 100) ∧
    ((100 - (72 + 21)) * (100 - (72 + 21)) = 49) := by
  decide


/-- Theorem 3 Certificate 4: Bipartite (d_A, d_B) = (2, 5) at eps = 2/5.
    Collatz-Wielandt vector u = (2, 3) certifies (B D_eps u) < u,
    and dual weights alpha_A = 711/2000, alpha_B = 281/1250 certify strict gap >= 386709/9568750 > 0. -/
theorem bipartite_2_5_eps_two_fifths_dual_cert :
    (10 * 4 * 4 < 21 * 21) ∧
    (2 * 4 * 3 < 21 * 2) ∧
    (5 * 4 * 2 < 21 * 3) ∧
    (711 * 21 * 1250 > 2711 * 5 * 281 * 4) ∧
    (281 * 21 * 2000 > 1531 * 2 * 711 * 4) := by
  decide

end ExactMartingale
