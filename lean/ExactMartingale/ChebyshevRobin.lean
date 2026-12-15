/-
  ExactMartingale/ChebyshevRobin.lean
  Pure-Init Lean 4.36.0 all-L inductive formalization of Theorem 2:
  - Recursive integer Chebyshev polynomials U_n(z) and T_n(z)
  - Exact tridiagonal Chebyshev-Robin determinant D_L(z, r) = U_L(z) - r^2 * U_{L-2}(z)
    proved by induction for ALL L >= 2 and ALL z, r in Z!
  - Exact critical factorization D_L(z, 1) = 2 * T_L(z) for ALL L >= 2
  - Exact finite-size edge-mode bifurcation D_L(1, r) = (L + 1) - r^2 * (L - 1) for ALL L >= 2
-/

namespace ExactMartingale

/-- Chebyshev polynomial of the second kind U_n(z) over Z. -/
def chebU : Nat → Int → Int
  | 0, _ => 1
  | 1, z => 2 * z
  | n + 2, z => 2 * z * chebU (n + 1) z - chebU n z

/-- Chebyshev polynomial of the first kind T_n(z) over Z. -/
def chebT : Nat → Int → Int
  | 0, _ => 1
  | 1, z => z
  | n + 2, z => 2 * z * chebT (n + 1) z - chebT n z

/-- Leading principal minors d_k(z, r) of the L x L tridiagonal matrix
    with diagonal (2z + r, 2z, ..., 2z, 2z - r) and off-diagonals -1. -/
def leadingMinor : Nat → Int → Int → Int
  | 0, _, _ => 1
  | 1, z, r => 2 * z + r
  | n + 2, z, r => 2 * z * leadingMinor (n + 1) z r - leadingMinor n z r

/-- Full determinant D_L(z, r) for L = m + 2 >= 2:
    D_{m+2}(z, r) = (2z - r) * d_{m+1}(z, r) - d_m(z, r). -/
def robinDet (m : Nat) (z r : Int) : Int :=
  (2 * z - r) * leadingMinor (m + 1) z r - leadingMinor m z r

/-- All-n evaluation U_n(1) = n + 1. -/
theorem chebU_at_one (n : Nat) : chebU n 1 = (n : Int) + 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => rfl
    | 1 => rfl
    | k + 2 =>
      simp only [chebU]
      have h1 := ih (k + 1) (by omega)
      have h0 := ih k (by omega)
      rw [h1, h0]
      omega

/-- All-n evaluation T_n(1) = 1. -/
theorem chebT_at_one (n : Nat) : chebT n 1 = 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => rfl
    | 1 => rfl
    | k + 2 =>
      simp only [chebT]
      have h1 := ih (k + 1) (by omega)
      have h0 := ih k (by omega)
      rw [h1, h0]
      omega

/-- All-n critical Chebyshev identity: U_{n+2}(z) - U_n(z) = 2 * T_{n+2}(z). -/
theorem chebU_sub_eq_two_chebT (n : Nat) (z : Int) :
    chebU (n + 2) z - chebU n z = 2 * chebT (n + 2) z := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 =>
      simp only [chebU, chebT]
      have hz : 2 * z * (2 * z) = 2 * (2 * z * z) := by
        rw [Int.mul_left_comm (2 * z) 2 z]
      rw [Int.mul_sub, hz]
      omega
    | 1 =>
      simp only [chebU, chebT]
      have h3 : 2 * z * (2 * z) = 2 * (2 * z * z) := by
        rw [Int.mul_left_comm (2 * z) 2 z]
      rw [h3]
      simp only [Int.mul_sub]
      have h4 : 2 * z * (2 * (2 * z * z)) = 2 * (2 * z * (2 * z * z)) := by
        rw [Int.mul_left_comm (2 * z) 2 (2 * z * z)]
      have h5 : 2 * z * 1 = 2 * z := Int.mul_one (2 * z)
      rw [h4, h5]
      omega
    | k + 2 =>
      have h1 := ih (k + 1) (by omega)
      have h0 := ih k (by omega)
      change (2 * z * chebU (k + 3) z - chebU (k + 2) z) -
             (2 * z * chebU (k + 1) z - chebU k z) =
             2 * (2 * z * chebT (k + 3) z - chebT (k + 2) z)
      have hl : (2 * z * chebU (k + 3) z - chebU (k + 2) z) -
                (2 * z * chebU (k + 1) z - chebU k z) =
                2 * z * (chebU (k + 3) z - chebU (k + 1) z) -
                (chebU (k + 2) z - chebU k z) := by
        rw [Int.mul_sub]
        omega
      rw [hl, h1, h0]
      rw [Int.mul_sub, Int.mul_left_comm (2 * z) 2 (chebT (k + 3) z)]

/-- All-k exact decomposition of leading principal minors:
    d_{k+1}(z, r) = U_{k+1}(z) + r * U_k(z) for ALL k : Nat. -/
theorem leadingMinor_decomp (k : Nat) (z r : Int) :
    leadingMinor (k + 1) z r = chebU (k + 1) z + r * chebU k z := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 =>
      simp only [leadingMinor, chebU]
      omega
    | 1 =>
      simp only [leadingMinor, chebU]
      rw [Int.mul_add, Int.mul_comm (2 * z) r]
      omega
    | j + 2 =>
      have h1 := ih (j + 1) (by omega)
      have h0 := ih j (by omega)
      change 2 * z * leadingMinor (j + 2) z r - leadingMinor (j + 1) z r =
             (2 * z * chebU (j + 2) z - chebU (j + 1) z) +
             r * (2 * z * chebU (j + 1) z - chebU j z)
      rw [h1, h0]
      rw [Int.mul_add, Int.mul_sub, Int.mul_left_comm (2 * z) r (chebU (j + 1) z)]
      have heq : j + 1 + 1 = j + 2 := rfl
      rw [heq]
      omega

/-- MASTER THEOREM 2 (Algebraic Core, ALL L = m + 2 >= 2):
    det((T_L - lambda I)/a) = U_L(z) - r^2 * U_{L-2}(z)
    for EVERY L >= 2 and EVERY z, r in Z! -/
theorem chebyshev_robin_det_all_L (m : Nat) (z r : Int) :
    robinDet m z r = chebU (m + 2) z - r * r * chebU m z := by
  unfold robinDet
  cases m with
  | zero =>
    simp only [leadingMinor, chebU]
    rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_one, Int.mul_comm (2 * z) r]
    omega
  | succ k =>
    have h1 := leadingMinor_decomp (k + 1) z r
    have h0 := leadingMinor_decomp k z r
    rw [h1, h0]
    change (2 * z - r) * (chebU (k + 2) z + r * chebU (k + 1) z) -
           (chebU (k + 1) z + r * chebU k z) =
           (2 * z * chebU (k + 2) z - chebU (k + 1) z) - r * r * chebU (k + 1) z
    have hrec : 2 * z * chebU (k + 1) z - chebU k z = chebU (k + 2) z := rfl
    have hmul1 : 2 * z * (r * chebU (k + 1) z) = r * (2 * z * chebU (k + 1) z) := by
      rw [Int.mul_left_comm]
    have hmul2 : r * (r * chebU (k + 1) z) = r * r * chebU (k + 1) z := by
      rw [Int.mul_assoc]
    rw [Int.sub_mul, Int.mul_add, Int.mul_add, hmul1, hmul2]
    have hsub : r * (2 * z * chebU (k + 1) z) - r * chebU k z = r * chebU (k + 2) z := by
      rw [← Int.mul_sub, hrec]
    omega

/-- Theorem 2(b) (ALL L >= 2): At the critical point r = 1 (eps = 1/sqrt(2)),
    the characteristic polynomial factors identically as D_L(z, 1) = 2 * T_L(z). -/
theorem critical_det_all_L (m : Nat) (z : Int) :
    robinDet m z 1 = 2 * chebT (m + 2) z := by
  rw [chebyshev_robin_det_all_L]
  simp only [Int.one_mul]
  exact chebU_sub_eq_two_chebT m z

/-- Theorem 2(c) (ALL L >= 2): Exact finite-size edge-mode bifurcation polynomial
    at z = 1 (zero momentum theta = 0):
    D_L(1, r) = (L + 1) - r^2 * (L - 1). -/
theorem edge_bifurcation_all_L (m : Nat) (r : Int) :
    robinDet m 1 r = ((m + 2 : Nat) : Int) + 1 - r * r * (((m + 2 : Nat) : Int) - 1) := by
  rw [chebyshev_robin_det_all_L, chebU_at_one (m + 2), chebU_at_one m]
  have h1 : ((m + 2 : Nat) : Int) - 1 = (m : Int) + 1 := by omega
  rw [h1]

/-- Exact finite-size bifurcation discriminant identity for ALL L. -/
theorem edge_bifurcation_four_a_sq (L : Int) :
    (L + 1) * (L - 1) = L * L - 1 := by
  rw [Int.add_mul, Int.mul_sub, Int.mul_one, Int.one_mul]
  omega

end ExactMartingale
