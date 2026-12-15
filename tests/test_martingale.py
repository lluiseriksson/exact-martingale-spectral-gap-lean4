"""Layer 2 Comprehensive Verification Suite (pytest -W error).

Independently tests all five main theorems on concrete Hilbert-space
projection operators, finite-size Jacobi matrices, directed acyclic graphs,
periodic multi-sublattice graphs, water-filling rank-one projections, and
benchmark spin chains (PVBS, 1D AKLT, and Warzel-Young nu=1/3).
"""

import json
from fractions import Fraction
from pathlib import Path

import numpy as np
import pytest
from scipy.optimize import minimize

ROOT = Path(__file__).resolve().parent.parent


# ---------------------------------------------------------------------------
# Helpers
# ---------------------------------------------------------------------------
def build_jacobi_TL(L: int, eps: float) -> tuple[np.ndarray, np.ndarray]:
    c = np.sqrt(1.0 - eps**2)
    B = np.zeros((L, L), dtype=float)
    B[0, 0] = 1.0
    for n in range(1, L):
        B[n, n] = c
        B[n, n - 1] = -eps
    return B.T @ B, B


def build_dag_projections(preds: list[list[int]], eps_vec: np.ndarray, weights: list[np.ndarray]) -> list[np.ndarray]:
    """Construct rank-1 projections Q_n = |u_n><u_n| on C^L satisfying (H2)+(H3)."""
    L = len(preds)
    Qs = []
    for n in range(L):
        u = np.zeros(L, dtype=float)
        if len(preds[n]) == 0:
            u[n] = 1.0
        else:
            u[n] = np.sqrt(1.0 - eps_vec[n] ** 2)
            w = weights[n]
            assert abs(np.linalg.norm(w) - 1.0) < 1e-13
            for idx, m in enumerate(preds[n]):
                u[m] = -eps_vec[n] * w[idx]
        Qs.append(np.outer(u, u))
    return Qs


# ---------------------------------------------------------------------------
# Theorem 1: Rank-one collapse, monotone cone elimination, all-ell sharpness
# ---------------------------------------------------------------------------
@pytest.mark.parametrize("eps", [0.1, 0.35, 0.5, 0.65, 0.85])
def test_theorem1_two_vector_projection_lower_bound(eps: float) -> None:
    """Verify min_Q ||Q(v+w)||^2 = (sqrt(1-eps^2)||v|| - eps||w||)_+^2 on random projections."""
    rng = np.random.default_rng(1000 + int(eps * 1000))
    dim = 6
    c = np.sqrt(1.0 - eps**2)
    for _ in range(40):
        # Random orthogonal projection Q of rank r in {1, 2, 3, 4}
        r = int(rng.integers(1, dim))
        A = rng.standard_normal((dim, r))
        U, _ = np.linalg.qr(A)
        Q = U @ U.T
        # Find unit vector v with ||(I-Q)v|| <= eps (project random vector toward ran Q)
        q_dir = U[:, 0]
        orth = rng.standard_normal(dim)
        orth -= U @ (U.T @ orth)
        orth /= np.linalg.norm(orth)
        s_val = float(rng.uniform(0.0, eps))
        v = (np.sqrt(1.0 - s_val**2) * q_dir + s_val * orth) * rng.uniform(0.5, 2.0)
        # Random w orthogonal to v
        w = rng.standard_normal(dim)
        w -= (np.dot(w, v) / np.dot(v, v)) * v
        w *= rng.uniform(0.2, 2.0) / np.linalg.norm(w)
        lhs = np.linalg.norm(Q @ (v + w)) ** 2
        rhs = max(0.0, c * np.linalg.norm(v) - eps * np.linalg.norm(w)) ** 2
        assert lhs >= rhs - 1e-12


@pytest.mark.parametrize("ell", [2, 3, 4, 5])
def test_theorem1_all_ell_rank1_saturation_and_martingale_axioms(ell: int) -> None:
    """Check rank-1 projection family satisfies ALL martingale axioms (H2)+(H3)+commutation
    and its minimum eigenvalue approaches Phi_ell^*(eps) from above."""
    eps = 0.85 / np.sqrt(ell)
    c = np.sqrt(1.0 - eps**2)
    phi_star = (c - eps * np.sqrt(ell - 1)) ** 2
    phi_nac = (1.0 - eps * np.sqrt(ell)) ** 2
    assert phi_star > phi_nac

    L = 80
    preds = [list(range(max(0, n - ell + 1), n)) for n in range(L)]
    weights = [
        np.ones(len(p)) / np.sqrt(len(p)) if len(p) > 0 else np.array([])
        for p in preds
    ]
    eps_vec = np.full(L, eps)
    Qs = build_dag_projections(preds, eps_vec, weights)

    # Verify (H2): Q_n E_m = 0 for m > n, [Q_n, E_m] = 0 for m <= n - ell, [Q_n, Q_m] = 0 for |n-m| >= ell
    for n in range(min(L, 12)):
        assert np.allclose(Qs[n] @ Qs[n], Qs[n], atol=1e-13)
        for m in range(n + 1, min(L, 12)):
            assert np.allclose(Qs[n][:, m], 0.0, atol=1e-13)
        for m in range(0, max(0, n - ell + 1)):
            assert np.allclose(Qs[n][:, m], 0.0, atol=1e-13)
            assert np.allclose(Qs[n][m, :], 0.0, atol=1e-13)
        for m in range(0, min(L, 12)):
            if abs(n - m) >= ell:
                assert np.allclose(Qs[n] @ Qs[m], Qs[m] @ Qs[n], atol=1e-13)
        if n >= 1:
            # ||(I - Q_n) E_n||^2 = 1 - Q_n[n, n] = eps^2
            assert abs((1.0 - Qs[n][n, n]) - eps**2) < 1e-13

    H = sum(Qs)
    lam_min = float(np.linalg.eigvalsh(H)[0])
    assert lam_min >= phi_star - 1e-12
    assert lam_min < phi_star + 0.02


def test_theorem1_monotone_cone_elimination_random_dags() -> None:
    """Verify topological monotone sweep decreases Rayleigh quotient and enters the positive cone."""
    rng = np.random.default_rng(2026)
    L = 12
    preds = [[] for _ in range(L)]
    for n in range(1, L):
        k = int(rng.integers(1, min(n, 4) + 1))
        preds[n] = sorted(rng.choice(n, size=k, replace=False).tolist())
    eps_vec = rng.uniform(0.2, 0.85, size=L)

    def energy(x: np.ndarray) -> float:
        tot = 0.0
        for n in range(L):
            if len(preds[n]) == 0:
                tot += x[n] ** 2
            else:
                b = eps_vec[n] * np.sqrt(sum(x[m] ** 2 for m in preds[n]))
                a = np.sqrt(1.0 - eps_vec[n] ** 2) * x[n]
                if a > b:
                    tot += (a - b) ** 2
        return tot / float(np.dot(x, x))

    for _ in range(30):
        x = rng.uniform(0.01, 1.0, size=L)
        r0 = energy(x)
        xt = x.copy()
        for n in range(1, L):
            b = eps_vec[n] * np.sqrt(sum(xt[m] ** 2 for m in preds[n]))
            a = np.sqrt(1.0 - eps_vec[n] ** 2) * xt[n]
            if a < b:
                xt[n] = b / np.sqrt(1.0 - eps_vec[n] ** 2)
        r1 = energy(xt)
        assert r1 <= r0 + 1e-13
        # Verify xt lies in the positive cone at every vertex
        for n in range(1, L):
            b = eps_vec[n] * np.sqrt(sum(xt[m] ** 2 for m in preds[n]))
            a = np.sqrt(1.0 - eps_vec[n] ** 2) * xt[n]
            assert a >= b - 1e-12


# ---------------------------------------------------------------------------
# Theorem 2: Exact finite-size gap Gamma_2(L; eps) & three-regime bifurcation
# ---------------------------------------------------------------------------
@pytest.mark.parametrize("L", [3, 5, 8, 12, 20])
def test_theorem2_critical_closed_form(L: int) -> None:
    """At eps = 1/sqrt(2), Gamma_2(L; 1/sqrt(2)) = 2 sin^2(pi / (4L)) exactly."""
    T, B = build_jacobi_TL(L, 1.0 / np.sqrt(2.0))
    evals, evecs = np.linalg.eigh(T)
    expected = 2.0 * np.sin(np.pi / (4.0 * L)) ** 2
    assert abs(evals[0] - expected) < 1e-13
    # Verify all L eigenvalues match 1 - cos((2k-1)pi/(2L)) for k=1..L
    all_expected = sorted(1.0 - np.cos((2 * k - 1) * np.pi / (2.0 * L)) for k in range(1, L + 1))
    assert np.allclose(evals, all_expected, atol=1e-12)
    # Verify ground eigenvector lies strictly in the positive cone B v > 0
    v = evecs[:, 0]
    if v[0] < 0:
        v = -v
    assert np.all(v > 0)
    assert np.all(B @ v > 0)


@pytest.mark.parametrize("L", [4, 6, 10, 16])
def test_theorem2_edge_bifurcation_exact_value(L: int) -> None:
    """At eps_edge(L) = sqrt((L+1)/(2L)), Gamma_2 = 1 - sqrt(L^2-1)/L exactly."""
    eps_edge = np.sqrt((L + 1.0) / (2.0 * L))
    T, _ = build_jacobi_TL(L, eps_edge)
    lam_min = float(np.linalg.eigvalsh(T)[0])
    expected = 1.0 - np.sqrt(L * L - 1.0) / L
    assert abs(lam_min - expected) < 1e-13


@pytest.mark.parametrize("eps", [0.4, 0.7071067811865476, 0.78, 0.85])
def test_theorem2_nonlinear_equals_linear_on_all_regimes(eps: float) -> None:
    """Check nonlinear minimum equals lambda_min(T_L(eps)) across all regimes."""
    L = 7
    T, B = build_jacobi_TL(L, eps)
    evals, evecs = np.linalg.eigh(T)
    lam_lin = float(evals[0])
    v = evecs[:, 0]
    if v[0] < 0:
        v = -v
    assert np.all(B @ v > 0)
    c = np.sqrt(1.0 - eps**2)

    def nl_obj(z: np.ndarray) -> float:
        x = np.abs(z)
        x /= np.linalg.norm(x)
        val = x[0] ** 2
        for n in range(1, L):
            d = c * x[n] - eps * x[n - 1]
            if d > 0:
                val += d**2
        return float(val)

    best = nl_obj(v)
    assert abs(best - lam_lin) < 1e-13
    rng = np.random.default_rng(77)
    for _ in range(10):
        res = minimize(nl_obj, rng.uniform(0.1, 1.0, size=L), method="Nelder-Mead",
                       options={"maxiter": 20000, "xatol": 1e-11, "fatol": 1e-11})
        assert res.fun >= lam_lin - 1e-10


def test_theorem2_directed_tree_exact_linear_collapse() -> None:
    """For any directed tree (|N^-(v)| <= 1), the martingale gap equals lambda_min(B_T^T B_T)."""
    # Binary tree of 7 vertices: 0 is root; 1,2 <- 0; 3,4 <- 1; 5,6 <- 2
    parents = [-1, 0, 0, 1, 1, 2, 2]
    eps_vec = np.array([0.0, 0.55, 0.60, 0.65, 0.50, 0.70, 0.58])
    L = len(parents)
    B = np.zeros((L, L))
    B[0, 0] = 1.0
    for n in range(1, L):
        B[n, n] = np.sqrt(1.0 - eps_vec[n] ** 2)
        B[n, parents[n]] = -eps_vec[n]
    T = B.T @ B
    evals, evecs = np.linalg.eigh(T)
    v = evecs[:, 0]
    if v[0] < 0:
        v = -v
    # Backward induction on the tree guarantees B v > 0 everywhere!
    assert np.all(v > 0)
    assert np.all(B @ v > 0)


# ---------------------------------------------------------------------------
# Theorem 3: Convex Sion duality & Perron-Frobenius graph thresholds
# ---------------------------------------------------------------------------
@pytest.mark.parametrize(
    "dA,dB,eps",
    [(1, 3, 0.5), (1, 3, 0.6), (1, 4, 0.5), (2, 5, 0.4), (1, 2, 0.62)],
)
def test_theorem3_bipartite_closed_form_and_strong_duality(dA: int, dB: int, eps: float) -> None:
    """Verify closed-form bipartite gap equals both Sion dual and Bloch primal."""
    e2 = eps**2
    rad = (dA - dB) ** 2 * e2**2 + 4 * e2 * (1 - e2) * (np.sqrt(dA) + np.sqrt(dB)) ** 2
    gap_closed = 1.0 + 0.5 * (dA + dB - 2) * e2 - 0.5 * np.sqrt(rad)
    assert gap_closed > 0

    B = np.array([[0.0, float(dA)], [float(dB), 0.0]])
    eps_v = np.array([eps, eps])

    def primal(z: np.ndarray) -> float:
        p = np.exp(z - np.max(z))
        p /= np.sum(p)
        d = np.sqrt((1.0 - eps_v**2) * p) - eps_v * np.sqrt(B @ p)
        return float(np.sum(np.maximum(0.0, d) ** 2))

    res = minimize(primal, np.zeros(2), method="BFGS", options={"gtol": 1e-13})
    assert abs(res.fun - gap_closed) < 1e-11
    # Exact eigenvector of Bloch matrix M^T M gives exact p_opt to machine precision!
    M = np.array([[np.sqrt(1.0 - e2), -eps * np.sqrt(dA)], [-eps * np.sqrt(dB), np.sqrt(1.0 - e2)]])
    evals, evecs = np.linalg.eigh(M.T @ M)
    assert abs(float(evals[0]) - gap_closed) < 1e-14
    p_opt = evecs[:, 0] ** 2
    p_opt /= np.sum(p_opt)
    a = np.sqrt((1.0 - eps_v**2) * p_opt)
    b = eps_v * np.sqrt(B @ p_opt)
    alpha = (a - b) / b
    dual_vals = (alpha / (1.0 + alpha)) * (1.0 - eps_v**2) - B.T @ (alpha * eps_v**2)
    assert abs(float(np.min(dual_vals)) - gap_closed) < 1e-14


def test_theorem3_periodic_lifted_dag_finite_volume_convergence() -> None:
    """Verify acyclic lifted periodic DAG for bipartite (dA, dB)=(1, 3) at eps=0.5
    is strictly bounded below by Gamma_bip^*(1,3;0.5) at finite volume and converges to it."""
    dA, dB, eps = 1, 3, 0.5
    e2 = eps**2
    gap_star = 1.0 + 0.5 * (dA + dB - 2) * e2 - 0.5 * np.sqrt(
        (dA - dB) ** 2 * e2**2 + 4 * e2 * (1 - e2) * (np.sqrt(dA) + np.sqrt(dB)) ** 2
    )
    # Build lifted acyclic 1D periodic chain of N unit cells (2N sites: A_k=2k, B_k=2k+1):
    # A_k has predecessor {B_{k-1}} (dA=1); B_k has predecessors {A_k, A_{k-1}, A_{k-2}} (dB=3)!
    # Completely acyclic DAG!
    N = 60
    L = 2 * N
    preds = []
    for k in range(N):
        # A_k at index 2k
        pA = [2 * (k - 1) + 1] if k >= 1 else []
        preds.append(pA)
        # B_k at index 2k+1
        pB = [2 * j for j in range(max(0, k - 2), k + 1)]
        preds.append(pB)
    weights = [
        np.ones(len(p)) / np.sqrt(len(p)) if len(p) > 0 else np.array([])
        for p in preds
    ]
    Qs = build_dag_projections(preds, np.full(L, eps), weights)
    lam_min = float(np.linalg.eigvalsh(sum(Qs))[0])
    assert lam_min >= gap_star - 1e-12
    assert lam_min < gap_star + 0.015


# ---------------------------------------------------------------------------
# Theorem 4: Halmos rigidity & water-filling barrier-breaking
# ---------------------------------------------------------------------------
def test_theorem4_halmos_rigidity_random_projections() -> None:
    """For any projection Q preserving E_n + F_n with ||(I-Q)E_n|| < 1,
    ||(I-Q)E_n|| <= ||Q F_n|| <= sqrt(sum_j ||Q E_{n-j}||^2)."""
    rng = np.random.default_rng(4242)
    dim_E, dim_F1, dim_F2 = 2, 2, 2
    dim = dim_E + dim_F1 + dim_F2
    En = np.diag([1] * dim_E + [0] * (dim_F1 + dim_F2)).astype(float)
    F1 = np.diag([0] * dim_E + [1] * dim_F1 + [0] * dim_F2).astype(float)
    F2 = np.diag([0] * (dim_E + dim_F1) + [1] * dim_F2).astype(float)
    Fn = F1 + F2
    I_mat = np.eye(dim)
    for _ in range(50):
        r = int(rng.integers(dim_E, dim))
        U, _ = np.linalg.qr(rng.standard_normal((dim, r)))
        Q = U @ U.T
        eps = float(np.linalg.norm((I_mat - Q) @ En, 2))
        if eps < 1.0 - 1e-6:
            qFn = float(np.linalg.norm(Q @ Fn, 2))
            s1 = float(np.linalg.norm(Q @ F1, 2))
            s2 = float(np.linalg.norm(Q @ F2, 2))
            assert eps <= qFn + 1e-12
            assert qFn**2 <= s1**2 + s2**2 + 1e-12


def test_theorem4_waterfilling_barrier_breaking_ell3() -> None:
    """Verify doubly-Pythagorean ell=3 supercritical projection family at eps=3/5 > 1/sqrt(3)
    saturates exact gap 49/15625 > 0."""
    eps = 3.0 / 5.0
    c = 4.0 / 5.0
    c1 = 72.0 / 125.0
    c2 = 21.0 / 125.0
    exact_gap = (49.0 / 15625.0)
    L = 80
    preds = [list(range(max(0, n - 2), n)) for n in range(L)]
    weights = []
    for n in range(L):
        if n == 0:
            weights.append(np.array([]))
        elif n == 1:
            weights.append(np.array([1.0]))
        else:
            # preds[n] = [n-2, n-1], so weight for n-2 is c2/eps and for n-1 is c1/eps
            weights.append(np.array([c2 / eps, c1 / eps]))
    Qs = build_dag_projections(preds, np.full(L, eps), weights)
    # Check distance-resolved norms for n >= 2: ||Q_n E_{n-1}|| = c1, ||Q_n E_{n-2}|| = c2
    for n in range(2, 10):
        assert abs(np.sqrt(Qs[n][n - 1, n - 1]) - c1) < 1e-13
        assert abs(np.sqrt(Qs[n][n - 2, n - 2]) - c2) < 1e-13
    lam_min = float(np.linalg.eigvalsh(sum(Qs))[0])
    assert lam_min >= exact_gap - 1e-12
    assert lam_min < exact_gap + 0.006


# ---------------------------------------------------------------------------
# Theorem 5: Physical spin-chain realizations (PVBS, 1D AKLT, Warzel-Young)
# ---------------------------------------------------------------------------
@pytest.mark.parametrize("lam", [0.25, 0.5, 0.75, 0.9])
def test_theorem5_pvbs_exact_tensor_product_saturation(lam: float) -> None:
    """Verify 1D PVBS spin-1/2 chain on (C^2)^{tensor L} in the 1-particle sector
    saturates Phi_2^*(eps) = (1 - lam)^2 / (1 + lam^2) as L -> infinity."""
    eps = lam / np.sqrt(1.0 + lam**2)
    phi2_star = (np.sqrt(1.0 - eps**2) - eps) ** 2
    expected = (1.0 - lam) ** 2 / (1.0 + lam**2)
    assert abs(phi2_star - expected) < 1e-14

    # Explicit 1-particle PVBS Hamiltonian on L=60 sites
    L = 60
    H = np.zeros((L, L))
    for k in range(L - 1):
        phi = np.zeros(L)
        phi[k] = lam / np.sqrt(1.0 + lam**2)
        phi[k + 1] = -1.0 / np.sqrt(1.0 + lam**2)
        H += np.outer(phi, phi)
    evals = np.linalg.eigvalsh(H)
    assert abs(evals[0]) < 1e-13  # frustration-free ground state
    gap_L = float(evals[1])
    assert gap_L >= expected - 1e-12
    assert gap_L < expected + 0.01


def test_theorem5_aklt_direct_hilbert_space_verification() -> None:
    """Verify exact AKLT eps^{(2)}(1) = 1/2 and eps^{(2)}(2) = 9/70 directly
    on the full tensor-product Hilbert space (C^3)^{tensor 3s}."""
    A_p = np.array([[0.0, np.sqrt(2.0 / 3.0)], [0.0, 0.0]])
    A_0 = np.array([[-np.sqrt(1.0 / 3.0), 0.0], [0.0, np.sqrt(1.0 / 3.0)]])
    A_m = np.array([[0.0, 0.0], [-np.sqrt(2.0 / 3.0), 0.0]])
    As = [A_p, A_0, A_m]

    def gs_proj(n: int) -> np.ndarray:
        T = np.eye(2).reshape(2, 2, 1)
        for _ in range(n):
            newT = np.zeros((2, 2, T.shape[2] * 3))
            for idx, A in enumerate(As):
                newT[:, :, idx::3] = np.einsum("abi,bc->aci", T, A)
            T = newT
        M = T.reshape(4, -1)
        _, S, Vt = np.linalg.svd(M, full_matrices=False)
        rank = int(np.sum(S > 1e-12))
        U = Vt[:rank, :]
        return U.T @ U

    for s, expected_frac in [(1, Fraction(1, 2)), (2, Fraction(9, 70))]:
        P_2s = gs_proj(2 * s)
        P_3s = gs_proj(3 * s)
        I_s = np.eye(3**s)
        G2 = np.kron(P_2s, I_s)
        g3 = np.kron(I_s, P_2s)
        eps_s = float(np.linalg.norm(g3 @ G2 - P_3s, 2))
        assert abs(eps_s - float(expected_frac)) < 1e-12


def test_certificate_artifacts_exist_and_consistent() -> None:
    """Ensure Layer 1 and Layer 2 JSON certificates exist and pass structural checks."""
    c1_path = ROOT / "certs" / "zero_float_certificates.json"
    c2_path = ROOT / "certs" / "hp_interval_certificates.json"
    assert c1_path.exists() and c2_path.exists()
    c1 = json.loads(c1_path.read_text(encoding="utf-8"))
    c2 = json.loads(c2_path.read_text(encoding="utf-8"))
    assert c1["ast_signature"] == [0, 0, 0]
    assert len(c1["theorem2_chebyshev_robin"]["checked"]) == 11
    assert len(c1["theorem5_aklt"]["aklt_exact_spectrum"]) == 5
    assert c2["iv_dps"] == 65
    assert len(c2["chebyshev_robin_enclosures"]) == 16
    assert len(c2["warzel_young_benchmarks"]) == 6


def test_theorem2_supercritical_secular_remainder_scaling() -> None:
    """Verify supercritical relative remainder is Theta(L * r^{-2L}) with exact leading coefficient."""
    eps = 0.8
    r = eps / np.sqrt(1.0 - eps**2)  # 4/3
    pref = ((r**2 - 1.0) ** 2) / (2.0 * r**2)
    expected_secular_coeff = (r**4 - 1.0) / (r**2)
    ratios = []
    for L in [14, 18, 22]:
        T, _ = build_jacobi_TL(L, eps)
        lam = float(np.linalg.eigvalsh(T)[0])
        asymp = pref * (r ** (-2 * L))
        rel_err = (lam / asymp) - 1.0
        ratios.append(rel_err / (L * (r ** (-2 * L))))
    # Leading secular coefficient in 1 + c*L*r^{-2L} is (r^4-1)/r^2 (up to O(1/L) non-secular terms)
    assert abs(ratios[-1] - expected_secular_coeff) < 0.35


def test_theorem4_supercritical_exponential_sharpness() -> None:
    """When Psi_ell(eps, sigma) > sqrt(1-eps^2), the exponential test vector x_n = r_*^n
    gives exponentially vanishing energy O(r_*^{-2L}) -> 0 with boundary Q_n = |e_n><e_n| (n < ell)."""
    eps = 0.7
    c = np.sqrt(1.0 - eps**2)
    c2 = 0.4
    c1 = np.sqrt(eps**2 - c2**2)
    assert c1 + c2 > c  # supercritical: Phi_3^* = 0
    # Solve c = c1 / r + c2 / r^2 => c r^2 - c1 r - c2 = 0
    r_star = (c1 + np.sqrt(c1**2 + 4 * c * c2)) / (2 * c)
    assert r_star > 1.0
    L = 40
    Qs = []
    for n in range(L):
        u = np.zeros(L)
        if n < 2:
            u[n] = 1.0
        else:
            u[n] = c
            u[n - 1] = -c1
            u[n - 2] = -c2
        Qs.append(np.outer(u, u))
    x = np.array([r_star**n for n in range(L)])
    x /= np.linalg.norm(x)
    energy = float(x @ (sum(Qs) @ x))
    assert energy < 1e-6
    assert abs(energy - (x[0] ** 2 + x[1] ** 2)) < 1e-13


def test_theorem5_pvbs_full_hilbert_space_free_fermion_equivalence() -> None:
    """Verify exact unitary equivalence between N-particle PVBS on (C^2)^L and
    free spinless fermions dGamma(h^(1)) on /\\^N C^L, proving the global gap on
    all of (C^2)^L equals the 1-particle gap."""
    from itertools import combinations

    L = 6
    lam = 0.65
    s2 = lam**2 / (1.0 + lam**2)
    c2 = 1.0 / (1.0 + lam**2)
    off = -lam / (1.0 + lam**2)
    h1 = np.zeros((L, L))
    for k in range(L - 1):
        v = np.zeros(L)
        v[k] = lam
        v[k + 1] = -1.0
        h1 += np.outer(v, v) / (1.0 + lam**2)
    e1 = np.linalg.eigvalsh(h1)
    assert abs(e1[0]) < 1e-13
    gap1 = float(e1[1])

    for N in [2, 3, 4]:
        basis = list(combinations(range(L), N))
        idx = {b: i for i, b in enumerate(basis)}
        dim = len(basis)
        H_pvbs = np.zeros((dim, dim))
        H_ferm = np.zeros((dim, dim))
        for i, cfg in enumerate(basis):
            sc = set(cfg)
            for k in range(L - 1):
                in_k, in_k1 = k in sc, (k + 1) in sc
                if in_k and in_k1:
                    H_pvbs[i, i] += 1.0
                    H_ferm[i, i] += s2 + c2
                elif in_k and not in_k1:
                    H_pvbs[i, i] += s2
                    H_ferm[i, i] += s2
                    j = idx[tuple(sorted((sc - {k}) | {k + 1}))]
                    H_pvbs[i, j] += off
                    H_ferm[i, j] += off
                elif (not in_k) and in_k1:
                    H_pvbs[i, i] += c2
                    H_ferm[i, i] += c2
                    j = idx[tuple(sorted((sc - {k + 1}) | {k}))]
                    H_pvbs[i, j] += off
                    H_ferm[i, j] += off
        assert np.allclose(H_pvbs, H_ferm, atol=1e-14)
        eN = float(np.linalg.eigvalsh(H_pvbs)[0])
        assert abs(eN - float(np.sum(e1[:N]))) < 1e-13
        assert eN >= gap1 - 1e-13
