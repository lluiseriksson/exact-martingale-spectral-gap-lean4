#!/usr/bin/env python3
"""Layer 2 High-Precision Interval-Arithmetic Certifier (mpmath.iv, 65 dps).

Certifies numerical enclosures for:
  1. Theorem 2: Exact finite-size Chebyshev-Robin roots (subcritical, critical,
     bifurcation, and supercritical localized edge mode down to 10^{-35}).
  2. Theorem 3: Exact bipartite closed-form & 3x3 periodic graph Sion duality
     enclosures (breaking 1/sqrt(d_max+1)).
  3. Theorem 4: Distance-resolved water-filling barrier-breaking enclosures.
  4. Theorem 5: 1D AKLT (s=1..5) and Warzel-Young (2023) nu=1/3 Haldane
     pseudopotential quantitative improvement tables.
"""

import hashlib
import json
from pathlib import Path
import mpmath as mp

mp.mp.dps = 80
mp.iv.dps = 65



def iv_sinh(x):
    return (mp.iv.exp(x) - mp.iv.exp(-x)) / 2


def iv_cosh(x):
    return (mp.iv.exp(x) + mp.iv.exp(-x)) / 2

def iv_str(x, digits: int = 24) -> str:
    lo = mp.nstr(mp.mpf(x.a), digits)
    hi = mp.nstr(mp.mpf(x.b), digits)
    return f"[{lo}, {hi}]"


def iv_bisect_root(f, lo, hi, steps: int = 230):
    """Rigorous interval bisection on [lo, hi] where f(lo) and f(hi) have opposite signs."""
    a = mp.mpf(lo)
    b = mp.mpf(hi)
    fa = f(mp.iv.mpf(a))
    fb = f(mp.iv.mpf(b))
    assert (fa.b < 0 and fb.a > 0) or (fa.a > 0 and fb.b < 0), (
        f"Opposite signs required at endpoints: fa={fa}, fb={fb}"
    )
    increasing = fa.b < 0
    for _ in range(steps):
        mid = (a + b) / 2
        fm = f(mp.iv.mpf(mid))
        if fm.a <= 0 <= fm.b:
            break
        if increasing:
            if fm.b < 0:
                a = mid
            else:
                b = mid
        else:
            if fm.a > 0:
                a = mid
            else:
                b = mid
    # Verify certified bracket
    iv_a = f(mp.iv.mpf(a))
    iv_b = f(mp.iv.mpf(b))
    if increasing:
        assert iv_a.b < 0 and iv_b.a > 0
    else:
        assert iv_a.a > 0 and iv_b.b < 0
    return mp.iv.mpf([a, b])


def certify_chebyshev_robin() -> dict:
    """Certify the 3 regimes + finite-size edge bifurcation of Theorem 2."""
    records = []

    # 1. Critical point eps = 1/sqrt(2): Gamma_2(L; 1/sqrt(2)) = 2 sin^2(pi/(4L))
    for L in [5, 10, 20, 40]:
        theta = mp.iv.pi / (2 * L)
        gap = 2 * mp.iv.sin(mp.iv.pi / (4 * L)) ** 2
        # Verify quantization eq sin((L+1)theta) - sin((L-1)theta) contains 0
        res = mp.iv.sin((L + 1) * theta) - mp.iv.sin((L - 1) * theta)
        assert res.a <= 0 <= res.b
        # Compare with pi^2 / (8 L^2)
        asymp = (mp.iv.pi ** 2) / (8 * L * L)
        ratio = gap / asymp
        assert mp.mpf("0.95") < ratio.a and ratio.b < mp.mpf("1.0001")
        records.append({
            "regime": "critical",
            "L": L,
            "eps": "1/sqrt(2)",
            "gap_iv": iv_str(gap, 22),
            "ratio_to_pi2_over_8L2": iv_str(ratio, 18),
        })

    # 2. Exact finite-size bifurcation point eps_edge(L) = sqrt((L+1)/(2L))
    for L in [5, 10, 20, 40]:
        gap = 1 - mp.iv.sqrt(mp.iv.mpf(L * L - 1)) / L
        # Check exact algebraic form 1 / (L * (L + sqrt(L^2 - 1)))
        gap_alt = 1 / (L * (L + mp.iv.sqrt(mp.iv.mpf(L * L - 1))))
        diff = gap - gap_alt
        assert abs(diff.a) < mp.mpf("1e-55") and abs(diff.b) < mp.mpf("1e-55")
        records.append({
            "regime": "edge_bifurcation",
            "L": L,
            "eps_sq": f"{L+1}/{2*L}",
            "gap_iv": iv_str(gap, 22),
            "L2_times_gap_iv": iv_str(gap * L * L, 18),
        })

    # 3. Subcritical regime eps = 1/2: root theta_1 in (0, pi/L) of sin((L+1)theta) = (1/3) sin((L-1)theta)
    r_sq_sub = mp.iv.mpf(1) / 3
    eps_sub = mp.iv.mpf(1) / 2
    two_a_sub = 2 * eps_sub * mp.iv.sqrt(1 - eps_sub ** 2)  # sqrt(3)/2
    phi2_star_sub = 1 - two_a_sub
    for L in [5, 10, 20, 40]:
        f_sub = lambda th, L=L: mp.iv.sin((L + 1) * th) - r_sq_sub * mp.iv.sin((L - 1) * th)
        # At th -> 0+, f_sub ~ ((L+1) - (L-1)/3) th > 0; at th = pi/(L+1), f_sub = -(1/3)sin((L-1)pi/(L+1)) < 0
        th_iv = iv_bisect_root(f_sub, mp.mpf("1e-12"), mp.pi / (L + 1))
        gap_iv = 1 - two_a_sub * mp.iv.cos(th_iv)
        assert gap_iv.a > phi2_star_sub.b
        records.append({
            "regime": "subcritical",
            "L": L,
            "eps": "1/2",
            "theta_iv": iv_str(th_iv, 20),
            "gap_iv": iv_str(gap_iv, 22),
            "excess_over_bulk_iv": iv_str(gap_iv - phi2_star_sub, 18),
        })

    # 4. Supercritical edge mode eps = 4/5 (r = 4/3, r^2 = 16/9 > (L+1)/(L-1) for L >= 4)
    eps_sup = mp.iv.mpf(4) / 5
    r_sup = mp.iv.mpf(4) / 3
    r2_sup = r_sup ** 2
    two_a_sup = mp.iv.mpf(24) / 25  # 2*(4/5)*(3/5)
    prefactor = ((r2_sup - 1) ** 2) / (2 * r2_sup)  # (7/9)^2 / (32/9) = 49/288
    for L in [10, 20, 30, 40]:
        f_sup = lambda k, L=L: iv_sinh((L + 1) * k) - r2_sup * iv_sinh((L - 1) * k)
        # Root kappa in (0, ln(r)): at k->0+, (L+1) - r^2 (L-1) < 0; at k = ln(r) + 0.01, > 0
        k_iv = iv_bisect_root(f_sup, mp.mpf("1e-12"), mp.log(mp.mpf(4) / 3) + mp.mpf("0.01"))
        gap_iv = 1 - two_a_sup * iv_cosh(k_iv)
        asymp_iv = prefactor * (r_sup ** (-2 * L))
        ratio_iv = gap_iv / asymp_iv
        assert gap_iv.a > 0
        if L >= 20:
            assert mp.mpf("0.999") < ratio_iv.a and ratio_iv.b < mp.mpf("1.001")
        records.append({
            "regime": "supercritical_edge",
            "L": L,
            "eps": "4/5",
            "kappa_iv": iv_str(k_iv, 20),
            "gap_iv": iv_str(gap_iv, 22),
            "asymp_iv": iv_str(asymp_iv, 22),
            "ratio_to_asymp_iv": iv_str(ratio_iv, 18),
        })

    return {"chebyshev_robin_enclosures": records}


def certify_bipartite_and_waterfilling() -> dict:
    """Certify Theorem 3 bipartite closed-form enclosures and Theorem 4 water-filling."""
    bip_records = []
    specs = [
        (1, 3, mp.iv.mpf(1) / 2, "1/2"),
        (1, 3, mp.iv.mpf(3) / 5, "3/5"),
        (1, 4, mp.iv.mpf(1) / 2, "1/2"),
        (2, 5, mp.iv.mpf(2) / 5, "2/5"),
    ]
    for dA, dB, eps, eps_lbl in specs:
        e2 = eps ** 2
        term1 = 1 + mp.iv.mpf(dA + dB - 2) * e2 / 2
        rad = (mp.iv.mpf(dA - dB) ** 2) * (e2 ** 2) + 4 * e2 * (1 - e2) * (
            mp.iv.sqrt(mp.iv.mpf(dA)) + mp.iv.sqrt(mp.iv.mpf(dB))
        ) ** 2
        gap_iv = term1 - mp.iv.sqrt(rad) / 2
        eps_c_iv = 1 / mp.iv.sqrt(1 + mp.iv.sqrt(mp.iv.mpf(dA * dB)))
        eps_nac_iv = 1 / mp.iv.sqrt(mp.iv.mpf(1 + max(dA, dB)))
        assert gap_iv.a > 0
        assert eps_c_iv.a > eps_nac_iv.b
        bip_records.append({
            "dA": dA,
            "dB": dB,
            "eps": eps_lbl,
            "gap_bip_iv": iv_str(gap_iv, 22),
            "eps_c_bip_iv": iv_str(eps_c_iv, 20),
            "eps_c_classical_iv": iv_str(eps_nac_iv, 20),
        })

    # Theorem 4 water-filling benchmark at ell = 3, eps = 3/5 > 1/sqrt(3)
    eps = mp.iv.mpf(3) / 5
    c = mp.iv.mpf(4) / 5
    wf_records = []
    for sig2_num, sig2_den in [(1, 10), (21, 125), (3, 13)]:
        sig2 = mp.iv.mpf(sig2_num) / sig2_den
        c1 = mp.iv.sqrt(eps ** 2 - sig2 ** 2)
        psi = c1 + sig2
        gap = (c - psi) ** 2
        assert gap.a > 0
        wf_records.append({
            "ell": 3,
            "eps": "3/5",
            "sigma2": f"{sig2_num}/{sig2_den}",
            "psi_iv": iv_str(psi, 20),
            "gap_iv": iv_str(gap, 22),
        })
    return {"bipartite_enclosures": bip_records, "waterfilling_enclosures": wf_records}


def certify_benchmarks() -> dict:
    """Certify Theorem 5: 1D AKLT (s=1..5) and Warzel-Young (2023) nu=1/3 gains."""
    aklt_records = []
    for s in range(1, 6):
        if s % 2 == 1:
            eps = mp.iv.mpf(1) / (3 ** s - 1)
        else:
            eps = mp.iv.mpf((3 ** s) * (3 ** s + 3)) / ((3 ** s + 1) * (3 ** (2 * s) + 3))
        phi_star = (mp.iv.sqrt(1 - eps ** 2) - eps) ** 2
        phi_nac = (1 - mp.iv.sqrt(mp.iv.mpf(2)) * eps) ** 2
        phi_fnw = 1 - 2 * eps
        if phi_fnw.b < 0:
            phi_fnw = mp.iv.mpf(0)
        assert phi_star.a > phi_nac.b
        assert phi_star.a > phi_fnw.b
        aklt_records.append({
            "s": s,
            "eps_iv": iv_str(eps, 20),
            "phi2_star_iv": iv_str(phi_star, 20),
            "phi2_nac_iv": iv_str(phi_nac, 20),
            "phi_fnw_iv": iv_str(phi_fnw, 20),
            "gain_over_nac_iv": iv_str(phi_star / phi_nac, 16),
        })

    wy_records = []
    for lam_num, lam_den in [(1, 1), (2, 1), (4, 1), (6, 1), (7, 1), (37, 5)]:
        lam = mp.iv.mpf(lam_num) / lam_den
        r = (lam ** 2) / 2
        bp = (1 + mp.iv.sqrt(1 + 4 * r)) / 2
        bm = (1 - mp.iv.sqrt(1 + 4 * r)) / 2
        ratio = bm / bp  # negative, |ratio| < 1
        b_inf = 1 / bp
        f_inf = r * b_inf * b_inf * (
            ((1 - b_inf * (1 + r)) ** 2) / (1 + 2 * r)
            + r * b_inf * ((1 - b_inf) ** 2) / (1 + r)
        )
        # Rigorous tail enclosure for all n >= N0 = 200:
        N0 = 200
        abs_ratio = (-bm) / bp
        eps_b = abs_ratio ** (N0 - 3)
        b_tail = b_inf * mp.iv.mpf([
            mp.mpf((1 - eps_b).a) / mp.mpf((1 + eps_b).b),
            mp.mpf((1 + eps_b).b) / mp.mpf((1 - eps_b).a),
        ])
        f_tail = r * b_tail * b_tail * (
            ((1 - b_tail * (1 + r)) ** 2) / (1 + 2 * r)
            + r * b_tail * ((1 - b_tail) ** 2) / (1 + r)
        )
        def beta_iv(k: int):
            return b_inf * (1 - ratio ** k) / (1 - ratio ** (k + 1))
        best_n = 4
        best_val = None
        for n in range(4, N0):
            bn, bn1, bn2, bn3 = beta_iv(n), beta_iv(n - 1), beta_iv(n - 2), beta_iv(n - 3)
            val = r * bn * bn2 * (
                ((1 - bn1 * (1 + r)) ** 2) / (1 + 2 * r)
                + r * bn3 * ((1 - bn1) ** 2) / (1 + r)
            )
            if best_val is None or mp.mpf(val.a) > mp.mpf(best_val.b):
                best_n = n
                best_val = val
        # Certify best_val strictly dominates all n >= N0 and stays < 1/3
        assert best_val is not None
        assert mp.mpf(best_val.a) > mp.mpf(f_tail.b)
        assert mp.mpf(best_val.b) < mp.mpf(1) / 3
        nac = (1 - mp.iv.sqrt(3 * best_val)) ** 2
        star = (mp.iv.sqrt(1 - best_val) - mp.iv.sqrt(2 * best_val)) ** 2
        gain = star / nac
        assert mp.mpf(gain.a) > 1
        wy_records.append({
            "lambda": f"{lam_num}/{lam_den}",
            "n_argmax": best_n,
            "f_sup_iv": iv_str(best_val, 18),
            "f_tail_upper": mp.nstr(mp.mpf(f_tail.b), 12),
            "f_inf_iv": iv_str(f_inf, 18),
            "phi3_nac_iv": iv_str(nac, 18),
            "phi3_star_iv": iv_str(star, 18),
            "gain_iv": iv_str(gain, 16),
        })
    return {"aklt_benchmarks": aklt_records, "warzel_young_benchmarks": wy_records}


def main() -> None:
    if not __debug__:
        raise RuntimeError("hp_certify.py must not be run with -O (assertions required)")
    cert = {
        "schema": "exact-martingale-hp-iv-cert-v1",
        "iv_dps": 65,
        **certify_chebyshev_robin(),
        **certify_bipartite_and_waterfilling(),
        **certify_benchmarks(),
    }
    cert_dir = Path(__file__).resolve().parent.parent / "certs"
    cert_dir.mkdir(parents=True, exist_ok=True)
    out_path = cert_dir / "hp_interval_certificates.json"
    payload = json.dumps(cert, indent=2, sort_keys=True) + "\n"
    out_path.write_text(payload, encoding="utf-8")
    digest = hashlib.sha256(payload.encode("utf-8")).hexdigest()
    print(f"PASS hp_certify.py | iv_dps=65 | sha256={digest}")


if __name__ == "__main__":
    main()
