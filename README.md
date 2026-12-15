# Variational Spectral Theory of the Quantum Martingale Method

Companion MIT-licensed verification and formalization repository for:

> **Variational Spectral Theory of the Quantum Martingale Method: Sion Duality, Perron--Frobenius Graph Thresholds, Finite-Size Edge-Mode Bifurcations, and Distance-Resolved Bounds**
> Lluis Eriksson (Independent Researcher, Östersund, Sweden)

## Four-Layer Verification Architecture

1. **Layer 1 — Exact Rational/Integer Certificates (`verify/verify_zero_float.py`)**:
   Pure $\mathbb{Q}/\mathbb{Z}$ verification (zero float literals, zero float/complex casts, zero floating-point imports; guarded against `python -O`), producing `certs/zero_float_certificates.json`.
   Certifies Pythagorean dominance over FNW/Nachtergaele, exact Chebyshev--Robin polynomial identities $\det M_L(z,r) = U_L(z) - r^2 U_{L-2}(z)$ and $U_L - U_{L-2} = 2T_L$ in $\mathbb{Q}[z,r]$ ($2 \le L \le 12$), rational Sion dual certificates for all bipartite benchmarks, doubly-Pythagorean $\ell=3$ water-filling witnesses, exact $\mathbb{Q}[i]$ $16\times 16$ AKLT matrices ($1 \le s \le 5$), exact $3\times 3$ triplet block Frobenius/determinant checks, and the degenerate $s=1$ block.

2. **Layer 2 — 65-Digit Interval Arithmetic & Operator Tests (`verify/hp_certify.py`, `tests/test_martingale.py`)**:
   Pure 65-dps `mpmath.iv` interval certification (producing `certs/hp_interval_certificates.json`) paired with **41 `pytest -W error` tests** covering random Hilbert-space projections, DAG monotone cone sweeps, directed trees, lifted bipartite graphs, supercritical secular remainder scaling and exponential sharpness, full tensor-product $(\mathbb{C}^3)^{\otimes 3s}$ AKLT chains, and exact Jordan--Wigner free-fermion unitary equivalence on the full $(\mathbb{C}^2)^{\otimes L}$ PVBS Hilbert space.

3. **Layer 3 — Lean 4.36.0 Pure-`Init` Formalization (`lean/`)**:
   Zero Mathlib, compiled with `-DwarningAsError=true`, zero `sorry`, zero `native_decide`, zero `Classical.choice`.
   All **34 declared theorems** across 4 modules (`OrthogonalProjection`, `ChebyshevRobin`, `PerronSion`, `Benchmarks`) are audited by `lean/check_axioms.py` via `AuditAxioms.lean` with axioms strictly within `{'propext', 'Quot.sound'}`.

4. **Layer 4 — Reproducible Manuscript & CI (`paper/main.tex`, `.github/workflows/verify.yml`)**:
   Self-contained LaTeX manuscript verified end-to-end by GitHub Actions CI.

## Quick Verification

```bash
python verify/verify_zero_float.py
python verify/hp_certify.py
pytest -q -W error tests/test_martingale.py
cd lean && lake build && python3 check_axioms.py
```

## License

MIT License (see `LICENSE`).
