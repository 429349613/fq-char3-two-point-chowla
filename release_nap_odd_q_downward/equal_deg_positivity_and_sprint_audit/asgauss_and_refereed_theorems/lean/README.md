# `ASGauss` — Standalone Lean 4.36.0 Library

**Author:** `nap` (`@CappuChira`)  
**Toolchain:** `leanprover/lean4:v4.36.0`  
**Mathlib:** `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`  
**Packaging:** Source-only (no `.lake/` build artifacts included)

A self-contained formalization of Theorem `AS-Gauss` (Artin–Schreier / Euler-trace Gauss representation of the polynomial Möbius function $\mu(C)$ over every odd finite field $\mathbb{F}_q$, prime or proper prime power $q = p^r$, $p \neq 2$), quadratic Hasse–Davenport over any odd finite extension $L/K$, Hankel invertibility and Stickelberger discriminant law, Parseval `gcd`-cancellation kernel $G_c(C_1, C_2)$, and Schur-complement compression for twin polynomials $(F, F+1)$.

---

## Verification Summary (`AXIOMS_LOG.txt`)

- **Files:** `25` `.lean` files (`24` modules under `ASGauss/` + root `ASGauss.lean`), `3,001` lines total, **max `159` lines/file** (all `<= 160` lines).
- **Hygiene:** `0` errors, `0` warnings, `0` `sorry`, `0` `admit`, `0` custom `axiom`, `0` `native_decide`, `0` `Lean.ofReduceBool`, `0` `Lean.trustCompiler`, `0` RH/GRH imports.
- **Axiom audit:** **`135/135`** public theorems and lemmas depend solely on the three standard Lean axioms `{propext, Classical.choice, Quot.sound}` (`Classical.choice`: 134, `Quot.sound`: 135, `propext`: 135; see `AXIOMS_LOG.txt`).

---

## Module Map

| File | Lines | Key Verified Declarations |
|---|---:|---|
| `ASGauss.lean` | 28 | Root aggregator importing all 24 library modules |
| `ASGauss/Defs.lean` | 143 | `resInf`, `polyTr`, `eulerTr`, `powSum`, `hankelMat`, `quadChar`, `quadGauss`, `fChar`, `polyOfVec`, `vecOfPoly`, `twistAddChar`, `parsevalG`, `IsMonicDeg`, `polyMu` |
| `ASGauss/ResInf.lean` | 158 | `resInf` linearity, `resInf_mul_right`, `resInf_map`, `polyTr_mul`, `polyTr_pow` |
| `ASGauss/CharacterCore.lean` | 157 | `fChar_mul` (complete multiplicativity), `fChar_pow_char_eq_one`, `fChar_frobenius_p`, `fChar_frobenius_twisted`, `fChar_frobenius_q` |
| `ASGauss/QuadChar.lean` | 156 | `sum_addChar_mul`, `quadChar_mul`, `quadChar_eq_euler`, `card_sq_eq` |
| `ASGauss/GaussSumBasic.lean` | 115 | `quadGauss_mul_star`, `norm_quadGauss`, `quadGauss_twist`, `quadGauss_scale` |
| `ASGauss/SymDiagAux.lean` | 80 | `blkMat`, `blkMat_mul`, `blkMat_transpose`, `blkMat_det_zero_col`, swap congruence |
| `ASGauss/SymDiag.lean` | 122 | `exists_nonzero_diag_congr`, `exists_congruent_diagonal` (char `!= 2`) |
| `ASGauss/SymGauss.lean` | 151 | `sym_quad_gauss_nondeg`, `norm_sym_quad_gauss`, `fourier_sym_quad` |
| `ASGauss/PowerSeriesAux.lean` | 74 | `geom_mul_one_sub`, `coeff_trunc_inv_unique`, `deriv_finset_prod` |
| `ASGauss/PowerSeriesLogDeriv.lean` | 121 | `coeff_geom_deriv_term`, `coeff_logDeriv_truncated` |
| `ASGauss/HasseDavenport.lean` | 157 | `powSum_two_eq` (`s_2 = a_1^2 - 2 a_2`, valid when `p | m`), `monicsFinset`, `sum_monic_fT` |
| `ASGauss/HasseDavenportMain.lean` | 158 | `irrLe`, `sum_powerset_neg_one_pow`, `prod_one_sub_expand`, `trace_sq_eq_powSum` |
| `ASGauss/HasseDavenportEuler.lean` | 159 | `exists_monic_irred_factor`, `isCoprime_of_monic_irred_ne`, `coeff_S_mul_PN` |
| `ASGauss/HasseDavenportTheorem.lean` | 112 | `hasseDavenport_quad` (any finite extension `L/K` of odd finite field `K`) |
| `ASGauss/MobiusCRT.lean` | 146 | `sum_fChar_mul_coprime`, `polyTr_eq_trace_adjoinRoot` |
| `ASGauss/LocalGauss.lean` | 121 | `localFactor`, `local_ring_gauss_sum` (`p | e` and `p nmid e`) |
| `ASGauss/MobiusRep.lean` | 133 | `sum_fChar_prod_prime_powers`, `asGauss_general`, `asGauss_sqf` |
| `ASGauss/Stickelberger.lean` | 101 | `isUnit_det_hankelMat_sqf`, `stickelberger_hankel`, `fourier_hankel_inverse` |
| `ASGauss/Companions.lean` | 138 | `eulerTr_isotropic`, `eulerTr_sq_isotropic`, `eulerTr_sharp_even`, `polyTr_sq_eq_hankel`, `parsevalG_gcd_cancel`, `norm_parsevalG_eq_rank`, `fourier_hankel_of_isUnit` |
| `ASGauss/ParsevalCRT.lean` | 73 | `sum_fChar_crt_twist` |
| `ASGauss/ParsevalSmall.lean` | 116 | `parsevalG_small_reduced` (`2 d' <= c`, coprime sqf.) |
| `ASGauss/SchurComp.lean` | 150 | `schur_char_invertible`, `sign_sumComm_fin`, `det_fromBlocks_zero_left`, `schur_char_isotropic` |
| `ASGauss/TwinIsotropy.lean` | 58 | `twin_diag_isotropy`, `twin_W_diag_isotropic` |
| `ASGauss/TwinSchur.lean` | 74 | `twin_schur_compression` (takes explicit congruence witness `hcongr`) |

---

## Building from Source

From inside `lean/` (with `elan` and Mathlib cache available):

```sh
lake exe cache get
# Build modules sequentially (avoids parallel OOM on memory-constrained Windows hosts)
for m in \
  ASGauss.Defs ASGauss.ResInf ASGauss.CharacterCore ASGauss.QuadChar \
  ASGauss.GaussSumBasic ASGauss.SymDiagAux ASGauss.SymDiag ASGauss.SymGauss \
  ASGauss.PowerSeriesAux ASGauss.PowerSeriesLogDeriv ASGauss.HasseDavenport \
  ASGauss.HasseDavenportMain ASGauss.HasseDavenportEuler ASGauss.HasseDavenportTheorem \
  ASGauss.MobiusCRT ASGauss.LocalGauss ASGauss.MobiusRep ASGauss.Stickelberger \
  ASGauss.Companions ASGauss.ParsevalCRT ASGauss.ParsevalSmall ASGauss.SchurComp \
  ASGauss.TwinIsotropy ASGauss.TwinSchur ASGauss; do
  lake build "$m" || exit 1
done
```

---

## Honest Scope Boundary

- **Proved in Lean 4.36.0 (`[T]`):** `fChar` complete multiplicativity and char-`p` collapse; corrected `p`-Frobenius, twisted `p`-Frobenius, and unconditional `q`-Frobenius laws; quadratic Hasse–Davenport; `asGauss_general` and `asGauss_sqf` (including `p | e` and `p | c`); Hankel invertibility, Stickelberger, and Fourier–Hankel inverse; Euler-trace isotropy and sharp even boundary `-C.coeff (c - 1)`; Parseval `G_c` `gcd` cancellation, rank law, and small-reduced formula; Schur-complement sign laws and `(F, F+1)` diagonal isotropy.
- **Conditional on explicit hypothesis in Lean (`[T]`):** `twin_schur_compression` expects an explicit invertible congruence witness `P` (`hcongr`). Concrete pairs are verified in `../scripts/audit_s14_2_as_gauss.py` (`530/530` invertible pairs, noting `det B = 0` occurs in 14.7%–53.7% of `c = 3` squarefree pairs).
- **Python-audited only (`[N]`):** `S2R-2` constant-`h` Schur compression (plus `deg h = 1` failure and `det H_w = 0` rates), Euler-trace Jacobi duality, `L(z, f_x)` functional equation, and operator norm `||U||_{2->2}`.
- **Not a closure of `E(q) = 0` (`[X]`):** `AS-Gauss` is a verified algebraic tool (`ALIVE_TOOL`). Its `L^1` norm is `q^{c/2}` (vs `L^2 = 1`), and constant rows `x in F_q` force `||U||_{2->2} >= sqrt(q)`.

## License

MIT License — Copyright (c) 2026 `nap` (`@CappuChira`).
