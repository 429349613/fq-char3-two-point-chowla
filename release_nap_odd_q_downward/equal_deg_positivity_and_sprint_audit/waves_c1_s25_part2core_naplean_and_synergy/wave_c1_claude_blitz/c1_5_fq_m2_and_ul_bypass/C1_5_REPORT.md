# Wave C1-5: Orthogonal F_5/F_7 `1 + o(1)` Attack — H-Averaged `M_2` (0.20n Slack) and `U_L^p` / Split Bypass of `Adm_{B^2}`

- **Author:** nap
- **Date:** 2026-12-21
- **Wave / contract:** C1-5 (Claude blitz), contract rev 1, mode EXPLORATION.
- **Inputs (read-only):** `S21_1_REPORT.md` (the 0.20n-slack `M_2` reduction; Angles A/B/C retired), `S22_1_REPORT.md` (the `U_L^p` quotient theorem; Weapons 1–3 retired; the missing `q^b` `Car_fin` gap), `S20_ALIEN_MECHANISMS_REPORT.md` (Theorem 1). Also consulted for definitions only: `S23_1_REPORT.md`, `S24_1_REPORT.md`.
- **Artifacts (this directory):** `scripts/exp_c1_5.py` (pure Python 3 stdlib, fixed seeds; SHA-256 `267d091db4d9e5323cc9f3a64f1bd111cdd9af25949cba38f00b568f6243601a`), `results/c1_5_results.json` (SHA-256 `d27b555dac020df6df6024c0827a6ebef164ab1f35e534fe3ce6104d2c0b3fbc`, byte-identical across both runs; see §5).
- **Epistemic tags:**
  - `[T]` rigorously proved identity, inequality or obstruction. Only classical inputs are used: Weil's theorem (RH for curves over finite fields), quadratic reciprocity in `F_p[T]`, and Stickelberger–Pellet.
  - `[T*]` proof sketch resting on standard facts that are quoted, not re-derived.
  - `[N]` deterministic pure-stdlib Python 3 computation.
  - `[X]` obstruction, killed route, or open gap.
  - House convention: classical RH and Dirichlet GRH are proved (Alpöge, Nov 2026; Lean FRO verified). Nothing below uses them.
- **ID conventions:** `arXiv:` is an arXiv identifier. `hexagon:` is the internal hexagon manuscript index; `hexagon:2612.01695v1` is **not** an arXiv number. `zenodo:` is a Zenodo record; none are cited here.
- **Pre-flight (contract rule):** `kb.py brief "M_2 four-point Chowla U_L^p quotient Adm_B2"` and `kb.py banlist --domain fq` were both run before any experiment.
  - Banned routes not used: DE-FQ-S23-1-01 (`CS(c_0)`, `CS(Psi_B)`, bare square-divisor counting, `U_L^p` L^1 + RW Frobenius), DE-FQ-S22-1-01/02, DE-FQ-S22-2-01, DE-FQ-S21-01/02/03, DE-FQ-S20-*, and entropy decrement (DE-FQ-S17-2-01, DE-FQ-80).
  - S21-1 Angles A/B/C and S22-1 Weapons 1–3 are not re-run. Where §4 mentions `CS(Psi_B)`, it only identifies it as the extremal *phase-blind* bound; it is not proposed as a proof step.
- **Independence:** this report does not use the sibling C1-1 object (the Kloosterman-square Gram matrix `K_b` of S24-1).

---

## 1. Executive Binary Verdict

**Verdict: `RETIRE_HAVG_M2_AND_SPLIT_ADM_BYPASS`**, with the retained exact identities filed as `PARTIAL_TOOL`. This is not `BREAKTHROUGH_FULL_1PO1` and not `ALIVE_HOT`.

Neither (A) nor (B) gives a proof route to `1 + o(1)` at `q = 5, 7`. In both parts the *target statement* is empirically true with a wide margin. What fails is every *mechanism* we tested for proving it.

**(A) H-averaging over `V = F_p[T]_{<m+1}` does not break the 0.20n Frobenius wall.**

1. **H-average = coset `L^2` (`[T][N]`).** `M_2 = sum_H C(H) = sum_Q Sigma(Q)^2`.
   - The H-Fourier spectrum `Chat(eta) = sum_Q |vhat_Q(eta)|^2` is nonnegative. Its zero mode is `M_2` itself, and its mean is the diagonal `C(0)`.
   - `Chat(0)` is the top mode in **9/14** cases and sits at or above the 57th percentile in all 14.
   - So Fourier-on-H has no cancellation to exploit, and H adds no averaging variable beyond `Q`.
2. **Polylog form (`[T]`).** `M_2 = o(p^{n+m+1}/n^4)` is equivalent to `E_Q[(Sigma(Q)/|V|)^2] = o(n^{-4})`.
   - This is only a polylog saving over the trivial bound `p^{n+m+1}`.
   - The "0.20n slack" is exactly trivial/diagonal `= p^{m+1}/c_2`.
3. **S20 Theorem 1 inside `M_2` (`[N][X]`).** Idealized coverage of `Q in D_n` is 3.6–36% (`p = 5`) and 0.6–5.3% (`p = 7`). The covered `Q` carry only **2.7–24%** and **0.3–4.2%** of `M_2`.
4. **Modulus-extension no-go (`[T]`).** Any large-sieve or duality bound over a modulus family with `>= p^{n-1}` members has a floor of `kappa p^{n+m}`. That misses the target by `kappa n^4/p -> infinity`. On the thin family `D_n` itself, the off-diagonal is the original problem.
5. **White-noise lemma (`[T][N]`).** `S(x) = sum_{G in V} chi((x+G)(x+G+1))` is a `V`-periodic process on `A = F_p[T]/(Qt)`.
   - Proved: `E S^2 = |V|(1 + o(1))`, and lag covariances are Weil-bounded by `3|V|^2 p^{-d/2}`.
   - The Frobenius point `r_Q` sits at the 18th–96th percentile of `|S|`, i.e. it is **typical**.
   - Controls: true/random `M_2` ratio 0.81–1.73 (mean 1.06). The zero shift is 1.3–3.0x larger.
6. **Mod-4 parity (`[T]`).** `Sigma(Q) ≡ |V| (mod 4)` whenever no term vanishes. This explains the recurring small odd values (−3, −11, −13).
7. **Betti budget (`[T]` arithmetic, `[X]`).**
   - Pointwise Weil at `q = p` fails by 0.65 / 0.49 / 0.39 bits per unit `n` (`p = 3/5/7`). It would need `q > 45.6 / 149 / 311.6`, which reproduces S20's `q > 149` at `p = 5`.
   - A family (Deligne-type) route would need Betti growth `<= 2^{1.06} / 2^{1.39} / 2^{1.60}` per unit `n`. No such bound is known at `q = p`.
8. **Truth check (`[N]`).** `M_2/C(0)` lies in `[1.0003, 1.77]` over 14 cases, consistent with `M_2 ~ C(0) ~ c_2 p^n`. At computable `n` the target itself is untestable: even the diagonal only fits below it from `n_0 = 37 / 41 / 50`.

**(B) No bilinear split, with or without `U_L^p`, bypasses the `Adm_{B^2}` sparsity.**

1. **dlog splitting (`[T][N]`).** `G_{B^2} ≅ G_B x (F_q[T]/B, +)` via `u -> (u mod B, u'/u mod B)`.
   - Consequences: `H_B = G_B x {0}`, `Adm_{B^2} = G_B x {beta}` with `beta = B''/B' mod B`, and `Car_fin = 0 <=> B | K'B' - KB''`.
2. **Coset-typicality identity (`[T]`).** `Var_Adm = R_B · avg_gamma Var_gamma`, where `0 <= R_B <= q^b` is an explicit phase sum over `Psi_B`. The `q^b` loss of S22-1/S23-1 is **exactly the worst-case value of `R_B`**.
3. **Phase-blindness (`[T][N]`).** Any bound that does not use the value of `beta` is capped at `R_B <= q^b`.
   - Examples: CS or triangle inequality over `Psi_B`, sup over cosets, an `L^1` bound on `f-hat`.
   - The cap is attained: `R_B = q^b` exactly in 10/266 rows.
4. **Split invariance (`[N]`).** On all 74 dense-support rows `R_B` lies in `[0.485, 1.981]` (mean 1.07), and `max_gamma Var_gamma / avg <= 2.87`.
   - Coverage of those rows: splits sym, asym+1, asym+2, long-Y, XYZ; weights `const_1`, `mu`; `p = 3, 5, 7`; `b <= 4`.
   - `Adm` is a typical coset for every split. The truth is `O(1)`; only the phase-blind proof pays `q^b`.
5. **`U_L^p` (`[T]`).** The S22-1 quotient theorem acts only on `eta` at the place `infinity`. For each `eta` the `Psi_B`-sum is unchanged, so pairing `U_L^p` with any split inherits the `q^b` cap.
6. **Cartier-shifted split `K = X·Y_0^p` (`[T][N]`).**
   - Once `deg Y_0 >= b`, `Var_Adm = 0` exactly (20/20 toy rows); in fact every coset variance vanishes.
   - But the shift needs `pb <= deg K = 2b + d`, which is **false at all 6 hexagon corners**.
7. **`theta`-smoothness (`[T]`).** `theta <= 0.0006 d` forces any degree-`b` factor of `K` to have between **2,420 and 71,226** prime factors.
8. **Open (`[X]`).** What remains is a *phase-sensitive* estimate. Two forms:
   - a k-th coset-moment bound with `k >= k_min = 4, 8, 100, 11, 150, 4` at the six corners;
   - S23-1's level-0.98 sparse-coset BDH.

---

## 2. Setup and Notation

Fix an odd prime `p in {3, 5, 7}` with `q = p`. Take `n ≢ 0 (mod p)`, `m = floor(n/p)`, and let `M_n` be the monic polynomials of degree `n` over `F_p`.

- **Frobenius fiber (`[T]`).** Every `F in M_n` can be written uniquely as `F = I(Q) + G^p`, where:
  - `Q = F' in D_n`, the degree-`(n-1)` polynomials with leading coefficient `n` whose coefficients at positions `j ≡ p-1 (mod p)` vanish;
  - `I(Q)` is the antiderivative with zero coefficients at positions `≡ 0 (mod p)`;
  - `G in V := F_p[T]_{<m+1}`.

  Sizes: `N_Q := |D_n| = p^{n-1-m}` and `|V| = p^{m+1}`. Shifts move within a fiber: `F + 1 <-> (Q, G+1)` and `F + H^p <-> (Q, G+H)`.
- **Pellet + Frobenius inverse (`[T]`, verified `[N]`).** Let `Qt = Q/lc(Q)`. Stickelberger–Pellet gives `mu(F) = (-1)^n chi(Disc F)` for squarefree `F`, and `mu(F) = 0` otherwise. Since `F` and `F + 1` share the derivative `Q`, we get `mu(F)mu(F+1) = (F(F+1) / Qt)` (Jacobi symbol in `F_p[T]`), zeros included. With `r_Q := Frob^{-1}(I(Q) mod rad Qt)`:
  $$v_Q(G) := \mu(F_G)\mu(F_G+1) = \Big(\frac{(r_Q+G)(r_Q+G+1)}{\tilde Q}\Big), \qquad \Sigma(Q) := \sum_{G\in V} v_Q(G).$$
  Verification:
  - Pellet-`mu` equals factorization-`mu` on 1,440 polynomials.
  - The fiber identity holds on 5 `(p, n)` cases, 56,962 `(F, F+1)` pairs, 0 mismatches.
  - Also checked: `(F(F+1)/Qt) = (N_c(N_c+1)/Qt)` for the graded representative `N_c = F - cTF' ≡ F (mod F')`, on 4,800 tests.
- **Two-point sum and the S21-1 reduction (`[T]`).**
  - Definitions:
    - `S_2(n) = sum_{F in M_n} mu(F)mu(F+1) = sum_Q Sigma(Q)`.
    - `M_2(n) := sum_Q Sigma(Q)^2 = sum_{H in V} C(H)`.
    - `C(H) := sum_F mu mu(F) · mu mu(F + H^p) = S_4(0, 1, H^p, 1 + H^p)`.
  - Cauchy–Schwarz gives `|S_2(n)|^2 <= N_Q · M_2(n)`. So `M_2(n) = o(p^{n+m+1}/n^4)` (= `o(p^{1.20n}/n^4)` at `p = 5`) gives `|S_2(n)| = o(p^n/n^2)`, which is the input S21-1 needs for `1 + o(1)`.
  - The diagonal is `C(0) = #{F : F(F+1) squarefree} = (c_2(p) + o(1)) p^n`, with `c_2(p) = prod_P (1 - 2|P|^{-2})`.
  - `[N]` `M_2` computed three ways. The three methods are: the direct sum `sum_H C(H)` over all `F`, the coset sum `sum_Q Sigma(Q)^2`, and the inverse FFT of `Chat`. They agree exactly:

    | `(p, n)` | `M_2` |
    |---|---:|
    | `(3, 7)` | `1038` |
    | `(3, 8)` | `4929` |
    | `(5, 6)` | `11250` (matches S21-1) |
    | `(5, 7)` | `54055` (matches S21-1) |

---

## 3. Part A — Does H-Averaging over `V` Break the 0.20n Wall?

### 3.1 Lemma A.1 — H-average = coset `L^2`; Fourier-on-H positivity (`[T]`, verified `[N]`)

For every `H in V`, `C(H) = sum_{Q in D_n} sum_{G in V} v_Q(G) v_Q(G+H)`. For additive characters `eta` of `(V, +) ≅ F_p^{m+1}`:
$$\widehat C(\eta) := \sum_{H\in V} C(H)\,\eta(H) = \sum_{Q} |\widehat{v_Q}(\eta)|^2 \ \ge 0,\qquad \widehat C(0) = M_2,\qquad \sum_\eta \widehat C(\eta) = |V|\,C(0).$$

*Proof.* The map `F -> F + H^p` sends the fiber point `(Q, G)` to `(Q, G+H)`. Since `v_Q` is real, `sum_H eta(H) sum_G v(G)v(G+H) = |sum_G v(G) eta(G)|^2`. The last identity is orthogonality. ∎

**Consequence (`[T]`).**
- `M_2 = Chat(0) <= |V| C(0)` is just the trivial bound, and the *mean* mode equals the diagonal `C(0)`.
- Proving `M_2 = o(trivial)` by H-Fourier analysis therefore means showing that the zero mode of a **nonnegative** spectrum is below `|V|/n^4` times the mean. That is a statement about `sum_Q Sigma(Q)^2` again.
- So H-averaging adds no averaging variable beyond `Q`: the H-sum is just the dual of the G-sum inside each fiber.

**Table 3.1 (`[N]`; Suites 0A and A1/A2).**
- Column definitions:
  - `c2hat = C(0)/p^n`.
  - `M_2/C(0)` equals `Chat(0)/mean_eta Chat`.
  - "pct" is the percentile of `Chat(0)` among all `|V|` modes.
  - `Gamma = |sum_{H≠0} C(H)| / sum_{H≠0} |C(H)|` measures net cancellation among the off-diagonal shifts.
  - Target `= p^{n+m+1}/n^4`.
- Sampled rows scale the sums by `N_Q/cosets`.

| `p` | `n` | `m` | `\|V\|` | `N_Q` | cosets used | `c2hat` | `M_2/C(0)` | pct of `Chat(0)` | `Gamma` | `M_2`/target |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 3 | 7 | 2 | 27 | 81 | all | 0.4252 | 1.116 | 1.00 | 0.250 | 42.2 |
| 3 | 8 | 2 | 27 | 243 | all | 0.4239 | 1.772 | 1.00 | 0.775 | 114.0 |
| 3 | 10 | 3 | 81 | 729 | all | 0.4235 | 1.038 | 0.83 | 0.095 | 54.3 |
| 3 | 11 | 3 | 81 | 2,187 | all | 0.4240 | 1.199 | 1.00 | 0.721 | 91.9 |
| 3 | 13 | 4 | 243 | 6,561 | all | 0.4237 | 1.327 | 1.00 | 0.864 | 66.1 |
| 3 | 16 | 5 | 729 | 59,049 | 700 | 0.4179 | 1.170 | 1.00 | 0.166 | 43.9 |
| 5 | 6 | 1 | 25 | 625 | all | 0.6349 | 1.134 | 1.00 | 0.624 | 37.3 |
| 5 | 7 | 1 | 25 | 3,125 | all | 0.6349 | 1.090 | 1.00 | 0.903 | 66.5 |
| 5 | 8 | 1 | 25 | 15,625 | all | 0.6344 | 1.144 | 1.00 | 1.000 | 118.9 |
| 5 | 9 | 1 | 25 | 78,125 | all | 0.6344 | 1.039 | 1.00 | 0.681 | 172.9 |
| 5 | 11 | 2 | 125 | 390,625 | 3,000 | 0.6359 | 1.0003 | 0.57 | 0.0012 | 74.5 |
| 7 | 8 | 1 | 49 | 117,649 | 3,000 | 0.7306 | 1.032 | 0.96 | 0.292 | 63.1 |
| 7 | 9 | 1 | 49 | 823,543 | 3,000 | 0.7313 | 1.007 | 0.67 | 0.076 | 98.6 |
| 7 | 15 | 2 | 343 | 13,841,287,201 | 350 | 0.7389 | 1.010 | 0.57 | 0.011 | 110.1 |

Observations:
- `c2hat` agrees with `c_2(p) = 0.42373 / 0.634447 / 0.732462` to within 1.4% in every row.
- The off-diagonal is `O(diagonal)`: `M_2/C(0) - 1` ranges over `[0.0003, 0.77]`.
  - At `p = 5, 7` it is small (0.0003–0.14).
  - At `p = 3` there is a persistent positive excess (0.04–0.77). It is spread over many H-classes rather than a few `H`; at `(3, 13)`, for example, the shifts with `deg H = 3` contribute `0.109 C(0)` and those with `deg H = 4` contribute `0.169 C(0)`.
- `Gamma` ranges over `[0.0012, 1.0]`. Summing over `H` produces anything from full cancellation to none (at `(5, 8)` every off-diagonal `C(H)` has the same sign), so there is no systematic gain.

### 3.2 Lemma A.2 — Polylog reformulation and the `n_0` threshold (`[T]`, table `[N]`)

Since `N_Q |V|^2 = p^{n-1-m} p^{2m+2} = p^{n+m+1}`, the trivial bound is exactly `p^{n+m+1}`, and
$$M_2 = o\big(p^{n+m+1}/n^4\big) \iff \mathbb E_{Q\in D_n}\big[(\Sigma(Q)/|V|)^2\big] = o(n^{-4}).$$
So the "0.20n slack" is the whole gap between trivial and diagonal, `p^{m+1}/c_2`. A proof only has to save a **polylog** over trivial. The catch is that it must do so for the `Q`-mean square of *short* sums: length `p^{m+1} ≈ p^{n/p}`, modulus degree `n - 1`.

`n_0(p)` below is the least `n ≢ 0 (mod p)` with `c_2 n^4 < p^{m+1}`, i.e. the first `n` at which even the diagonal fits under the target.

| `p` | `c_2(p)` | `n_0(p)` |
|---:|---:|---:|
| 3 | 0.42373 | 37 |
| 5 | 0.634447 | 41 |
| 7 | 0.732462 | 50 |
| 11 | 0.825815 | 67 |

**Honest consequence.** At every computable `n` (here `n <= 16`), `M_2/target = 37–173` simply because `n^4 > p^{m+1}`. Finite data can test only the proxy `M_2/C(0) = O(1)` (Table 3.1), never the `o(.)` target itself.

### 3.3 S20 Theorem 1 inside `M_2` (`[N][X]`)

S20 Theorem 1 gives a power saving for the fiber sum whenever the odd-multiplicity primes of `Qt` can be block-packed. We use an **idealized** (`epsilon -> 0`) criterion, which over-estimates the theorem's true reach: the odd-multiplicity primes of degree `>= m+1` must have total degree `< 2(m+1)`.

| `p` | `n` | cosets | Thm-1 covered | share of `M_2` (covered) | prime `Qt` | share of `M_2` (prime `Qt`) |
|---:|---:|---:|---:|---:|---:|---:|
| 3 | 7 | 81 | 0.778 | 0.593 | 0.185 | 0.361 |
| 3 | 8 | 243 | 0.580 | 0.421 | 0.099 | 0.209 |
| 3 | 10 | 729 | 0.691 | 0.592 | 0.107 | 0.256 |
| 3 | 11 | 2,000 | 0.586 | 0.427 | 0.112 | 0.310 |
| 3 | 13 | 2,000 | 0.674 | 0.677 | 0.049 | 0.085 |
| 3 | 16 | 700 | 0.663 | 0.582 | 0.074 | 0.144 |
| 5 | 6 | 625 | 0.362 | 0.241 | 0.198 | 0.219 |
| 5 | 7 | 3,125 | 0.163 | 0.135 | 0.166 | 0.256 |
| 5 | 8 | 3,000 | 0.074 | 0.036 | 0.137 | 0.272 |
| 5 | 9 | 3,000 | 0.036 | 0.027 | 0.127 | 0.198 |
| 5 | 11 | 3,000 | 0.108 | 0.138 | 0.106 | 0.155 |
| 7 | 8 | 3,000 | 0.053 | 0.026 | 0.131 | 0.200 |
| 7 | 9 | 3,000 | 0.019 | 0.042 | 0.123 | 0.162 |
| 7 | 15 | 350 | 0.0057 | 0.0028 | 0.069 | 0.133 |

**Reading.**
- At `p = 3` the theorem covers most `Q` (58–78%), yet the uncovered `Q` still carry 32–58% of `M_2`.
- At `p = 5, 7` coverage is 0.6–36% and shrinks with `n`. The uncovered `Q` carry **76–99.7%** of `M_2`.
- The target is a `o(n^{-4})` saving relative to trivial, so any uncovered positive proportion needs a different mechanism.
- The uncovered `Q` are exactly those with large odd prime factors (total degree `>= 2n/p`). There the residual problem is a length-`p^{n/p}` character sum modulo a large prime: exponent `1/p < 1/4`, i.e. S20's Wall 2 and S21-1's `0.20n < 0.25n` wall.
- Prime `Qt` (fraction ≈ `1/(n-1)`, as for random polynomials) alone carry 8.5–36% of `M_2`.
- Iterating q-VdC on these `Q` is S21-1 Angle C (retired) and is not re-run.

### 3.4 Lemma A.4 — Modulus-extension / large-sieve floor (`[T]`)

**Setting.** Let `(phi_j)_{j in J}` be functions `V -> C` with `M_2 <= sum_{j in J} |sum_{G in V} phi_j(G)|^2`. Suppose the right side is bounded through the duality (large-sieve) inequality `sum_j |sum_G a_G phi_j(G)|^2 <= Delta ||a||^2` at `a = 1_V`.

**Floor.** The best `Delta` is `||Phi||_op^2 >= max_G sum_j |phi_j(G)|^2`, so the resulting bound is at least `|V| · max_G sum_j |phi_j(G)|^2`.

**Large families fail.** Suppose `J` contains all `p^{n-1}` monic moduli of degree `n - 1`, or all `(Q, r)` pairs (S21-1 Angle B's unfolding), with a column density `kappa` of nonvanishing entries.
- Then the bound is at least `kappa p^{n-1} · p^{m+1} = kappa p^{n+m}`.
- Since `target / (kappa p^{n+m}) = p / (kappa n^4) -> 0`, this fails for every `n > (p/kappa)^{1/4}`.
- At `kappa = 1` the miss factor is `n^4/p`: 819 at `(5, 8)`, 2.9e3 at `(5, 11)`, 2.1e7 at `(5, 101)`. All 15 tabulated `(p, n)` cases fail.

**The thin family is circular.** On `J = D_n` itself the column norm is only `p^{n-1-m}`, so the floor `p^n` does no harm. But `||Phi||_op` is then governed by the cross-correlations `sum_G phi_Q(G) phi_{Q'}(G)` for `Q ≠ Q'` with shifts `r_Q, r_{Q'}`, and that is the original four-point problem again (`[X]`, circular).

*Proof.* `Delta >= ||Phi e_G||^2` for every unit vector `e_G`. ∎

### 3.5 Lemma A.5 — White-noise lemma (`[T]`) and the landscape (`[N]`)

**Lemma.** Let `Qt` be irreducible of degree `d`, `A = F_p[T]/(Qt) ≅ F_{p^d}`, and `chi` the quadratic character of `A` (with `chi(0) = 0`). For `x in A` put `S(x) = sum_{G in V} chi((x+G)(x+G+1))`, where `m + 1 <= d`. Then:
- (i) `S(x + H) = S(x)` for `H in V`, so `S` lives on `A/V` (`|A/V| = p^{d-m-1}`), and `Sigma(Q) = S(r_Q)`;
- (ii) `E_x S(x)^2 = |V| + O(|V|^2 p^{-d/2})`;
- (iii) for `delta in A \ V`: `|E_x S(x) S(x+delta)| <= 3 |V|^2 p^{-d/2}`.

*Proof.*
- (i) Reindex `G`.
- (iii) For `G, G' in V`, the quartic `(x+G)(x+G+1)(x+delta+G')(x+delta+G'+1)` has four distinct roots: any coincidence would force `delta in G - G' + {-1, 0, 1} ⊂ V`. Weil's theorem then gives `|sum_{x in A} chi(f(x))| <= 3 p^{d/2}`. Sum over the `|V|^2` pairs.
- (ii) The diagonal `G = G'` contributes `|V|(1 - 2p^{-d})`. The pairs `G' = G ± 1` give `chi` of a square times a separable quadratic, which is `O(1)` per pair. All other pairs are bounded as in (iii). ∎

Since `|V| p^{-d/2} = p^{m+1-(n-1)/2} -> 0` for `p >= 3`, the values `S/sqrt|V|` on `A/V` form an asymptotically uncorrelated, unit-variance process.

**Table 3.5a (`[N]`, Suite A3).** Prime `Qt`, exhaustive over `A/V`, 12 random lags `delta ∉ V` per case.

| `p` | `n` | `deg Qt` | `\|V\|` | `\|A/V\|` | `E S^2/\|V\|` | kurtosis | max\|cov\| / Weil bound | max\|cov\| / `E S^2` | `Sigma(Q) = S(r_Q)` | percentile of `\|S(r_Q)\|` |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 3 | 10 | 9 | 81 | 243 | 1.102 | 2.78 | 0.055 | 0.087 | −3 | 0.18 |
| 3 | 13 | 12 | 243 | 2,187 | 0.997 | 3.13 | 0.055 | 0.055 | −13 | 0.57 |
| 5 | 7 | 6 | 25 | 625 | 0.956 | 3.09 | 0.127 | 0.080 | −3 | 0.32 |
| 5 | 8 | 7 | 25 | 3,125 | 1.013 | 2.87 | 0.090 | 0.024 | −11 | 0.96 |
| 7 | 8 | 7 | 49 | 16,807 | 1.008 | 2.93 | 0.098 | 0.016 | −3 | 0.22 |

**Table 3.5b (`[N]`, controls).** `M_2` per coset divided by `|V|`, using the true `r_Q`, a uniformly random `r`, and `r = 0`, on the same cosets. The diagonals agree to within 1.4% (≈ `c_2`) for all three shifts.

| `(p, n)` | true `r_Q` | random `r` | `r = 0` | true/random | zero/true |
|---|---:|---:|---:|---:|---:|
| (3, 7) | 0.475 | 0.588 | 1.200 | 0.81 | 2.53 |
| (3, 8) | 0.751 | 0.435 | 0.992 | 1.73 | 1.32 |
| (3, 10) | 0.409 | 0.469 | 1.168 | 0.87 | 2.85 |
| (3, 11) | 0.510 | 0.468 | 1.112 | 1.09 | 2.18 |
| (3, 13) | 0.732 | 0.728 | 1.392 | 1.005 | 1.90 |
| (3, 16) | 0.553 | 0.551 | 0.845 | 1.005 | 1.53 |
| (5, 6) | 0.720 | 0.612 | 1.064 | 1.18 | 1.48 |
| (5, 7) | 0.714 | 0.711 | 1.492 | 1.004 | 2.09 |
| (5, 8) | 0.655 | 0.629 | 1.022 | 1.04 | 1.56 |
| (5, 9) | 0.651 | 0.638 | 1.392 | 1.02 | 2.14 |
| (5, 11) | 0.523 | 0.614 | 1.545 | 0.85 | 2.96 |
| (7, 8) | 0.840 | 0.752 | 1.087 | 1.12 | 1.29 |
| (7, 9) | 0.772 | 0.754 | 1.581 | 1.02 | 2.05 |
| (7, 15) | 0.811 | 0.733 | 1.974 | 1.11 | 2.43 |

**Reading (`[N]`).**
- `r_Q` behaves statistically like a typical point of a white-noise landscape: true/random ratio 0.81–1.73, mean 1.06.
- Showing that `Sigma(Q)` is small therefore needs information on *where* `r_Q = Frob^{-1}(I(Q))` lands as `Q` varies, and that is exactly the `Q`-averaged problem. By Lemma A.1, the H-average cannot supply it.
- The zero shift is systematically worse (x1.3–3.0) because `chi` correlates with the multiplicative structure of the low-degree `G`.
- So the Frobenius point is *generic*, not structured. There is also no algebraic structure at `r_Q` to exploit.

### 3.6 Lemma A.6 — Mod-4 parity (`[T]`, verified `[N]`)

If `v_Q(G) ≠ 0` for all `G in V`, then `Sigma(Q) ≡ |V| (mod 4)`. In particular `Sigma(Q) ≠ 0`.

*Proof.* `prod_G v_Q(G) = prod_G J(G) · prod_G J(G+1) = (prod_G J(G))^2 = 1`, because `G -> G+1` permutes `V`. So `#{G : v = -1}` is even, and `Sigma = |V| - 2 #{v = -1}`. ∎

`[N]` There were 0 violations over all 14 cases; the number of fully nonvanishing cosets per case ranged from 15 to 15,890. The lemma explains the recurrent values −3, −11, −13 (each `≡ |V| mod 4`). The parity floor contributes at most `N_Q` to `M_2`, which is negligible.

### 3.7 Exponent and Betti bookkeeping (`[T]` arithmetic, `[X]`; Suite A4)

| `p` | slack `m/n -> 1/p` | PV gap at prime `Qt` (`1/2 - 1/p`) | Thm-1 limit `2/p` | `H_2(1/p)` bits/n | pointwise budget `log2(p)/(2p)` | deficit | `q` threshold `2^{2p H_2(1/p)}` | family budget `(1+1/p) log2(p)/2` |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 3 | 1/3 | 1/6 | 2/3 | 0.918 | 0.264 | 0.654 | 45.6 | 1.057 |
| 5 | 1/5 | 3/10 | 2/5 | 0.722 | 0.232 | 0.490 | 149.0 | 1.393 |
| 7 | 1/7 | 5/14 | 2/7 | 0.592 | 0.201 | 0.391 | 311.6 | 1.604 |
| 11 | 1/11 | 9/22 | 2/11 | 0.440 | 0.157 | 0.282 | 814 | 1.887 |
| 13 | 1/13 | 11/26 | 2/13 | 0.391 | 0.142 | 0.249 | 1154 | 1.993 |

- **Pointwise (`[T]` arithmetic).** A single-`Qt` Weil/Katz-type bound with Betti number ≈ `binom(n, n/p)` needs `binom <= p^{(m+1)/2}/n^2`.
  - This fails by 0.65 / 0.49 / 0.39 bits per unit `n` at `p = 3/5/7`.
  - It would work only for `q > 45.6 / 149 / 311.6`, reproducing S20's `q > 149` at `p = 5`.
- **Family (`[X]`).** `sum_{H≠0} C(H)` is one trace sum over `(F, H) in A^{n+m+1}`.
  - Deligne-type square-root cancellation would need a Betti number `<= p^{(n+m+1)/2}/n^4`, i.e. growth `<= 2^{1.057} / 2^{1.393} / 2^{1.604}` per unit `n`.
  - We know of no bound of this size for the four-fold Möbius (discriminant-Kummer) sheaf at `q = p`.
  - Sawin–Shusterman's cohomological method (`arXiv:1808.04001`) proves Chowla-type asymptotics in `F_q[T]` only when `q` is large relative to `p`. It does not reach the prime-field regime `q = p in {5, 7}`. This is literature context, not re-verified here.
- **`p = 3` side remark (`[X]`).**
  - At `p = 3`, `1/p = 1/3 > 1/4`, so `F_3` lies inside the Burgess length range for *linear* arguments.
  - A Burgess-type route would still need a Burgess bound for the *quadratic* argument `(x+G)(x+G+1)` over `F_3[T]`-intervals. We know of none.
  - This is not an `F_5/F_7` route.

### 3.8 Part A disposition

- **RETIRED (`[X]`):**
  - (a) H-averaged `M_2` via Fourier-on-H. It is circular: `Chat >= 0` and `Chat(0) = M_2`.
  - (b) S20 Theorem 1 inside `M_2`. A positive proportion of the mass is uncovered.
  - (c) Modulus-extension or unfolded large sieve. The floor is `kappa p^{n+m}`.
- **RETAINED (`[T]`):** Lemmas A.1, A.2 (with the `n_0` table), A.4, A.5, A.6.
- **OPEN target** (unchanged in substance from S21-1, now in polylog form): `E_{Q in D_n}[(S_Q(r_Q)/|V|)^2] = o(n^{-4})`. Equivalently: `r_Q` is equidistributed in `A/V` against the specific test function `S_Q^2`, at polylog precision.

---

## 4. Part B — Can `U_L^p` Plus a Split `K = XY` (`XYZ`, Cartier-Shifted, B-Free) Bypass `Adm_{B^2}`?

### 4.1 Lemma B.1 — dlog splitting of `G_{B^2}` (`[T]`, verified `[N]`)

Let `B` be squarefree monic of degree `b`, and write `G_R := (F_q[T]/R)^x`. The map
$$u \mapsto \big(u \bmod B,\ u'/u \bmod B\big):\ G_{B^2} \to G_B \times (\mathbb F_q[T]/B, +)$$
is a group isomorphism. Consequently:
- `H_B := {w^p mod B^2} = G_B x {0}`, of index `q^b`;
- `Adm_{B^2} = B' · H_B = G_B x {beta}`, with `beta := B''/B' mod B`;
- `K mod B^2 in Adm <=> K'/K ≡ B''/B' (mod B) <=> B | K'B' - KB''` (the finite Cartier condition).

*Proof.*
- Homomorphism: `(uv)'/(uv) = u'/u + v'/v`.
- Kernel: for `u = 1 + Bw`, `u'/u ≡ B'w (mod B)`. Since `B` is separable, `B'` is a unit mod `B`, so this vanishes iff `B | w`.
- Orders match: `phi(B^2) = phi(B) q^b`.
- `(w^p)'/w^p = 0` and Frobenius is bijective on `G_B`, so `H_B = G_B x {0}`.
- Finally, `(B'u)'/(B'u) = B''/B' + u'/u`. ∎

`[N]` Checks on 20 moduli (`p in {3, 5, 7}`, `b in {2, 3}`):
- The map is bijective, and homomorphic on 30 random pairs per modulus.
- The Frobenius, dlog and `Car_fin` descriptions of `Adm` coincide.
- The additive admissible set `{u : B | u'B' - uB''}` equals `{R'B - RB'}` and has size `p^b`.
- `#{K in M_{2b+d} : Car_inf = Car_fin = 0} = p^{b+d-a}` exactly (81, 27, 625, 243, 729) on `(p, b, d) = (3,2,3), (3,2,1), (5,2,2), (3,3,3), (3,2,6)`, with `a = #{j < d : j ≡ -1 mod p}`.

In these coordinates the S22-1 characters `Psi_B = (G_{B^2}/H_B)^` are just the additive characters `psi_lambda` of the second factor, and `psi_lambda(B') = psi_lambda(beta)`.

### 4.2 Lemma B.2 — Coset-typicality identity (`[T]`, verified `[N]`)

Let `N : G_{B^2} -> C` be any weight, for example the count of `K = XY` in a given residue class. Let `Var_gamma` be the variance of `N` on the coset `G_B x {gamma}`, and let `c(chi_1, lambda) := Nhat(chi_1 psi_lambda)`. Then
$$\mathrm{Var}_{\mathrm{Adm}} = \mathrm{Var}_\beta = R_B \cdot \operatorname{avg}_\gamma \mathrm{Var}_\gamma,\qquad R_B := \frac{\sum_{\chi_1\ne 1}\big|\sum_\lambda c(\chi_1,\lambda)\,\psi_\lambda(\beta)\big|^2}{\sum_{\chi_1\ne 1}\sum_\lambda |c(\chi_1,\lambda)|^2}\ \in [0, q^b].$$

*Proof.*
- Restricting to the coset `gamma` and applying Parseval on `G_B` gives `Var_gamma ∝ sum_{chi_1 ≠ 1} |sum_lambda c(chi_1, lambda) psi_lambda(gamma)|^2`.
- Averaging over `gamma` by orthogonality gives `∝ sum_{chi_1 ≠ 1} sum_lambda |c|^2`, with the same constant.
- Cauchy–Schwarz over the `q^b` values of `lambda` gives `R_B <= q^b`. ∎

`[N]` The character formula reproduces the direct coset computation with relative difference `0.0` on the 12 checked rows. Rows with `R_B = 0` agree to float noise (~1e-31).

### 4.3 Lemma B.3 — Phase-blindness and sharpness (`[T]`, sharpness `[N]`)

**Definition.** A bound for `Var_Adm` is *phase-blind* if it remains valid with `beta` replaced by an arbitrary coset label `gamma`. Examples: triangle or CS over `Psi_B`; `sup_gamma Var_gamma`; any `L^1(f-hat)`-type estimate at `infinity` that leaves the `psi`-sum untouched.

**Claims.**
- (i) A phase-blind bound must dominate `max_gamma Var_gamma`. The best a-priori control of that maximum is `sum_gamma Var_gamma = q^b avg_gamma Var_gamma`, i.e. `R_B <= q^b`.
- (ii) The cap is sharp over admissible weights. If `N` is supported on a single `H_B`-coset, then `R_B = q^b`.
  - In our audit, `R_B = q^b` holds exactly in **10/266** rows. All of them are 1-smooth weights over `F_3`, with support fraction 0.009–0.028.
  - These rows cover the split shapes sym, asym+1, asym+2 and XYZ.

So, for any split shape tested, a phase-blind estimate that holds uniformly over the weight class cannot beat `q^b`. The `q^b = q^{0.49n}` gap of S22-1 is **not a property of the `Adm` coset**: it is the price of not using `beta`.

### 4.4 Split audit (`[N]`, Suite B3)

**Configurations.**
- `(p, b, d) in {(3,2,2), (3,3,2), (3,2,3), (3,3,3), (3,4,2), (5,2,2), (5,3,2), (7,2,2)}`, with 2–4 squarefree `B` each.
- Splits of `deg K = 2b + d`:
  - sym: `(ceil(k/2), floor(k/2))`;
  - asym+1 and asym+2: shifted by 1 or 2;
  - long-Y: `(d - 1, 2b + 1)`, kept where it is not a duplicate;
  - XYZ: three factors.
- Weights: `const_1`, 1-smooth, `mu`.
- `Car_inf` is imposed when `d = p`.
- "Dense" means support fraction `>= 0.9` on `G_{B^2}`.

**Table 4.4a — overall.**

| subset | rows | `R_B` min | `R_B` mean | `R_B` max | max `R_B/q^b` | max `max_gamma Var_gamma / avg` | mean percentile of `Var_Adm` |
|---|---:|---:|---:|---:|---:|---:|---:|
| all | 266 | 0 (float) | 1.912 | 27 (`= q^b`) | 1.000 | 27.0 | 0.603 |
| dense support | 74 | 0.485 | 1.070 | 1.981 | 0.122 | 2.868 | 0.559 |
| sparse support | 192 | 0 (float) | 2.236 | 27 (`= q^b`) | 1.000 | 27.0 | 0.620 |

**Table 4.4b — dense rows by split.**

| split | rows | `R_B` range | mean | max `R_B/q^b` | max `max/avg` |
|---|---:|---|---:|---:|---:|
| sym | 25 | 0.485–1.981 | 1.117 | 0.122 | 2.693 |
| asym+1 | 22 | 0.724–1.686 | 1.148 | 0.080 | 2.868 |
| asym+2 | 9 | 0.539–1.223 | 0.920 | 0.023 | 1.533 |
| long-Y `(d-1, 2b+1)` | 4 | 0.513–1.054 | 0.724 | 0.019 | 1.535 |
| XYZ | 14 | 0.799–1.397 | 1.061 | 0.105 | 2.052 |

**Table 4.4c — dense rows by `(p, b, d)` and by weight.**

| `(p, b, d)` | (3,2,2) | (3,2,3) | (3,3,2) | (3,3,3) | (3,4,2) | (5,2,2) | (5,3,2) | (7,2,2) |
|---|---|---|---|---|---|---|---|---|
| dense rows | 2 | 6 | 10 | 6 | 6 | 14 | 13 | 17 |
| `R_B` range | 1.099 | 0.724–0.947 | 0.513–1.777 | 1.108–1.981 | 0.930–1.179 | 0.485–1.265 | 0.817–1.397 | 0.539–1.201 |

By weight:
- `const_1`: 46 dense rows, `R_B` 0.485–1.981, mean 1.168.
- `mu`: 28 dense rows, 0.513–1.397, mean 0.909.
- 1-smooth: 0 dense rows. Every 1-smooth row has sparse support (tiny alphabet; cf. the sparse-alphabet caveat in S22-1/S23-1).

**Reading.**
- On dense supports `R_B = O(1)` for **every** split (0.485–1.981, mean 1.07).
- `Var_Adm` sits at mean percentile 0.56 among the `q^b` coset variances.
- The coset-variance profile is flat on dense rows:
  - `max_gamma Var_gamma / avg <= 2.87`;
  - `(avg Var_gamma^2)^{1/2} / avg <= 1.22`;
  - `(avg Var_gamma^4)^{1/4} / avg <= 1.54`.
- No split (asymmetric, long-Y, three-factor) shifts `R_B` systematically; the differences between splits are within the spread over `B`.

**Consequences.**
- (a) The truth is favourable, consistent with S23-1's "zero `q^b` growth".
- (b) Every tested split is still subject to Lemma B.3. A split only factors `c(chi_1, lambda) = Xhat(chi_1, lambda) Yhat(chi_1, lambda)`; it never supplies the value of `beta`.
- (c) A **B-free** split (degrees and weights independent of `B`, including character-twisted weights) carries no `beta`-information at all. Any bound derived from its structure alone is phase-blind and capped at `q^b`.

### 4.5 Lemma B.4 — `U_L^p` cannot touch `Psi_B` (`[T]`)

In the S22-1 `Adm`-Parseval formula, the summand is
`sum_{psi in Psi_B} psibar(B') sum_eta fhat(eta) eta(w)^{-2} A_x(chi_1 psi, eta) A_h(chi_1 psi, eta)`.

- The `U_L^p` quotient theorem restricts `eta` to `(U_L/U_L^p)^` and bounds `||fhat_k||_1 <= q^{(L+1)/2}`. It acts only on the character `eta` of `U_L` at `infinity`.
- For each fixed `eta`, the `psi`-sum is a Lemma B.2 phase sum with `c_eta(chi_1, lambda) = A_x(chi_1 psi_lambda, eta) A_h(chi_1 psi_lambda, eta)`, and Lemma B.3 applies verbatim.
- Hence `U_L^p` combined with any split inherits the `q^b` cap.
- This is separate from DE-FQ-S23-1-01 (`U_L^p` L^1 + RW Frob), which concerns the loss on the `eta` side.

*Proof.* The character group of `G_{B^2} x U_L` is a direct product (finite place vs. the place at `infinity`). `U_L^p`-invariance is a statement in the second factor only. ∎

### 4.6 Lemma B.5 — Cartier-shifted split: exact annihilation, degree-infeasible (`[T]`, toy `[N]`)

**Lemma.** Let `K = X · Y_0^p` with `Y_0` ranging over `M_{y_0}` and any weight on `X`. If `y_0 >= b`, then `N` is constant on every `H_B`-coset. In particular `Var_Adm = 0` exactly, and so is every coset variance.

*Proof.*
- `(Y_0 + Bw)^p ≡ Y_0^p (mod B^2)`, so `Y_0^p mod B^2` depends only on `Y_0 mod B`.
- For `y_0 >= b`, the monic `Y_0` of degree `y_0` hit every residue class mod `B` exactly `q^{y_0-b}` times.
- So the Y-weight is `q^{y_0-b}` times the uniform measure on `H_B` (non-units drop out), and `N = N_X * N_Y` is `H_B`-invariant. ∎

**Partial shift (`y_0 < b`, `[T]`).** Here `c(chi_1, lambda) = Xhat(chi_1, lambda) · Yhat_0(chi_1^p)`, and `Yhat_0` does not depend on `lambda`. The `Psi_B` phase sum is therefore that of `X` alone. A partial shift damps `chi_1` but supplies no phase information, so Lemma B.3 still applies.

**Feasibility (`[T]`).** The shift needs `deg K = 2b + d >= x + p y_0 >= pb`, i.e. `d >= (p-2) b`. At all six corners of S22-1 Table 2.2 (`b ≈ 0.49–0.50`, `d <= 0.3375`) this fails by a wide margin; at `p = 5`, for example, `2b + d <= 1.32 < pb = 2.45`.

**Table 4.6 (`[N]`, Suite B3b).** All 20 rows (`(p, b, x, y_0) = (3,2,1,2), (3,2,2,2), (3,2,1,3), (5,2,1,2), (3,3,1,3)`; two `B` each; `const_1` and `mu` on `X`) match the prediction:
- `Var_Adm <= 1.8e-31` (float zero);
- average coset variance `<= 7.7e-32`;
- total `Var_G = 0.069–2.0`.

### 4.7 `theta`-smoothness and corner bookkeeping (`[T]` arithmetic; Suite B4)

Corners are taken from S22-1 Table 2.2 / S23-1. Units are fractions of `N`, and `tau = (tau/d) · d`.

| `p` | `(u, v)` | `b` | `d` | `tau` | phase-blind excess `b - d + tau` | Cartier `pb <= 2b + d`? | `k_min = ceil(b/(d - tau))` | `theta_max = 0.0006 d` | min # primes in a degree-`b` factor `ceil(b/theta)` |
|---:|---|---:|---:|---:|---:|---|---:|---:|---:|
| 5 | (0.24, 0.49) | 0.49 | 0.3375 | 0.1826 | 0.3351 | no | 4 | 2.03e-4 | 2,420 |
| 5 | (0.36, 0.50) | 0.50 | 0.1750 | 0.1050 | 0.4300 | no | 8 | 1.05e-4 | 4,762 |
| 5 | (0.49, 0.50) | 0.50 | 0.0125 | 0.0075 | 0.4950 | no | 100 | 7.5e-6 | 66,667 |
| 7 | (0.36, 0.50) | 0.50 | 0.1633 | 0.1166 | 0.4533 | no | 11 | 9.8e-5 | 5,104 |
| 7 | (0.49, 0.50) | 0.50 | 0.0117 | 0.0084 | 0.4967 | no | 150 | 7.0e-6 | 71,226 |
| 3 | (0.36, 0.50) | 0.50 | 0.2100 | 0.0699 | 0.3599 | no | 4 | 1.26e-4 | 3,969 |

What the columns show:
- **Phase-blind excess.** `b - d + tau > 0` at every corner (0.34–0.50), so phase-blind routes close nowhere. This is optimistic: it omits `+a`.
- **Cartier shift.** Infeasible at every corner.
- **`theta`-smoothness** (`theta_max = 0.0006 d`, L4706). A factor of degree `b` has at least 2,420–71,226 prime factors. Any split that relies on a *structured* factor of degree `>= b` must build it from thousands of primes of degree `<= theta N`.
- **k-th coset moment.**
  - `Var_Adm^k <= sum_gamma Var_gamma^k` gives `Var_Adm <= q^{b/k} (avg_gamma Var_gamma^k)^{1/k}`.
  - With a flat profile (empirical 4th-moment ratio `<= 1.54`) and `avg ≈ q^{a-d}`, closing requires `k >= k_min` (optimistic: `a` omitted).

**Survival matrix (contract check: `q^b` sparsity and `theta <= 0.0006 d`).**

| candidate bypass | survives `q^b` `Adm` sparsity? | survives `theta <= 0.0006 d`? | degree budget `deg K = 2b + d` | status |
|---|---|---|---|---|
| symmetric `K = XY` + `CS(Psi_B)` (S22-1 baseline) | no: phase-blind, cap `q^b` attained (B.3) | yes | yes | retired upstream (S22-1/S23-1) |
| asymmetric splits (asym+1, asym+2) | no (B.3); `R_B` unchanged empirically (B.4) | yes | yes | **RETIRED** `[T][N]` |
| long-Y split `(d-1, 2b+1)` | no (B.3, B.4) | Y needs `>= ceil((2b+1)/theta)` primes; allowed | yes | **RETIRED** `[T][N]` |
| three-factor `K = XYZ` | no (B.3, B.4) | yes (S22-1 Weapon 2 already retired the free-`Z` variant) | yes | **RETIRED** `[T][N]` |
| any B-free / character-twisted split | no: no `beta`-information, hence phase-blind (B.3) | n/a | n/a | **RETIRED** `[T]` |
| any split + `U_L^p` quotient theorem | no: `U_L^p` acts on `eta` at `infinity` only (B.4) | n/a | n/a | **RETIRED** `[T]` |
| Cartier-shifted `K = X·Y_0^p`, `y_0 >= b` | **yes**: `Var_Adm = 0` exactly (B.5) | `Y_0` needs `>= 2,420–71,226` primes; allowed | **no**: needs `d >= (p-2)b`, false at all 6 corners | **RETIRED** `[T]` (infeasible) |
| partial Cartier shift, `y_0 < b` | no: the factor is `lambda`-flat and carries no phase information | yes | yes | **RETIRED** `[T]` |
| k-th coset-moment bound (phase-sensitive) | would survive if proved for `k >= k_min` (4–150) | n/a | n/a | **OPEN** `[X]` |
| uniform coset equidistribution `max_gamma Var_gamma <= q^{o(N)} avg` | would survive; empirically `max/avg <= 2.87` | n/a | n/a | **OPEN** `[X]` |

**Net result.** Only the Cartier shift survives the `q^b` sparsity, and it fails the degree budget. Every candidate that fits the degree budget is phase-blind, i.e. it fails the sparsity test.

### 4.8 Part B disposition

- **RETIRED (`[X]`):**
  - Split-based `Adm` bypass: sym, asym, long-Y, XYZ and B-free/twisted splits, with or without the `U_L^p` pairing. All are phase-blind, with a split-invariant `q^b` cap.
  - The Cartier-shifted split: exact, but degree-infeasible.
- **RETAINED (`[T]`):** Lemmas B.1–B.5, the survival matrix, the `k_min` and `theta` tables.
- **OPEN (`[X]`):** a `beta`-sensitive `Adm` estimate. Since `avg ≈ q^{a-d}`, `cor:odd-smooth` (`hexagon:2612.01695v1`) needs only `E_B R_B <= q^{d-a-tau-Omega(N)}`, a *positive* power of `q`, against the phase-blind `q^b`. Any of the following would do:
  - (i) uniform coset equidistribution, `max_gamma Var_gamma <= q^{o(N)} avg_gamma Var_gamma`;
  - (ii) its k-moment form for `k >= k_min`;
  - (iii) S23-1's level-0.98 sparse-coset BDH / `z^p`-shift correlation theorem.

  Each requires using `beta = B''/B'`, i.e. the arithmetic of `B` rather than that of the split. S22-1 Weapon 1 (B_top 3-tensor B-averaging, retired) does not supply it.

---

## 5. Verification

- **Command:** `py -3 -B -I scripts/exp_c1_5.py`, run from this directory with Python 3.14.5, pure stdlib, fixed seeds.
- **Output:** `results/c1_5_results.json`. Timings go to stdout only, so the JSON is deterministic.
- **Dual run.** Two independent runs both finished with `TOTAL checks=602 violations=0` and exit code 0 (runtimes 287.2 s and 314.8 s). Both runs produced results SHA-256 `d27b555dac020df6df6024c0827a6ebef164ab1f35e534fe3ce6104d2c0b3fbc`, and the two outputs are byte-identical (`cmp`).
- **Script:** SHA-256 `267d091db4d9e5323cc9f3a64f1bd111cdd9af25949cba38f00b568f6243601a`.
- **Encoding:** script, JSON and report are UTF-8 without BOM, LF line endings. The JSON is ASCII-only.

| suite | content | checks | violations |
|---|---|---:|---:|
| `suite_0A_partA_identities` | Pellet vs factorization `mu`; Frobenius-fiber identity; `M_2` three ways; graded `N_c` identity | 24 | 0 |
| `suite_0B_partB_identities` | dlog isomorphism (bijective + homomorphic); `Adm` = Frobenius = dlog = `Car_fin`; additive subspace `{R'B - RB'}`; admissible count `p^{b+d-a}` | 85 | 0 |
| `suite_A1_A2_H_landscape_and_coverage` | `C(0)`, `sum_H C(H) = M_2` exactly, `Chat(0) = M_2`, `Chat >= 0`, Parseval-on-H, integrality, mod-4 parity (14 cases) | 98 | 0 |
| `suite_A3_white_noise` | `S(r_Q) = Sigma(Q)`, `V`-periodicity, Weil covariance bounds (5 cases x 12 lags) | 70 | 0 |
| `suite_A4_exponents` | exponent table, `c_2` and `n_0`, modulus-extension arithmetic | 15 | 0 |
| `suite_B3_split_audit` | `R_B` identity (direct vs characters), `0 <= R_B <= q^b`, 266 rows | 278 | 0 |
| `suite_B3b_cartier_toy` | exact annihilation for `y_0 >= b` (20 rows) | 20 | 0 |
| `suite_B4_exponents` | phase-blind excess `> 0` and Cartier infeasibility at 6 corners | 12 | 0 |
| **total** | | **602** | **0** |

---

## 6. Disposition and Recommendations

1. **Negative cache.** `report_failure` (`mark_attempt_failed = false`) is filed for three routes:
   - (i) H-averaged `M_2` via Fourier-on-H / Theorem-1-in-`M_2` / modulus-extension large sieve;
   - (ii) split-based `Adm_{B^2}` bypass (asym, long-Y, XYZ, B-free/twisted, `U_L^p` pairing);
   - (iii) the Cartier-shifted split (degree-infeasible).
2. **Retained `PARTIAL_TOOL` identities (`[T]`):**
   - A.1: H-average = coset `L^2`, with `Chat >= 0`.
   - A.2: polylog reformulation, plus the `n_0` table.
   - A.4: large-sieve floor.
   - A.5: white-noise covariance lemma.
   - A.6: mod-4 parity.
   - B.1: dlog splitting, `Adm = G_B x {beta}`.
   - B.2: coset-typicality identity.
   - B.3: phase-blindness cap.
   - B.4: `U_L^p` / `Psi_B` orthogonality.
   - B.5: Cartier annihilation.
3. **Do not invest further waves in:** H-averaging or Fourier-on-H for `M_2`; modulus extension; split engineering (degrees, number of factors, twists) for `Adm_{B^2}`; `U_L^p` pairings at the finite place.
4. **Live targets (both `[X]`, both phase-sensitive):**
   - **(A)** A `Q`-averaged distribution statement for the Frobenius point `r_Q = Frob^{-1}(I(Q))` in `A/V` against `S_Q^2`, at polylog precision. This is the exact content of `M_2 = o(p^{n+m+1}/n^4)` (§3.8).
   - **(B)** A `beta`-sensitive `Adm` estimate, `E_B R_B <= q^{d-a-tau-Omega(N)}` (§4.8). Empirically `R_B = O(1)`.
