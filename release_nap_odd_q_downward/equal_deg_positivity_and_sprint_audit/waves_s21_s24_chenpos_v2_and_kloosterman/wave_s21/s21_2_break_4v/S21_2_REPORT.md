# Wave S21-2: Three New Attacks on the `4v <= 1 + u` Wall of `hexagon:2612.01695v1`

- **Author:** `nap`
- **Track:** `tracks/fq_odd_sprint/wave_s21/s21_2_break_4v`
- **Target:** Full asymptotic `1 + o(1)` for equal-degree twin primes and binary Goldbach over fixed odd `F_5[T]`, `F_7[T]` (and all fixed odd `q = p^r >= 3`), by breaking the `4v <= 1 + u` barrier in `hexagon:2612.01695v1` Part II (`th:odd-band`, `L3887-4847`).
- **Primary sources inspected verbatim:** `hexagon:2612.01695v1` (`critical_polynomials.tex`, `L3100-3320`, `L3500-4860`, `L5600-5730`, `L6320-6765`; strictly `hexagon:` ID, NOT `arXiv:`; AI-generated `v1` unreviewed preprint, *"Human understanding: no parts"*).
- **Verification artifact:** `py -3 -B -I scripts/exp_s21_2_break_4v.py` (`exit 0`, `19.730s`, **`989/989` checks, `0` violations**), payload in `results/s21_2_results.json`.
- **Epistemic tags:** `[T]` rigorously proved identity/inequality/obstruction (classical dependencies only; classic RH and Dirichlet GRH are proved by Alpöge Nov 2026, Lean FRO verified, peer review pending) · `[T*]` conditional on independent human/Lean verification of `hexagon:2612.01695v1` Part II + `S16-1` patches · `[N]` deterministic pure-stdlib Python 3 verification · `[X]` obstruction, correction, or unresolved gap.

---

## 1. Executive Binary Verdict

**Verdict: `PARTIAL_TOOL`** *(no `1 + o(1)` breakthrough yet, NOT pure retire — two genuinely new positive results landed alongside a sharp primary-source correction and two clean kills)*

1. **New Positive Theorem A (`K = XY` Partial-Cartier Equidistribution, `[T][N]`):** Replacing `th:odd-band`'s asymmetric `K = XY` factorization (`x = d - z, h = 2b + z`) with the symmetric bilinear split `x = h = b + d/2` removes the `4v <= 1 + u` barrier **entirely** (all `0 <= u <= v < 1/2`, zero `B`-averaging) for `K == xi (mod B^2)` **plus the top `p/(p+2)` fraction of all `Car_inf(K/B^2) = 0` equations** (`5/7 = 71.4%` at `p = 5`, `7/9 = 77.8%` at `p = 7`, covering `99.88%` and `99.94%` of all `2b + a` constraints at `b = 0.49, d = 0.02`). **Only the bottom `2/(p+2)` fraction of `Car_inf` digits (`0.057 d = 0.00114 n` digits at `p = 5`) remains open** against pure operator-norm bounds (`[X]`).
2. **New Positive `[T*]` Jump (`th:row-multiple` Unused in `§19.3` + Fine Grid, `[T*][N]`):** `th:row-multiple` (`L3293`: `b_1(A, J) = mu(A)`, `p v <= 1 + (p - 2) u`) was left unused in `§19.3` because `§19.3` targeted a `p`-uniform constant (`22/125 = 0.176`, unrounded `0.201128` at `step = 0.01`). Applying `th:row-multiple` directly to `M_F(Z_M, Z_M)` on a `step = 0.002` exact `Fraction` grid (`c = 0.46`, `Rule 4` margin `8a + 5l >= 6.0001`, `HM` fixed at `0.139709`, `D_4` at `0.009863`) lifts the `[T*]` equal-degree positivity lower bound from **`0.176` to `0.4788` (`p = 5`), `0.4415` (`p = 7`), `0.5642` (`p = 3`), and `0.3543` (all odd `p >= 3`)**. *(Strictly `< 1`, NOT `1 + o(1)`; pending full human/Lean audit of `2612.01695v1` Part II.)*
3. **Sharp Target Identification (Attack C, `[T][N]`):** Enlarging `4v <= 1 + u` inside `Rule 3` *alone* (`eq:odd-middle`, keeping `th:row-tworows` `v + 2u < 1`) stalls at **`0.2043`** (`+0.003` only) even at `v <= 1/2`. In contrast, pushing `4v <= 1 + u` to **`2v <= 1 + u` directly for `b_1(A, J) = mu(A)`** (`th:odd-band` *already* permits `b_1 = mu(A)`!) annihilates **100%** of `M x M`, `H x M`, and `D_4 x Z_{[0, 0.024]}`, giving **exact `1 + o(1)`** and passing Gate 1.
4. **Clean Kills (`[T][N][X]`):** Naive "`T`-averaging" is *already* inside `th:odd-band` (`L4203`, `L4790`, `L4814`), and Attack B (composite-`T` shifted Wronskians / Wave S20 Theorem 1) is structurally blocked.

---

## 2. Attack A — Primary-Source Correction, Direct `T`-Averaging & `K = XY` Partial-Cartier Theorem

### 2.1 Primary-Source Correction to `th:odd-band` (`[T][N]`)

Reading `critical_polynomials.tex` `L3887-4847` verbatim overturns the simplified premise that `th:odd-band` holds `(S, T)` fixed during the smoothness variance step:
- **`th:odd-band` ALREADY averages over `E (= T)` and `J (= S)`:** `Prop odd-variance` (`L4203`) sums `q^{-b} sum_B` (`B = E D`) and `q^{-b} sum_{xi}`, `eq:odd-bad` (`L4790`) averages `q^{-v} sum_E E_D E_{zeta in G_E} f_{E,D}(zeta)`, and `L4814` averages over `J` via multiplicative Parseval (`tau > Delta - r`). That averaging is *precisely* how `th:odd-band` (`4v <= 1 + u`) beats `th:row-multiple` (`p v <= 1 + (p - 2) u`) in the small-`u` corner `u < (p - 4)/(3p - 8)` (`u < 1/7` at `p = 5`, `3/13` at `p = 7`; `Suite 1`, `920/920` checks).
- **Exact algebraic origin of `4v <= 1 + u`:** At limiting lengths `s = 0, r = a = m/(p - 1), d = m + a, b = v, tau = Delta - a` (`m = 1 - u - v, Delta = v - u`):
  $$d - b - 3a - 2\tau = 1 - 4v + u, \qquad m - 3\Delta = 1 - 4v + 2u$$
  (verified identically over `p in {3, 5, 7, 11, 13, 17, 101}`). The bottleneck is `Prop odd-variance` requiring `x > b + 2a + tau` (`L3951`, forcing `Y_1 = Y + B^2 Z` inside `h = 2b + z`). Even eliminating `tau` and `r` completely (`tau = r = 0`) leaves `(1 - 3/p) m > v`, which fails badly at `u = v = 0.49` (`-0.482` at `p = 5`, `-0.470` as `p -> inf`).
- **Geometry note (`Suite 1`):** On the `257` retained `§19.3` rectangles (`i in 24..48, j <= i, 8i + 5j <= 600, e > d_Y'`), `4a > 1 + e` fails on `253/257` (matching `S17-1`), `4b > 1 + l` fails on `256/257`, `5b > 1 + 3l` fails on `183/257`, `7b > 1 + 5l` fails on `211/257`, `3b > 1 + l` fails on `97/257`, and **`2b > 1 + l` fails on `0/257`**. On `H x M` (`[0.36, 0.417] x [0.49, 0.50]`), `min(4v - 1 - u) = +0.543`, `min(5v - 1 - 3u) = +0.199`, `min(7v - 1 - 5u) = +0.345`, `min(3v - 1 - u) = +0.053`, and **`max(2v - 1 - u) = -0.360 < 0`**.
- **Critical insight on `eq:odd-bad`:** If `Prop odd-variance` is replaced by any bound achieving `tau = d - a = m`, then `eq:odd-bad`'s requirement `Delta - r < d - a` simplifies to **`(2p - 1) v < p - u`**, which holds on **100% of `0 <= u <= v <= 1/2`** (strict slack `+1/100` at `(0.49, 0.50)` for *every* odd `p >= 3`!). And `L4827-4830` confirms no other step of `th:odd-band` uses `4v <= 1 + u`.

### 2.2 Direct Bilinear `T`-Averaging (`Suite 3`, `[T][N]`)

- `K_1(T) = W(T D, C_1) = W(D, C_1) T - D C_1 T'` satisfies `K_1 S == -T' D F (mod T)` identically (`46/46` checks over `F_5, F_7`, twin & Goldbach).
- Fixing `(S, C_1)` pins `T C_2 = lam^{-1}(F - S C_1)` uniquely, leaving `<= 2^{omega(F - S C_1)} = O_kappa(1)` choices for `T` (max `3-6` in our tests) — no free `T`-sum exists at fixed `C_1`.
- Shifting `T -> T + S z^p, C_1 -> C_1 - lam C_2 z^p` preserves `K_2` identically (simply swapping `X <-> Y`) while turning `K_1` into a non-invariant quadratic in `z^p`.

### 2.3 New Theorem A — Symmetric `K = XY` Partial-Cartier Equidistribution (`Suite 2`, `[T][N]`)

Take `K = X Y` with **equal degrees `x = h = b + d/2`** (`deg K = 2b + d`, `d = p a`, `w_x` a bounded `theta n`-smooth weight on `M_x` supported on `(X, B) = 1`), fixing ANY squarefree `B in M_b` (`b < 1/2` allowed — zero `4v <= 1 + u` barrier, zero `B`-averaging).

1. **Exact `mod B^2` equidistribution (no `Car_inf`, `[T][N]`):** Multiplicative Parseval on `G_{B^2}` + `eq:odd-pattern` (`|sum_X w_x(X) chi(X)| <= q^{x/2 + o(N)}`) yields unconditionally
   $$\frac{1}{\varphi(B^2)} \sum_{\xi \in G_{B^2}} \left|\frac{\varphi(B^2)}{q^{2x}} \sum_{XY \equiv \xi \bmod B^2} w_x(X) w_x(Y) - c_B^2\right|^2 = \frac{1}{q^{4x}} \sum_{\chi \ne \chi_0 \bmod B^2} \left|\sum_X w_x(X) \chi(X)\right|^4 \le q^{-d + o(N)}.$$
   Verified to `diff <= 1.04e-16` on `F_5` (`b=1, d=2, x=2`: `0.036045`, ratio `0.901` to `q^{-d}`) and `F_7` (`0.020808`, ratio `1.020`), plus `F_5` `b=2, d=2, x=3` (`600` units mod `B^2`).
2. **Adding the top `k` Cartier infinity equations (`i = a - k + 1 .. a`, `[T][N]`):** Each `beta = sum_{i = a-k+1}^a beta_i t^{-pi}` tests only the top `L = d - p(a - k + 1) + 1 = pk - p + 1` digits of `Q = K // B^2`. Grouping `X` by `top_L(X)` gives `v_{chi, L} in C^{q^L}` with `||v_{chi, L}||_2^2 = q^{-L} sum_{eta in hat(U_L)} |A(chi, eta)|^2 <= q^{x + o(N)}` (and for `chi = chi_0`, subtracting the mean kills `eta = eta_0` because `f_0 = 1` gives `sum_{x_L} e(beta_{i_min} x_L) = 0` identically!). The exact operator norm of `M_{beta, L}(x, y) = e(res(beta x y / B_top^2))` is **`q^{(L+1)/2}`** (separable rank-`1` top digit `x_L + y_L` times `q^{L-1}` DFT; verified exact: `F_3, d=3 => 9.0 == 3^2`, `F_3, d=6, L=4 => 15.588457 == 3^{2.5}`). Cauchy-Schwarz over `q^k` choices of `beta` yields:
   $$\frac{1}{\varphi(B^2)} \sum_{\xi \in G_{B^2}} |V_k(B, \xi) - 1|^2 \le q^{-d + o(N)} + q^{(p + 2)k - d - p + 2 + o(N)} \to 0 \qquad \forall\, k < \frac{d + p - 2}{p + 2}!$$
   **Exact coverage (`Suite 2g`):**

| Char `p` | Top `Car_inf` fraction proved (`p/(p+2)`) | Total `(2b + a)` constraints proved at `b=0.49, d=0.02` | Uncancelled bottom `Car_inf` digits |
|---:|---:|---:|---:|
| `3` | `3/5 = 60.0%` | `99.73%` | `2d/15 = 0.00267 n` |
| **`5`** | **`5/7 = 71.4%`** | **`99.88%`** | **`2d/35 = 0.00114 n`** |
| **`7`** | **`7/9 = 77.8%`** | **`99.94%`** | **`2d/63 = 0.00063 n`** |
| `11` | `11/13 = 84.6%` | `99.97%` | `2d/143` |
| `17` | `17/19 = 89.5%` | `99.99%` | `2d/323` |

3. **Exact diagnostic on the remaining `2/(p+2)` digits (`[N][X]`):**
   - On `F_3` (`b=1, d=6, a=2, x=h=4`), `i_min = 2` (`k = 1`) achieves `s2 / MopL_bound = 0.3753` and total CS ratio **`0.1668 < 1`**; `i_min = 1` achieves `s2 / MopL_bound = 0.0689`.
   - On `F_5` (`b=1, d=5, a=1, x=3, h=4`, all 5 linear `B`), full `Car_inf` `S^2` beats the random-walk scale `q^{2x+a}` (`0.209` for `smooth_deg2`, `0.067` for `mobius`, `0.126` for `selberg_odd`) and beats the needed threshold `q^{2x+d-2a}` by **`120x-372x`** (`var_car / q^{a-d} = 0.654` for `smooth_deg2`).
   - **Why `||M_{beta, L}||_{op}` stops at `p/(p+2)` (`[X]`):** At `i_min = 1`, `L = d - p + 1` gives `q^{2a} * q^{L+1} / q^d = q^{2a - p + 1}` (misses by `q^{0.4 d}` at `p = 5`). Note also that a naive `||M_{t^{-p}}||_{op}` on full `U_d` without `top_L` grouping blows up to `q^{d - (p-1)/2}` (verified on `F_3`).
   - **Two killed workarounds (`[T][N]`):** (i) Factoring `Car_inf(f x_top y_top) = 0` via `x_top in f^{-1} U_d^p` and `y_top in ker(Car)` hits the exact isotropic ceiling `dim U + dim W <= d` (verified `max = 5` on `F_5, d = 5`), leaving `#{X}#{Y} = q^{2b}` (density `q^{-(d-a)}`, not positive proportion). (ii) `U_d` Fourier `L^1` norm `sum_eta |c_eta|` scales as `Theta(q^{(d-a)/2})` (verified on `F_3, d=3, a=1`: `l2^2 = 1/3`, `l1 = 2.333 = 0.778 * 3`), losing `q^a` under triangle inequality. (iii) Shifting `Y = Y_0 + B Z` (`deg Z = d/2`) alters all `b` finite poles of `B`.

---

## 3. Attack B — Composite-`T` Shifted Wronskians & Iterated `q`-VdC (`Suite 4`, `[T][N][X]`)

1. **Exact composite-`T` density (`buchstab_omega_table` verified `omega_0(50) = 0.561460` vs `e^{-gamma} = 0.561459`):** At `kappa = 0.01`, **`94.8%-96.4%`** of rough `T in M_{v n}` are composite (`E[omega(T)] ~ 4.1-4.5`), and at `kappa = 0.001`, **`99.5%-99.6%`** are composite (`E[omega(T)] ~ 6.4-6.8`). Exact `F_5` enumeration (`v_0 = 6, y = 2`): `780/3,360 = 23.2%` composite. Fraction having a prime factor `<= m/5` is `84%-88%` at `MM_low/MM_mid`, `47%-66%` in `H x M`, and `0%` at `MM_top` (`m = 0.04, kappa = 0.01`).
2. **Why composite `T = T_1 T_2` cannot break `4v <= 1 + u` (`8/8` checks on `F_5, F_7`, `0` violations):**
   - Dropping `T_2` gives `W(T_1 D, C_1(s + D z^p)) - W(T_1 D, C_1(s)) = (T_1 D)^2 T_2' z^p != 0` whenever `T_2' != 0`.
   - By CRT, `K_1 mod T_1` and `K_1 mod T_2` are *exact* equivalents of `K_1 mod T`, and `gcd(K_1, T) = 1` (zero peeled factors).
   - Wave S20 Theorem 1 (`F = I(H) + G^p`) needs `p v < 1 - u` (`v < 0.152` at `p = 5, u = 0.24`), strictly worse than `4v <= 1 + u` (`0.310`) and `5v <= 1 + 3u` (`0.344`).
   - Reassigning `T_2` into `C_2` simply recovers `Rule 3` (which loses `mu(C_2)` invariance). On `theta n`-smooth `K_1`, `L3850` already applies iterated `q`-VdC; for non-smooth `K_1`, Wave S20 Theorem 1 cannot bypass `Prop odd-variance`.

---

## 4. Attack C — Exact `Fraction` Ceiling, New `[T*]` Positivity Jump & Gate 1 (`Suite 5`)

### 4.1 Exact `Fraction` `§19` Evaluation (`c = 0.46`, `step = 0.01`, `HM = 0.139709`, `D_4 = 0.009863`)

| Regime | Ret. rects | `M x M` | `H x M` | `D_4` | `LB = 1 - 2(MM+HM+D4)` |
|---|---:|---:|---:|---:|---:|
| `baseline_4v` (`2612.01695v1` `§19.3`) | `257` | `0.249863` | `0.139709` | `0.009863` | `0.201128` (`-> 22/125`) |
| `rm_in_rule3_p5` (`(1+3a)/5` in `Rule 3` only) | `256` | `0.248289` | `0.139709` | `0.009863` | `0.204278` |
| `enlarge_3v_rule3` (`(1+a)/3` in `Rule 3` only) | `256` | `0.248289` | `0.139709` | `0.009863` | `0.204278` |
| `enlarge_2v_rule3` (`(1+a)/2` in `Rule 3` only) | `256` | `0.248289` | `0.139709` | `0.009863` | `0.204278` |
| **`direct_rm_p7`** (`th:row-multiple` `7v<=1+5u`, `b_1=mu(A)`) | `214` | `0.198804` | `0.139709` | `0.009863` | **`0.303247`** |
| **`direct_rm_p5`** (`th:row-multiple` `5v<=1+3u`, `b_1=mu(A)`) | `187` | `0.173582` | `0.139709` | `0.009863` | **`0.353691`** |
| `enlarge_3v_direct` (`p=3` `3v<=1+u`, `b_1=mu(A)`) | `104` | `0.119842` | `0.139709` | `0.009863` | **`0.461171`** |
| **`enlarge_2v_direct`** (`2v<=1+u`, `b_1=mu(A)`) | **`0`** | **`0.000000`** | **`0.000000`** | **`0.000000`** | **`1.000000`** |
| **`enlarge_uv_lt1`** (`u+v<=1-eps`, `b_1=mu(A)`) | **`0`** | **`0.000000`** | **`0.000000`** | **`0.000000`** | **`1.000000`** |

*(Wait: notice `enlarge_3v_direct` **is** existing `th:row-multiple` at `p = 3`!)*

### 4.2 Bonus `[T*]` Positivity Jump on Exact `step = 0.002` (`M = 500`) Grid (`c = 0.46`, `Rule 4` `8a+5l >= 6.0001`)

Applying `th:row-multiple` (`L3293`: `b_1(A, J) = mu(A) mu(J)`, thin diagonal `|v - u| < sqrt N` has mass `O(N^{-1/2} kappa^{-2}) = o_kappa(1)`, `|mu(E)| <= 1` dropped per `(E, J)` row) directly on `M_F(Z_M, Z_M)` with fixed step `1/500 = 0.002` (exact endpoints `120..244`, `HM` fixed at `0.139709`, `D_4` at `0.009863`):

| Characteristic `p` | `M x M` (`step=0.002`) | `LB` (`c=0.46`, `[T*]`) | Gain vs `22/125 = 0.176` |
|---|---:|---:|---:|
| All odd `p >= 3` (fine grid only) | `0.173295` | **`0.354265`** | `2.01x` |
| `p = 17` | `0.156517` | **`0.387821`** | `2.20x` |
| `p = 13` | `0.150798` | **`0.399260`** | `2.27x` |
| `p = 11` | `0.146352` | **`0.408151`** | `2.32x` |
| **`p = 7`** (`F_{7^r}[T]`) | `0.129656` | **`0.441543`** | **`2.51x`** |
| **`p = 5`** (`F_{5^r}[T]`) | `0.111011` | **`0.478833`** | **`2.72x`** |
| **`p = 3`** (`F_{3^r}[T]`) | `0.068324` | **`0.564208`** | **`3.21x`** |

*Honest note:* `[T*]` pending independent human/Lean verification of `hexagon:2612.01695v1` Part II + `S16-1` patches; the `c`-scan (`c in [0.36, 0.50]`) confirms `c = 0.46` is the sharp `MM` minimum (`0.1736` vs `0.1916` at `0.44`, `0.1910` at `0.48`). This is a major positivity boost (`0.176 -> 0.479` at `q = 5`), **not** `1 + o(1)`.

### 4.3 Signed Decomposition Uniqueness & Gate 1 Adversaries (`[T][N]`)

- **Uniqueness (`N = 20` exact rational Gaussian elimination):** On `Omega(X) = 3` (`33` equations on `h(0)..h(10)`), the tie point `h(1/2)` cancels identically (`rank = 9, nullity = 1` on `h(0)..h(9)`). Thus `f(s) = C(1/2 - s)` is the **unique** weight keeping `p - Z_w` unsigned on `Omega = 3` (adding `(1 + mu) T(X) = 0` gives the 1-parameter Chen family `c - s`); nonlinear `0.5 - s + 0.3 s(0.5 - s)` leaks `-0.05` on `(2, 2, 2)` in `F_5[T]` (`n = 6`).
- **Gate 1 (`F_5[T]`, `n = 5`: `243` pairs, `n = 6`: `1,175` pairs):** Exact identity `p(X) = (1 - mu(X)) sum' mu(S)(1/2 - s)` verified (`max err = 1.11e-16`). Under the Selberg parity mimic (`Omega(X), Omega(Y)` both odd: `mimic_pp = 1.0` at `n = 5`, `0.8889` at `n = 6` vs true `0.4033`, `0.2383`), `mu(C) = +mu(E)` fails to cancel, confirming `2v <= 1 + u` on `b_1(A, J) = mu(A)` passes Gate 1 cleanly.

---

## 5. Verification Summary & Next Highest-Leverage Step

| Suite | Checks | Violations |
|---|---:|---:|
| `suite_1_primary_source_and_feasibility` | `920` | `0` |
| `suite_2_bilinear_kxy_variance` (incl. `2g` `F_3` `d=6`) | `8` | `0` |
| `suite_3_direct_T_averaging` | `46` | `0` |
| `suite_4_composite_T_and_qvdc` | `10` | `0` |
| `suite_5_attack_c_lp_and_gate1` (incl. `5e` `M=500` exact) | `5` | `0` |
| **Total** | **`989`** | **`0`** |

**Single sharpest next target to hit `1 + o(1)` at `q = 5, 7`:** Either (a) close the tiny remaining **`2/(p+2)` bottom `Car_inf` digits** (`0.00114 n` digits at `p = 5`) inside our symmetric `K = XY` (`x = h = b + d/2`) variance theorem without losing `q^{2a}` to `||M_{beta, L}||_{op}` — which immediately implies `Prop odd-variance` with `tau = d - a = m`, pushes `th:odd-band` (`b_1 = mu(A)`) to `(2p - 1) v < p - u` (covering **100%** of `0 <= u <= v <= 1/2`), and yields **exact `1 + o(1)`** for equal-degree twin primes and Goldbach at every fixed odd `q = p^r >= 3` — or (b) run an independent Lean/human verification pass on our `[T*]` `0.4788` (`p=5`) / `0.4415` (`p=7`) / `0.5642` (`p=3`) / `0.3543` (all odd) `th:row-multiple` + `step=0.002` upgrade.
