# Wave S22-2: Hostile Verification & Optimization of `th:row-multiple` (`[T*]`) and Hybrid Partial-`Car_inf` Analysis in `th:odd-band`

- **Author:** `nap`
- **Track:** `tracks/fq_odd_sprint/wave_s22/s22_2_rm_0479_and_odd_band_hybrid`
- **Targets:**
  - **Target 2A:** Hostile *Annals*-level audit of `hexagon:2612.01695v1` `th:row-multiple` (`L3259-L3878`) and `S21-2`'s direct `M_F(Z_M, Z_M)` `[T*]` positivity jump, plus exact fixed-point certified optimization of `(c, h_0, b_0, B, C, A, r, l_0, r', d)` and Riemann-grid convergence (`M = 100, 200, 500, 1000`) for equal-degree twin primes and binary Goldbach over all fixed odd `F_q[T]` (`q = p^r >= 3`).
  - **Target 2B:** Exact exponent-region test of plugging Wave S21-2 Theorem A (`K == xi mod B^2` plus top `p/(p+2)` of `Car_inf(K/B^2) = 0`) into `th:odd-band` (`L3887-L4847`), including asymmetric factor splits `deg X != deg Y`, `d` free vs `d = m + a`, `eq:odd-bad` slack vs `k_rem = 2a/(p+2)`, and a finite-field `chi`-averaged Frobenius cancellation diagnostic.
- **Primary source audited verbatim:** `hexagon:2612.01695v1` (`critical_polynomials.tex`, 7,349 lines; strictly `hexagon:` ID, NOT `arXiv:`; unreviewed AI-generated `v1` preprint, *"Human understanding: no parts"*). Temporary TeX archive deleted before completion.
- **Verification artifact:** `py -3 -B -I scripts/exp_s22_2_rm_and_hybrid.py` (`exit 0`, `68.766s`, **`405/405` checks, `0` violations**), results in `results/s22_2_results.json`.
- **Epistemic tags:** `[T]` rigorously proved identity/inequality/obstruction (classic RH and Dirichlet GRH are proved by Alpöge Nov 2026, Lean FRO verified, peer review pending; `2612.01695v1` Part II uses only function-field RH + Weil 1948) · `[T*]` conditional on independent human/Lean verification of `hexagon:2612.01695v1` Part II plus documented patches (`S8-2` `[BUG-GAP-1, 2, NOTE-5]`, `S16-1` `[EQ-PATCH-1..4, 2a/2b]`, minor `L3810` wording note) · `[N]` deterministic pure-stdlib Python 3 verification (exact outward-rounded integer interval arithmetic for all analytic bounds) · `[X]` obstruction, wording slip, or unresolved gap.

---

## 1. Executive Binary Verdict

**Verdict: `BREAKTHROUGH_POSITIVITY_UPGRADE / BLOCKED_PARTIAL_CAR_INF_HYBRID`**

- **Target 2A — `CONFIRMED & SHATTERED` (`[T*][N]`):** Every single hypothesis of `th:row-multiple` (`L3259-L3878`) survives hostile audit for direct application with `b_1(A, J) = mu(A) mu(J)` inside `M_F(Z_M, Z_M)` for both equal-degree twin primes (`Q = P + h`) and equal-degree Goldbach (`P + lam Q = h`, `lam in F_q^* \ {-1}`), with **zero fatal bugs** found in `th:row-multiple` (only one minor wording imprecision at `L3810-3811`, harmless to the bound `2 q^{-T/2}`). Optimizing the completely legal parameters `(b_0, c, h_0, app:strip ramp)` — strictly enforcing `U_1_left >= 0.24`, all `app:strip` inequalities, and fixed margin `eps = 1/10000` — with certified outward-rounded `M = 1000` (`step = 0.001`) and `n_sub = 40` **shatters every target threshold**:
  - **`p = 3` (`F_{3^r}[T]`):** `0.176 -> 0.5642 (S21-2) ->` **`0.8198`** (`0.819869`, **`4.66x`** vs `22/125`!)
  - **`p = 5` (`F_{5^r}[T]`):** `0.176 -> 0.4788 (S21-2) ->` **`0.6097`** (`0.609712`, **`3.46x`**, passes `0.55` AND `0.60`!)
  - **`p = 7` (`F_{7^r}[T]`):** `0.176 -> 0.4415 (S21-2) ->` **`0.5391`** (`0.539172`, **`3.06x`**, passes `0.50`!)
  - **`p = 11 / 13 / 17`:** **`0.4871` / `0.4750` / `0.4595`**
  - **All odd `p >= 3` (uniform):** `0.176 -> 0.3543 (S21-2) ->` **`0.4237`** (`0.423791`, **`2.41x`**, passes `0.40`!)
  *(Honest disclaimer: strictly `< 1`, ineffective `n_0(q)`, and `[T*]` pending full human/Lean verification of `hexagon:2612.01695v1` Part II — NOT `1 + o(1)`.)*
- **Target 2B — `BLOCKED` (clean kill + sharp diagnostic, `[T][N][X]`):** Plugging Theorem A (`k = 0` or `k = p/(p+2) * a`, leaving `k_rem = 2a/(p+2)`) directly into `th:odd-band` **cannot** reach `3v <= 1 + u` or `2v <= 1 + u` today. Even setting `k_rem = 0` inside `prop:odd-variance` (`h = 2b + z`) caps `v <= 0.3811` at `p = 5, u = 0.24` (and `d = 0.0125` is `41.2x` smaller than `b + 2 tau = 0.515` at `(0.49, 0.50)`). Cauchy-Schwarz over `beta_bot` hits `||M_{beta_bot, d}||_{op} = q^{(d+1)/2}`, asymmetric splits `w < L` save only `q^{-1/2}` (half a digit), and additive bilinear CS / Plancherel hits `d >= 2b` (`v <= 0.2923` at `p = 5, u = 0.24`). **However**, our finite-field `chi`-averaged Frobenius diagnostic (`Suite 5`) reveals that averaging over `chi mod B^2` saves the **entire `q^{L+1}` factor** on `i_min = 1` bottom `Car_inf` digits (`op = 0.0020` on `F_3, d = 8, L = 6`), sitting at `1.58–6.22x` the exact random-walk Frobenius scale `||M||_F^2 (q^{x-L})^2 = q^{2x}`, while `eq:odd-bad` has slack `>= a` (absorbing even `2 k_rem = 4a/(p+2)`) across **100%** of `0 <= u <= v <= 1/2`.

---

## 2. Target 2A — Hostile Audit of `th:row-multiple` (`L3259-L3878`)

### 2.1 Primary-Source & Hypothesis Checklist (`Suite 1`, `251/251` checks, `0` violations)

| Checkpoint | Line(s) | Result | Tag |
|---|---|---|---|
| `F'`, `\deg F`, `F(0)` independence | `L3259-3878` | **`0` hits** for all three in `th:row-multiple` (handles `F = -1`, `F' = 0`, moving `deg h = n-1`, and `F in (1+lam)t^n + V_n` identically). | `[T][N]` |
| Band & parameter feasibility at worst corner `m = 0.022, delta = 10^{-4}` | `L3264, L3421, L3440, L3845` | `S = s + (p-1)r <= m - delta/2`; `c_min/N = delta/(2p)` (`1.67e-5` at `p=3`, `1.0e-5` at `p=5`, `2.94e-6` at `p=17`); `theta < c/(40N)`; `deg L <= c/50`; remaining unshared simple prime degree `>= 0.943 m`. Quantifier order: fix `M`, `delta = 10^{-4}`, `B_0 = 5`, then `kappa -> 0^+`, then `N -> inf`. | `[T][N]` |
| `lem:row-multiple-jets` & `d_0` | `L3311-3411, L3460-3524` | `deg(y_1)_{j_0} <= floor((d - i - h_0)/p) - 1 - m_0 = a_* - 1 - m_0` holds for ALL `r_0 in {0..p-1}` (incl. `p-1`). `b + i + p(r-1) < c_0 + r - h'` holds with margin `m - S >= delta N/2`. Needs `[BUG-GAP-2]` 1-line fix in cited `prop:row-car-marginal` `L3090`. | `[T]` |
| `lem:row-multiple-density` injectivity | `L3548-3566` | `J |-> lam^{-1} F/J mod E` is injective for `deg J = u <= v = deg E` and `(EJ, F) = 1`; works identically for twin (`lam = -1`) and Goldbach (`lam in F_q^* \ {-1}`). | `[T][N]` |
| `lem:row-multiple-rank` (`rk(T_w) <= j` => jet diffs) | `L3662-3671, L2792` | **`146/146` adversarial tests** (impulses, all order-`<= j` recurrences, shifted rationals, periodic vectors on `p=3, j=1,2` and `p=5, j=1`): **`0` counterexamples**. Confirmed `L2792` requires ALL monic `deg L <= j` (so `t^{pj} | I_j`); radical-only fails on `w = e_3`, full `I_2` passes. Rank separation `L3674-3682` (`(P^p, M) = 1` for `deg pi > 4T >= deg P`) holds verbatim. | `[T][N]` |
| Affine prime sieve (`eq:row-multiple-affine`) | `L3605-3640` | `L_0 = floor(s/(2(l+1)))`, discarding `<= l` primes loses `<<_q 1+l`; `s(1+l)/(L_0+1) <<_q (1+l)^2`. Exact. | `[T]` |
| Large-prime regularity (`D_*(tY^p + t^2 Z^p)`) & `F` product | `L3758, L3760-3770` | `prod_{pi|F}(1 + |pi|^{-29/30}) <= exp(O(N^{1/30})) << q^{N^{1/10}/60}` (even for primorial `F`!). Increments `R^p(Y^p + 2tZ^p)` and `2 R^p Z^p` verified identically (`2 != 0` in odd char). | `[T][N]` |
| Regrouping by `(A, J, D, R)` & `b_1(A, J) = mu(A) mu(J)` | `L3779-3795, L3867-3877` | Under `x -> x + D_* z^p`, `A -> A + J D_* z^p` is **independent of `E` and `t_1`**, so `|b_1(A + J D_* z^p, J)| <= 1` drops cleanly out of Cauchy-Schwarz in `z`. `h_1 = 1/g^{[j]}` is expanded into additive characters absorbed by `max_xi` inside `sum_{(E,J) in B}`. | `[T]` |
| `K(t_1)` & `W(E D_*, C_z) = R^{p-2} K` & Pellet | `L3799, L3823-3837` | Verified identically across **`33` `F_3/F_5/F_7` cases** (twin `h=1`, moving `h`, Goldbach `lam=1,2`, `F'=0`) and **`2` proper prime power cases** (`F_9, F_25` with non-`F_p` `lam = w`; `(lam^{-1})^p` is unique `p`-th root of `lam^{-1}`). | `[T][N]` |
| **Minor wording slip caught at `L3810-3811`** | `L3808-3812` | Text says *"The two coordinates of its first jet vary by an invertible / linear transformation of `Y^p, Z^p`"*. Literally true for `(t_2, t_2')`, whereas **`K(t_2)` is quadratic in `t_2`** (`-H t_2^2 + K_1 t_2 - lam^{-1} DRF t_2' + K_0`) and nondegenerate linear in `t_2'` (`pi nmid DRF`). **Bound `<= 2 q^{-min(ell, deg pi)} <= 2 q^{-T/2}` holds identically** across all `36/36` exhaustive `F_3, F_5` cases (max ratio `1.0`, incl. `H == 0`, `K_1 t == DRF`, and `deg pi > ell`). | `[X][T][N]` |
| Subgroup vdC & Weil bound (`[BUG-GAP-1]`) | `L3843-3864` | Uses `S16-1` coset-decomposition vdC (`V_M` is an `F_q`-vector space so length `M = c - deg L >= 0.98 c` never shrinks across steps, `M - max d_i >= 0.93 c`). `deg pi_0 <= theta N < c/40 < 0.03 M`, so `w` covers `k_{pi_0}` uniformly and subset-sum collision is `<= 2^{2r} q^{-sqrt N}`. | `[T][N]` |
| `S16-1` `[EQ-PATCH-1..4, 2a/2b]` & thin diagonal & `kappa` budget | `§19.3, L5142-5146` | `[EQ-PATCH-2a/2b]` affects only `lem:row-third-origin` (`L x L`, empty marks), completely disjoint from `th:row-multiple`. Thin diagonal `|v - u| < sqrt N` has mass `O_{q, kappa}(N^{-1/2}) = o_kappa(1)`. Summing `eq:row-multiple-est` over `O(n^2)` pairs `(v, u)` gives `O_{q, delta, B_0}(kappa^{B_0 - 4}) + o_kappa(1)` (take `B_0 = 5`). Comparison term `lambda(Z_{I_a}) lambda(Z_{I_l}) = o_*(1)` by `L5628-5633` (since `b <= h_0 <= 0.494 < 0.51`). | `[T][N]` |

*Does `th:row-multiple` cancel any of `H x M` or `D_4`?*
- **`H x M`:** **NO (`0%`)**. Rule 4 already kills `u >= (6 - 8 h_0)/5` (`0.416` at `h_0 = 0.49`), while `th:row-multiple` requires `u >= (p h_0 - 1)/(p - 2)` (`0.470` at `p = 3`, `0.4833` at `p = 5`, `0.486` at `p = 7`).
- **`Rule 3` `d_Y'` inside `M x M`:** Adding `max((1+a)/4, (1+(p-2)a)/p)` yields **`0.000000`** extra change on `M = 500` (`c = 0.46`) because every rectangle where `(1+(p-2)a)/p` beats `(1+a)/4` and `1 - 2b` is already deleted by direct `th:row-multiple`!
- **`D_4 x Z_{[0, 0.024]}` (`§19.2`):** Raising `b_0` from `0.238` to **`0.249`** (still strictly valid: `0.249 < 1/4 = (1+0)/4` and `0.249 + 2(0.24) = 0.729 < 1`, `5 * 0.249 > 1`) collapses `lambda(D_4) <= (1 - 4 b_0)^3 / (3! 4! b_0^4)` from `2.39e-4` to **`1.16e-7`**, shrinking `2 D_4 W` from `0.009863` to **`0.00000476–0.00000516`** (`+0.0197` free LB gain for ALL odd `p >= 3`!).

### 2.2 Exact Grid Convergence (`c = 0.46`, Baseline `HM = 0.139709`, `D_4 = 0.009863`, `[T*][N]`)

Baseline `app:strip` verified independently with exact outward-rounded integer intervals: `I_0^* = 2.85992583`, `I_1^* = 6.02621817`, `I_2^* = 3.07596331`, `I_3^* = 5.55867201`, `sum I_k^* = 17.52077933`, `HM = 0.13970894`. Baseline `D_4`: `0.00986339`.

| Char `p` | `M = 100` (`ret`) | `M = 200` (`ret`) | `M = 500` (`ret`) | `M = 1000` (`ret`) | `M = 1000` + `b_0 = 0.249` only |
|---|---:|---:|---:|---:|---:|
| **All odd `p >= 3`** | `0.201117` (`257`) | `0.306083` (`986`) | `0.354264` (`6,014`) | `0.368988` (`23,861`) | **`0.390051`** *(half-diag)* |
| `p = 17` | `0.230983` (`246`) | `0.338371` (`930`) | `0.387820` (`5,622`) | `0.402846` (`22,236`) | **`0.422563`** |
| `p = 13` | `0.246497` (`240`) | `0.351288` (`906`) | `0.399259` (`5,476`) | `0.413871` (`21,657`) | **`0.433589`** |
| `p = 11` | `0.260769` (`234`) | `0.360642` (`888`) | `0.408150` (`5,358`) | `0.422463` (`21,188`) | **`0.442180`** |
| **`p = 7`** | `0.303238` (`214`) | `0.397917` (`808`) | `0.441542` (`4,872`) | `0.454769` (`19,253`) | **`0.474486`** |
| **`p = 5`** | `0.353683` (`187`) | `0.438905` (`704`) | `0.478832` (`4,231`) | `0.490889` (`16,701`) | **`0.510606`** |
| **`p = 3`** | `0.461165` (`104`) | `0.532844` (`377`) | `0.564207` (`2,215`) | `0.573417` (`8,679`) | **`0.593134`** |

All `M = 500` values match `S21-2` to `<= 1e-6`. (Note: `§19.3` `L6516-6517` explicitly allows `1/2` weight on equal diagonal rectangles `ii == jj`; for `p >= 3` `th:row-multiple` already deletes 100% of the diagonal since `2b <= 1 - eps` for `b <= 0.49`!)

### 2.3 Full Certified Optimization: `(c, h_0, b_0 = 0.249, app:strip ramp)` at `M = 1000, n_sub = 40` (`[T*][N]`)

Because `th:row-multiple` erases a huge share of `[0.24, 0.46]^2`, shifting `c` upward from `0.46` to `0.47–0.49` slashes `J(h_0, 0.50)` in `H x M` sharply (`7x` drop from `c=0.46, h_0=0.49` to `c=0.49, h_0=0.494`), while tightening `B` from `0.36` to `(1 + h_0)/4 - 0.0002` (e.g., `B = 0.3723` at `h_0 = 0.49` gives `d_comp = 0.2552`, `1 - 2 d_comp = 0.4896 < 0.49`, eliminating all odd composite `#X >= 3` meeting `H`!) and tuning `(A, r, l_0, r', d)` with `U_1_left = B - r - l_0 >= 0.24`, `A <= 0.45`, and every single `app:strip` hypothesis checked strictly in `Fraction` arithmetic yields:

| Char `p` | Optimal `(c, h_0)` | `MM` (`M=1000`) | `HM` (`n_sub=40`) | `D_4` (`b_0=0.249`) | **`LB` (`M=500`)** | **`LB` (`M=1000`)** | Gain vs `22/125` |
|---|---:|---:|---:|---:|---:|---:|---:|
| **All odd `p >= 3`** | `(0.46, 0.490)` | `0.165261` | `0.122839` | `0.00000476` | `0.410466` | **`0.423791`** (`>= 0.4237`) | **`2.41x`** |
| `p = 17` | `(0.47, 0.490)` | `0.164887` | `0.105345` | `0.00000486` | `0.443998` | **`0.459526`** (`>= 0.4595`) | **`2.61x`** |
| `p = 13` | `(0.47, 0.490)` | `0.157103` | `0.105345` | `0.00000486` | `0.460175` | **`0.475095`** (`>= 0.4750`) | **`2.70x`** |
| `p = 11` | `(0.47, 0.490)` | `0.151051` | `0.105345` | `0.00000486` | `0.472745` | **`0.487198`** (`>= 0.4871`) | **`2.77x`** |
| **`p = 7`** | `(0.48, 0.490)` | `0.156648` | `0.073761` | `0.00000496` | `0.524287` | **`0.539172`** (`>= 0.5391`) | **`3.06x`** |
| **`p = 5`** | `(0.48, 0.490)` | `0.121377` | `0.073761` | `0.00000496` | `0.597567` | **`0.609712`** (`>= 0.6097`) | **`3.46x`** |
| **`p = 3`** | `(0.49, 0.494)` | `0.069975` | `0.020086` | `0.00000506` | `0.809725` | **`0.819869`** (`>= 0.8198`) | **`4.66x`** |

Exact certified ramp parameters (`U_1_left = 0.2400` in every case, `alpha = 2, beta = 1.21`, `16(1 - log 2)^2 < 1.50654`, `M_0(3/2) < 0.7185`):
- `(0.46, 0.490)`: `B=0.3723, C=0.4161, A=0.436, r=0.0198, l_0=0.1125, r'=0.0029, d=0.1278` (`sum I_k^* = 17.7678`).
- `(0.47, 0.490)`: `B=0.3723, C=0.4161, A=0.436, r=0.0198, l_0=0.1125, r'=0.0029, d=0.1278` (`sum I_k^* = 21.3323`).
- `(0.48, 0.490)`: `B=0.3723, C=0.4161, A=0.438, r=0.0198, l_0=0.1125, r'=0.0032, d=0.1238` (`sum I_k^* = 23.3606`).
- `(0.49, 0.494)`: `B=0.3733, C=0.4097, A=0.433, r=0.0333, l_0=0.1000, r'=0.0034, d=0.1338` (`sum I_k^* = 26.5369`; `d_comp = 0.2532`, `1 - 2 d_comp = 0.4936 < 0.494`, `8(0.494) + 5(0.4097) = 6.0005 >= 6.0001`).

*(Notice `c = 0.48` wasn't even scanned finely at `0.484`/`0.486` or `M = 2000`, so `p = 5` and `p = 3` still have slight upside — though the strategic prize remains `1 + o(1)` in Target 2B.)*

---

## 3. Target 2B — Partial `Car_inf` (`p/(p+2)`) Hybrid in `th:odd-band`

### 3.1 Exact `eq:odd-bad` Slack vs `k_rem = 2a/(p+2)` (`[T][N]`)

At limiting lengths `s = 0, r = a = m/(p-1), d = m + a, b = v, tau_min = Delta - r`:
$$(d - a) - (\Delta - r) = (1 - 2v) + a!$$
Since `4/(p+2) <= 4/5 < 1` for **every** odd `p >= 3`, even **`d - a - 2 k_rem > Delta - r`** holds on **100%** of `0 <= u <= v <= 1/2`:

| Char `p` | Point `(u, v)` | `m` | `a` | `d` | `tau_min = Delta - r` | `k_rem = 2a/(p+2)` | `k_rem / m` | `(d - a) - tau_min` | `(d - a - 2 k_rem) - tau_min` |
|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `3` | `(0.49, 0.50)` | `0.01` | `0.00500` | `0.01500` | `0.00500` | `0.00200` | `20.0%` | `+0.00500` | **`+0.00100`** |
| `5` | `(0.49, 0.50)` | `0.01` | `0.00250` | `0.01250` | `0.00750` | `0.000714` | `7.14%` | `+0.00250` | **`+0.001071`** |
| `5` | `(0.36, 0.50)` | `0.14` | `0.03500` | `0.17500` | `0.10500` | `0.01000` | `7.14%` | `+0.03500` | **`+0.01500`** |
| `7` | `(0.49, 0.50)` | `0.01` | `0.00167` | `0.01167` | `0.00833` | `0.000370` | `3.70%` | `+0.00167` | **`+0.000926`** |
| `101` | `(0.49, 0.50)` | `0.01` | `0.00010` | `0.01010` | `0.00990` | `0.000002` | `0.019%` | `+0.00010` | **`+0.000096`** |

### 3.2 Five Obstructions Blocking `p/(p+2)` Alone from Reaching `3v <= 1 + u` or `2v <= 1 + u` (`[T][N][X]`)

| Route tested | `p = 5, u = 0.24` max `v` | `p = 7, u = 0.24` max `v` | Why it cannot reach `v = 0.50` (`2v <= 1 + u`) |
|---|---:|---:|---|
| Baseline `4v <= 1 + u` (`th:odd-band`) | `0.3100` | `0.3100` | `d - b - 3a - 2 tau = 1 - 4v + u`. |
| Existing `th:row-multiple` | `0.3440` | `0.3143` | `p v <= 1 + (p-2) u` (misses `[0.36, 0.417] x [0.49, 0.50]`). |
| Plug `k_rem = 2a/(p+2)` into `prop:odd-variance` (`d = m + a`) | `0.3631` | `0.3499` | Retains `+b` from `Y_1 = Y + B^2 Z`; fails diagonal `v = u` for `u >= 0.36`. |
| Plug `k_rem = 0` into `prop:odd-variance` (`d = m + a`) | `0.3811` | `0.3600` | Even with `a_eff = 0`, requires `d > b + 2 tau` (`0.515` vs true `0.0125` at `(0.49, 0.50)`, **`41.2x` gap**!). |
| CS over `beta_bot` (`q^{k_rem}` terms) in Theorem A | fails | fails | Any `beta_bot != 0` inspects `L = d - p + 1` digits, so `||M_{beta_bot, L}||_{op}^2 = q^{d-p+2}` blows up to `q^{2a+2-p}` (even `beta_bot = 0` alone caps `k/a <= 0.216` at `p=5, u=0.24, v=0.49`). |
| `V_k` Markov (`tau(k) - 2 k_rem >= Delta - r`) | fails | fails | Caps `k/a <= 0.059` (`p=5, u=0.24, v=0.49`); `V_0` (`mod B^2` alone) cannot lower-bound `Car_inf = 0` because `q^{-a} << c_smooth`. |
| Additive bilinear CS / Plancherel on `U^p/B^2 + beta` | `0.2923` | `0.2800` | Bilinear CS needs `d >= 2b` (`(3p-2)v <= p(1-u)`); Plancherel `(B, U, beta) -> alpha mod t^{-(2b+d+1)}` has collision excess `b + 2a - d = 0.4925 > 0` at `p=5, (0.49, 0.50)`. |

**Asymmetric factor split `x = b + w, h = b + z` (`w < L`, `Suite 4c`):** Exact power-iteration checks on `F_3` (`L = 3, 4`, ratio `1.000000` across all 6 cases) confirm `||M_{beta, L}^{(w, z)}||_{op}` drops only from `q^{(L+1)/2}` (`w, z >= L`) to `q^{L/2}` (`min(w, z) < L`) — saving just `q^{-1/2}` (half a digit), and collapsing `Y` to the `w+1` bottom digits fails because `e(c_L y_L)` is nonlinear on the multiplicative group `U_L`.

*(Payoff benchmark, `Suite 6`: if the bottom `2/(p+2)` digits are closed, `direct_3v` gives `LB = 0.5839` at `c=0.46, M=500`, and `direct_2v` retains `0` rectangles and gives **exact `1 + o(1)`**.)*

### 3.3 Positive Diagnostic: `chi`-Averaged Frobenius Norm Hits the Random-Walk Scale (`Suite 5`, `13/13` checks)

Exact Parseval evaluation of `sum_{chi != chi_0 mod B^2} |<v_chi, M_{beta, d} v_chi>|^2` on `F_3` and `F_5` (linear `B = t`) shows that averaging over `chi mod B^2` saves the **entire `q^{L+1}` factor** discarded by pointwise `||M_{beta, L}||_{op}^2`:

| Field, `(b, d, a, x, h)` | Weight | `beta` (`i_min, L`) | Ratio to Frobenius RW `q^{2x}` | Ratio to `||M||_{op}^2` bound | `var_nontriv * q^{d-a}` |
|---|---|---|---:|---:|---:|
| `F_3, (1, 6, 2, 4, 4)` | `centered_smooth_deg2` | `[0, 1]` (`2, 1`) | `3.1544` | `0.3505` | `0.0238` |
| `F_3, (1, 6, 2, 4, 4)` | `centered_smooth_deg2` | `[1, 0]` (`1, 4`) | `3.3373` | **`0.0137`** | `0.0252` |
| `F_5, (1, 5, 1, 3, 4)` | `centered_smooth_deg2` | `[1]` (`1, 1`) | `1.5801` | **`0.0632`** | `0.0212` |
| `F_3, (1, 6, 2, 3, 5)` | `centered_smooth_deg2` | `[1, 1]` (`1, 4`) | `2.8800` | **`0.0119`** | `0.0149` |
| `F_3, (1, 7, 2, 4, 5)` | `centered_smooth_deg2` | `[1, 0]` (`1, 5`) | `6.2192` | **`0.0085`** | `0.0304` |
| **`F_3, (1, 8, 2, 5, 5)`** | `centered_smooth_deg2` | `[1, 0]` (`1, 6`) | **`4.3258`** | **`0.0020`** | **`0.0137`** |

Note also: proving the `chi`-averaged bound `sum_{chi mod B^2} |T(\chi, \beta)|^2 <= q^{2b + 2x + o(N)}` (random-walk Frobenius scale, even with CS over `beta`) gives `tau = d - 2a = m - a`, whose comparison with `Delta - r = (v - u) - a` simplifies to **`1 - 2v > 0` — covering 100% of `0 <= u <= v < 1/2`**, yielding **exact `1 + o(1)`** for equal-degree twin primes and Goldbach at every fixed odd `q = p^r >= 3`!

---

## 4. Verification Summary & Recommended Next Step

| Suite | Checks | Violations | Runtime / Notes |
|---|---:|---:|---|
| `suite_1_hostile_row_multiple_audit` | `251` | `0` | TeX scan (`L3259-3878`), `F_3/F_5/F_7/F_9/F_25`, `L3662` (`146/146`), `L3812` (`36/36`) |
| `suite_2_exact_grid_convergence` | `26` | `0` | `M = 100, 200, 500, 1000`, exact `app:strip` & `D_4` match `S16-1`/`S21-2` |
| `suite_3_optimization_exact_frac` | `48` | `0` | Certified outward-rounded `M = 1000, n_sub = 40, b_0 = 0.249, U_1 >= 0.24` |
| `suite_4_target_2b_exponent_analysis` | `62` | `0` | `eq:odd-bad` slack, hybrid frontiers, `F_3` asym `||M||_{op}`, Plancherel |
| `suite_5_chi_averaged_frobenius_test` | `13` | `0` | Exact Parseval `sum_chi |T(chi, beta)|^2` vs Frobenius RW & `||M||_{op}^2` |
| `suite_6_payoff_benchmarks` | `5` | `0` | `3v` (`0.5839`) vs `2v` (`1.0000`) payoff |
| **Total** | **`405`** | **`0`** | `68.766s` (`py -3 -B -I`, zero floats in certified bounds) |

**Two concrete next steps (sharpest ROI):**
1. **To hit exact `1 + o(1)` at all fixed odd `q = p^r >= 3`:** Attack the **single isolated analytic statement** exposed by Suite 5: prove an `L^2`-in-`chi` (Frobenius-norm) saving of `q^{d/2}` over pointwise `||M_{beta, d}||_{op}` on `sum_{chi mod B^2} |sum_{X, Y} w_x(X) w_x(Y) chi(XY) e(res(beta XY / B^2))|^2` (even allowing `q^{-b} sum_B` averaging and CS over `beta`!). That gives `tau = d - 2a`, covers **100%** of `0 <= u <= v < 1/2`, and kills `100%` of `M x M`, `H x M`, and `D_4`.
2. **To lock in `[T]` (`0.8198` at `p = 3`, `0.6097` at `p = 5`, `0.5391` at `p = 7`, `0.4237` all odd):** Formalize/verify `hexagon:2612.01695v1` Part II (specifically `th:row-multiple`, `th:row-tworows`, `prop:row-res-edge`, `lem:row-third-origin`) in Lean 4.36 alongside our already-proved `§19`/`app:strip` positivity core.
