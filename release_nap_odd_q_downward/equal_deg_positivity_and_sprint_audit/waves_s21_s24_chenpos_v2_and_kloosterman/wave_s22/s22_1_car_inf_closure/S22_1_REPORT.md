# Wave S22-1: Hostile Bridge Audit, `U_L^p` Quotient Theorem, and Four-Weapon Attack on `Car_inf` & `Car_fin`

- **Author:** `nap`
- **Track:** `tracks/fq_odd_sprint/wave_s22/s22_1_car_inf_closure`
- **Target:** Close the remaining `2/(p+2)` bottom `Car_inf` digits of Wave S21-2 Theorem A to push `th:odd-band` (`hexagon:2612.01695v1`) to `(2p-1)v < p - u` and full `1 + o(1)` for equal-degree twin primes and binary Goldbach over all fixed odd `F_q[T]` (`q = p^r >= 3`, specifically `q = 5, 7`).
- **Primary sources audited verbatim:** `hexagon:2612.01695v1` (`critical_polynomials.tex`, `L2833-2890`, `L2985-3260`, `L3880-4880`, `L6170-6360`; strictly `hexagon:` ID, NOT `arXiv:`; AI-generated `v1` unreviewed preprint, temporary source deleted after audit).
- **Verification artifact:** `py -3 -B -I scripts/exp_s22_1_car_inf.py` (`exit 0`, `14.096s`, **`146/146` checks, `0` violations**), payload in `results/s22_1_results.json`.
- **Epistemic tags:** `[T]` rigorously proved identity/inequality/obstruction (classical dependencies only; classic RH and Dirichlet GRH are proved by Alpöge Nov 2026, Lean FRO verified, peer review pending) · `[N]` deterministic pure-stdlib Python 3 verification · `[X]` obstruction, correction, or unresolved gap.

---

## 1. Executive Binary Verdict

**Verdict: `PARTIAL_TOOL`** *(NOT `BREAKTHROUGH_FULL_1PO1` and NOT `ALIVE_HOT` — our hostile audit uncovered a **second, 25x–700x larger `q^b` gap (`Car_fin` / `Adm_{B^2}`)** missing from Wave S21-2 Theorem A, while our new 3-line `U_L^p` quotient theorem eliminates **100% of `q^{2a}`** on `G_{B^2}` and cleanly retires all three remaining weapons as standalone `1 + o(1)` closures.)*

1. **Critical Hostile Audit Discovery — Missing `q^b = q^{0.49 n}` `Car_fin` Gap in S21-2 Theorem A (`[T][N][X]`):** `cor:odd-smooth` (`L4639`) requires `#{bad (B, xi in Adm_{B^2})} <= q^{2b - tau - Omega(N)}`, where `Adm_{B^2} = {B' w^p mod B^2 : w in G_B}` is a `q^{-b}`-sparse coset of `H_B = (G_B)^p mod B^2` (`|Adm_{B^2}| = phi(B) ~ q^b`). Wave S21-2 averaged over ALL `phi(B^2) ~ q^{2b}` units `xi in G_{B^2}`, giving `#{bad (B, xi in G_{B^2})} <= q^{3b - d}` — a full factor **`q^b = q^{0.49 n}` too large** (`25x–700x` bigger than the `2/(p+2)` `Car_inf` deficit `0.00071n–0.0193n`!). Furthermore, `eq:odd-bad` (`L4817`) requires `tau > Delta - r = 0.60 d` at `p = 5` (`0.714 d` at `p = 7`), NOT merely `tau > 0`.
2. **New Positive Theorem — 3-Line `U_L^p` Quotient Bound (`[T][N]`, `40/40` checks):** For every prime `p`, `d = p a`, `1 <= k <= a`, `L = pk - p + 1`, the centered top-`k` Cartier indicator `f_k(g) = q^k 1_{Car_inf^{top k}(g)=0} - 1` on `U_L = (1 + s F_q[s])/(s^{L+1})` is **strictly invariant under `U_L^p`** (`|U_L^p| = q^{k-1}`), so `supp(f_hat_k) subseteq (U_L/U_L^p)^` (`q^{L-k+1}` characters). Parseval + Cauchy-Schwarz gives `||f_hat_k||_1 <= q^{(L+1)/2}` (and exact `||f_hat_{imin}||_1 = ((p-1)/p) q^{(L+1)/2}`), killing **`q^{2k}` (100% of `q^{2a}`)** compared to S21-2! On `G_{B^2}` (without `Car_fin`), this upgrades S21-2's `p/(p+2)` (`71.4%` at `p=5`, `77.8%` at `p=7`) to **`1 - eps` (`99.99%`)** with variance `q^{-eps d + o(N)} -> 0`, and drops `k = a` (**100%** of `Car_inf`) from `q^{2a - p + 2}` down to **`q^{2 - p + o(N)}`** (`729x` gain at `F_3, d=9, a=3`; `495,416x` empirical gain over S21-2 at `F_5, d=10, a=2, 244M pairs`). **It still does NOT close `1 + o(1)`**, because `q^{2 - p + o(N)}` lacks `q^{-tau - Omega(N)}` (`tau = 0.60 d` at `p=5`) AND `Car_fin` still lacks `q^b = q^{0.49 n}`.
3. **All Four Weapons Brutally Adjudicated (`[T][N][X]`):**
   - **Weapon 1 (`B_top` 3-tensor):** Exact identity verified (`rel_diff <= 5.26e-16`) with the mandatory carry phase `e(beta_1 [s^L](u_0 v_0))`, saving the full `q^{L+1}` factor (`77x–128x` on `F_3, L=4`) **only** when `v` is independent of `w = top_L(B)`; **blocked** in reality because `v_{chi, B, L}` couples to `B` via `chi mod B^2`, and direct `B`-averaging on `Adm_{B^2}` yields `< 1%` gain on `F_3, b=2, d=3, a=1` (`1.029` vs `1.037`).
   - **Weapon 2 (Free factor `Z` in `theta`-smooth `K = XYZ`):** `L4706` enforces `theta < c_0/(100 N) <= 0.0006 d`, forcing any `Z` of degree `z >= L` to be a product of **`>= 1,600` primes**; even at `2`-smooth (`theta = 0.5 d`), exact annihilation fails completely (`chi0_imin1` jumps `0 -> 3.24x` RW on `F_3, d=6`, `0 -> 3.53e-4` on `F_5, d=5, 115_2smZ`, and prime sums scale as `Theta(q^{z/2})`).
   - **Weapon 3 (No `CS(beta)`, Schatten-4, multi-factor `K = X_1 ... X_r`):** `||M_{imin, L}||_{op} = q^{k + (L-1)/2}` exact (`ratio = 1.000000` on all `9` cases — saves only `q^2` over `CS(beta)`); `||M||_{S_4} / ||M||_{op}` grows strictly (`1.19 -> 3.57` on `F_3`, `1.41 -> 7.07` on `F_5`); cross-`eta` off-diagonal is `1.27x` of `diag` on `F_3, d=6` (and `3.59x–4.88x` on `const_1`); multi-factor `r = 2, 3, 4, 8` keeps the exact same `q^{2 - p + o(N)}` asymptotic bound.
   - **Weapon 4 (Asymptotic scaling up to `244M` exact pairs):** Pure `const_1` scaling proves the **true** `G_{B^2}` variance tracks `Theta(q^{a - d})` (`F_3 d=6: 1.284`, `F_3 d=9: 1.580`, `F_5 d=10: 3.942` times `q^{a - d}`), confirming `L^1(f_hat) L^inf(|A|^2)` still loses `q^{d - a - (p-2)} = q^{0.8 d - (p-2)}` relative to reality.
4. **Status of S21-2's `[T*]` Positivity Jump:** Untouched! S21-2's `th:row-multiple` + `step=0.002` upgrade (`0.4788` at `p=5`, `0.4415` at `p=7`, `0.5642` at `p=3`, `0.3543` all odd `p >= 3`) does NOT use S21-2 Theorem A.

---

## 2. Mandatory Hostile Audit of the Bridge (`critical_polynomials.tex`, `hexagon:2612.01695v1`)

### 2.1 Exact `w_x`, `w_h`, `eq:odd-pattern`, and Multiplicity (`[T]`)

Reading `L2990-3038`, `L4000-4058`, `L4077-4193`, and `L4638-4696` verbatim:
- **`w_h(Y)` (`L4044-4058`):** Normalized indicator of one prime in each of finitely many disjoint degree intervals in `[rho_1 N, theta N]` times an arbitrary monic residual factor of degree in `[rho N, 2 rho N]` with `0 < 2 rho < rho_1 < theta` (so the residual factor is automatically `theta N`-smooth). Bounded `O(1)`, mean `1`, nonnegative, depends only on the degree pattern alone. Note `L4058` fixes `rho, rho_1, theta` *before* taking `kappa` small; `W_B(Y) = 1_{(Y,B)=1}(w_h(Y) - sum_{M in I_B} a_M c_M(Y))` (`L4079-4080`), and `W_0(Y)` adds fixed mod-`I_1` and `j_0`-leading-digit indicators (`L4188-4193`).
- **`X` in `cor:odd-smooth` (`L4650-4656`):** Squarefree products of distinct primes in disjoint short intervals within `[rho_1 N, theta N]` (last prime degree fixed by subtraction), prime to `BI`, of count `>> q^x / N` (NO residual factor!). This keeps `K = XY` multiplicity `O(1)` (`L4691-4694`: every prime of `X` has degree `>= rho_1 N`, so `<= 2^{x/(rho_1 N)} = O(1)` decompositions — using `w_h` with a residual factor on *both* `X` and `Y` would leak `q^{o(N)}` divisors and lose positive proportion!).
- **`eq:odd-pattern` (`L4003-4006`):** Holds for ANY degree-pattern weight bounded by `q^{o(N)}` (including `cor:odd-smooth`'s normalized `w_x` with `||w_x||_inf = O(N)`) and ANY nonprincipal character of residue and leading-coefficient classes of total modulus length `O(N)`, including omitting primes of `B` and distinguishing valuations at primes of fixed `I` (`L4007-4008`, `L4030-4031`). Note `b = v + s` need not even satisfy `b < 1/2`: `deg(B^2 I) = 2b + i = O(N)` suffices for `eq:odd-pattern`, and `q^{2b} * q^{2x} / q^{4x} = q^{-d}` holds identically for `x = h = b + d/2`!
- **`cor:odd-smooth` (`L4638-4647`) vs `prop:odd-variance` (`L4200-4211`):** `th:odd-band` (`L4783`) only cites `cor:odd-smooth` (`#{bad (B, xi adm.)} <= q^{2b - tau - Omega(N)}`). Thus an `X`-averaged variance `E_B E_{xi in Adm_{B^2}} |V_avg(B, xi) - c_{B,I,j_0}|^2 <= q^{-tau - Omega(N)}` **would** drop into `cor:odd-smooth` directly (splitting `top_{j_0}(K)` into `q^{j_0} = O_j(1)` pairs of Hayes leading-digit tests and `K == K_0 mod I` via `g = (K_0, I)` valuations in `Y` since `(X, I) = 1` for large `N`; `d != -1 mod p` by `O_j(1)` shift; `B = ED` transfer at `L4793-4796` loses only `O(N^2) = q^{o(N)}`; `s = floor(eps N) > 0`, `r = floor(m/(p-1) - eps N) > 0`, `m - S = (p-2)eps N + O(p) >> N`, `c_0 >> N` all hold; `b_1(A, J) = mu(A)` is explicitly permitted at `L3893`).

### 2.2 The Fatal Missing `q^b` Gap (`Adm_{B^2}` vs `G_{B^2}`) & Exact Parameters (`[T][N][X]`)

**Discovery:** Every `K = W(B, CR)` satisfies `Car_fin(K/B^2) = 0`, so `xi = K mod B^2` lands strictly in the admissible subset `Adm_{B^2}` of size `phi(B) ~ q^b` — **a `q^{-b}`-sparse coset of `G_{B^2}`!**
- **Exact coset identity (`[T][N]`, verified on all squarefree `B` in `F_3, F_5`, `b = 1, 2`):**
  $$\mathrm{Adm}_{B^2} = \{ B' w^p \bmod B^2 : w \in G_B \} = B' H_B, \qquad H_B = \{ w^p \bmod B^2 : w \in G_B \},\quad [G_{B^2} : H_B] = q^b.$$
- **Exact `Adm_{B^2}` Parseval (verified to `6.94e-18` on `F_3, b=2, d=3, a=1`):** Writing `Psi_B = (G_{B^2}/H_B)^` (`|Psi_B| = q^b`),
  $$\frac{1}{\varphi(B)} \sum_{\xi \in \mathrm{Adm}_{B^2}} |V(B, \xi) - \bar{V}|^2 = \frac{1}{q^{4x}} \sum_{\chi_1 \in \widehat{G_B} \setminus \{1\}} \left| \sum_{\psi \in \Psi_B} \overline{\psi(B')} \sum_{\eta} \widehat{f_a}(\eta)\eta(w)^{-2} A_x(\chi_1 \psi, \eta) A_h(\chi_1 \psi, \eta) \right|^2.$$
  For `beta = 0` (`f_0 = 1`), `L^1` over `psi in Psi_B` has size `q^b` (every `|psi_hat| = 1`), giving **`q^{b - d}`** instead of `q^{-d}` — **missing a full `q^b = q^{0.49 n}`!!** Dropping `xi in Adm_{B^2}` to `xi in G_{B^2}` likewise multiplies the average variance by `q^b`.
- **Empirical `var_Adm` vs `var_G` (`Suite 1b`):**

| Case | `phi(B^2)` / `phi(B)` | `var_G_nocar` | `var_Adm_nocar` | `var_G_car` | `var_Adm_car` | `q^{a-d}` | `var_Adm_car / q^{a-d}` |
|---|---:|---:|---:|---:|---:|---:|---:|
| `F_5, b=1, d=5, a=1` | `20 / 4` | `4.03e-6` | `2.08e-30` | `0.00105` | `0.00113` | `0.0016` | `0.71` |
| `F_5, b=2, d=2, a=0` | `600 / 24` | `0.1305` | `0.0752` | `0.1305` | `0.0752` | `0.0400` | `1.88` |
| `F_3, b=2, d=3, a=1` | `72 / 8` | `0.1143` | `0.0256` | `0.9068` | `1.0369` | `0.1111` | `9.33` |
| `F_3, b=3, d=3, a=1` | `702 / 26` | `1.2230` | `0.5313` | `4.6655` | `3.5607` | `0.1111` | `32.05` |

- **Exact `th:odd-band` parameter constraints (`Suite 1c`, `tau = d - a = m` => `(2p-1)v < p - u` passes all `24/24` corner checks across `p in {3,5,7,11,13,17}`):**

| `p` | `(u, v)` | `d_lim` | `a_lim` | Required `tau/d = (Delta-r)/d` | `slack (p-u)-(2p-1)v` | `eps_max` | `theta_max (L4706)` | `theta_max / d` | S21-2 `Car_inf` deficit | Missing `Car_fin` `b` |
|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `3` | `(0.36, 0.50)` | `0.2100` | `0.0700` | `0.333` | `+0.140` | `0.0300` | `0.000100` | `0.00048` | `0.02800` | **`0.50`** |
| `5` | `(0.24, 0.49)` | `0.3375` | `0.0675` | `0.541` | `+0.350` | `0.0337` | `0.000202` | `0.00060` | `0.01929` | **`0.49`** |
| `5` | `(0.36, 0.50)` | `0.1750` | `0.0350` | **`0.600`** | `+0.140` | `0.0135` | `0.000081` | `0.00046` | `0.01000` | **`0.50`** |
| `5` | `(0.49, 0.50)` | `0.0125` | `0.0025` | **`0.600`** | `+0.010` | `0.00096` | `5.77e-6` | **`0.00046`** | `0.00071` | **`0.50`** |
| `7` | `(0.36, 0.50)` | `0.1633` | `0.0233` | **`0.714`** | `+0.140` | `0.0086` | `0.000061` | `0.00038` | `0.00519` | **`0.50`** |
| `7` | `(0.49, 0.50)` | `0.0117` | `0.0017` | **`0.714`** | `+0.010` | `0.00061` | `4.39e-6` | **`0.00038`** | `0.00037` | **`0.50`** |

*(Also note `prop:row-car-marginal` at `L2990-3239` already proves `Car_fin + Car_inf` positivity for `K = XY` on the **union** over `Adm_{B^2}` via `c_0 = X'/X mod B` `F_q[T^p]`-lattices, and explicitly flags at `L3235-3239` that conditioning on `xi mod E` hits a `q^{-v}` sparsity wall!)*

---

## 3. New Positive Theorem: The 3-Line `U_L^p` Quotient Bound (`Suite 2`, `[T][N]`)

Let `p` be any prime, `d = p a`, `1 <= k <= a`, `L = p k - p + 1`, and `U_L = (1 + s F_q[s])/(s^{L+1})` (`|U_L| = q^L`). Define `f_k(g) = q^k 1_{Car_inf^{top k}(g)=0} - 1` on `U_L`.

1. **Invariance:** `U_L^p = {h(s)^p mod s^{L+1} : h in U_L}` has exact order `q^{floor(L/p)} = q^{k-1}`, and `Car(h^p g) = h Car(g)` implies `f_k(h^p g) = f_k(g)` identically. Hence `f_hat_k(eta) = 0` outside `(U_L / U_L^p)^` (`q^{L - k + 1}` characters).
2. **Parseval + Cauchy-Schwarz:** Since `sum_eta |f_hat_k(eta)|^2 = q^{-L} sum_g |f_k(g)|^2 = q^k - 1`,
   $$\sum_{\eta \in \widehat{U_L}} |\widehat{f_k}(\eta)| \le \sqrt{q^{L - k + 1}(q^k - 1)} < q^{(L+1)/2} = q^{(pk - p + 2)/2}.$$
3. **Eliminating `q^{2k}` on `G_{B^2}`:** Expanding `M_{all, k, L}(u, v) = f_k(uv/w^2) = sum_eta f_hat_k(eta) eta(w)^{-2} eta(u) eta(v)` and applying `eq:odd-pattern` (`|A_x(chi, eta)| <= q^{x/2 + o(N)}`, `|A_h(chi, eta)| <= q^{h/2 + o(N)}`) yields unconditionally:
   $$\frac{1}{\varphi(B^2)} \sum_{\xi \in G_{B^2}} |V_k(B, \xi) - 1|^2 \le q^{-d + o(N)} + q^{pk - p + 2 - d + o(N)} = q^{-d + o(N)} + q^{-(a - k)p + 2 - p + o(N)}.$$
   - For **any** fixed `eps > 0`, `k <= (1 - eps)a` converges exponentially as `q^{-eps d + o(N)}` (jumping S21-2's `p/(p+2)` = `71.4%` at `p=5`, `77.8%` at `p=7` to **`99.99%`**, leaving only `eps a` digits instead of `2/(p+2) a`!).
   - At `k = a` (**100%** of `Car_inf`), it saves **`q^{2a}` completely**, dropping S21-2's `q^{2a - p + 2}` to **`q^{2 - p + o(N)}`** (`O(1) * q^{o(N)}`).

| `p, d, a, k, L` | `|U_L| / |U_L^p| / |Quot|` | `parseval_err` | `||f_hat_k||_1 / q^{(L+1)/2}` | `||f_hat_{imin}||_1 / q^{(L+1)/2}` | `||M_{imin}||_{op} / q^{k+(L-1)/2}` | `S_4 / op` | S21-2 exp | `U_L^p` exp | Saved |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `3, 6, 2, 2, 4` | `81 / 3 / 27` | `8.9e-16` | `0.7950` | `0.6667` (`2/3`) | `1.000000` | `2.060` | `+3` | **`-1`** | `q^4` |
| `3, 9, 3, 2, 4` | `81 / 3 / 27` | `8.9e-16` | `0.7950` | `0.6667` (`2/3`) | `1.000000` | `2.060` | `0` | **`-4`** | `q^4` |
| `3, 9, 3, 3, 7` | `2187 / 9 / 243` | `0.0` | `0.8197` | `0.6667` (`2/3`) | `1.000000` | `3.568` | `+5` | **`-1`** | **`q^6`** |
| `5, 5, 1, 1, 1` | `5 / 1 / 5` | `0.0` | `0.8000` | `0.8000` (`4/5`) | `1.000000` | `1.414` | `-1` | **`-3`** | `q^2` |
| `5, 10, 2, 2, 6` | `15625 / 5 / 3125` | `0.0` | `0.8143` | `0.8000` (`4/5`) | `1.000000` | `7.071` | `+1` | **`-3`** | **`q^4`** |

*(Exact `U_L`-structure isomorphism verified: `U_L = prod_{p nmid j <= L} <1+s^j>`, e.g., `U_7 ~ Z_9^2 x Z_3^3`, `U_6 (p=5) ~ Z_{25} x Z_5^4`.)*

---

## 4. All-Out Attack Results: Weapons 1–4 (`Suites 3–6`, `[T][N][X]`)

### 4.1 Weapon 1 — `B`-Averaging 3-Tensor Over `B_top` (`Suite 3`)
- **Exact bijection & 3-tensor identity (`[T][N]`):** `w |-> w^{-2}` is a bijection on `U_L` (`p = 3, 5, 7`), and for any `w`-independent `v in C^{q^L}`,
  $$q^{-L} \sum_{z \in U_L} |v^T M_{\beta z, L} v|^2 = \sum_{g \in U_{L-1}} \left|\sum_{u_0 v_0 \equiv g \bmod s^L} w(u_0) w(v_0) \, e(\beta_1 [s^L](u_0 v_0))\right|^2, \qquad w(u_0) = \sum_{u_L} v(u_0, u_L) e(\beta_1 u_L).$$
  Verified to `rel_diff = 1.65e-16`–`5.26e-16` on `F_3, d=6, L=4` (the carry phase `e(beta_1 [s^L](u_0 v_0))` is essential: omitting it introduces `14%–31%` error!). It saves `76.7x–127.9x` vs `||M_{\beta, L}||_{op}^2 = 243` (the full `q^{L+1}` factor!).
- **Why it fails on `B`-coupled `v_{chi, B, L}` (`[X]`):** Varying `B_top` changes the modulus `B^2` and hence `chi mod B^2`, preventing `sum_w` from moving inside `|v_{chi, B, L}^T M v_{chi, B, L}|^2`. Direct `B`-averaging over all `6` squarefree `B in M_2` on `F_3, b=2, d=3, a=1` gives `avg_var_G_car = 0.574` vs `max = 0.907` (`1.58x`), and `avg_var_Adm_car = 1.029` vs `max = 1.037` (`0.7%` drop — no real cancellation!). Physically, `B`-averaging equals the twin-smoothness sum `sum_B sum_{K_1 - K_2 = B^2 U'} w_tilde(K_1) w_tilde(K_2)` (identity verified to `diff = 2.27e-13`).

### 4.2 Weapon 2 — Free Factor `Z` Inside `theta`-Smooth `K = XYZ` (`Suite 4`)
- **Fatal parameter mismatch (`[T][X]`):** `L4706` enforces `theta < c_0/(100 N) <= 0.00060 d` (Table §2.2), so `z >= L = d - p + 1` requires `Z` to be a product of **`>= 1,600` primes**!
- **Smoothness breaks exact annihilation (`[N][X]`):** On `F_5 (b=1, d=5, a=1, L=1)` and `F_3 (b=1, d=6, a=2, L=4)`:
  - `F_5_XYZ_223_freeZ` (`z=3 >= L=1`): `var_G = 0.0`, `chi0_imin1 = 0.0`. Replacing by `2`-smooth `Z`: `var_G / rw = 0.228`, `chinz_imin1 / rw = 0.608`. `F_5_XYZ_115_2smZ`: `chi0_imin1 / rw = 0.000353 != 0`, `chinz_imin1 / rw = 0.932`.
  - `F_3_XYZ_224_freeZ` (`z=4 == L=4`): `var_G / rw = 0.856`, `chi0_imin1 / rw = 0.148`. Replacing by `2`-smooth `Z`: `6.311` (`chi0 = 3.24`). By `1`-smooth `Z`: `22.72` (`3.6x` worse!).
  - Prime sums `sum_{P in P_z} e([s^L](alpha P))` vanish only for `L = 1` (since `p_1` is uniform across `P_z` for `z >= 2`); for `F_3, L = 4`, they equal `1.732 = 0.192 * 3^2` (`z=4`) and `4.583 = 0.294 * 3^{2.5}` (`z=5`) — `Theta(q^{z/2})`, not `0`.

### 4.3 Weapon 3 — Avoiding `CS(beta)`, Schatten-4, Cross-`eta`, and Multi-Factor `K = X_1 ... X_r` (`Suites 2 & 5`)
- **No `CS(beta)` alone:** `||M_{imin, L}||_{op} = q^{k + (L-1)/2}` exact (`9/9` cases), saving only `q^2` over `CS(beta)`.
- **Schatten-4:** `||M_{imin, L}||_{S_4} / ||M_{imin, L}||_{op}` increases monotonically (`1.19 -> 2.06 -> 3.57` on `F_3`, `1.41 -> 7.07` on `F_5`); never beats `||M||_{op}`.
- **Cross-`eta` off-diagonal (`Suite 5b`):** On `F_3, d=6, a=2, x=h=4`, `diag = 6.48 * rw`, `offdiag = +8.226 * rw` (`1.27x` diag); on `const_1`, `offdiag / diag = 3.59x` (`F_3 d=6`), `4.29x` (`F_3 d=9`), `4.88x` (`F_5 d=10`). Not negligible.
- **Multi-factor `K = X_1 ... X_r` (`Suite 5a`):** Improves small-degree constants (`F_3 d=6`: `14.7 -> 6.3 -> 2.8` for `r = 2, 3, 4`; `F_5 d=5`: `0.62 -> 0.23 -> 0.10`), spikes at pure-linear `r = 7, 8` (`29.7` on `F_5`), and leaves `L^1(f_hat) L^inf(prod |A_{x_j}|)` pinned at `q^{2 - p + o(N)}`.

### 4.4 Weapon 4 — Exact Asymptotic Scaling up to `244,140,625` Pairs (`Suite 6`, `[N]`)

Computed 100% exactly via separable mixed-radix abelian DFT on `G_{B^2} x (U_L / U_L^p)` (cross-checked against brute-force physical pair enumeration on `F_3, d=6` and `F_5, d=5`):

| Case (`B = T`, `b = 1`) | Pairs | `var_car` | `log_p(var_car)` | `diag / rw` | `var_car / rw` | `var_car / U_L^p` | `var_car / S21-2` | `max |A_x| / q^{x/2}` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `F_3, d=3, a=1, (2,3), 1-sm` | `243` | `0.4280` | `-0.77` | `4.15` | `3.85` | `1.284` | `0.143` | `2.00` |
| `F_3, d=6, a=2, (4,4), 2-sm` | `6,561` | `0.1816` | `-1.55` | `6.48` | `14.71` | `0.545` | `6.7e-3` | `3.46` |
| `F_3, d=6, a=2, (4,4), const_1` | `6,561` | `0.01585` | **`-3.77`** (`rw: -4`) | `0.28` | **`1.28`** | `0.048` | `5.9e-4` | `1.15` |
| `F_3, d=9, a=3, (5,6), 2-sm`* | `177,147` | `1.6750` | `+0.47` | `162.3` | `1221` | `5.025` | `6.9e-3` | **`10.39`** |
| `F_3, d=9, a=3, (5,6), 3-sm` | `177,147` | `0.07582` | `-2.35` | `7.43` | `55.27` | `0.227` | `3.1e-4` | `5.60` |
| `F_3, d=9, a=3, (5,6), const_1` | `177,147` | `0.00217` | **`-5.58`** (`rw: -6`) | `0.30` | **`1.58`** | `0.0065` | `8.9e-6` | `2.31` |
| `F_5, d=5, a=1, (3,4), 2-sm` | `78,125` | `0.00099` | `-4.30` | `0.67` | `0.62` | `0.124` | `4.9e-3` | `1.14` |
| `F_5, d=10, a=2, (6,6), 3-sm` | `244,140,625` | `0.000297` | `-5.05` | `25.48` | `116.0` | `0.037` | `5.9e-5` | `10.35` |
| `F_5, d=10, a=2, (6,6), const_1` | `244,140,625` | `1.01e-5` | **`-7.15`** (`rw: -8`) | `0.67` | **`3.94`** | **`0.00126`** | **`2.0e-6`** | `1.79` |

*\*Artifact diagnosed directly: in `F_3`, only `5` primes of degree `<= 2` are coprime to `T`, strictly fewer than the `Z_3`-rank `6` of `G_{T^2} x (U_7/U_7^3)`, so a nonprincipal `chi * eta` equals `1` on ALL `30` `2`-smooth monics of degree `5` (`|A_x| = 162 = 10.39 * 3^{2.5}`).*

**Key asymptotic takeaway:** On `const_1`, `var_car` tracks **`Theta(q^{a - d})`** (`-3.77 -> -5.58` as `a - d` shifts `-4 -> -6` on `F_3`; `-7.15` vs `-8` on `F_5`). Thus the true `G_{B^2}` variance obeys Poisson scaling `q^{-(d-a)}`, whereas `U_L^p` (`L^1(f_hat) L^inf(|A|^2)`) stops at `q^{2 - p + o(N)}` (missing `q^{d - a - (p-2)}`) and `Car_fin` (`Adm_{B^2}`) misses **`q^b = q^{0.49 n}`**.

---

## 5. Verification Summary & Honest Next Step

| Suite | Checks | Violations | Runtime |
|---|---:|---:|---:|
| `suite_1_hostile_audit_bridge` | `73` | `0` | `0.547s` |
| `suite_2_ULp_quotient_theorem` | `40` | `0` | `0.358s` |
| `suite_3_weapon1_B_averaging_3tensor` | `7` | `0` | `3.273s` |
| `suite_4_weapon2_free_factor_Z` | `5` | `0` | `2.111s` |
| `suite_5_weapon3_multifactor_and_corr` | `8` | `0` | `0.277s` |
| `suite_6_weapon4_asymptotic_scaling` | `13` | `0` | `7.530s` |
| **Total** | **`146`** | **`0`** | **`14.096s`** |

**Brutally honest strategic pivot (endpoint ceiling test):**
Pure `eq:odd-pattern` on symmetric `K = XY` (`x = h = b + d/2`) hits a **double ceiling** inside `cor:odd-smooth`: `q^{2 - p + o(N)}` on `Car_inf` (even after our exact `U_L^p` theorem!) and **`q^{b - d + o(N)}`** on `Car_fin` (`Adm_{B^2}`). Do NOT pour another wave into tweaking `||M_{\beta, L}||_{op}`, `Z` smoothness, Schatten-`p`, or multi-factor splits of `K = X_1 ... X_r`! To actually reach `1 + o(1)` at `q = 5, 7`, future work must attack **`Car_fin` + `Car_inf` simultaneously**, either via:
1. **`c_0`-summed / `B`-averaged bilinear dispersion inside `prop:row-car-marginal`'s `F_q[T^p]`-lattice `Lambda(c_0)`** (which kills `Car_fin` identically and `Car_inf` for `p >= 5`, needing `chi_1 mod B` cancellation across `c_0`), OR
2. **A genuinely new `K_1 - K_2 = B^2 U'` twin-smoothness / large-sieve estimate** for `sum_{B in M_b} sum_{xi in Adm_{B^2}} |V(B, xi) - 1|^2` exploiting `B^2 | (K_1 - K_2)`, OR
3. **Independently Lean/human-verifying our S21-2 `[T*]` jump** (`0.4788` at `p=5`, `0.4415` at `p=7`, `0.5642` at `p=3`, `0.3543` all odd `p >= 3` — completely independent of Theorem A!).
