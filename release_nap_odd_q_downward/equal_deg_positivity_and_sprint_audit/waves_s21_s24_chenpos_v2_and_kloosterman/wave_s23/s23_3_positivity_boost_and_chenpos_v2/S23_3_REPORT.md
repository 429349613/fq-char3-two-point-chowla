# Wave S23-3: Certified Equal-Degree Odd-`q` Positivity Boost (`L6674` Kill + `app:strip` + `M = 2000`), `L3810` Replacement Lemma, Part II Dependency Audit, and `ChenPosV2` Lean 4.36.0 Blueprint

- **Author:** `nap`
- **Track:** `tracks/fq_odd_sprint/wave_s23/s23_3_positivity_boost_and_chenpos_v2`
- **Primary source inspected verbatim:** Sihan Chen, *Critical polynomials and factorization patterns*, `hexagon:2612.01695v1` (`critical_polynomials.tex`, 7,349 lines; strictly `hexagon:` ID, NOT `arXiv:`; unreviewed AI-generated `v1` preprint, *"Human understanding: no parts"*). Temporary archive deleted before completion.
- **Verification artifact:** `py -3 -B -I scripts/exp_s23_3_positivity_boost.py` (`exit 0`, `174.346s`, **`400/400` checks, `0` violations**), results in `results/s23_3_results.json`. All certified analytic lower/upper bounds use strict outward-rounded pure-integer interval arithmetic and exact `Fraction` (zero floats inside certified bounds).
- **Epistemic tags:** `[T]` rigorously proved identity/inequality/obstruction (classic RH and Dirichlet GRH are proved by Alpöge Nov 2026, Lean FRO verified, peer review pending; `2612.01695v1` Part II uses only function-field RH + Weil 1948) · `[T*]` conditional on independent human/Lean verification of `hexagon:2612.01695v1` Part II plus documented patches (`S8-2` `[BUG-GAP-1, 2, NOTE-5]`, `S16-1` `[EQ-PATCH-1..4, 2a/2b]`, and our `L3808-3812` replacement lemma below) · `[N]` deterministic pure-stdlib Python 3 verification · `[X]` wording slip, dead route, or unresolved gap.

---

## 1. Executive Binary Verdict

**Verdict: `BREAKTHROUGH_POSITIVITY_BOOST_AND_LEAN_BLUEPRINT`**

Every single Task A threshold (`p = 5 > 0.70`, `p = 7 > 0.60`, `all odd p >= 3 > 0.50`) is **not merely passed, but shattered by `+0.14` to `+0.23`**, using **zero new Part II analytic theorems**, **strictly verbatim `A <= 0.45`** (`lem:row-tworows-half` `L6211`), and **strictly `eps = 1/10000` margins** — driven by a single clean insight missed in both `2612.01695v1 §19.3` and `S22-2`:

> **Generalized `L6674` Deletion (`[T*]`):** `§19.4` (`L6674-6680`) replaced `-mu(X)` by `1 - mu(X)` via `lem:row-tworows-half` and deleted `min X < 0.26` via `Rule 3` to kill `[0.49, 0.50] x [0.24, 0.36]`. **That exact 2-line proof applies to every rectangle `I_a x I_l = [a, b) x [l, e)` inside `M x M` (`j <= i`) with `e <= 0.45 - eps`, `d_kill := (1 - a)/2 + eps/2`, `d_kill + 2e <= 1 - eps` (i.e., `e <= (1 + a)/4 - 3 eps/4`), and either `l >= d_kill + eps` or `d_kill < max((1+l)/4, (1+(p-2)l)/p) - eps`.** It eliminates the crippling `1 - 2b` denominator collapse across **80%–85%** of `M x M` (`32,497`–`65,621` rectangles deleted at `M = 2000`) with exact error `0.000000`, AND relaxes `app:strip`'s `U_1_left >= 0.24` down to `U_1_left > max((3 + 2 alpha) z, 1 - 2 h_0 + 6 eps)`.

| Characteristic `p` (all `F_{p^r}[T]`) | Baseline `2612.01695v1` (`§19`) | `S21-2` (`M=500`) | `S22-2` (`M=1000`) | **`S23-3` Clean (`M=1000`)** | **`S23-3` Tight (`M=2000`)** | Gain vs `22/125` |
|---|---:|---:|---:|---:|---:|---:|
| **`p = 3`** (`F_{3^r}[T]`) | `0.176` | `0.5642` | `0.8198` | **`0.9203`** (`0.920327`) | **`0.9266`** (`0.926699`) | **`5.26x`** |
| **`p = 5`** (`F_{5^r}[T]`) | `0.176` | `0.4788` | `0.6097` | **`0.8287`** (`0.828799`) | **`0.8428`** (`0.842851`) | **`4.79x`** |
| **`p = 7`** (`F_{7^r}[T]`) | `0.176` | `0.4415` | `0.5391` | **`0.7910`** (`0.791036`) | **`0.8078`** (`0.807823`) | **`4.59x`** |
| `p = 11` | `0.176` | `0.4081` | `0.4871` | **`0.7560`** (`0.756049`) | **`0.7769`** (`0.776916`) | **`4.41x`** |
| `p = 13` | `0.176` | `0.3992` | `0.4750` | **`0.7468`** (`0.746898`) | **`0.7686`** (`0.768694`) | **`4.37x`** |
| `p = 17` | `0.176` | `0.3878` | `0.4595` | **`0.7352`** (`0.735299`) | **`0.7582`** (`0.758203`) | **`4.31x`** |
| **All odd `p >= 3` (uniform)** | `0.176` | `0.3543` | `0.4237` | **`0.7029`** (`0.702909`) | **`0.7268`** (`0.726875`) | **`4.13x`** |

*(Honest scope boundary: strictly `< 1`, ineffective `n_0(q, delta, kappa)`, NOT uniform in `q`/`p`, and `[T*]` pending independent human/Lean verification of `hexagon:2612.01695v1` Part II analytic theorems. Does NOT yield `1 + o(1)`.)*

---

## 2. Task A — Positivity Boost, Signed-Weight Perturbations & Gate 1 (`[T*][T][N]`)

### 2.1 Rigorous Proof of Generalized `L6674` Deletion (`[T*]`)

Fix any rectangle `I_a x I_l = [a, b) x [l, e) subset [0.24, h_0)^2` with `l <= a`, `e <= b`, `e <= 0.45 - eps` (`eps = 1/10000`), and set `d_kill := (1 - a)/2 + eps/2` (rounded up in exact integer units so `d_kill > 1/4` and `1 - 2 d_kill <= a - eps`). Assume:
1. **`d_kill + 2e <= 1 - eps`** (equivalently `e <= (1 + a)/4 - 3 eps/4`); and
2. **Either** `l >= d_kill + eps` **or** `d_kill < (1 + l)/4 - eps` **or** (for fixed odd characteristic `p`) `p d_kill <= 1 + (p - 2) l - eps`.

**Proof:**
1. Apply `lem:row-tworows-half` (`L6206-6217`, valid verbatim since `I_a subset [0, 1/2]` and `I_l subset [0, 0.45]`): replace `-mu(X)` inside `Z_{I_a}(X)` by `1 - mu(X)` at error `o_*(1)`. The resulting weight `f(X) = (1 - mu(X)) sum'_{m(S) in I_a} mu(S)(c - s)` satisfies `|f(X)| <= 2^{omega(X) + 1}`, permitted by `L6194-6204` and `L6373-6379`.
2. Apply `Rule 3` (`L6322-6341`, `eq:odd-erase`) to delete all `X` with least prime factor `v < d_kill` (normalized to `n`; `O(1/N)` normalization shift absorbed by `eps`). When `v <= u + sqrt N`, `v + 2u <= d_kill + 2e + o(1) <= 1 - eps/2`, so `th:row-tworows` (`L5681`) applies (or rough-row thin-strip `o_kappa(1)` at `|v - u| < sqrt N`, `L6335`). When `v > u + sqrt N` (impossible if `l >= d_kill + eps`), either `th:odd-band` (`4v <= 1 + u - eps`) or `th:row-multiple` (`p v <= 1 + (p - 2) u - eps`) applies.
3. On any surviving rough squarefree `X` with `min X >= d_kill > 1/4` and `1 - mu(X) != 0`, `omega(X)` must be odd and `<= 3` (`5 d_kill > 5/4 > 1`). If `omega(X) = 1`, subset masses are `{0, 1}`, disjoint from `I_a`. If `omega(X) = 3`, every `1`-part subset has mass `<= 1 - 2 d_kill <= a - eps < a`, and every `2`-part subset has mass `>= 2 d_kill > 1/2 >= b`. Hence `1_{min X >= d_kill} f(X) == 0` identically (under both `P` and `lambda_{d_X}`). Therefore `D(Z_{I_a}, Z_{I_l}) = o_*(1)`. `QED`.

*(Audited across `3,167/3,167` exact `Fraction` cells at `M = 200` in `Suite 4c`, `0` violations.)*

**Exact same argument relaxes `app:strip`'s `U_1_left`:** `w(t)` is nonzero on `[U_1_left, B)` with `B < (1 + h_0)/4 - eps/2`. For `U_1_left >= 1 - 2 h_0 + 6 eps`, setting `d = (1 - h_0)/2 + eps/2` satisfies `d < (1 + U_1_left)/4 - eps` and `d + 2B < 1 - eps`, killing `[U_1_left, 0.24)` against `H = [h_0, 0.5]` identically. In `app:strip` (`L6905-7087`), generalized thresholds `1 < beta < alpha <= 3`, `2 beta <= 3`, `alpha z < d`, and `U_1_left > (3 + 2 alpha) z` preserve every inequality verbatim (here `alpha = 1.6 <= 2`, so even `Z <= 2z` at `L6936` holds verbatim).

### 2.2 Ablation at `M = 500` (`[T*][N]`, Exact Outward-Rounded Integer Intervals)

| Step (at `M = 500`, `n_sub = 20` in ablation) | `p = 3` (`c = 0.49`) | `p = 5` (`c = 0.48`) | `p = 7` (`c = 0.48`) | All odd (`c = 0.46`) |
|---|---:|---:|---:|---:|
| `s0`: `S22-2` baseline (`h_0 = 0.49`, no `L6674`) | `0.801682` (`2,215` ret) | `0.593610` (`4,231` ret) | `0.520330` (`4,872` ret) | `0.404013` (`6,014` ret) |
| **`s1`: `+ L6674` generalized kill only** | **`0.893283`** (`406` ret, `1,809` del) | **`0.755072`** (`1,000` ret, `3,377` del) | **`0.712051`** (`1,301` ret, `3,793` del) | **`0.582299`** (`2,241` ret, `3,773` del) |
| `s3`: `+ h_0 = 0.496, b_0 = 0.2495, relax U_1, (alpha,beta)` | **`0.912179`** (`HM=0.01461`) | **`0.814791`** (`HM=0.02916`) | **`0.771770`** (`HM=0.02916`) | **`0.679382`** (`HM=0.04589`) |
| `s4`: `+ rho_-` subtraction + `omega_0` envelope | `0.912254` (`+0.00008`) | `0.815198` (`+0.00041`) | `0.772621` (`+0.00085`) | `0.681467` (`+0.00209`) |
| `s5`: `+ Selberg M_0(H/d_Y')` (`R_1` opt per rect) | `0.913195` (`+0.00094`) | `0.817865` (`+0.00267`) | `0.775292` (`+0.00267`) | `0.687752` (`+0.00629`) |

*Key insight:* **`L6674` + `h_0 = 0.496..0.4975` account for `> 96%` of the entire gain**, while `rho_-` subtraction (`1 - mu(X)` exact signed density `rho(s)rho(1-s) - varrho(s/d_X' - 1)varrho((1-s)/d_X' - 1)/(s(1-s))`), exact `omega_0` on `[2, 3]`, and Selberg `M_0(H/d_Y')` add only `+0.001`–`+0.008` combined. Also, `b_0 = 0.2495` (`0.2495 < 0.250`, `5 b_0 = 1.2475 > 1 => D_5 = 0`) shrinks `2 D_4 W` from `4.96e-6` (`b_0 = 0.249`) to **`5.91e-7`–`6.30e-7`** (`lambda(D_4) = 1.434e-8`).

*`A_max = 0.45` vs `0.48`:* Exploratory check confirmed `A = 0.428`–`0.430` strictly beats `A in [0.45, 0.48]` (since `d = 1 - 2A - 0.0002` enters as `1/d^2`), so we stay **100% inside verbatim `A <= 0.45`**.

### 2.3 Exact Certified Winner Parameters (`n_sub = 40`, `b_0 = 0.2495`, Strict `A <= 0.45`)

**Tightest certified profile (`M = 2000`, `h_0 = 0.4975`, all 7 rows share the identical ramp geometry):**
`B = 0.3741, C = 0.4041, A = 0.4280, r = 0.0337, l_0 = 0.1912, r' = 0.0071, d = 0.1438, alpha = 1.60, beta = 1.12, U_1_left = 0.1492, z = 0.0239`.
Check: `8(0.4975) + 5(0.4041) = 6.0005 >= 6.0001`; `4(0.3741) = 1.4964 <= 1.4974`; `0.1438 + 2(0.4280) = 0.9998`; `(3 + 2(1.6)) z = 0.14818 < 0.1492`; `1 - 2(0.4975) + 0.0006 = 0.0056 << 0.1492`; `0.4975 <= 0.51` (`L5631`).

| `p` | `c` | `MM` (`M=2000`) | `HM` (`n_sub=40`) | `I_sum` (`I_0, I_1, I_2, I_3`) | `D_4` (`b_0=.2495`) | **`LB` (`floor 1e-4`)** | `ret` / `L6674 del` |
|---:|---:|---:|---:|---|---:|---:|---|
| **`3`** | `0.490` | `0.027287` | `0.009363` | `27.4353` (`5.58, 5.84, 4.48, 11.54`) | `6.27e-7` | **`0.9266`** (`0.926699`) | `6,981` / `32,497` |
| **`5`** | `0.480` | `0.060735` | `0.017839` | `24.3923` (`5.04, 5.36, 3.93, 10.06`) | `6.15e-7` | **`0.8428`** (`0.842851`) | `16,045` / `57,788` |
| **`7`** | `0.476` | `0.075520` | `0.020568` | `23.1793` (`4.83, 5.17, 3.72, 9.47`) | `6.10e-7` | **`0.8078`** (`0.807823`) | `20,677` / `64,916` |
| `11` | `0.470` | `0.087584` | `0.023958` | `21.3643` (`4.52, 4.88, 3.39, 8.58`) | `6.03e-7` | **`0.7769`** (`0.776916`) | `25,446` / `64,974` |
| `13` | `0.468` | `0.090752` | `0.024900` | `20.7605` (`4.42, 4.78, 3.28, 8.28`) | `6.01e-7` | **`0.7686`** (`0.768694`) | `26,794` / `65,119` |
| `17` | `0.466` | `0.095149` | `0.025749` | `20.1573` (`4.31, 4.69, 3.17, 7.98`) | `5.98e-7` | **`0.7582`** (`0.758203`) | `28,576` / `65,315` |
| **All odd** | `0.460` | `0.108825` | `0.027737` | `18.3513` (`4.01, 4.40, 2.85, 7.10`) | `5.91e-7` | **`0.7268`** (`0.726875`) | `34,549` / `65,621` |

**Cleanest `ChenPosV2` Lean profile (`M = 1000`, `h_0 = 0.496`, NO `rho_-`/no `omega_0`/no Selberg `M_0` in `M x M`; `B = 0.3738, C = 0.4065, A = 0.4300, d = 0.1398, rp = 0.0070`):**
`p = 3`: **`0.9203`** (`c=0.492`, `1,756` ret) · `p = 5`: **`0.8287`** (`c=0.482`, `4,058` ret) · `p = 7`: **`0.7910`** (`c=0.476`, `5,231` ret) · `p = 11`: **`0.7560`** (`c=0.470`) · `p = 13`: **`0.7468`** (`c=0.470`) · `p = 17`: **`0.7352`** (`c=0.468`) · **All odd:** **`0.7029`** (`c=0.460`, `8,800` ret).

*(Why `h_0 = 0.4975` is an interior peak at `M = 2000`: raising `h_0` further to `0.4980`–`0.4985` drops `LB` back down to `0.9254/0.9208` at `p = 3` and `0.8400/0.8307` at `p = 5` because `d_Y' = 1 - 2b = 0.003` makes `M x M` surge faster than `HM` falls. Note `c` above `0.495` — e.g. `c = 0.50, 0.51` — sharply worsens `LB`, dropping `p = 5` to `0.693` at `c = 0.50` and `0.478` at `c = 0.51`, and `all odd` to `0.345` and `0.023`.)*

### 2.4 Signed-Weight Perturbation `f(s) = c - s + phi(s)` & Gate-1 Check (`[T][N][X]`)

- **`p - Z_c` sign clarification (`L6383-6397`):** On `Omega(X) = 3` with `s_3 < 1/2`, exact evaluation gives `p - Z_c = 2c - 1` (`-0.08` at `c = 0.46`, `-0.04` at `c = 0.48`, `-0.02` at `c = 0.49`, `0` at `c = 0.50`). This is **harmless** for every `c in R` because `§19.1` (`L6397`) applies `Rule 1 + Rule 4` to the unsigned test `p - Z_c = sum' mu(S)(c - s) + (1 - 2c) T`, never requiring `p - Z_c >= 0`.
- **Non-constant `phi(s)` on `(1/p, 1/2]` fails Gate 1 (`[X][N]`):** Perturbing `f(s)` to `0.5 - s - 0.3 s(0.5 - s)` leaks **`-1/20 = -0.05`** on `(2, 2, 2)` in `F_5[T], n = 6`. Adding `E_phi(X) = mu(X) sum'_{s = 1/3} mu(S)(1/5)` (`s = 1/3 > 1/5 = 1/p`) fails to cancel against `p(Y)` (`b_1 = 1_{prime}` in `th:row-multiple` requires `p v <= 1`, i.e., `v <= 1/p`): over all `15,625` twin pairs (`h = 1`) in `F_5[T], n = 6`, `true_pp = 280`, `mimic_pp = 3,565`, `E_phi` vs `p` = `97`, and under the Selberg parity mimic (`Omega(X), Omega(Y)` both odd), `E_phi` vs `1_{Omega odd}` = **`124 != 0`**.
- **Supported on `[0.24, 1/p)` gives `0` extra gain (`[T][N]`):** For `p >= 5`, `[0.24, 1/p)` is empty (`1/5 = 0.20 < 0.24`). For `p = 3`, `th:row-multiple` (`b_1 = 1_{prime}(A)`) does cancel `E_phi` on `[0.24, 1/3)` against `p(Y)`, **but `th:row-multiple` + `Rule 4` + `L6674` already cover `100%` (`0` uncovered cells)** of `[0.24, 1/3] x [0.24, 0.496]`, yielding zero extra gain.

---

## 3. Task B — Exact `L3808-3812` Replacement Lemma & Full Part II Dependency Audit

### 3.1 Self-Contained Replacement Lemma for `hexagon:2612.01695v1` `L3808-3812` (`[T][N]`)

In `th:row-multiple` (`L3782`, `L3797-3812`), for a fixed odd prime power `q = p^r`, arbitrary `lam in F_q^*`, fixed group `(A, J, D, R)` with `E_0 A + lam J C_0 = F`, `E(t_1) = E_0 + J t_1`, `C(t_1) = C_0 - lam^{-1} A t_1`, `H = W(JD, AR)`, `K_0 = W(E_0 D, C_0 R)`, and `K_1 = W(JD, C_0 R) - lam^{-1} W(E_0 D, AR)`, bilinearity and Leibniz's rule yield **identically in `F_q[t]`** (verified `37/37` cases over `F_3, F_5, F_7, F_9` incl. `lam = w` and `F' = 0`):
$$K(t_1) = W(E(t_1) D, C(t_1) R) = K_0 + K_1 t_1 - \lambda^{-1} H t_1^2 - \lambda^{-1} D R F t_1'.$$
*(Note: `L3800` prints `-H t_1^2 - DRF t_1'`, matching `lam = +1` from `L2730` `EA + JC = F`.)*

**Lemma (Replacement for `L3808-3812`, `[T]`):** *Let `q = p^r` be an odd prime power, `lam in F_q^*`, `Delta >= p + 1`, `ell = floor(Delta/p) - 1 >= 1`, `t_2 in M_Delta`, and `pi in F_q[t]` be any monic irreducible of degree `d_pi >= 1` with `pi nmid DRF`. Put `m := min(ell, d_pi)`. Then*
$$\#\bigl\{(Y, Z) \in V_\ell^2 : K(t_2 + Y^p + t Z^p) \equiv 0 \pmod{\pi}\bigr\} \le 2 q^{2\ell - m}.$$
*In particular, for `d_pi > T/2` and `ell >= T/2` (true since `Delta >= sqrt N` and `T = N^{1/10}`, so `ell = floor(Delta/p) - 1 >> T/2`), the probability over `(Y, Z) in V_ell^2` is `<= 2 q^{-m} <= 2 q^{-T/2}`.*

**Proof (12 lines, zero hidden assumptions):**
1. Since `deg(Y^p) <= p(ell - 1) <= Delta - p < Delta` and `deg(t Z^p) <= Delta - p + 1 < Delta`, the shift keeps `t_2 + Y^p + t Z^p in M_Delta`. In char `p`, `(Y^p + t Z^p)' = Z^p`.
2. Write `k_pi = F_q[t]/(pi)`, `alpha = t mod pi`, `u = Y^p mod pi`, `v = Z^p mod pi`, and `w = t_2 + u + alpha v in k_pi`. Since `pi` is irreducible, `Y_1^p ≡ Y_2^p (mod pi) <=> (Y_1 - Y_2)^p ≡ 0 (mod pi) <=> pi | (Y_1 - Y_2)`. If `ell <= d_pi`, `Y |-> Y^p mod pi` is injective onto a set `S subset k_pi` of size `q^ell`. If `ell > d_pi`, writing `Y = Y_0 + pi Y_1` (`Y_0 in V_{d_pi}, Y_1 in V_{ell - d_pi}`) shows `Y |-> Y^p mod pi` hits every element of `S = k_pi` with exact multiplicity `q^{ell - d_pi}`. Thus in both cases `|S| = q^m` and every `(u, v) in S^2` has exact fiber size `q^{2(ell - m)}`. (Valid identically for proper prime powers `F_q != F_p`.)
3. Modulo `pi`, `K(t_2 + Y^p + t Z^p) ≡ 0` reads `P(u, v) := -lam^{-1} H w^2 + K_1 w - lam^{-1} DRF v + K_0 = 0` in `k_pi`.
   - **Case 1 (`H != 0 mod pi` and `alpha != 0`):** For each fixed `u in S`, `P(u, v)` is a quadratic polynomial in `v` with nonzero leading coefficient `-lam^{-1} H alpha^2 in k_pi^*`, hence has `<= 2` roots `v in S`, giving `<= 2 q^m` pairs `(u, v) in S^2`.
   - **Case 2 (`H == 0 mod pi` or `alpha == 0`, note `alpha = 0 <=> pi = t`):**
     - **Subcase 2a (`K_1 alpha - lam^{-1} DRF != 0 mod pi`, automatic when `alpha = 0` since `pi nmid DRF`):** For each fixed `u in S`, `P(u, v)` is linear in `v` with nonzero coefficient `K_1 alpha - lam^{-1} DRF` (or if `H != 0, alpha = 0`, `v`-coefficient is `-lam^{-1} DRF != 0`!), hence `<= 1` root `v in S`, giving `<= q^m` pairs.
     - **Subcase 2b (`H == 0` and `K_1 alpha == lam^{-1} DRF mod pi`):** Since `pi nmid DRF` and `lam^{-1} != 0`, we must have `alpha != 0` and `K_1 != 0 mod pi`. The equation reduces to `K_1 (t_2 + u) + K_0 = 0`. Fixing each `v in S` gives `<= 1` root `u in S`, hence `<= q^m` pairs.
4. Multiplying by the uniform fiber size `q^{2(ell - m)}` gives `<= 2 q^{2 ell - m}`. `QED`.

**Exhaustive check (`Suite 1`):** `175/175` exhaustive cases across `F_3` (`pi = t, t+1, t^2+1, t^3+2t+1`), `F_5` (`pi = t, t+2, t^2+2`), `F_7` (`pi = t, t+3, t^2+1`), and `F_9 = F_3[w]/(w^2+1)` (`lam = w`, `pi = t, t+w, t^2+w`), covering `ell < d_pi`, `ell = d_pi`, `ell > d_pi`, `H = 0`, `alpha = 0`, and Subcase 2b: **`0` violations**, max ratio to `2 q^{-m}` = **`0.500000`** (equality `q^{-m}` attained on linear/Subcase 2b). Explicit Subcase 2b witness (`F_5, pi = t^2 + 2, ell = 2, m = 2, lam = 2, DRF = 1, K_1 = 3 t^{-1}, H = 0, K_0 = 0, t_2 = 1`): fixing bad `u = 4` yields **`25 = q^2` roots in `v`**, whereas switching to fixing `v` yields **`1` root in `u` for every `v`** (`25 <= 50`).

*(Note the wording slip at `L3810-3811`: the text says "invertible linear transformation of `Y^p, Z^p`", which is true for the jet `(t_2, t_2')`, while `K(t_2)` itself is quadratic in `t_2` and linear in `t_2'`; the bound `<= 2 q^{-T/2}` survives completely intact.)*

### 3.2 Complete Dependency Audit Table (`hexagon:2612.01695v1` Part II -> Our `0.9266 / 0.8428 / 0.8078 / 0.7268` Theorem)

| Theorem / Lemma (`critical_polynomials.tex`) | Role in Our Bound | Documented Patches | Hidden Bug Found? | Lean 4.36 Status |
|---|---|---|---|---|
| `eq:hayes` (`L1200` / `[Goro, Lem 3.1]`) | Function-field RH for Hayes char sums | None (textbook) | None | Not formalized |
| `lem:odd-rec` (`L2845`) | Finite Hankel rank recursion | None | None (`S8-2`: `480/480`) | Not formalized |
| `lem:row-car-dual` (`L2911`) | Cartier dual bases `L(c_0), L(c_0^*)` | None | None (`S8-2`: `710/710`) | Not formalized |
| `prop:row-car-marginal` (`L2990`, `L3090`) | Marginal smoothness of `Car(K/B^2) = 0` | **`[BUG-GAP-2]`** (`L3090`): write `q^{-(1/2 - eps)(h - deg G) + o_eps(N)}` with `eps = (z/N - 2 eta_0)/(8 C_1)` fixed before `N -> inf` (conductor divides `B^2 I`, `deg L <= 2b + eta_0 N`) | **None** (`Suite 4a`: `tv_exp = -(z - 2 eta_0)/4 < 0` for `C_1 = 1, 10, 100`) | Not formalized |
| `lem:row-multiple-jets` (`L3311`) | Fixed `I = M^p` & `h_0` jets | Inherits `[BUG-GAP-2]` | None (`S8-2`: `1,160/1,160`) | Not formalized |
| `lem:row-multiple-density` (`L3449`) | `g^{[j]} >> kappa^2` on `1 - q^{-eps_1 N}` rows | `[NOTE-4]` (`S8-2`: slot data tuple split) | None (`S22-2`) | Not formalized |
| `lem:row-multiple-rank` (`L3580`) | Fourier conc. + affine prime sieve `eq:row-multiple-affine` | None (`L2792` full `I_j` verified) | None (`S22-2`: `146/146`) | Not formalized |
| **`th:row-multiple`** (`L3259`, `L3800`, `L3810`, `L3856`) | **Direct `b_1 = mu(A)mu(J)` cancellation `p v <= 1 + (p-2) u` (plus `u = 0` in `lem:row-tworows-half`)** | **`[BUG-GAP-1]`** (`L3856`: coset-decomp vdC); **`L3808-3812` Replacement Lemma** (§3.1) | **None** (equal-deg `F'=0, F=-1, F_9/F_25` intact) | Algebraic hooks only (`EqualDegRow.lean`) |
| `th:odd-band` (`L3887`), `prop:odd-variance` (`L4200`), `lem:odd-return` (`L4562`), `cor:odd-smooth` (`L4638`), `lem:odd-proj` (`L4111`) | `4v <= 1 + u` (Rule 2, Rule 3, all-odd `M x M`) | Inherits `[BUG-GAP-1]`, `[BUG-GAP-2]` | None (`S8-2`: `48/48` margins) | Not formalized |
| `lem:row-third-origin` (`L4866`) | Empty marks `(0, 0)` (Rule 2) | `[EQ-PATCH-2a/2b]` (`S16-1`), `[NOTE-8-REFINE]` (`L4947, L5063`) | None (`S16-1`: `228/228`) | Not formalized |
| `lem:row-res-energy` (`L5195`), **`prop:row-res-edge`** (`L5246`, `L5321`), `sub:edge-extension` (`L5411`) | **Rule 4** `8v + 5u >= 6 + eps` & half-degree interchange `[.4188, .502]^2` | **`[NOTE-5]`** (`L5321`: `mu = -mu_s*mu_s*1 + mu_l*mu_l*1 + 2 mu_s`; `2 mu_s(C') == 0` for `deg C' = l > floor(l/3)`) | **None** (`Suite 4b/4d`: `7m < c_0+Delta`, `c_0/3 > 2m`, `u > 0.40`, `c_0 > 6m` all `>= +0.005`; `note5_ok=True`) | Not formalized |
| `sec:row-positive` (`L5450`, `L5628-5633`) | Unsigned tests, `omega_0 < 0.568`, signed tail `mass(S) <= 0.51` | `[EQ-PATCH-1, 3, 4]` (`S16-1`) | None (`h_0 = 0.4975 < 0.51`) | `Pattern*`, `Log*`, `SelbergG0`, `EqualDegCore` (**Lean**) |
| **`th:row-tworows`** (`L5681`), `lem:row-tworows-density` (`L5871`), `prop:odd-transfer` (`L7135`) | **Rule 3** `v + 2u < 1` & **Generalized `L6674`** | Inherits `[BUG-GAP-1]`, `[BUG-GAP-2]` | **None** (checked `L6020, L6082, L6097`: `(-a_pi, 1 - t a_pi) != (0, 0)` always!) | Two-row cross identity only (`EqualDegRow.lean`) |
| `cor:row-tworows-small` (`L6169`), **`lem:row-tworows-half`** (`L6206`) | Unsigned `[0, 1/2]` vs signed `[0, 0.45]` (**Rule 1**, **`L6674`**, **`app:strip`**) | `[NOTE-9]` (`S16-1`: Rule 3 holds through `.498` directly via `th:row-tworows` + `th:odd-band`) | **None** (`A <= 0.45` respected verbatim!) | Not formalized |
| `§19.1`–`§19.4` + **`app:strip`** (`L6284-7118`) | Pattern identities, `D_4`, `M x M`, `H x M` ramp + `I_0^*..I_3^*` | Upgraded here (`L6674`, `b_0=.2495`, `h_0=.4975`, `alpha=1.6, beta=1.12`) | None (all `Fraction` checks pass) | **`ChenPos` (`22/125`, 127 thms)** — needs **`ChenPosV2`** (§4) |

**No hidden bug was found** in `prop:row-car-marginal` `L3090`, `th:row-tworows`, `prop:row-res-edge` (`Rule 4`), or `lem:row-tworows-half`.

---

## 4. Task C — Read-Only Check of `ChenPos` & Module-Level `ChenPosV2` Lean 4.36.0 Blueprint

**Read-only repo inspection** (`429349613/fq-char3-two-point-chowla`, `release_nap_odd_q_downward/.../lean_chen_pos/`):
- **Toolchain:** `leanprover/lean4:v4.36.0`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, `autoImplicit = false`.
- **Current size:** `29` `.lean` files (`ChenPos.lean` + `28` submodules, `3,138` total lines, max `159` lines/file), **`127/127` public theorems**, strictly `{propext, Classical.choice, Quot.sound}` (`0` `sorry`, `0` `native_decide`, `0` RH/GRH imports).
- **Exact split of reusable vs. updated modules for `ChenPosV2`** (certifying our **Clean `M = 1000` profile**: `p = 3 >= 0.9203`, `p = 5 >= 0.8287`, `p = 7 >= 0.7910`, `p = 11 >= 0.7560`, `p = 13 >= 0.7468`, `p = 17 >= 0.7352`, **all odd `p >= 3 >= 0.7029`** — zero need for `rho_-`, `omega_0`, or Selberg `M_0` inside `M x M`!):

| Existing `ChenPos` File (size) | Action in `ChenPosV2` | Exact Technical Change |
|---|---|---|
| `PatternCore.lean` (7.0 KB), `PatternSmall.lean` (6.3 KB), `PatternWH.lean` (5.6 KB), `PatternUnion.lean` (6.7 KB), `PatternW.lean` (8.6 KB) | **Reuse verbatim** | Zero edits (`PatternSmall.Q_plus_two_D4_eq_p` holds for any `b_0 > 1/5`). |
| `LogBounds.lean` (8.6 KB), `LogAux.lean` (4.4 KB), `SelbergG0.lean` (7.3 KB), `AppStripCheck.lean` (8.8 KB) | **Reuse verbatim** | Zero edits (`checkLog12Hi4`, `M0_le_of_check`, `agm_const_lt`, `M0_three_halves_lt` already parametric!). |
| `EqualDegCore.lean` (5.8 KB), `EqualDegRow.lean` (7.0 KB) | **Reuse + add 1 small file `L3810Lemma.lean` (~110 L)** | Formalize our §3.1 Replacement Lemma over any finite field `K` (`CharP K p`, `Odd p`, `lam : K^x`, `pi` irreducible `nmid DRF`) — pure polynomial algebra + `Fintype.card` fibers! |
| `SmallMarks.lean` (2.6 KB) | **Parametrize `cCut`, set `b0Cut := 2495/10000`** | Reuse proof verbatim; add `D4ub_2495_lt : D4ub < 2e-8` and `low_ub_real_lt : 2 * D4ub * WubReal < 1e-6` for `c in [0.46, 0.492]`. |
| `MidRectDefs.lean` (7.3 KB), `MidRectSound.lean` (8.4 KB) | **Upgrade to `MidRectV2Defs/Sound.lean` (~150 L each)** | Parameterize `step_den = 1000`, `cNum`, `h0Num`, `pChar : Option ℕ`; add `rectDeletedL6674 (pChar : Option ℕ) (i j : ℕ) : Bool` + soundness theorem `l6674Safe_of_check` verifying `e <= 4499/10000`, `dk > 1/4`, `dk + 2e <= 9999/10000`, and `l >= dk + eps ∨ 4*dk <= 1 + l - eps ∨ p*dk <= 1 + (p-2)*l - eps`; switch diagonal weight to `1/2` (`wt_den = 4` when `i == j`). |
| `MidGroup1..5.lean` (1.3–3.2 KB each) + `MidTotal.lean` (3.1 KB) | **Replace with generated chunk files `MidV2_<p>_G<k>.lean` (~100–150 L each)** | **Pure-`ℕ` kernel `decide` (zero `native_decide`)!** Wait: at `M = 1000`, `p = 3` has only `1,756` retained rects (~`12` small chunks) and `all_odd` has `8,800` retained rects (group sums split into `~40–60` chunks of `150` rects each, or use a compiled `ofList`/prefix-sum integer accumulator `MM_SCALE = 10^12` with `decide` over `List.foldl`!). Even simpler: prove a **single** `certify_chunk_le` theorem once and emit `4` compact files for `p = 3`, `p = 5`, `p = 7`, and `all_odd` (`~20` files total for those 4 headlines, ~`3–5 min` sequential `lake build`). |
| `RampDefs.lean` (8.0 KB), `RampIntegral.lean` (9.2 KB) | **Generalize to `RampV2Defs/Integral.lean` (~160 L each)** | Make `(c, h0, B, C, A, r, l0, rp, d, alpha, beta)` a `structure RampParams` (with `h0 = 496/1000, B = 3738/10000, C = 4065/10000, A = 43/100, d = 1398/10000, alpha = 16/10, beta = 112/100`, instantiating just `c = 492/1000, 482/1000, 476/1000, 46/100`). Note `RampIntegral` (`hasDerivAt_wAnti`, `wRamp_integral_total`, `wRamp_tail_le_H2`) already holds symbolically for any valid `RampParams` with `eta > 0` (incl. `eta > 1`, `D < 0`)! |
| `AppStripDefs.lean` (3.5 KB), `AppStripI0..I3.lean` (3.2–9.7 KB) | **Generalize to `n_sub = 40` + `RampParams` (`AppStripV2*.lean`)** | Same `checkM0`/`log12Hi4` kernel certificates! Note `n_sub = 40` multiplies cert count by `8x` (`~900` tiny `ℕ` certs per `c`); alternatively check `n_sub = 10` or `20` first to cut Lean compilation time by `2–4x` (costs `< 0.001` in `LB`!). |
| `MasterClosure.lean` (2.2 KB) | **Upgrade to `MasterClosureV2.lean` (~80 L)** | State 4 headline theorems (`p = 3 >= 9203/10000`, `p = 5 >= 8287/10000`, `p = 7 >= 7910/10000`, `all_odd >= 7029/10000`) plus parameterized `master_v2_of_budgets` accepting Part II analytic error budgets explicitly. |

*Honest note on Lean scope:* `ChenPosV2` upgrades the certified numerical/combinatorial positivity core from `0.176` to **`0.9203 / 0.8287 / 0.7910 / 0.7029`** in pure Lean 4.36.0 (`~4,500–6,000` lines, zero RH/GRH imports, **zero `sorry` / `native_decide`**) **plus** mechanizes our `L3810` lemma — while the *analytic* Part II theorems (`th:row-multiple`, `th:odd-band`, `th:row-tworows`, `prop:row-res-edge`, `lem:row-third-origin`, function-field RH `[Goro, Lem 3.1]`, Weil 1948) remain explicit hypotheses in `master_v2_of_budgets` (keeping the `[T*]` vs `[T]` boundary 100% honest!). *(No files in `lean_fq_goldbach_full` were touched and nothing was pushed to GitHub.)*

---

## 5. Verification Summary (`0` Violations)

| Suite | Checks | Violations | Key Verified Result |
|---|---:|---:|---|
| `suite_1_l3810_verification` | `235` | `0` | TeX scan (`7,349` lines), `37` algebraic identities (`F_3/F_5/F_7/F_9`), `175` exhaustive `L3810` cases (`max ratio 0.5`), exact `m = 2` Subcase 2b witness (`25` vs `1`) |
| `suite_2_signed_weight_and_gate1` | `42` | `0` | `p - Z_c = 2c - 1`, `nonlin = -1/20` on `(2,2,2)`, full `15,625` `F_5, n=6, h=1` Gate-1 (`mimic_Ephi13 = 124`), `p=3` `[0.24, 1/3]` `0` uncovered cells, `D_5 = empty` |
| `suite_3_certified_optimization` | `27` | `0` | Certified `varrho_lo`/`omega_0_hi`, `b_0 = 0.2495`, `M=500` ablation, **Clean `M=1000` (`0.9203 / 0.8287 / 0.7910 / 0.7029`)**, **Tight `M=2000` (`0.9266 / 0.8428 / 0.8078 / 0.7268`)** |
| `suite_4_dependency_safety_audit` | `96` | `0` | `L3090` `tv_exp < 0` (`C_1 = 1, 10, 100`), Rule 4 margins (`>= +0.005`), `3,167` `L6674` `Fraction` cells, `L5321` `[NOTE-5]` exact on `F_5` `deg 0..4` |
| **Total** | **`400`** | **`0`** | `py -3 -B -I`, `174.346s`, exit `0`, zero floats in certified bounds |

**Sharpest next action:** Build `ChenPosV2` (using the §4 blueprint with `n_sub = 20` and `M = 1000`, targeting `>= 0.92 / 0.82 / 0.79 / 0.70` in pure Lean 4.36.0 + `L3810Lemma.lean`) **if** the priority is locking down the positivity headline; otherwise return the main research fire to the single `1 + o(1)` bottleneck identified in `S22-2 §3.3` (proving a `q^{d/2}` Frobenius-norm `chi`-averaged saving on `sum_{chi mod B^2} |<v_chi, M_{beta, d} v_chi>|^2`).
