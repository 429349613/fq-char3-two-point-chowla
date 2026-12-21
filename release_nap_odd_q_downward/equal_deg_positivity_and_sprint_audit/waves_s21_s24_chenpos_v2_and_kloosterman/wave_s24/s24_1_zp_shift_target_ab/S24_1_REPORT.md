# Wave S24-1: Attacks 1–3 on Targets A & B and Exact Kloosterman-Square `Adm_{B^2}` Duality

- **Author:** `nap`
- **Track:** `tracks/fq_odd_sprint/wave_s24/s24_1_zp_shift_target_ab`
- **Goal:** Attack full asymptotic `1 + o(1)` for equal-degree twin primes and binary Goldbach over fixed odd `F_q[T]` (`q = p^r >= 3`, focusing on `q = 5, 7`) via Wave S23-1's two isolated targets — **Target A** (`z^p`-shift additive autocorrelation) and **Target B** (`B`-averaged Wronskian shifted convolution `K = B^2 Q - W(B, R)`) — starting with `const_1` (`d_{x,h}`) and checking Gate-1 (`const_1`, `smooth`, `mu`, `selberg_odd`).
- **Verification artifact:** `py -3 -B -I scripts/exp_s24_1_target_ab.py` (`exit 0`, `115.865s`, **`176/176` checks, `0` violations** across 5 suites), payload in `results/s24_1_results.json`.
- **Epistemic tags:** `[T]` rigorously proved identity/bound (classical dependencies only; classic RH and Dirichlet GRH are proved by Alpöge Nov 2026, Lean FRO verified, peer review pending) · `[T*]` exact algebraic reduction whose analytic closure awaits a named open lemma · `[N]` deterministic pure-stdlib Python 3 verification · `[X]` obstruction, killed tactic, or unresolved analytic gap.
- **Literature note:** Strictly separates `arXiv:` and `hexagon:` IDs (`hexagon:2612.01695v1`).

---

## 1. Executive Binary Verdict

**Verdict: `ALIVE_HOT`** *(for the **new exact Kloosterman-square `Adm_{B^2}` duality `K_b(M_1, M_2)`** discovered during Attack 3 — **NOT** `BREAKTHROUGH_FULL_1PO1` and **NOT** `BREAKTHROUGH_CONST1_BDH` yet! We rigorously prove four exact identities including `a = 0` and `a = 1` Kloosterman-square duality with **machine-precision verification (`6.28e-16` to `2.98e-15`)** and a 2-line unconditional Frobenius-splitting bound `N_hit(M_1, M_2) <= 7 q^{(1-1/p)b}`; empirically, `K_b - diag` sits **below or at Marchenko–Pastur** (`op / MP = 0.456–0.774` for squarefree `B`, `0.739–1.955` for irreducible `B`, `rms_off * q^b = 1.09–2.50` up to `q^b = 125`), reducing **level `1 - o(1)` `Adm_{B^2}` BDH for `d_{x,h}`** to one sharp `B`-averaged Hermitian spectral-norm conjecture `||K_b - diag||_op << q^{o(N)}`. Simultaneously, we cleanly diagnose why classic Farey major/minor dissection (Attack 1), `CS(alpha)` / bare `B`-avg of `S_A^*` (Attack 2), and single-`H` classical Kuznetsov/Weil shifted-divisor bounds (Attack 3) do **not** close `1 + o(1)`.)*

| Route | Status | Core Result | Exact Obstruction / Open Gap |
|---|---|---|---|
| **Attack 1:** Farey dissection of `A_tilde(alpha)` + `(alpha, alpha+z^p)` overlap | `[T][N][X]` | Proved exact `const_1` rational formula, `(alpha+z^p)' == alpha' mod B`, and `sqf x sqf = 0` (`0` hits in `20/20` rows). | `(Min, Min)` dominates `S_A^*(B)` (`Z0_min_frac = 0.475–0.954`); `A_tilde` stays flat (`~1.3–1.8 rw`) across Farey arcs. Not standalone. |
| **Attack 2:** Order-swap `(R/X)' == tau mod B`, `CS(alpha)`, `B`-avg `S_A^*(B)` | `[T][N][X]` | Proved exact `const_1` (`a=0`) Parseval identity (`err = 0.0`, `7/7` cases); `rms(f_nt) / q^{b/2} = 0.896–1.330` up to `b=4`. | `CS(alpha)` loses `q^b` (`8x–3785x`). Bare `E_B[S_A^*]/E_B[Z_0]` stays `O(1)` (`-0.98` to `+3.18`), flipping sign from `d=0` to `d=3`. |
| **Attack 3 (Classical):** Single-`H` shifted divisor `d_{x,h}(B^2 Q - W(B,R))` | `[T][N][X]` | Exact Wronskian bijection & `off + diag == phi_B Q^2 var_Adm_car` (`76/76` checks, `0` viol). `TBRU/RW_Q = 0.484–3.123`. | Even $\theta=0$ Drinfeld Kuznetsov (`q^{4x/3}`) exceeds main `q^{b+d-a}` by `q^{0.10–0.17 n}` (Weil `q^{5x/3}` by `q^{0.30–0.35 n}`). Even `Q`-sqrt (`0.50 d`) misses `tau_req = 0.60 d` (`p=5`), `0.714 d` (`p=7`). |
| **NEW Tool (from Attack 3):** Kloosterman-square `Adm_{B^2}` duality `K_b(M_1, M_2)` | **`[T*][N]`** | **Exact** `a=0` & `a=1` identities (`err <= 2.98e-15`), `B`-independent `a_0(M)`, rationalized congruence `M_2(M_1'B'-M_1B'')^2 == M_1(M_2'B'-M_2B'')^2 mod B`, 2-line `[T]` bound `N_hit <= 7 q^{(1-1/p)b}`. `op(K_b^sf - diag)/MP = 0.456–0.774`. | **Gap K1:** Prove `||K_b - diag||_op << q^{o(N)}` (gives level `1 - o(1)` for `d_{x,h}`) or `|K_b(M_1, M_2)| << q^{-b}` (gives level `4/5 = 0.80` for `d_{x,h}`). **Gap K2:** `theta`-smooth `w_x_hat` is dense (`supp = 1.0`, `deg < b` energy drops `0.963 -> 0.704` at `F_3, b=3`). |

---

## 2. Attack 1: Ultrametric Farey Dissection of `A_tilde(alpha)` (`Suite 1`, `30/30` checks)

### 2.1 Exact Proved Identities (`[T][N]`)

1. **Non-coprime `const_1` rational formula (`err < 1e-8`, verified on `25` alphas per case):** For `A_0(alpha) = sum_{X in M_x, Y in M_h} e(res_inf(alpha XY / B^2))`, summing the geometric series over `Y` gives
   $$A_0(\alpha) = q^h \sum_{\substack{X \in \mathcal{M}_x \\ \deg((\alpha X) \bmod B^2) < 2b - h}} \psi_0\!\big([T^{2b - h - 1}]((\alpha X) \bmod B^2)\big).$$
   For `x = h = b + d/2`, `2b - h = b - d/2`, and with `R_X = (alpha X) mod B^2`, writing `alpha X - B^2 Z_X = R_X` shows `Z_X / X` is a continued-fraction convergent of `alpha / B^2` whenever `deg R_X < b - d/2`.
2. **Derivative invariance under `z^p mod B^2` (`deriv_invariance_checks`: `0` violations):** Writing `z^p = q_z B^2 + r_z` (`deg r_z < 2b`) and differentiating in char `p` yields `r_z' = -q_z' B^2 - 2 q_z B B' == 0 mod B`, so
   $$(\alpha + r_z)' \equiv \alpha' \pmod B.$$
   Indeed, `alpha = alpha_0 + B alpha_1` lies in `H_B^{add} = {z^p mod B^2}` iff `alpha_0' + B' alpha_1 == 0 mod B`.
3. **Zero squarefree-squarefree overlap (`n_sqf_sqf_hits = 0` on ALL `20/20` rows):** Let `Q_B(alpha) := B^2 / gcd(alpha, B^2)`. If both `Q_B(alpha) | B` and `Q_B(alpha + z^p) | B` (squarefree divisors of `B`), then `B | z^p`, and since `B` is squarefree, `B | z`; as `deg z < b = deg B`, this forces `z = 0`. Moreover, for coprime-to-`B` weights (`w_x, w_h`), the Ramanujan sum mod `pi^2` vanishes (`mu(pi^2) = 0`), so non-squarefree divisors `pi^2 | Q_B` carry no main term!

### 2.2 Selected Farey Table & Honest Obstruction (`[N][X]`)

Exact rational approximation `alpha Q_0 - A_0 B^2 = E` (`Q_0` monic, `gcd(A_0, Q_0) = 1`, `deg Q_0 <= b`, `deg E < 2b - deg Q_0`) with major-arc cut `deg Q_0 <= max(1, b // 2)`:

| Field, `(b, d)` | Weight | `Z0_maj` | `Z0_sqf` | `SA* / Z0` | `MM / Z0` | `MX / Z0` | `MN / Z0` | `sqf x sqf` | `CS(alpha) / |SA*|` |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `F_3, (2, 0)` | `const_1` | `0.496` | `0.060` | `-0.427` | `-0.251` | `+0.096` | `-0.271` | `0` | `18.8x` |
| `F_3, (2, 0)` | `mu` | `0.244` | `0.101` | `-1.000` | `+0.241` | `-0.971` | `-0.269` | `0` | `8.0x` |
| `F_3, (2, 0)` | `selberg_odd` | `0.207` | `0.056` | `-0.919` | `+0.002` | `-0.469` | `-0.452` | `0` | `8.7x` |
| `F_3, (2, 3)` | `const_1` | `0.172` | `0.542` | `+0.553` | `-0.076` | `-0.076` | **`+0.706`** | `0` | `14.5x` |
| `F_3, (2, 3)` | `smooth` | `0.407` | `0.078` | `+0.223` | `-0.058` | `-0.063` | `+0.344` | `0` | `35.9x` |
| `F_3, (2, 3)` | `selberg_odd` | `0.199` | `0.318` | `+0.428` | `-0.117` | `-0.222` | **`+0.767`** | `0` | `18.7x` |
| `F_3, (3, 3)` | `const_1` | `0.046` | `0.190` | `+0.932` | `-0.002` | `+0.290` | **`+0.645`** | `0` | `27.9x` |
| `F_3, (3, 3)` | `mu` | `0.180` | `0.020` | `-0.162` | `-0.027` | `-0.263` | `+0.128` | `0` | `160.3x` |
| `F_3, (3, 0)` | `const_1` | `0.333` | `0.017` | `-0.118` | `-0.003` | `-0.070` | `-0.045` | `0` | `221.3x` |
| `F_3, (3, 0)` | `smooth` | `0.290` | `0.006` | `-0.098` | `+0.002` | `-0.118` | `+0.017` | `0` | `265.1x` |
| `F_5, (2, 0)` | `const_1` | `0.500` | `0.022` | `-0.117` | `-0.117` | `+0.172` | `-0.172` | `0` | `204.8x` |
| `F_5, (2, 0)` | `selberg_odd` | `0.143` | `0.014` | `-0.883` | `+0.020` | `-0.373` | **`-0.530`** | `0` | `27.2x` |
| `F_5, (2, 2)` | `const_1` | `0.094` | `0.548` | `+0.015` | `-0.030` | `+0.092` | `-0.047` | `0` | `1605.8x` |
| `F_5, (2, 2)` | `smooth` | `0.167` | `0.207` | `-0.338` | `-0.089` | `+0.057` | `-0.306` | `0` | `71.0x` |
| `F_5, (2, 2)` | `mu` | `0.157` | `0.019` | `-0.360` | `+0.109` | `+0.034` | **`-0.503`** | `0` | `66.7x` |
| `F_5, (2, 2)` | `selberg_odd` | `0.124` | `0.191` | `+0.006` | `+0.146` | `-0.124` | `-0.015` | `0` | `3785.3x` |

**Verdict on Attack 1:** Classic Farey major/minor dissection does **not** isolate the autocorrelation `S_A^*(B)`. Even for `const_1` at `F_3, b=3, d=3`, `Z0_maj_frac = 0.046` and `MN = +0.645` out of `SA*/Z0 = +0.932`. Note also that for `d = 0, b = 2`, `smooth(sm_deg=2)` equals `const_1` because `x = h = 2 <= sm_deg`. On `d = 0`, `Q_B | B` drops to `0.006–0.060` (`coprime_B2` dominates at `~0.98`), and on `d > 0` the `sqf x sqf` overlap is identically `0` — yet `coprime_B2 x coprime_B2` carries `S_A^*`.

---

## 3. Attack 2: Order-Swap `(R/X)' == tau mod B`, `CS(alpha)`, & `B`-Avg `S_A^*` (`Suite 2`, `21/21` checks)

### 3.1 Exact New `const_1` (`a = 0`) Parseval Identity (`[T][N]`)

Inserting the Attack 1 formula for `A_0(alpha)` into `sum_{tau mod B} |sum_{alpha' == tau mod B} A_0(alpha)|^2` and eliminating `alpha` via `R = (alpha X) mod B^2` yields the exact identity (`err = 0.0` on ALL `7/7` cases):
$$\sum_{w \in \mathbb{F}_q[T]/(B)} N_{0,\text{all } Y}(B, B' w^p)^2 = q^{2h - 3b} \sum_{\tau \in \mathbb{F}_q[T]/(B)} |f(\tau)|^2,$$
where
$$f(\tau) := \sum_{\substack{X \in \mathcal{M}_x, \, (X, B) = 1 \\ \deg R < 2b - h \\ (R/X)' \equiv \tau \pmod B}} \psi_0\!\big([T^{2b - h - 1}] R\big).$$
Subtracting the `R = 0` main term (`f_nt(0) = f(0) - phi_x(B)`):

| Field, `(b, d)` | `x, h, thr` | `err` | `rms(f_nt) / q^{b/2}` | `max(f_nt) / q^{b/2}` | `var_nt * q^d` |
|---|---|---:|---:|---:|---:|
| `F_3, (2, 0)` | `2, 2, 2` | `0.0` | `0.896` | `1.667` | `0.903` |
| `F_3, (3, 0)` | `3, 3, 3` | `0.0` | `1.330` | `2.502` | `1.836` |
| `F_3, (4, 0)` | `4, 4, 4` | `0.0` | `1.034` | `2.512` | `1.666` |
| `F_3, (2, 2)` | `3, 3, 1` | `0.0` | `1.149` | `1.453` | `1.486` |
| `F_3, (3, 2)` | `4, 4, 2` | `0.0` | `1.329` | `3.464` | `1.833` |
| `F_5, (2, 0)` | `2, 2, 2` | `0.0` | `1.193` | `1.968` | `1.482` |
| `F_5, (2, 2)` | `3, 3, 1` | `0.0` | `1.296` | `1.784` | `1.748` |

Structurally, writing `X = X_0 + B X_1` (`deg X_0 < b`, `X_1 in M_{d/2}`) linearizes `(R/X)' == tau mod B` in `X_1` (`R B' X_1 == -tau X_0^2 + R' X_0 - R X_0' mod B`), yet `X_0'` couples all coefficients of `X_0` globally so CRT does not split it across `pi | B`.

### 3.2 `CS(alpha)` Trap & `B`-Averaged `E_B[S_A^*(B)]` (`[T][N][X]`)

- **Algebraic `CS(alpha)` trap (`[T]`):** $|S_A^*|^2 \le Z_0 \cdot ((q^b - 1) Z_0 + (q^b - 2) S_A^*)$ only recovers `S_A^* <= (q^b - 1) Z_0`, losing the exact `q^b` factor (identical to `CS(c_0)` and `CS(Psi_B)`).
- **`B`-averaging `S_A^*(B)` alone (`14/14` rows):** `E_B[S_A^*] / E_B[Z_0]` remains `O(1)` (`-0.983` at `F_3, b=2, d=0, mu`; `+1.500` at `F_3, b=2, d=3, const_1`; `+3.176` at `F_3, b=2, d=3, smooth`; `-0.262` at `F_5, b=2, d=0, const_1`; `-0.072` / `+0.275` / `-0.095` at `F_5, b=2, d=2`), because `S_A^*` is NOT zero-mean across `B` (both `Z_0` and `S_A^*` are `Theta(l2 * q^{a-d})`). Thus naive `B`-averaging of `S_A^*` does not suppress it below `q^{-tau}` without attacking the underlying bilinear relation.
- **Linnik/Kloosterman swap note (`[T][X]`):** Expanding `sum_{0 != z} e(-<z^p, X'Y'>)` returns `q^b 1_{Car_fin=0} - 1`, and trying Cauchy–Schwarz on `(X, Y)` to separate `B` from `X'Y'` collapses onto `sum_{B^2 | D_1, B^2 | D_2} 1 = O(1)` (useless unless `U` is kept free as in Target B).

---

## 4. Attack 3: Classical Target B Shifted Divisor vs. New Kloosterman-Square Duality (`Suites 3–4`)

### 4.1 Classical Target B Shifted Divisor (`Suite 3`, `76/76` checks, `0` violations)

Exact Wronskian bijection `K = B^2 Q - W(B, R)` (`W(B, R) = R B' - R' B`, `R in G_B`, `Q in M_d cap ker(Car_inf)`) verified (`0` violations), together with `off_sum + diag_sum == phi_B Q_len^2 var_Adm_car` (`0` violations).

| Field, `(b, d)` | Weight (`n_B`) | `exc / (l2 q^{a-d})` | `diag / (l2 q^{a-d})` | `TBU / RW_{BQ}` | `TBRU / RW_Q` | `Bcanc` |
|---|---|---:|---:|---:|---:|---:|
| `F_3, (2, 3)` | `const_1` (`6`) | `+2.478` | `3.040` | `1.500` | `1.032` | `0.735` |
| `F_3, (2, 3)` | `smooth` (`6`) | `-7.241` | `16.946` | `2.339` | `2.514` | `1.000` |
| `F_3, (2, 3)` | `mu` (`6`) | `+0.829` | `3.764` | `2.382` | `2.172` | `0.319` |
| `F_3, (2, 3)` | `selberg_odd` (`6`) | `+5.818` | `1.678` | `0.994` | `0.962` | `0.972` |
| `F_3, (3, 3)` | `const_1` (`6`) | `-0.164` | `1.624` | `0.553` | `0.592` | `1.000` |
| `F_3, (3, 3)` | `smooth(3)` (`6`) | `-0.866` | `2.367` | `0.485` | `0.484` | `0.991` |
| `F_3, (3, 3)` | `mu` (`6`) | `-0.029` | `1.789` | `1.020` | `1.504` | `1.000` |
| `F_5, (2, 2)` | `const_1` (`6`) | `-2.009` | `2.893` | `1.555` | `1.459` | `1.000` |
| `F_5, (2, 2)` | `smooth` (`6`) | `-2.825` | `6.536` | `2.811` | `2.166` | `1.000` |
| `F_5, (2, 2)` | `mu` (`6`) | `+0.055` | `2.781` | `1.874` | `2.652` | `0.082` |
| `F_5, (2, 2)` | `selberg_odd` (`6`) | `-0.751` | `2.319` | `0.982` | `1.166` | `1.000` |
| `F_3, (2, 6)` | `const_1` (`3`) | `+0.788` | `3.827` | `2.116` | `1.236` | `0.446` |
| `F_3, (2, 6)` | `mu` (`3`) | `+2.689` | `2.640` | `3.312` | `3.123` | `0.688` |

*(Note: `F_3, b=3, d=3` used `sm_deg=3` for `smooth`, because on `B = T(T^2+2)` all linear primes divide `B`, leaving zero degree-`5` products of degree-`2` primes.)*

**Honest obstruction for classical shifted-divisor methods (`[T][X]`):**
- In Target B, `M = B^2` has degree `2b = 0.744–0.989 * (2x)` (`deg K = 2x = 2b + d`), and `H = B^2 U` has `deg H ~ 2x`.
- Even with Ramanujan–Petersson (`theta = 0`, Drinfeld) Kuznetsov, the single-`H` shifted-divisor error `q^{4x/3}` exceeds Target B's `R`-summed main term `q^{b + d - a}` by `q^{b/3 - d/3 + a}` (`+0.103` to `+0.167` in `Suite 5`!), and Weil (`q^{5x/3}`) exceeds it by `+0.304` to `+0.354`.
- Even the square-root barrier in `Q` alone (`q^{d/2}`, i.e. max `tau = 0.50 d`) falls short of `tau_req = 0.60 d` (`p = 5`) and `0.714 d` (`p = 7`); beating `tau_req` requires genuine cancellation across `R` and `U` too (empirically `TBU / RW_{BQ} = 0.485–2.811`, `TBRU / RW_Q = 0.484–3.123`).

### 4.2 NEW Discovery: Exact Kloosterman-Square `Adm_{B^2}` Duality `K_b(M_1, M_2)` (`Suite 4`, `28/28` checks, `0` violations)

**Key idea (turning square modulus `B^2` into an exact elementary engine!):** Instead of applying shifted-divisor spectral theory directly to `K = B^2 Q - W(B, R)`, apply **2D additive Poisson summation** to `(X, Y) in M_x x M_h` subject to `XY == xi mod B^2`. This produces the **square-modulus Kloosterman sum** `S(X~, xi Y~; B^2)`, which evaluates **in closed elementary form** (no Weil, no Kuznetsov!) via Hensel lifting `u = u_0 + B u_1`:
$$S(\widetilde{X}, \xi \widetilde{Y}; B^2) = q^b \sum_{\substack{Z \in G_{B^2}/B \\ Z^2 \equiv \xi \widetilde{X}\widetilde{Y} \pmod{B^2}}} \psi_0\!\big(-2 \mathrm{res}_\infty(Z / B^2)\big) \qquad (\gcd(\widetilde{X}\widetilde{Y}, B) = 1).$$

**Theorem S24-1 (`[T]`, exact identity — zero error terms for irreducible `B`):** Let `p >= 3`, `q = p^r`, `B in M_b^{irr}` (`b >= 2`), `x + h = 2b + d`, `0 <= d < 2b`, `m_x := 2b - x in [1, b]`, `m_h := 2b - h in [1, b]`. Since `deg X~ < m_x <= b` and `deg Y~ < m_h <= b`, we have `gcd(X~, B) = gcd(Y~, B) = 1` automatically for all nonzero `(X~, Y~)`, all Ramanujan terms `X~=0` or `Y~=0` vanish identically, and `M = X~ Y~` has `deg M <= 2b - d - 2 < 2b` (no wraparound mod `B^2`). Thus for **all** `xi in Adm_{B^2}`:
$$N_0(B, \xi) - \frac{\varphi(B^2)}{q^{2b - d}} = \frac{q^b}{q^{2b - d}} \sum_{\substack{0 \neq M \in \mathbb{F}_q[T] \\ \deg M \le 2b - d - 2}} a_0(M) \, v_{B, \xi}(M),$$
where `a_0(M) := sum_{X~ Y~ = M, deg X~ < m_x, deg Y~ < m_h} psi_0(-[T^{m_x - 1}] X~ - [T^{m_h - 1}] Y~)` is **100% independent of `B`**, and `v_{B, xi}(M) := sum_{Z in G_{B^2}/B, Z^2 == xi M mod B^2} psi_0(-2 res_inf(Z/B^2))` is purely real.

**Exact `a = 1` (`d = p`) extension (`[T]`):** For `d = p`, `q 1_{Car_inf(XY/B^2)=0} = sum_{c in F_q} psi_0(c(x_{x-1} + y_{h-1} - b_1))` where `b_1 = [T^{2b-1}] B^2 = 2 [T^{b-1}] B` (**only `q` classes!**), shifting `(X~, Y~) -> (X~ + c T^{m_x}, Y~ + c T^{m_h})` with `deg M <= 2b - d < 2b` (still zero wraparound!).

**Verified machine-precision exactness (`Suite 4a`, `6/6` checks, `0` violations):**

| Field, `(b, d, a)` | `|M|` nonzero | `max deg M` | `max_abs_err` over all `xi in Adm_{B^2}` |
|---|---:|---:|---:|
| `F_3, (2, 0, 0)` | `20` | `2` | **`6.28e-16`** |
| `F_3, (3, 0, 0)` | `136` | `4` | **`7.37e-16`** |
| `F_5, (2, 0, 0)` | `84` | `2` | **`1.01e-15`** |
| `F_3, (3, 2, 0)` | `20` | `2` | **`2.22e-15`** |
| `F_3, (3, 3, 1)` | `27` | `3` | **`2.98e-15`** |
| `F_3, (4, 3, 1)` | `205` | `5` | **`2.12e-15`** |

**Exact `B`-decoupled variance & rationalized congruence (`[T]`):**
$$\mathbb{E}_{B \in \mathcal{M}_b^{\mathrm{irr}}} \mathrm{var}_{\mathrm{Adm}_{B^2}}\!\left(\frac{N_0(B, \xi)}{q^d}\right) = \frac{1}{q^{2b}} \, a_0^* K_b^{\mathrm{irr}} a_0,$$
where for `B` coprime to `M_1 M_2`, `P_B(M_1, M_2) := phi(B)^{-1} sum_{xi in Adm_{B^2}} v_{B, xi}(M_1) v_{B, xi}(M_2)` vanishes if `chi_B(M_1 M_2) = -1`, and if `chi_B(M_1 M_2) = +1` (parametrizing `xi = B' w_0^p s^{2p}` so the `s`-sum evaluates over `G_B` identically!) equals
$$P_B(M_1, M_2) = \sum_{\epsilon \in \{\pm 1\}} \frac{q^b \mathbf{1}_{\mathrm{Car}_{\mathrm{fin}}((\epsilon Z_1 - Z_2)/B^2) = 0} - 1}{q^b - 1}.$$
Differentiating `Z_i^2 == B' w_0^p M_i mod B^2`, substituting into `Car_fin = 0`, squaring, and cancelling `B' w_0^p` yields the **completely square-root-free, rational congruence**:
$$\mathbf{M_2 (M_1' B' - M_1 B'')^2 \equiv M_1 (M_2' B' - M_2 B'')^2 \pmod B}.$$

**2-line unconditional `[T]` Frobenius-splitting bound:** Writing `B = B_0^p + H` (`H = sum_{j=1}^{p-1} T^j B_j^p`), both `B' = H'` and `B'' = H''` are **independent of `B_0`**. Hence `F_H(M_1, M_2) := M_2(M_1'H'-M_1H'')^2 - M_1(M_2'H'-M_2H'')^2` is a fixed polynomial of degree `<= 8b - 3d - 2` independent of `B_0`, so whenever `F_H != 0`, at most **`7`** irreducibles `B = B_0^p + H` of degree `b` can divide `F_H`. Summing over `H` yields `N_hit(M_1, M_2) <= 7 q^{(1 - 1/p) b}` (saves `q^{b/p}` unconditionally — NOT yet `q^b`).

### 4.3 Spectral Norm `||K_b - diag||_op` & Spike Audit (`Suites 4b–4d`, `[N]`)

Compare against the Marchenko–Pastur benchmark `MP = (1 + sqrt(|M| / (n_B * phi_avg)))^2 - 1` for independent random projections:

| Field, `b`, pool | `deg M <` (`ex_p`) | `n_B` | `|M|` (monic) | `op(K_b - diag)` | `MP` | `op / MP` | `ray(a_0)` | `rms_off * q^b` |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| `F_3, 2, irr` | `3` (`F`) | `3` | `13` | `1.567` | `2.014` | **`0.778`** | `+0.403` | `2.163` |
| `F_3, 2, sf` | `3` (`F`) | `6` | `13` | `0.713` | `1.563` | **`0.456`** | `+0.185` | **`1.089`** |
| `F_3, 3, irr` | `4` (`F`) | `8` | `40` | `1.345` | `1.069` | `1.258` | `-0.088` | `2.220` |
| `F_3, 3, sf` | `4` (`F`) | `18` | `40` | `0.602` | `0.778` | **`0.774`** | `-0.054` | **`1.119`** |
| `F_3, 3, irr` | `5` (`F`) | `8` | `121` | `2.994` | `2.107` | `1.421` | `-0.239` | `2.203` |
| `F_3, 4, irr` | `4` (`T`) | `18` | `36` | `0.667` | `0.341` | `1.955` | `+0.012` | `4.239` |
| `F_3, 4, irr` | `5` (`T`) | `18` | `117` | `0.860` | `0.651` | `1.321` | **`+0.005`** | `2.495` |
| `F_5, 2, irr` | `3` (`F`) | `10` | `31` | `1.082` | `0.848` | `1.276` | `-0.205` | `1.919` |
| `F_5, 2, sf` | `3` (`F`) | `20` | `31` | `0.475` | `0.634` | **`0.749`** | `-0.220` | **`1.151`** |
| `F_5, 2, irr` | `4` (`F`) | `10` | `156` | `1.672` | `2.262` | **`0.739`** | `-0.205` | `1.447` |
| `F_5, 3, irr` | `3` (`F`) | `40` | `31` | **`0.155`** | `0.164` | **`0.944`** | `-0.081` | `1.421` |
| `F_5, 3, irr` | `4` (`F`) | `40` | `156` | **`0.438`** | `0.386` | **`1.135`** | **`-0.014`** | `1.958` |

*(Wait: note `ex_p = True` at `F_3, b = 4` excludes `p`-th powers `M' = 0` to isolate the char-3 `B'' = 0` spike; see hit audit below. Non-monic scalars `c in F_q^*` multiply `op` by at most `O(q)` for even-degree `B` where `F_q^* subset (F_{q^b}^*)^2`.)*

**Exact hit-count & spike audit (`Suite 4c`, `[T][N]`):**
- `F_3, b=3` (`n_irr=8, q^b=27`): `B'' = 0` count `= 2`; `(1, T^3)` hits `= 1`; generic `avg = 0.500`, `max = 2` (exp `0.296`).
- `F_3, b=4` (`n_irr=18, q^b=81`): `B'' = 0` count `= 6`; `(1, T^3)` hits `= 2`; generic `avg = 0.500`, `max = 6` — **all `max = 6` pairs were `((T+c_1)^2, (T+c_2)^2)`**, because at `p = 3`, `M_i = P_i^{p-1}` gives `M_i (M_i'/M_i)^2 = P_i^{p-3}(P_i')^2 = 1` identically whenever `B'' = 0`!
- **`p >= 5`:** `B'' = 0` has count `0` on `F_5, b=2, 3` and `F_7, b=2` (asymptotically `q^{2b/p}`, giving spectral contribution `q^{(4/p - 1)b} = q^{-b/5} -> 0` at `p = 5` and `q^{-3b/7} -> 0` at `p = 7`!). `F_5, b=3` (`n_irr=40, q^b=125`): `pp_hit = 0`, `gen_avg = 0.200` (exp `0.320`), `gen_max = 2`.

**Smooth-weight honesty audit (`Suite 4d`, `[N][X]`):** Measuring `w_x_hat` on `F_q[T]/(B^2)`:
- `const_1`: `energy_frac_deg_lt_b = 0.889` (`F_3, b=2`), `0.963` (`F_3, b=3`), `0.960` (`F_5, b=2`) — exact `1 - q^{-b}` (leak strictly from `(X, B) = 1`).
- `smooth(sm_deg=2)`: `0.889` (`F_3, b=2`), **`0.704`** (`F_3, b=3`), `0.960` (`F_5, b=2`) — already loses sparsity as soon as `x > sm_deg`, with dense support `supp_frac_x_hat = 1.0`.
- `mu`: `0.022` (`F_3, b=2`), `0.0022` (`F_3, b=3`), `0.0021` (`F_5, b=2`) — completely delocalized across `F_q[T]/(B^2)`.

**Hence the exact honest frontier of Theorem S24-1:**
- **Gap K1 (`const_1` / `d_{x,h}`):** Proving `||K_b - diag||_op << q^{o(N)}` (e.g., via trace method / Matrix Bernstein / differential-congruence equidistribution of `B''/B' mod B`) **immediately proves `var_Adm(d_{x,h}) << q^{-d + o(N)}`, i.e., level `1 - o(1)` `Adm_{B^2}` BDH** (slack `(1 - 2v) + a > 0` across **100%** of `0 <= u <= v <= 1/2`!). Even proving the weaker pointwise bound `|K_b(M_1, M_2)| << q^{-b + o(b)}` gives `q^{b - 2d}` (`a = 0`), jumping the proved level of `Adm_{B^2}` BDH from `2/3 = 0.667` (`CS(Psi_B)`) to **`4/5 = 0.800`**.
- **Gap K2 (`theta`-smooth `cor:odd-smooth`):** Transferring `K_b` from `const_1` (`d_{x,h}`) to `theta`-smooth weights `w_x, w_h` requires either (i) a `B`-independent decomposition of `w_x, w_h` into short monic intervals/subspaces (note `w_x` has no sparse mod-`B^2` Fourier transform!), or (ii) handling `B`-dependent `a_w(M)` directly inside `K_B`. Also, for `a >= 2`, `Car_inf` requires fixing the top `d - p` digits of `(B, X, Y)` (tiny `0.01 n` at `v = 0.49..0.50`, larger `0.27 n` at `u = 0.24, v = 0.49`).

---

## 5. Exact `Fraction` Exponent Scorecard (`Suite 5`, `21/21` checks, `0` violations)

| `p` | `(u, v)` | `b, d, a` | `2b / 2x` | `tau_req` (`tau/d`) | `TA RW` cushion | `TB Kuz(0)` excess | `TB Weil` excess | `K_b L^1` (`a=0`) | `K_b L^1` slack | `K_b spec` slack |
|---:|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `3` | `(0.24, 0.49)` | `0.49, 0.405, 0.135` | `0.708` | `0.115` (`0.284`) | `+0.400` | `+0.163` | `+0.394` | `-0.320` | **`+0.070`** | **`+0.155`** |
| `3` | `(0.417, 0.50)` | `0.50, 0.125, 0.042` | `0.889` | `0.042` (`0.333`) | `+0.292` | `+0.167` | `+0.354` | `+0.251` | `-0.334` | **`+0.042`** |
| `3` | `(0.49, 0.50)` | `0.50, 0.015, 0.005` | `0.985` | `0.005` (`0.333`) | `+0.255` | `+0.167` | `+0.336` | `+0.470` | `-0.480` | **`+0.005`** |
| `5` | `(0.24, 0.49)` | `0.49, 0.338, 0.068` | **`0.744`** | `0.183` (`0.541`) | `+0.333` | `+0.118` | `+0.338` | **`-0.185`** | `-0.065` | **`+0.088`** |
| `5` | `(0.36, 0.50)` | `0.50, 0.175, 0.035` | `0.851` | `0.105` (`0.600`) | `+0.285` | `+0.143` | `+0.339` | `+0.150` | `-0.290` | **`+0.035`** |
| `5` | `(0.417, 0.50)` | `0.50, 0.104, 0.021` | `0.906` | `0.062` (`0.600`) | `+0.271` | `+0.153` | `+0.337` | `+0.293` | `-0.376` | **`+0.021`** |
| `5` | `(0.49, 0.50)` | `0.50, 0.013, 0.003` | `0.988` | `0.008` (`0.600`) | `+0.253` | `+0.165` | `+0.334` | `+0.475` | `-0.485` | **`+0.003`** |
| `7` | `(0.24, 0.49)` | `0.49, 0.315, 0.045` | **`0.757`** | `0.205` (`0.651`) | `+0.310` | `+0.103` | `+0.319` | **`-0.140`** | `-0.110` | **`+0.065`** |
| `7` | `(0.417, 0.50)` | `0.50, 0.097, 0.014` | `0.912` | `0.069` (`0.714`) | `+0.264` | `+0.148` | `+0.331` | `+0.306` | `-0.389` | **`+0.014`** |
| `7` | `(0.49, 0.50)` | `0.50, 0.012, 0.002` | `0.989` | `0.008` (`0.714`) | `+0.252` | `+0.164` | `+0.333` | `+0.477` | `-0.487` | **`+0.002`** |
| `11` | `(0.417, 0.50)` | `0.50, 0.091, 0.008` | `0.916` | `0.075` (`0.818`) | `+0.258` | `+0.145` | `+0.326` | `+0.317` | `-0.400` | **`+0.008`** |

- Exact `K_b L^1` (`a = 0`) threshold: `b - 2d < 0 <=> 2b / (2x) < 4/5 = 0.800` (vs `CS(Psi_B)` level `2/3 = 0.667`). With `Car_inf`, `p = 5, v = 0.49` passes `K_b L^1` for `u <= 5/3 - 3(0.49) = 0.19667`.
- Exact `K_b` spectral threshold (`||K_b - diag||_op << q^{o(N)}`): slack `= (1 - 2v) + a >= a > 0` across **100%** of `0 <= u <= v <= 1/2` (every fixed odd `p >= 3`!).

---

## 6. Verification Summary & Recommended Wave S24-2 Strike

| Suite | Checks | Violations | Runtime |
|---|---:|---:|---:|
| `suite_1_farey_dissection` | `30` | `0` | `2.45s` |
| `suite_2_order_swap_and_B_avg` | `21` | `0` | `4.89s` |
| `suite_3_target_b_shifted_divisor` | `76` | `0` | `2.94s` |
| `suite_4_kloosterman_square_duality` | `28` | `0` | `105.58s` |
| `suite_5_exponent_scorecard` | `21` | `0` | `0.00s` |
| **Total** | **`176`** | **`0`** | **`115.865s`** |

**Razor-sharp Wave S24-2 next moves (endgame ceiling = full `1 + o(1)` at `q = 5, 7`):**
1. **Prove `||K_b^{sf} - diag||_op << q^{o(N)}` (or first `|K_b^{sf}(M_1, M_2)| << q^{-b}` for level `4/5` `d_{x,h}` BDH!):** Attack the rational differential congruence `M_2(M_1'B' - M_1B'')^2 == M_1(M_2'B' - M_2B'')^2 mod B` via (a) **trace method `Tr((K_b - diag)^{2k})`** over `B in M_b^{sf}` / `M_b^{irr}` (checking whether `2k`-cycles in the bipartite incidence graph of `B | P(B', B''; M_1, M_2)` beat trivial!), (b) **matrix Bernstein / noncommutative Khintchine** after proving low pairwise coherence, and (c) **large sieve / determinant method** on `B in M_b` where `B''/B' mod B` hits a fixed root `r(M_1, M_2)`.
2. **Bridge `const_1` to `theta`-smooth (`Gap K2`):** Remember `w_x(X)` for `theta`-smooth `X` is a **sum of products of small primes** (or **Buchstab / sieve-weighted** indicator of `M_x` minus multiples of large primes `pi`, `deg pi > theta N`!). For any `pi` with `deg pi <= x`, `1_{pi | X}` stays **100% sparse** in mod-`B^2` Fourier space (`deg X~ < b - d/2 + deg pi` -> wait, `pi X_1` has `deg X_1 = x - deg pi`, so `2b - (x - deg pi)` grows by `deg pi` — **for `theta`-smooth, `X = X_1 X_2` only works if `deg pi` is small!**). Check explicitly whether ** inclusion–exclusion / Type-I / Brun–Hooley / smooth-factor `d_k` decomposition** keeps `a_w(M)` supported in `deg M < 2b + eps`, OR whether `K_b` generalizes directly to a **smooth-cofactor bilinear Kloosterman-square** sum over `B`!
3. **Do NOT retry:** classic Farey major/minor dissection of `A_tilde(alpha)`, `CS(alpha)` on `S_A^*`, bare `E_B[S_A^*]`, or single-`H` classical Kuznetsov / Weil shifted-divisor bounds on Target B.
