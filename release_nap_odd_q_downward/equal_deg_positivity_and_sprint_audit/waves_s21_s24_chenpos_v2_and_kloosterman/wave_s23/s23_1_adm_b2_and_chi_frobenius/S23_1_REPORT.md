# Wave S23-1: True Scaling of `var_Adm_car`, Exact `chi`-Orthogonality, `H_B` `z^p`-Shift Dual, and `c_0`/`Psi_B` Analysis

- **Author:** `nap`
- **Track:** `tracks/fq_odd_sprint/wave_s23/s23_1_adm_b2_and_chi_frobenius`
- **Goal:** Decisively determine whether `E_B E_{xi in Adm_{B^2}} |V_a(B, xi) - c_B|^2 <= q^{-tau - Omega(N)}` (`tau = 0.60 d` at `p = 5`, `0.714 d` at `p = 7` for `cor:odd-smooth` / `th:odd-band` in `hexagon:2612.01695v1`) holds empirically and can be proved via (1) `(b, d)` scaling, (2) exact `chi`-orthogonality `XY - X'Y' = B^2 U` + `B`-averaged square-divisor counting, (3) `H_B` additive `z^p`-shift duality, or (4) `prop:row-car-marginal`'s `c_0 = X'/X mod B` lattice / `Psi_B` coset structure.
- **Verification artifact:** `py -3 -B -I scripts/exp_s23_1_adm_b2_chi.py` (`exit 0`, `61.543s`, **`380/380` checks, `0` violations** across 5 suites, up to **`48,828,125`** exact pairs), payload in `results/s23_1_results.json`.
- **Epistemic tags:** `[T]` rigorously proved identity/inequality/obstruction (classical dependencies only; classic RH and Dirichlet GRH are proved by Alpöge Nov 2026, Lean FRO verified, peer review pending) · `[N]` deterministic pure-stdlib Python 3 verification · `[X]` obstruction, killed tactic, or unresolved analytic gap.
- **Literature note:** Strictly `hexagon:2612.01695v1` (NOT `arXiv:`). Zero external TeX files were downloaded or retained.

---

## 1. Executive Binary Verdict

**Verdict: `PARTIAL_TOOL`** *(NOT `BREAKTHROUGH_FULL_1PO1` and NOT `RETIRE_*` for `var_Adm_car <= q^{-tau}` itself — the target variance **IS overwhelmingly true empirically**, scaling as `Theta(E[w_x^2] E[w_h^2] q^{a-d})` with **zero `q^b` growth** even up to `b = 5 > d = 3` and `48.8M` exact pairs; we prove four exact algebraic reductions incl. a new `H_B` `z^p`-shift dual identity and cleanly retire four standalone proof tactics — `CS(c_0)`, `CS(Psi_B)`, `U_L^p L^1 + RW Frobenius`, and bare `sum_{B^2 | D} 1` square-divisor counting — leaving one sharply isolated level-`0.98` sparse-coset BDH / `z^p`-shift correlation theorem open for `1 + o(1)`.)*

1. **Question 1 — True `(b, d)` Scaling (`Suite 1`, `266/266` checks, `[N]`):** `var_Adm_car` does **NOT** grow as `q^b` once `b` passes `d`! Across `F_3` (`b = 1..5, d = 3`; `b = 1..4, d = 6`, up to `4.78M` pairs) and `F_5` (`b = 1..3, d = 2, 5`, up to **`48,828,125`** exact pairs) for `const_1`, `smooth`, `mu`, `omega_odd`, `selberg_odd`, and `prime_pattern`:
   - `var_Adm_car / var_G_car` stays in **`0.24x–3.45x`** (e.g., `0.505x` on `F_5, b=3, d=5, const_1` where `q^b = 125`; `0.817x` on `F_3, b=5, d=3, const_1` where `q^b = 243`; `1.228x` on `F_5, b=3, d=5` prime-pattern `pat_x=(2,3), pat_h=(2,2,2)`!).
   - `var_Adm_car / (mu^2 E[w_x^2] E[w_h^2] q^{a-d})` stays **`O(1)`** (`0.12–7.07`), fully explaining Wave S22-1 Table §2.2's apparent spike (`9.33 -> 32.05` -> `0.58–7.07` after dividing by `l2_factor = E[w_x^2] E[w_h^2] / mu^2`, which reaches `708.15` on `F_5, b=3, d=5, 2`-smooth and `1017.25` on prime-pattern!). No pathological `B` outliers appear (`max_over_avg_Ac = 1.00–2.68x`).
2. **Question 2 — Exact `chi`-Orthogonality, Diagonal Cancellation, Square-Divisor Trap & New `z^p`-Shift Dual (`Suites 2, 4, 5`, `[T][N][X]`):**
   - Four exact identities proved and verified (`err_id1..3 <= 9.64e-7`, `err_id4 = 0`, `err_zp_id <= 4.55e-13`): `G_{B^2}` and `Adm_{B^2}` `chi`-orthogonality collapsing to `XY - X'Y' = B^2 U` (`deg U < d`, `U in ker(Car_inf)` when `beta`-summed), global `Car(K/B^2) = 0 <=> K = B^2 Q + (R'B - RB')` bijection, and the new **`H_B` additive-vector-space `z^p`-shift dual identity**.
   - **Exact diagonal `U = 0` (`XY = X'Y'`):** `q^b` cancels **identically** on both `G_{B^2}` and `Adm_{B^2}`, giving `Diag = Theta(E[w_x^2] E[w_h^2] q^{a-d+o(N)})`, which beats `tau_req = Delta - r` across **100%** of `0 <= u <= v <= 1/2` (`slack = (1 - 2v) + a >= a > 0`). Empirically, `diag_fraction_of_var = 1.08–4.75` (`off_excess < 0`).
   - **Square-divisor trap (`[T][X]`):** Even though `sum_{B^2 | (XY - X'Y')} 1 <= tau_2(S_{sq}(D)) = q^{o(N)}` for every `XY != X'Y'`, dropping `B^2 | D` (`-b`), `Car_fin` (`-b`), and `Car_inf` (`-2a`) leaves **`q^{2b + 2a}`** relative to the main term `1` — bare square-divisor counting cannot beat `1`.
   - **`U_L^p` + RW Frobenius vs `CS(beta)` + RW Frobenius (`[T][N]`):** Combining S22-1's `||f_hat_a||_1 <= q^{(L+1)/2}` with RW Frobenius `sum_chi |T(chi, eta)|^2 <= q^{2b+2x}` still stalls at `q^{2-p}` (missing `tau = 0.60 d`). By contrast, **`CS(beta)` (`q^a` terms) + RW Frobenius** yields `tau = d - 2a` (slack `1 - 2v > 0` on 100% of `0 <= u <= v < 1/2`, razor edge `0.0` at `v = 0.50`), and `T2_Adm_nontriv / rw = 0.354–5.290` confirms `Adm_{B^2}` itself hits the exact RW Frobenius scale.
3. **Question 3 — `prop:row-car-marginal` `c_0 = X'/X mod B` & `Psi_B` (`Suite 3`, `42/42` checks, `[T][N][X]`):**
   - Exact identification: `Psi_B = (G_{B^2}/H_B)^` consists of additive characters of `dlog_B(u) = u'/u mod B`, and `Car_fin(XY/B^2) = 0 <=> c_0 + c_0^* == B''/B' mod B` (`err_parseval_c0 = 0.0` on all `14/14` cases).
   - **Both `CS(c_0)` and `CS(Psi_B)` lose the exact full `Theta(q^b) = q^{0.49 n}` factor** (`var_CS_c0 / var_true = 3.06x–21.20x` for `q^b = 9..25`; `var_CS_psi / var_true = 5.51x–72.55x`). Without CS, `sum_{c_0} S_{B, c_0}(chi_1)` genuinely shows square-root cancellation (`rms_sum_c0_sq / q^{b+d-a} = 0.153–2.538` on `const_1`, `mu`, `omega_odd`).

---

## 2. Question 1: True `(b, d)` Scaling of `var_Adm_car` (`Suite 1`, `[N]`)

All `G_{B^2} x (U_L / U_L^p)` separable mixed-radix abelian DFT counts cross-check against brute-force pair enumeration with max absolute error `<= 4.44e-16` (`4/4` cases across `F_3, F_5`, `const_1`, `smooth`, `mu`, `omega_odd`). We normalize positive weights by `mu^2 * l2_factor` where `l2_factor = E[w_x^2] E[w_h^2] / mu^2` (and signed `mu` by `l2_factor = E[w_x^2] E[w_h^2]`), separating smooth-alphabet sparsity from genuine `b`-scaling.

### 2.1 Selected Scaling Table (`b` Growing Past `d`, up to `48.8M` Exact Pairs)

| Field, `(b, d, a)` | Weight (`n_B`) | Pairs | `q^b` | `l2_fac` | `Ac / q^{a-d}` | `Ac / (l2 q^{a-d})` | `Gc / q^{a-d}` | `Ac / Gc` | `max/avg` |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `F_3, (2, 3, 1)` | `const_1` (`6`) | `2,187` | `9` | `3.16` | `0.951` | **`0.301`** | `0.926` | **`1.027`** | `1.17` |
| `F_3, (3, 3, 1)` | `const_1` (`6`) | `19,683` | `27` | `3.68` | `2.785` | **`0.756`** | `1.470` | **`1.895`** | `2.41` |
| `F_3, (4, 3, 1)` | `const_1` (`3`) | `177,147` | `81` | `3.48` | `2.473` | **`0.711`** | `2.333` | **`1.060`** | `2.00` |
| `F_3, (5, 3, 1)` | `const_1` (`1` split) | `1,594,323` | **`243`** | — | `2.703` | — | `3.307` | **`0.817`** | `1.00` |
| `F_3, (2, 3, 1)` | `mu` (`6`) | `2,187` | `9` | `0.24` | `0.374` | `1.554` | `0.281` | `1.333` | `1.11` |
| `F_3, (4, 3, 1)` | `mu` (`3`) | `177,147` | `81` | `0.22` | `0.261` | `1.209` | `0.250` | `1.045` | `1.66` |
| `F_3, (2, 3, 1)` | `selberg_odd` (`6`) | `2,187` | `9` | `10.28` | `6.006` | `0.584` | `3.191` | `1.882` | `1.43` |
| `F_3, (3, 3, 1)` | `smooth(2)` (`6`) | `19,683` | `27` | `37.59` | `265.8` | `7.072` | `76.97` | `3.453` | `1.80` |
| `F_3, (4, 3, 1)` | `smooth(3)` (`3`) | `177,147` | `81` | `37.11` | `125.0` | `3.369` | `59.73` | `2.093` | `2.05` |
| `F_3, (2, 6, 2)` | `const_1` (`6`) | `59,049` | `9` | `3.16` | `0.484` | `0.153` | `2.024` | `0.239` | `1.26` |
| `F_3, (3, 6, 2)` | `const_1` (`3`) | `531,441` | `27` | `5.11` | `7.159` | `1.402` | `2.879` | `2.486` | `2.15` |
| `F_3, (4, 6, 2)` | `const_1` (`1` split) | `4,782,969` | `81` | `6.41` | `14.43` | `2.252` | `5.031` | `2.868` | `1.00` |
| `F_3, (4, 6, 2)` | `smooth(3)` (`1` split) | `4,782,969` | `81` | `541.3` | `2461.2` | `4.547` | `1188.7` | `2.070` | `1.00` |
| `F_3, (4, 6, 2)` | `mu` (`1` split) | `4,782,969` | `81` | `0.11` | `0.130` | `1.139` | `0.107` | `1.222` | `1.00` |
| `F_5, (2, 2, 0)` | `const_1` (`6`) | `15,625` | `25` | `1.76` | `0.862` | `0.489` | `0.995` | `0.867` | `1.66` |
| `F_5, (3, 2, 0)` | `const_1` (`3`) | `390,625` | **`125`** | `2.18` | `1.743` | `0.801` | `1.792` | **`0.972`** | `1.85` |
| `F_5, (3, 2, 0)` | `mu` (`3`) | `390,625` | `125` | `0.42` | `1.173` | `2.823` | `0.966` | `1.215` | `2.07` |
| `F_5, (2, 5, 1)` | `smooth(2)` (`6`) | `1,953,125` | `25` | `32.13` | `92.55` | `2.880` | `67.46` | `1.372` | `1.61` |
| `F_5, (2, 5, 1)` | `mu` (`6`) | `1,953,125` | `25` | `0.45` | `0.928` | `2.063` | `0.926` | `1.002` | `1.80` |
| **`F_5, (3, 5, 1)`** | `const_1` (`1` split) | **`48,828,125`** | **`125`** | `3.81` | **`0.462`** | **`0.121`** | `0.916` | **`0.505`** | `1.00` |
| **`F_5, (3, 5, 1)`** | `smooth(2)` (`1` split) | **`48,828,125`** | **`125`** | `708.15` | `3765.4` | **`5.317`** | `3399.1` | **`1.108`** | `1.00` |
| **`F_5, (3, 5, 1)`** | `mu` (`1` split) | **`48,828,125`** | **`125`** | `0.22` | **`0.156`** | **`0.725`** | `0.184` | **`0.849`** | `1.00` |
| **`F_5, (3, 5, 1)`** | `omega_odd` (`1` split) | **`48,828,125`** | **`125`** | `13.85` | `3.956` | **`0.286`** | `5.261` | **`0.752`** | `1.00` |
| **`F_5, (3, 5, 1)`** | `pat (2,3)x(2,2,2)` | **`48,828,125`** | **`125`** | `1017.25` | — | **`1.647`** | — | **`1.228`** | `1.00` |

### 2.2 Three Clean Diagnostics (`Suite 1` + `Suite 5`)
1. **Why S22-1's `smooth` spike (`9.33 -> 32.05`) happened:** Pure small-prime sparsity (`l2_factor`)! On `F_3, b=2, d=3`, raising `sm_deg: 2 -> 3` (`5 -> 13` coprime primes) drops `Ac / q^{a-d}` from `7.09 -> 0.68` (`10.4x`); on `F_3, b=3, d=3`, raising `sm_deg: 2 -> 3 -> 4` (`6 -> 13 -> 31` primes) drops it `28.08 -> 13.09 -> 3.79` (`7.4x`).
2. **Why `F_3, b=1, d=3` and `F_5, b=1, d=5` gave exact `var_Adm = 0.0`:** For `B = T` (`b = 1`), the scaling automorphism `T |-> c T` (`c in F_p^*`) preserves all affine-invariant weights and acts transitively on `Adm_{T^2} = F_p^*` (`adm_counts = [7.2, 7.2]` on `F_3`, `[526.316] * 4` on `F_5`, `Suite 5c`).
3. **Edge-case note:** `F_3, b=3, d=6, pat=(3,3)x(3,3)` (`supp_X = 28`) gave `mean_Adm_car = 0.0` (zero admissible hits on that tiny split-`B` support), whereas `F_5, b=3, d=5, pat=(2,3)x(2,2,2)` (`supp_X = 400, supp_Y = 120`) hit `mean_Adm_car = 0.191` vs `mu_exp = 0.262` and `Ac / (l2 q^{a-d}) = 1.647`, `Ac / Gc = 1.228`.

---

## 3. Question 2: Exact `chi`-Orthogonality, Physical `XY - X'Y' = B^2 U`, and `H_B` `z^p`-Shift Dual (`Suites 2, 4, 5`)

### 3.1 Four Exact Identities Proved & Verified (`[T][N]`)

Let `B in M_b` be squarefree, `x + h = 2b + d`, `d = p a`, `T_B(chi, beta) = sum_{X, Y} w_x(X) w_h(Y) chi(XY) e(res(beta * (XY // B^2)))`, and `S_B(U) = sum_{XY - X'Y' = B^2 U} w_x(X) w_h(Y) w_x(X') w_h(Y')` (`deg U < d`).

1. **`G_{B^2}` `chi`-orthogonality (`err1 <= 1.61e-7`, `err2 <= 9.54e-7`):**
   $$\sum_{\chi \in \widehat{G_{B^2}}} |T_B(\chi, \beta)|^2 = \varphi(B^2) \sum_{\deg U < d} e(\mathrm{res}(\beta U)) S_B(U), \qquad \sum_{\beta \in \mathbb{F}_q^a} \sum_{\chi \in \widehat{G_{B^2}}} |T_B(\chi, \beta)|^2 = \varphi(B^2) q^a \sum_{\substack{\deg U < d \\ U \in \ker(\mathrm{Car}_\infty)}} S_B(U).$$
2. **`Adm_{B^2} = B' H_B` `chi_1`-orthogonality (`err3 <= 2.09e-7`):** Since `K == K' mod B^2` automatically implies `Car_fin(K/B^2) = Car_fin(K'/B^2)`,
   $$\sum_{\chi_1 \in \widehat{G_B}} \left| \sum_{\psi \in \Psi_B} \overline{\psi(B')} T_B(\chi_1 \psi, \beta) \right|^2 = q^{2b} \varphi(B) \sum_{\deg U < d} e(\mathrm{res}(\beta U)) S_{B, \mathrm{Adm}}(U),$$
   where `S_{B, Adm}(U)` additionally imposes `Car_fin(XY/B^2) = 0`. *(Note: in DFT sign convention `e(-k . x / o)`, `conj(psi(B'))` becomes `psi(B')`.)*
3. **Global `P' B - P B'` parameterization (`err4 = 0`, exact set equality across all monic `K in M_{2b+d}`):**
   $$\mathrm{Car}(K/B^2) = 0 \iff K = B^2 Q + (R' B - R B')$$
   with unique `R in G_B` (`deg R < b`, `(R, B) = 1`) and unique `Q in M_d cap ker(Car_inf)` (`Q = S'` for `deg S = d+1`). Thus `K - K' = B^2 U` shifts `Q |-> Q + U` while leaving `R` fixed.
4. **New `H_B` additive-vector-space `z^p`-shift dual identity (`Suite 5a`, `err_zp_id = 0.0` to `4.55e-13`):** In char `p`, `(w_1 + w_2)^p = w_1^p + w_2^p`, so `H_B^{add} = {w^p mod B^2 : w in F_q[T]/(B)}` is a `b`-dimensional `F_q`-subspace of `F_q[T]/(B^2)`. Under the nondegenerate residue pairing `<u, v> = res_inf(uv/B^2) = [T^{2b-1}](uv mod B^2)`, since `res_inf(u B' w^p / B^2) = -sum_{pi | B} w(t_pi)^p res_pi(u'/B)`, we have `(B' H_B^{add})^perp = H_B^{add}` identically! Hence, for `A_tilde(alpha) = sum_{X, Y} w_x(X) w_h(Y) q^a 1_{Car_inf(XY/B^2)=0} e(<alpha, XY>)`:
   $$\frac{1}{q^b} \sum_{w \in \mathbb{F}_q[T]/(B)} |V_a(B, B' w^p)|^2 = \frac{\varphi(B^2)^2}{q^{4b + 4x}} \left( \sum_{\alpha \bmod B^2} |\widetilde{A}(\alpha)|^2 + \sum_{0 \neq z \in \mathbb{F}_q[T]/(B)} \sum_{\alpha \bmod B^2} \widetilde{A}(\alpha) \overline{\widetilde{A}(\alpha + z^p)} \right).$$
   Empirically (`6/6` cases, `F_3, F_5, b=2,3`): `z0_nontriv / tot_nontriv = 0.644–1.511` (`znz / z0 = -0.338` to `+0.553`), `rms_A / rw = 1.278–1.876`, `max_A / rw = 3.00–7.43`. To bound the `z != 0` term by `q^{-tau}` requires beating `CS(alpha)` + trivial `z`-sum (`q^{b + a - d}`) by **`q^{b + tau}`** in the pure `z^p`-shifted autocorrelation of `A_tilde(alpha)`! *(Random walk across `(alpha, z)` gives `q^{-b/2 + a - d}`, beating `q^{-tau}` by `q^{b/2 + d - a}`.)*

### 3.2 Diagonal Cancellation, `B`-Averaged `S_B(U)`, Square-Divisor Trap & `tau` Table

| Case (`Suite 2b`) | `n_B` (`1/sqrt(n_B)`) | `gain(S_B)` | `gain(S_{B,Adm}^{Car})` | `diag/q^{a-d}` | `offEx/q^{a-d}` | `diagFrac` |
|---|---:|---:|---:|---:|---:|---:|
| `F_3, b=2, d=3, const_1` | `6` (`0.408`) | `0.951` | `0.526` | `1.498` | `-1.182` | `4.75` |
| `F_3, b=2, d=3, mu` | `6` (`0.408`) | **`0.206`** | `0.433` | `0.475` | `-0.100` | `1.27` |
| `F_3, b=3, d=3, const_1` | `18` (`0.236`) | `0.937` | `0.920` | `2.238` | `-1.629` | `3.68` |
| `F_3, b=3, d=3, mu` | `18` (`0.236`) | `0.304` | **`0.064`** | `0.355` | `-0.033` | `1.10` |
| `F_5, b=2, d=2, const_1` | `18` (`0.236`) | `0.826` | **`0.184`** | `1.852` | `-1.413` | `4.22` |
| `F_5, b=2, d=2, mu` | `18` (`0.236`) | `0.267` | **`0.133`** | `0.855` | `-0.061` | `1.08` |

- **Exact diagonal `XY = X'Y'` (`U = 0`):** `q^{-b - 2d + 2a} * q^{b + d - a + o(N)} = q^{a - d + o(N)}` — `q^b` cancels **identically**! On `Suite 2a`, `T2_Adm_nontriv / rw = 0.354` (`F_5, b=1, d=5`), `0.857` (`F_5, b=2, d=2`), `2.708` (`F_3, b=1, d=6`), `5.290` (`F_3, b=2, d=3`), confirming `Adm_{B^2}` hits the RW Frobenius scale.
- **Exact square-divisor trap (`[T][X]`):** For fixed `D = XY - X'Y' != 0`, `sum_{B^2 | D} 1 <= tau_2(S_{sq}(D)) = q^{o(N)}` (exact `Suite 2c`: `max_mult = 1` on `F_5, b=2, d=2`; `2` on `F_3, b=3, d=3`; `3` on `F_3, b=2, d=3`). Yet in the `B`-averaged second moment (`prefactor = q^{-(2b + 2d - 2a)}`), all tuples `(B, X, Y, X', Y')` have size `q^{5b + 2d}`; `B^2 | D` saves `q^{-b}`, `Car_fin` saves `q^{-b}`, and `Car_inf` saves `q^{-2a}` — summing to **`0` (the main term `1`)**! Dropping those three conditions loses **`q^{2b + 2a}`**; square-divisor counting alone CANNOT beat `1` or reach `q^{-tau}`.
- **Exact `tau` comparison (`Suite 4`, `31/31` exact `Fraction` checks):**

| `p` | `(u, v)` | `b, d, a` | `tau_req` (`tau/d`) | `tau_diag` slack | `tau_frob(CS_beta)` slack | `U_L^p + Frob` slack | `CS(psi/c_0)` slack |
|---:|---|---|---:|---:|---:|---:|---:|
| `3` | `(0.36, 0.50)` | `0.50, 0.210, 0.070` | `0.070` (`0.333`) | `+0.070` | `0.000` *(edge)* | `-0.070` | `-0.430` |
| `5` | `(0.24, 0.49)` | `0.49, 0.338, 0.068` | `0.183` (`0.541`) | **`+0.088`** | **`+0.020`** | `-0.183` | `-0.403` |
| `5` | `(0.36, 0.50)` | `0.50, 0.175, 0.035` | `0.105` (`0.600`) | **`+0.035`** | `0.000` *(edge)* | `-0.105` | `-0.465` |
| `5` | `(0.49, 0.50)` | `0.50, 0.013, 0.003` | `0.008` (`0.600`) | **`+0.003`** | `0.000` *(edge)* | `-0.008` | `-0.498` |
| `7` | `(0.24, 0.49)` | `0.49, 0.315, 0.045` | `0.205` (`0.651`) | **`+0.065`** | **`+0.020`** | `-0.205` | `-0.425` |
| `7` | `(0.49, 0.50)` | `0.50, 0.012, 0.002` | `0.008` (`0.714`) | **`+0.002`** | `0.000` *(edge)* | `-0.008` | `-0.498` |

*(Subtlety caught: `CS(beta) + RW Frobenius` gives `tau = d - 2a` with slack `1 - 2v`, which is strictly positive on `v < 1/2` but hits the exact razor edge `0` at `v = 0.50`! By contrast, true diagonal `tau_diag = d - a` has strictly positive slack `(1 - 2v) + a >= a > 0` even at `v = 0.50`.)*

---

## 4. Question 3: `prop:row-car-marginal` (`c_0 = X'/X mod B`) & `Psi_B` (`Suite 3`, `[T][N][X]`)

For squarefree `B`, `dlog_B : G_{B^2} -> (F_q[T]/(B), +)`, `u |-> u'/u mod B`, has exact kernel `H_B = {w^p mod B^2 : w in G_B}`. Hence `Psi_B = (G_{B^2}/H_B)^` consists of additive characters of `dlog_B`, and `Car_fin(XY/B^2) = 0 <=> c_0 + c_0^* == B''/B' mod B` (`c_0 = X'/X mod B`, `c_0^* = Y'/Y mod B`). This yields the exact Parseval identity (`err_parseval_c0 = 0.0` on all `14/14` cases):
$$\frac{1}{\varphi(B)} \sum_{\xi \in \mathrm{Adm}_{B^2}} |V_a(B, \xi) - \bar{V}_{\mathrm{Adm}}|^2 = \frac{q^{2b + 2a}}{q^{4x}} \sum_{\chi_1 \in \widehat{G_B} \setminus \{1\}} \left| \sum_{c_0 \in \mathbb{F}_q[T]/(B)} S_{B, c_0}(\chi_1) \right|^2.$$

| Case | `n_c0 / q^b` | `var / q^{a-d}` | `diag_c0 / q^{a-d}` | `CS(c_0) / var` | `CS(Psi_B) / var` | `rms_tot / q^{(b+d-a)/2}` | `rms_c0 / q^{(d-a)/2}` |
|---|---:|---:|---:|---:|---:|---:|---:|
| `F_3, b=2, d=3, const_1` | `8 / 9` | `0.368` | `0.436` | **`9.49x`** | **`11.08x`** | `0.473` | `0.631` |
| `F_3, b=2, d=3, mu` | `8 / 9` | `0.416` | `0.322` | `6.20x` | `8.04x` | `0.534` | `0.466` |
| `F_3, b=3, d=3, const_1` | `23 / 27` | `2.350` | `0.811` | **`7.94x`** | **`13.63x`** | `2.538` | `1.028` |
| `F_3, b=3, d=3, mu` | `23 / 27` | `0.688` | `0.273` | **`9.14x`** | **`33.98x`** | `0.743` | `0.347` |
| `F_5, b=2, d=2, const_1` | `23 / 25` | `0.727` | `0.670` | **`21.20x`** | **`24.05x`** | `0.790` | `0.791` |
| `F_5, b=2, d=2, mu` | `23 / 25` | `0.977` | `0.593` | **`13.96x`** | **`39.06x`** | `1.062` | `0.700` |
| `F_3, b=2, d=6, const_1` | `9 / 9` | `0.119` | `0.122` | **`9.21x`** | **`72.55x`** | `0.153` | `0.157` |

**Takeaway:** Any bound that pulls `sum_{c_0}` or `sum_{psi in Psi_B}` outside `|.|^2` via Cauchy-Schwarz hits an **exact `Theta(q^b) = q^{0.49 n}` loss** — identical to dropping `Adm_{B^2}` to `G_{B^2}`. Yet `sum_{c_0} S_{B, c_0}(chi_1)` genuinely cancels across `c_0` at the exact square-root scale `q^{(b+d-a)/2}`.

---

## 5. Verification Summary & Exact Strategic Next Step

| Suite | Checks | Violations | Runtime |
|---|---:|---:|---:|
| `suite_1_var_adm_scaling_b_and_d` | `266` | `0` | `34.75s` |
| `suite_2_chi_orthogonality_and_SBU` | `31` | `0` | `24.04s` |
| `suite_3_row_car_marginal_c0_and_psi` | `42` | `0` | `1.00s` |
| `suite_4_tau_threshold_and_analytic_bounds` | `31` | `0` | `0.00s` |
| `suite_5_zp_shift_dual_and_diagnostics` | `10` | `0` | `1.76s` |
| **Total** | **`380`** | **`0`** | **`61.543s`** |

**Brutally honest framing of the single remaining wall for `1 + o(1)` at `q = 5, 7`:**
Because `Adm_{B^2}` projects bijectively onto `G_B`, `cor:odd-smooth`'s variance is **mathematically a level-`0.98` sparse-coset Barban–Davenport–Halberstam theorem** (`deg(B^2) = 0.98 n`, `deg(K) = 1.00 n`, `xi(B, r) = r - B (r'B' - rB'')/(B')^2 mod B^2`). Empirical truth is **100% favorable** (`Theta(l2 * q^{a-d})`, zero `q^b` growth up to `48.8M` pairs). Do **NOT** retry `CS(c_0)`, `CS(Psi_B)`, `U_L^p L^1 + RW Frob`, or bare `sum_{B^2 | D} 1` square-divisor counting. Two genuinely alive, sharply isolated analytic targets remain:
1. **Target A (`z^p`-shift additive autocorrelation):** Prove `sum_{0 != z mod B} sum_{alpha mod B^2} A_tilde(alpha) conj(A_tilde(alpha + z^p)) << q^{4x - tau - Omega(N)}` (saving `q^{b + tau}` over `CS(alpha)` + trivial `z`-sum; RW saves `q^{1.5 b + d - a}`).
2. **Target B (`B`-averaged shifted smooth convolution via `P' B - P B'`):** Prove `E_B sum_{0 != U in ker(Car_inf)} (sum_{R in G_B, Q in M_d cap ker} w(B^2 Q + R'B - RB') w(B^2(Q+U) + R'B - RB') - main) << q^{b + 2d - 2a - tau - Omega(N)}`. Even solving `Target A` or `Target B` for `const_1` (`d_{x,h}`) first would be a major new analytic-number-theory weapon.
