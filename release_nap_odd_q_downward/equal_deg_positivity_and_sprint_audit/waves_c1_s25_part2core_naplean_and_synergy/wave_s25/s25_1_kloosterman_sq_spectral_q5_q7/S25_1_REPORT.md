# Wave S25-1: Kloosterman-Square `Adm_{B^2}` Spectral Norm `||K_b - diag||_op`, Iterated Frobenius Splitting, and `Gap K2` Smooth-Weight Bridge

- **Author:** `nap`
- **Track:** `tracks/fq_odd_sprint/wave_s25/s25_1_kloosterman_sq_spectral_q5_q7`
- **Goal:** Advance from Wave S24-1's Kloosterman-square `Adm_{B^2}` duality (`K_b(M_1, M_2)`) toward full `1 + o(1)` equal-degree twin primes and binary Goldbach over fixed small odd fields `F_5[T], F_7[T]` (and `F_3[T]`) by executing three targeted attacks on `Gap K1` (trace moments / Matrix Bernstein and iterated Frobenius splitting) and `Gap K2` (bridging `const_1` to `theta`-smooth weights `w_x, w_h` under `cor:odd-smooth`, `hexagon:2612.01695v1`).
- **Verification artifact:** `py -3 -B -I scripts/exp_s25_1.py` (`exit 0`, dual-run SHA-256 identical: `706AAE6DF2114F3CFB88B6A0D9BE6EF7210254C532F0C9CE45DDAF8AB2289ADA`, **`132/132` checks, `0` violations** across 3 suites, ~`102.6s`/run), payload in `results/s25_1_results.json`.
- **Epistemic tags:** `[T]` rigorously proved identity/bound/disproof (classical dependencies only; classic RH and Dirichlet GRH over `Z` are established by Alpöge, Nov 2026, Lean FRO verified, journal peer review pending) · `[T*]` exact algebraic reduction whose analytic closure awaits a named open lemma · `[N]` deterministic pure-stdlib Python 3 verification · `[X]` obstruction, disproof, or unresolved gap.
- **Literature hygiene:** Strictly separates `arXiv:`, `zenodo:`, and `hexagon:` identifiers (`hexagon:2612.01695v1`). Read-only upstream Lean directories untouched.

---

## 1. Executive Binary Verdict

**Verdict: `ALIVE_TOOL`** *(Four exact new algebraic theorems/identities verified to `<= 1.58e-14`, including the multiplicative CRT closed form of `P_B(M_1, M_2)` for all squarefree `B`, the rational-fraction Type-I kernel `K_b^{rat}`, the `B', B'', chi_B`-free 1D-Poisson congruence operator `L_b(tau_1, tau_2)` for arbitrary `w_x` paired with `Y = const_1`, and an unconditional `Omega(q^{2b/p}/b)` disproof of uniform `|K_b(M_1, M_2)| << q^{-b}` at all odd `p >= 3` — while honestly finding that neither trace moments / Matrix Bernstein, nor iterated Frobenius splitting, nor `Gap K2` smooth-weight bridges close `1 + o(1)` yet!)*

| Attack | Status | New Exact `[T]` / `[T*]` Results | Exact `[X]` Obstruction / Verdict |
|---|---|---|---|
| **Attack 1 (`Gap K1`):** Trace moments `Tr((K_b - diag)^{2k})` (`k=1..4`) & Matrix Bernstein | `[T][N][X]` | Proved exact closed form `P_B(M_1, M_2) = prod_{pi | B} P_{pi; B}(M_1, M_2)` via shifted log-deriv hash `u_{pi; B}(M) = M(M'/M - B''/B')^2 mod pi` (`err <= 8.88e-16` on all `10/10` irr + composite sqf `B`). Exact 4-cycle `B`-partition decomposition (`T_1111..T_1234`) and `M`-backtrack audit (`65%–99%` of `Tr(A^4)`). Proved `B''=0` clique spikes: `C_p = {W^p}` (`>= Omega(q^{(4/p-1)b}/b)`, blows up at `p=3`!) and `C_sq = {(T+W^p)^2}` (`>= Omega(q^{(3/p-1)b}/b)`). | **Two sharp obstructions:** (i) At `p=3`, `b equiv 0,1 (mod 3)`, `B''=0` causes `m8/MP = 742.8` (`ex_p=True`) and unbounded `q^{+b/3}/b` (`ex_p=False`). (ii) For `p >= 5`, Bernstein parameters `(R, sigma)` are benign (`bern = 0.244–1.794` at `F_5 b=3`), and `op/MP <= 1.28` (`0.869` at `F_7 b=2 deg<4`), **but** deterministic replacement for independence is missing: `T_1234` (`27.2%` at `F_5 b=3 irr`) and `T_1123` (`24.5%`) remain macroscopic, so fixed-`k` trace needs signed `2k`-fold correlation cancellation of `u_B(M)`. |
| **Attack 2 (`Gap K1`):** Iterated Frobenius splitting `B = sum_{j=0}^{p-1} T^j B_j^p` | `[T][N][X]` | Exact characterization of `F_H(M_1, M_2) = 0`: `M_1 = g U^2, M_2 = g V^2` and `H' = g(U -+ V)^2 W^p`. **Unconditional disproof** of uniform `|K_b(M_1, M_2)| << q^{-b}`: for ALL odd `p >= 3` and `b equiv 0,1 (mod p)`, `N_hit(T^2, (T+1)^2) >= #{B = B_0^p + T B_1^p irr} = Omega(q^{2b/p}/b)` (`120x q^{-b}` at `F_5, b=6`; `672x q^{-b}` at `F_7, b=8`!). Verified exact `p=3` `3x3` Cartier determinant criterion `det M_K(T) = 0` (`100%` hit coverage on `b=3,4`). Diagnosed `F_5 b=3 sf` `(1, T^2)` star as exact ODE `2B' - (T +- 1)B'' = 0` (`6` hits) and `F_7 b=2` `max=4` as finite-degree artifact (`max=1` at `b=3`). | **Uniform `|K_b(M_1, M_2)| << q^{-b}` is FALSE** at all odd `p >= 3` (`Omega(q^{2b/p}/b)` lower bound from `F_H = 0`; `theta = 2/p >= 0.40` at `p=5`, `0.286` at `p=7`, `0.667` at `p=3` — **cannot** hit `q^{o(b)}`). On generic `F_H != 0`, iterated 2-var splitting `B_0^p + T B_1^p + H_tilde` yields a quadratic `Q(B_1^p) = B K` equivalent to two simultaneous `p`-th root degree caps `deg <= b/p`; no unconditional bound beating `7 q^{(1-1/p)b}` emerged. |
| **Attack 3 (`Gap K2`):** Bridging `const_1` to `theta`-smooth `(w_x, w_h)` | **`[T*][N][X]`** | **(3a)** Proved exact Type-I `K_b^{rat}` duality on `M = N/D` (incl. Ramanujan `S(mult*B, 0; B^2) = -q^b` when `mx1 > b`; `err <= 1.57e-15`, `op/MP = 0.773–0.974`). **(3c)** Verified `S_3` Hensel lift for `p=5` (`err <= 1.58e-14`). **(3d)** **NEW `B', B'', chi_B`-free tool `L_b(tau_1, tau_2)`:** exact 1D-Poisson variance operator for **arbitrary** `w_x` (`const_1`, `smooth`, `mu`, `selberg_odd`, primes!) paired with `Y = const_1` (`err = 0.0` on all `8/8` checks; `op/MP = 0.664–0.805`!). | **Honest `Gap K2` verdict = `[X]` BLOCKED for `cor:odd-smooth`!** (3a) `K_b^{rat}` MP cutoff is `delta < (d - a - tau_req)/2` (`0.0438 n` at `p=5, v=0.49`, shrinking to `0.00125 n` at `v=0.50` — `0.25%–6.6%` of `x`), whereas `L4706` requires `theta <= 0.0006 d` (`r_X >= 3,254–72,262` primes, `log10(1/rho(u)) >= 11,426–351,114`). (3b) Smooth box explained variance at `s >= b` is `<= 0.047` (`0.000–0.029`). (3c) `S_{k+1}` blows up `n_M` to `q^{2kb - d}` (`q^{2(k-1)b}` loss for `k >= 2`). (3d) `L_b` eliminates `B', B'', chi_B, B''=0` completely for `(w_x, const_1)`, **but** cannot handle a *second* `theta`-smooth factor `w_h`. |

---

## 2. Attack 1: Exact Closed Form of `P_B`, Trace Moments `Tr((K_b - diag)^{2k})`, and Matrix Bernstein (`Suite 1`, `63/63` checks, `0` violations)

### 2.1 Theorem S25-1a: Exact Shifted Log-Derivative Multiplicative Formula for `P_B` (`[T][N]`)

Let `p >= 3` be prime, `q = p^r`, and `B = prod_{pi | B} pi in M_b^{sf}` be any monic squarefree polynomial. For any `M_1, M_2` coprime to `B`, define for each prime `pi | B`:
$$\lambda_{\pi; B} := \frac{B''}{B'} \bmod \pi = \frac{\pi''}{\pi'} + 2 \frac{(B/\pi)'}{B/\pi} \pmod \pi, \qquad u_{\pi; B}(M) := M \left(\frac{M'}{M} - \lambda_{\pi; B}\right)^2 \bmod \pi.$$
By CRT partial fractions on `Z / B^2` and Möbius inversion over `D | B` (where `(p - 2) D'/D == -2 D'/D mod pi` cancels `2 D'/D` in `B''/B'` identically!), the `Adm_{B^2}` kernel `P_B(M_1, M_2) := phi(B)^{-1} sum_{xi in Adm_{B^2}} v_{B, xi}(M_1) v_{B, xi}(M_2)` factors **exactly**:
$$P_B(M_1, M_2) = \prod_{\pi \mid B} P_{\pi; B}(M_1, M_2),$$
$$P_{\pi; B}(M_1, M_2) = \frac{q^{\deg \pi}}{q^{\deg \pi} - 1} \mathbf{1}_{\chi_\pi(M_1) = \chi_\pi(M_2)} \mathbf{1}_{u_{\pi; B}(M_1) = u_{\pi; B}(M_2)} \big(1 + \mathbf{1}_{u_{\pi; B}(M_1) = 0}\big) - \frac{2}{q^{\deg \pi} - 1} \mathbf{1}_{\chi_\pi(M_1) = \chi_\pi(M_2)}.$$
Notice that for `u != 0`, `chi_pi(u_{pi; B}(M)) = chi_pi(M)` automatically, so `P_{pi; B}` is essentially the centered collision kernel of the hash `M |-> u_{pi; B}(M)` (with a `+1` boost at the zero fiber `u = 0`, where both signs `eps = +-1` hit!).

**Verified against direct Hensel-lifted `v_{B, xi}` summation (`10/10` configs, `0` violations):** `max_abs_err = 1.11e-16` to `8.88e-16` across `F_3` (`b=2,3`, `omega=1,2`), `F_5` (`b=2`, `omega=1,2`), and `F_7` (`b=2`, `omega=1,2`).

### 2.2 Exact Trace Moments `Tr(A^{2k})` (`A = K_b - diag`), 4-Cycle `B`-Partitions, & Bernstein Parameters (`[N]`)

Let `lam := n_M / (n_B * phi_avg)` and compare `A := K_b - diag` against the centered Marchenko–Pastur bulk edge `MP = (1 + sqrt(lam))^2 - 1` and exact centered Wishart moments `m_2 = lam`, `m_4 = 2 lam^2 + lam^3`, `m_6 = 5 lam^3 + 6 lam^4 + lam^5`, `m_8 = 14 lam^4 + 28 lam^5 + 14 lam^6 + lam^7`, plus the Matrix Bernstein parameters `R := max_B ||P_tilde_B||_op / n_B`, `sigma := ||n_B^{-2} sum_B P_tilde_B^2||_op^{1/2}`, `bern := sigma sqrt(2 log(2 n_M)) + (2/3) R log(2 n_M)`:

| `F_q, b, pool` | `d<` (`ex_p`) | `n_B, n_M` | `op` | `MP` | `op/MP` | `bern` | `m2/MP` | `m4/MP` | `m6/MP` | `m8/MP` | `ray(a_0)` | `1111` | `1122` | `1212` | `1123` | `1234` |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `F_3, 2, irr` | `3` (`F`) | `3, 13` | `1.567` | `2.014` | `0.778` | `4.382` | `1.280` | `1.162` | `1.102` | `1.087` | `+0.403` | `0.267` | `0.424` | `0.045` | `0.023` | `0.000` |
| `F_3, 2, sf` | `3` (`F`) | `6, 13` | `0.713` | `1.563` | `0.456` | `2.247` | `0.486` | `0.168` | `0.054` | `0.017` | `+0.185` | `0.287` | `0.641` | `0.048` | `-0.112` | `-0.068` |
| `F_3, 2, sf` | `4` (`F`) | `6, 40` | `1.450` | `3.219` | `0.450` | `5.151` | `0.337` | `0.097` | `0.031` | `0.010` | `+0.185` | `0.290` | `0.600` | `0.025` | `0.044` | `0.027` |
| `F_3, 3, irr` | `4` (`F`) | `8, 40` | `1.345` | `1.069` | `1.258` | `5.055` | `1.371` | `2.495` | `5.577` | `13.37` | `-0.088` | `0.146` | `0.454` | `0.031` | `0.130` | `0.107` |
| `F_3, 3, irr` | `4` (`T`) | `8, 36` | `1.136` | `1.005` | `1.130` | `3.620` | `1.232` | `1.774` | `3.026` | `5.668` | `-0.255` | `0.155` | `0.553` | `0.024` | `0.120` | `0.113` |
| `F_3, 3, sf` | `4` (`F`) | `18, 40` | `0.602` | `0.778` | `0.774` | `2.284` | `0.603` | `0.385` | `0.281` | `0.228` | `-0.054` | `0.127` | `0.619` | `0.028` | `0.137` | `-0.006` |
| `F_3, 3, irr` | `5` (`F`) | `8, 121` | `2.994` | `2.107` | `1.421` | `15.10` | `1.374` | `2.346` | `6.024` | `18.00` | `-0.239` | `0.455` | `0.460` | `0.006` | `0.024` | `0.056` |
| `F_3, 3, sf` | `5` (`F`) | `18, 121` | `1.618` | `1.496` | `1.082` | `6.942` | `0.763` | `0.706` | `0.924` | `1.519` | `-0.168` | — | — | — | — | — |
| `F_3, 4, irr` | `4` (`F`) | `18, 40` | `0.756` | `0.361` | **`2.094`** | `1.801` | `3.644` | `19.79` | `116.0` | **`678.2`** | `-0.006` | `0.034` | `0.194` | `0.034` | **`0.467`** | **`0.215`** |
| `F_3, 4, irr` | `4` (`T`) | `18, 36` | `0.672` | `0.341` | **`1.970`** | `1.770` | `3.835` | `21.68` | `128.2` | **`742.8`** | `+0.012` | `0.039` | `0.205` | `0.023` | **`0.486`** | **`0.192`** |
| `F_3, 4, sf` | `4` (`T`) | `54, 36` | `0.292` | `0.225` | `1.299` | `0.610` | `1.756` | `3.756` | `8.954` | `21.46` | `+0.050` | — | — | — | — | — |
| `F_3, 4, irr` | `5` (`T`) | `18, 117` | `0.862` | `0.651` | `1.324` | `2.312` | `1.355` | `2.530` | `5.853` | `14.43` | `+0.005` | `0.040` | `0.402` | `0.012` | `0.392` | `0.087` |
| `F_3, 4, sf` | `5` (`T`) | `54, 117` | `0.435` | `0.421` | `1.033` | `1.003` | `0.674` | `0.633` | `0.774` | `1.078` | `+0.053` | — | — | — | — | — |
| `F_5, 2, irr` | `3` (`F`) | `10, 31` | `1.082` | `0.848` | `1.276` | `3.271` | `1.369` | `2.192` | `4.901` | `12.74` | `-0.205` | `0.264` | `0.958` | `0.018` | `-0.254` | `0.142` |
| `F_5, 2, sf` | `3` (`F`) | `20, 31` | `0.475` | `0.634` | `0.749` | `1.665` | `0.820` | `0.667` | `0.510` | `0.378` | `-0.220` | `0.222` | `1.149` | `0.021` | `-0.412` | `0.147` |
| `F_5, 2, irr` | `4` (`F`) | `10, 156` | `1.674` | `2.262` | `0.740` | `6.637` | `0.799` | `0.538` | `0.402` | `0.312` | `-0.205` | `0.222` | `0.789` | `0.009` | `-0.059` | `0.028` |
| `F_5, 2, sf` | `4` (`F`) | `20, 156` | `0.938` | `1.639` | **`0.572`** | `3.680` | `0.525` | `0.234` | `0.105` | **`0.048`** | `-0.220` | `0.153` | **`0.962`** | `0.007` | `-0.128` | `0.016` |
| `F_5, 3, irr` | `3` (`F`) | `40, 31` | `0.155` | `0.164` | **`0.944`** | **`0.262`** | `0.620` | `0.504` | `0.496` | `0.561` | `-0.081` | `0.047` | `0.418` | `0.013` | `0.245` | **`0.272`** |
| `F_5, 3, sf` | `3` (`F`) | `100, 31` | `0.144` | `0.112` | `1.281` | **`0.244`** | `0.669` | `1.207` | `2.696` | `6.022` | `-0.029` | — | — | — | — | — |
| `F_5, 3, irr` | `4` (`F`) | `40, 156` | `0.439` | `0.386` | `1.136` | `1.794` | `1.209` | `1.663` | `2.482` | `3.861` | `-0.014` | — | — | — | — | — |
| `F_7, 2, irr` | `3` (`F`) | `21, 57` | `0.878` | `0.532` | `1.650` | `2.707` | `2.196` | `5.323` | `15.16` | `51.27` | `+0.080` | `0.152` | `0.661` | `0.013` | `0.127` | `0.059` |
| `F_7, 2, sf` | `3` (`F`) | `42, 57` | `0.553` | `0.392` | `1.411` | `1.466` | `1.513` | `3.026` | `7.302` | `18.79` | `-0.043` | `0.072` | `0.687` | `0.007` | `0.106` | `0.151` |
| `F_7, 2, irr` | `4` (`F`) | `21, 400` | `1.439` | `1.657` | **`0.869`** | — | `0.895` | `0.796` | — | — | `+0.080` | — | — | — | — | — |

*(Every row passed `op <= Tr(A^8)^{1/8} <= ...` and `(Tr(A^8)/n_M)^{1/8} <= op`; `r8/op = 1.006–1.294`. `M`-backtracks `M_1=M_3` or `M_2=M_4` account for `64.7%–99.4%` of `Tr(A^4)` across all 26 configs — `90.1%` at `F_5 b=3 irr d<4`, `99.4%` at `F_5 b=2 sf d<4`.)*

### 2.3 Exact Diagnosis of Outlier Eigenvalues & `B'' = 0` Clique Spikes (`[T][N]`)

1. **`B'' = 0` clique lower bounds (`[T]`):** Whenever `b equiv 0, 1 (mod p)`, there are `Theta(q^{2b/p}/b)` irreducibles `B = B_0^p + T B_1^p` with `B'' = 0` identically:
   - On `p`-th powers `C_p = {W^p : deg W^p < 2b}` (`|C_p| ~ q^{2b/p}`), `u_B(W^p) = 0` for all `B` with `B'' = 0`, giving `P_B(M_1, M_2) = 2 * 1_{chi_B(M_1)=chi_B(M_2)}` and hence **`||K_b^{irr} - diag||_op >= Omega(q^{(4/p - 1)b}/b)`**:
     - `p = 3`: **`+1/3`** (`q^{+b/3}/b -> inf`! Verified: `ray_Cp = 1.125` at `b=3`, **`3.897`** at `b=4`, `0` at `b=5` where `b mod 3 = 2`!). Note that in `Adm_{B^2}` BDH at `p = 3`, `a_0` only places `q^{2b/3}` weight on `C_p`, so the `C_p` spike contributes at most `q^{-b} << q^{-d}` to `var_Adm`.
     - `p = 5`: `-1/5` (`q^{-b/5}/b -> 0`). `p = 7`: `-3/7` (`q^{-3b/7}/b -> 0`).
   - On `C_sq = {(T + W^p)^2 : deg(T + W^p) < b}` (`|C_sq| ~ q^{b/p}`), `u_B(M) = 4` identically when `B'' = 0`, giving **`||K_b^{irr} - diag||_op >= Omega(q^{(3/p - 1)b}/b)`**: `Omega(1/b)` at `p = 3` (verified: `ray_Csq = 0.500` at `b=3`, **`1.667`** at `b=4` — and **that exact clique**, together with `T{(T+c)^2}` giving `u_B = T` for `c in F_3^*`, produces the `0.672 = 1.970 * MP` outlier eigenvalue and **`m8/MP = 742.8`** at `F_3, b=4, irr, d<4, ex=True`!), while decaying as `q^{-2b/5}/b` (`p=5`) and `q^{-4b/7}/b` (`p=7`).
2. **`F_5, b=3, sf, d<3` (`eig = +0.144`, `m8/MP = 6.02`)** is the exact `F_H = 0` star `(1, (T+c)^2)` (`c in F_5`), driven by the `6` squarefree cubics `T^3 + 2T^2 + 3T + a_0` and `T^3 + 3T^2 + 3T + a_0` solving the exact linear ODE `2B' - (T +- 1)B'' = 0` (Section 3.2)! On `F_5, b=3, irr, d<3`, those `6` cubics are all reducible, leaving only a `-0.155` background eigenvector (`op/MP = 0.944`, `m8/MP = 0.561`).
3. **`F_7, b=2, irr, d<3` (`op = 0.878`, `op/MP = 1.650`, `m8/MP = 51.27`)** comes from the `F_7`-translation orbit of `(T, (T+2)(T+3))` (`4/21` hits at `b = 2`, because `deg F_H <= 8` splits into up to `4` deg-`2` irreducibles!). At `b = 3`, `(T, (T+2)(T+3))` has `0/112` hits, and the max over all `21` pairs `(T, (T+c_1)(T+c_2))` is `1/112` (`exp = 0.327`); at `b = 2, deg M < 4` (`n_M = 400`), `op/MP` drops to `0.869` (`m2/MP = 0.895`, `m4/MP = 0.796`).
4. **Honest Obstruction for Trace Method & Matrix Bernstein (`[X]`):**
   - For **Matrix Bernstein / noncommutative Khintchine**, the parameters `(R, sigma)` are completely benign at `p >= 5` (`R ~ b q^{-d}`, `sigma ~ sqrt(b) q^{-d/2}`, giving `O(b log n_M) = q^{o(N)}` even at `d = 0`!). **The sole missing ingredient is independence** (a deterministic replacement for independence of `B |-> P_tilde_B`; triangle inequality loses the full `q^b`).
   - For the **trace method** `||A||_op <= Tr(A^{2k})^{1/(2k)}`, closing `q^{o(N)}` requires `k ~ N` AND **signed `2k`-fold cancellation** of `B |-> P_tilde_B(M_i, M_{i+1})` across distinct `B`'s: even at `k = 2` on `F_5, b=3, irr, d<3` (zero `B''=0`, zero `F_H=0`), `T_1234` (all 4 `B_i` distinct) is `27.2%` of `Tr(A^4)` and `T_1123` is `24.5%` (vs `T_1122 = 41.8%`), while on `F_5, b=2, sf, d<4` `T_1122` rises to `96.2%` with negative `T_1123 = -12.8%`. No known unconditional tool cancels `2k`-fold cycles of `B |-> M(M'/M - B''/B')^2 mod B`.

---

## 3. Attack 2: Iterated Frobenius Splitting & Exact Hit Geometry (`Suite 2`, `24/24` checks, `0` violations)

### 3.1 Theorem S25-1b: Unconditional `Omega(q^{2b/p}/b)` Disproof of `|K_b(M_1, M_2)| << q^{-b}` (`[T][N]`)

Let `F(B; M_1, M_2) := M_2(M_1' B' - M_1 B'')^2 - M_1(M_2' B' - M_2 B'')^2`. Splitting `B = B_0^p + H` (`H = sum_{j=1}^{p-1} T^j B_j^p`), `F_H(M_1, M_2) = 0` identically in `F_q[T]` holds (for monic `M_1 != M_2`) **if and only if**:
$$M_1 = g U^2, \quad M_2 = g V^2 \quad \text{and} \quad H' = g (U \mp V)^2 W(T)^p$$
for some monic `g`, coprime `U, V`, and `W in F_q[T]` with `deg W <= (b - 1 - deg(g(U -+ V)^2)) / p` (and `Car(g(U -+ V)^2 W^p) = 0`). In particular, for `(M_1, M_2) = (T^2, (T+1)^2)` (or any `(U^2, (U+c)^2)`, `c in F_q^*`), `g(U - V)^2 = c^2` is constant, so **every** `B = B_0^p + T B_1^p` (`B'' = 0`) hits with `chi_B(M_1 M_2) = +1`! Since such irreducibles exist whenever `b equiv 0, 1 (mod p)`:
$$N_{\mathrm{hit}}(T^2, (T+1)^2) \ge \#\{B = B_0^p + T B_1^p \in \mathcal{M}_b^{\mathrm{irr}} : (B, T(T+1)) = 1\} = \Omega\!\left(\frac{q^{2b/p}}{b}\right) \qquad (b \equiv 0, 1 \pmod p).$$
Hence uniform `|K_b(M_1, M_2)| << q^{-b}` (or `O(q^{o(b)})` hits for all pairs) is **FALSE at every fixed odd prime `p >= 3`**!

| `p` | `b` (`b mod p`) | `B''=0` irr | `B''=0` sf | `q^{2b/p}/b` | Implied `K_b(T^2,(T+1)^2) >=` | `q^{-b}` | Excess `/ q^{-b}` |
|---:|---:|---:|---:|---:|---:|---:|---:|
| `3` | `3` (`0`) | `2` | `3` | `3.00` | `0.222222` | `0.037037` | **`6.0x`** |
| `3` | `4` (`1`) | `6` | `11` | `4.68` | `0.296296` | `0.012346` | **`24.0x`** |
| `3` | `6` (`0`) | `15` | `29` | `13.50` | `0.123457` | `0.001372` | **`90.0x`** |
| `5` | `5` (`0`) | `4` | `13` | `5.00` | `0.006400` | `0.000320` | **`20.0x`** |
| `5` | `6` (`1`) | `20` | `71` | `7.93` | `0.007680` | `0.000064` | **`120.0x`** |
| `7` | `7` (`0`) | `6` | `31` | `7.00` | `0.000051` | `0.000001` | **`42.0x`** |
| `7` | `8` (`1`) | `84` | `227` | `10.68` | `0.000117` | `1.7e-7` | **`672.0x`** |

*(Exact `0` hits at `b mod p >= 2` because `deg B'' <= b - 2 < b` forces `B'' = 0` iff `b equiv 0, 1 (mod p)`.)*

### 3.2 Stratified `N_hit`, 2-Variable Iterated Splitting `B = B_0^p + T B_1^p + H_tilde`, & `p=3` Cartier Determinant (`[T][N][X]`)

- **Stratified fiber counts (`fH_bound_ok = True` on all `5/5` configs):** Every `F_H != 0` pair satisfies `max_1var_H <= floor(deg F_H / b)` (`<= 1` in all tested rows!). For generic non-square pairs (`250` pairs/case): `F_3 b=3` `avg=0.228 (exp 0.296), max=3`; `F_3 b=4` `avg=0.112 (exp 0.222), max=1`; `F_5 b=2` `avg=0.336 (exp 0.400), max=2`; `F_5 b=3` `avg=0.128 (exp 0.320), max=2`; `F_7 b=2` `avg=0.436 (exp 0.429), max=4` (`b=3` follow-up confirms `max = 1`, `exp = 0.327`!). For `p`-th powers / `ratio_sq` at `F_3, b=3, 4`: `F_H = 0` appears on `12–18` of `24` `ratio_sq` pairs and `6/6` `ppow` pairs, giving `max_2var_Htilde = 6` at `F_3, b=4`.
- **Iterated splitting `B = B_0^p + T B_1^p + H_tilde` (`[T][X]`):** Fixing `H_tilde = sum_{j=2}^{p-1} T^j B_j^p` leaves `B'' = H_tilde''` fixed and `B' = B_1^p + H_tilde'` linear in `B_1^p`, turning the hit congruence into a quadratic `Q(B_1^p) = A_2 B_1^{2p} + A_1 B_1^p + A_0 equiv 0 (mod B)` with discriminant `Delta = 4 M_1 M_2 (M_2 M_1' - M_1 M_2')^2 (H_tilde'')^2`. Equivalently, for `u` a root of `Q(u) = 0 mod B`, **both** `p`-th roots `u^{q^b/p} mod B` and `(-T u - H_tilde)^{q^b/p} mod B` must simultaneously have degree `<= b/p` (`generic_shift_hit_frac = 0.0` vs random `0.04–0.14` across `F_3 b=4`, `F_5 b=3`, `F_7 b=2`). No Sylvester/resultant elimination beats `7 q^{(1-1/p)b}` unconditionally over all `H_tilde`, because writing `Q(B_1^p) = B K` yields `p` Cartier equations with `deg K ~ 3 deg M + b` (scalar system underdetermined by `2b/p` unknowns for generic `M`).
- **Special `p=3` `3x3` Cartier determinant test (`[T][N]`):** When `p = 3` and `M_1 = U^2, M_2 = V^2`, `Q` factors into linear equations `A B_1^3 + C B_2^3 = K (B_0^3 + T B_1^3 + T^2 B_2^3)` (`A = 2(U' -+ V')`, `C = 4T(U' -+ V') - 2(U -+ V)`), Cartier-splitting to a `3x3` matrix `M_K(T)` over `F_3[T]` whose determinant MUST vanish (`100%` coverage: `2/2` and `6/6` for `(T, T+1)`, `2/2` and `0/0` for `(T^2, T+1)`). However, `K = 0` already catches all `B'' = 0` hits, and for generic `deg M ~ 2b`, `deg K ~ 2b` is too large to enumerate!
- **Squarefree CRT nuance:** For `B = pi C`, `B''/B' == pi''/pi' + 2 C'/C (mod pi)`, so `B` can hit `F_H = 0` even at `p = 5, b = 3` via the exact ODE `2B' - (T +- 1)B'' = 0`, verified to yield exact **`6`** squarefree hits (`T^3 + 2T^2 + 3T + a_0`, `T^3 + 3T^2 + 3T + a_0`) explaining `F_5, b=3, sf`'s `+0.144` star eigenvector!
- **Honest Attack 2 conclusion:** Iterating Frobenius splitting does **not** prove `N_hit(M_1, M_2) <= O(q^{o(b)})` (indeed `N_hit(T^2, (T+1)^2) >= Omega(q^{2b/p}/b)` disproves it for all odd `p >= 3`!). Even excluding `F_H = 0`, beating `7 q^{(1-1/p)b}` down to `theta < 1/2` remains open (needed for `L^1` level `4/5 = 0.800` on `d_{x,h}`).

---

## 4. Attack 3: `Gap K2` — Bridging `const_1` to `theta`-Smooth Weights `(w_x, w_h)` (`Suite 3`, `45/45` checks, `0` violations)

### 4.1 Route 3a: Type-I / Buchstab `K_b^{rat}` (`M = N/D`, `deg D <= delta`) (`[T*][N][X]`)

For `X = D X_1` (`deg D = delta`, `(D, B) = 1`, `X_1 in M_{x - delta}`) and `Y in M_h` free, setting `M = X_1~ Y~ / D` preserves **100% `B`-independence**! Exact identity verified to `<= 1.57e-15` (including the exact extra Ramanujan term `S(mult * B, 0; B^2) = -q^b` when `mx1 = 2b - x + delta > b`, which had been missed before adding `ram_extra`!):

| `F_q, b, d, delta` | `mx1, mh` | `n_N` | `max_abs_err` |
|---|---:|---:|---:|
| `F_3, 2, 0, 1` | `3, 2` | `150` | **`3.50e-16`** |
| `F_3, 3, 0, 1` | `4, 3` | `1350` | **`4.68e-16`** |
| `F_3, 3, 2, 1` | `3, 2` | `208` | **`1.07e-15`** |
| `F_5, 2, 0, 1` | `3, 2` | `500` | **`1.57e-15`** |

Spectral norm of `K_b^{rat}` on reduced fractions `N/D` sits right at Marchenko–Pastur (`op/MP = 0.773` at `F_3 b=2 N<=3 D<=1 nR=121`; `0.924` at `F_3 b=3 N<=2 D<=1 nR=40`; `0.974` at `F_5 b=2 N<=2 D<=1 nR=156`).

**Fatal Type-I cutoff vs `L4706` `theta`-smoothness (`[T][X]`):** Because `n_M ~ q^{2b - d + 2 delta}`, even assuming ideal MP scaling gives `var_Adm ~ q^{-d} + q^{2 delta - 2d}` (with `Car_inf`: `q^{a - d} + q^{2 delta - 2d + a}`), forcing:
$$\delta < \frac{d - a - \tau_{\mathrm{req}}}{2}.$$
Exact `Fraction` scorecard against `cor:odd-smooth` (`L4706`: `theta <= 0.0006 d`, requiring Buchstab `delta ~ x`!):

| `p` | `(u, v)` | `d` | `x` | `tau_req` | `delta_max (K_b^{rat})` | `delta_max / x` | `theta_max (L4706)` | `min primes r_X` | `log10(1/rho(u))` |
|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `3` | `(0.24, 0.49)` | `0.4050` | `0.6925` | `0.1150` | `0.07750` | `11.2%` | `0.000243` | `>= 2,850` | `9,846` |
| `3` | `(0.49, 0.50)` | `0.0150` | `0.5075` | `0.0050` | `0.00250` | `0.5%` | `9.0e-6` | `>= 56,389` | `267,915` |
| `5` | `(0.24, 0.49)` | `0.3375` | `0.6588` | `0.1825` | `0.04375` | `6.6%` | `0.000203` | `>= 3,254` | `11,426` |
| `5` | `(0.36, 0.50)` | `0.1750` | `0.5875` | `0.1050` | `0.01750` | `3.0%` | `0.000105` | `>= 5,596` | `20,970` |
| `5` | `(0.49, 0.50)` | `0.0125` | `0.5063` | `0.0075` | `0.00125` | **`0.25%`** | `7.5e-6` | **`>= 67,500`** | **`325,978`** |
| `7` | `(0.24, 0.49)` | `0.3150` | `0.6475` | `0.2050` | `0.03250` | `5.0%` | `0.000189` | `>= 3,426` | `12,110` |
| `7` | `(0.49, 0.50)` | `0.0117` | `0.5058` | `0.0083` | `0.00083` | **`0.16%`** | `7.0e-6` | **`>= 72,262`** | **`351,114`** |

*(Thus `K_b^{rat}` covers rough/Type-I weights of level `delta <= 0.044 n` at `v = 0.49` — far short of Buchstab-detecting `theta`-smoothness, which requires `delta ~ x`!)*

### 4.2 Routes 3b & 3c: Short-Interval Boxes & Multi-Factor `S_{k+1}` Kloosterman Sums (`[T][N][X]`)

- **3b (Short-interval boxes):** Fourier sparsity mod `B^2` (`deg X~ < b`) requires box degree `s >= b ~ x`. Measured variance fraction of `2`-smooth indicator explained by degree-`s` monic boxes: at `F_3, x=6`, `s=1 -> 0.290`, `s=2 -> 0.047`, `s=3 -> 0.0084`, `s=4 -> 0.0007`, `s=5 -> 0.0001`; at `F_5, x=4`, `s=1 -> 0.130`, `s=2 -> 0.0052`, `s=3 -> 0.0000`. Smoothness is completely non-constant on every box of degree `s >= 1`.
- **3c (Multi-factor `S_{k+1}` for `X = X_1 ... X_k`):** Verified exact `S_3(a_1, a_2, a_3; B^2) = q^{2b} sum_{Z^3 == a_1 a_2 a_3 mod B^2} psi_0(3 res_inf(Z/B^2))` at `p = 5, b = 1` (`err = 1.58e-14`) and Hensel uniqueness at `p = 5, b = 2` (`err = 0.0`). (Note: at `p = 3`, `Z^3` is wildly ramified!) However, for `r = k + 1` free factors with `sum x_i = 2b + d`, `sum(2b - x_i) = 2kb - d`, so `n_M ~ q^{2kb - d}` **exceeds `n_B q^b ~ q^{2b}` by `q^{2(k-1)b}` for every `k >= 2`**! `r = 2` (`K = XY`) is unique in achieving `n_M <= q^{2b}`.

### 4.3 Route 3d: **NEW Exact 1D-Poisson Congruence Operator `L_b(tau_1, tau_2)` for Arbitrary `w_x` + `Y = const_1`** (`[T*][N]`)

Generalizing Wave S24-1's Attack 2 Parseval identity from `const_1` to **any arbitrary weight `w_x` on `M_x`** (including `theta`-smooth, `mu`, `selberg_odd`, or primes `Lambda`!) while keeping `Y` free (`const_1`):
$$\mathbb{E}_{B \in \mathcal{M}_b^{\mathrm{irr}}} \mathrm{var}_{\mathrm{Adm}_{B^2}}\!\left(\frac{N_{w_x, 1}(B, \xi)}{q^d}\right) = \frac{1}{q^{2b + d}} a_{w_x}^* L_b a_{w_x}, \qquad L_b(\tau_1, \tau_2) := \frac{1}{n_B} \sum_{B \in \mathcal{M}_b^{\mathrm{irr}}} \frac{q^b \mathbf{1}_{\tau_1 \equiv \tau_2 \pmod B} - 1}{q^b - 1},$$
with `a_{w_x}(tau) := sum_{X in M_x, 0 != R deg < 2b-h : (R/X)' = tau} w_x(X) psi_0([T^{2b-h-1}] R)` (100% `B`-independent, and **no `B'`, no `B''`, no `chi_B`, and no `B'' = 0` spikes**!). Verified to **`err = 0.0`** on all `8/8` checks (after including the exact `w = 0` subtraction `-mu_w^2 / (q^b - 1)`):

| `F_q, b, d` | `n_B, n_tau` | `op` | `MP` | `op/MP` | `m2/MP, m4/MP` | `ray(const_1)` | `ray(smooth)` | `ray(mu)` | `ray(selberg_odd)` | `id_err` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `F_3, 2, 0` | `3, 60` | `4.302` | `5.662` | **`0.760`** | `0.743, 0.620` | `-0.323` | `-0.323` | `-0.588` | `-0.494` | **`0.0`** |
| `F_3, 2, 2` | `3, 49` | `3.253` | `4.899` | **`0.664`** | `0.763, 0.445` | `-0.046` | `+0.369` | `+0.448` | `-0.146` | **`0.0`** |
| `F_3, 3, 0` | `8, 493` | `4.386` | `5.449` | **`0.805`** | — | `-0.195` | `-0.183` | `+0.081` | — | — |
| `F_5, 2, 0` | `10, 520` | `4.060` | `5.111` | **`0.794`** | — | `-0.074` | `-0.074` | `-0.537` | — | — |

**Honest `Gap K2` verdict for `L_b`:** `L_b` is a dramatically cleaner spectral conjecture than `K_b` (pure linear congruence `tau_1 == tau_2 mod B`!) and covers **any** `w_x` (`theta`-smooth, `mu`, `Lambda`) paired with `Y = const_1` (or Type-I `deg D < (d - a - tau_req)/2`). **However**, it still does **not** close `cor:odd-smooth` (`hexagon:2612.01695v1`), where *both* `X` and `Y` must be `theta`-smooth so that `K = XY` stays `theta`-smooth with `O(1)` multiplicity — 1D Poisson on `Y` destroys sparsity as soon as `w_h` is `theta`-smooth!

---

## 5. Verification Summary & Next Strategic Move

| Suite | Checks | Violations | Runtime |
|---|---:|---:|---:|
| `suite_1_kb_trace_moments` | `63` | `0` | `99.77s` |
| `suite_2_iterated_frob_splitting` | `24` | `0` | `0.67s` |
| `suite_3_gap_k2_smooth_bridge` | `45` | `0` | `2.17s` |
| **Total** | **`132`** | **`0`** | **`102.61s`** |

- **Dual-run determinism:** Two independent `py -3 -B -I scripts/exp_s25_1.py` runs both exited `0` with identical `results/s25_1_results.json` SHA-256: `706AAE6DF2114F3CFB88B6A0D9BE6EF7210254C532F0C9CE45DDAF8AB2289ADA`.

**First-principles strategic assessment (endpoint ceiling test):**
1. **Stop trying to prove uniform `|K_b(M_1, M_2)| << q^{-b}`** — it is **FALSE** for all odd `p >= 3` at `b equiv 0, 1 (mod p)` (`Omega(q^{2b/p}/b)` lower bound on `(T^2, (T+1)^2)`).
2. **Do NOT pour another wave into `cor:odd-smooth`'s `theta`-smooth `(w_x, w_h)` inside `K_b` alone:** Routes 3a (`delta <= 0.044 n` vs `x`), 3b (`s >= b`), and 3c (`2kb - d`) are structurally blocked by `L4706`'s `theta <= 0.0006 d`.
3. **The two cleanest genuinely live open levers from S25-1:**
   - **Pure `L_b` spectral norm (`||L_b - diag||_op << q^{o(N)}`) for `tau = (R/X)'` mod `B`:** strictly simpler than `K_b` (no `B'`, `B''`, `chi_B`, or `B'' = 0` spikes!) and works for **arbitrary** `w_x` (`theta`-smooth, `mu`, `Lambda`) paired with `Y = const_1` (or Type-I `deg D < (d - a - tau_req)/2`). **Crucial prerequisite check before investing a wave:** verify whether `hexagon:2612.01695v1`'s `th:odd-band` (or a modified Brun/Buchstab sieve on `K = XY` with `X` rough/prime and `Y` free) can consume `Adm_{B^2}` BDH for **`(w_x, const_1)`** directly instead of requiring `w_h` to be `theta`-smooth!
   - **Excluding `F_H = 0` + deterministic Matrix-Bernstein / decoupling for `K_b` at `p = 5, 7`:** Test whether `B`-averaging `sum_{B in M_b^{irr}} P_tilde_B` admits a **deterministic** large-sieve / incidence-geometry replacement (e.g. `sum_{B} |{M : u_B(M) = u}|^2` or `p`-adic/ultrametric Bourgain–Demeter / Gowers-like decoupling of `M |-> u_B(M)`), OR pivot back to **direct `c_0`-summed `F_q[T^p]`-lattice dispersion** (S22-1 §5.1) and **independent verification/formalization of our S21-2 `[T*]` positivity jump** (`0.4788` at `p=5`, `0.4415` at `p=7`, `0.5642` at `p=3`).
