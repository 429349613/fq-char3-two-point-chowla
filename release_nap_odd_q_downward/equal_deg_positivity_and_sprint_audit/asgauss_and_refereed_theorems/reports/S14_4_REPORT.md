# Wave S14-4: `F_q[T] -> Z` Binary Goldbach (`1+1`) Cross-Domain Migration Under Proven RH/GRH

- **Author:** `nap`
- **Track:** `tracks/fq_odd_sprint/wave_s14/s14_4_z_goldbach_migration`
- **Overall Verdict:** **`DEAD_ON_ARRIVAL_Z`** for crossing the parity barrier to integer binary Goldbach (`1+1`) *(with two clean reusable **`ALIVE_TOOL_Z`** sub-mechanisms noted below, none of which breaks parity)*.
- **End-State Ceiling Veto (`1+1`):** **NO** — across all four migration vectors `(a), (b), (c), (d)`, **none** can prove `R_2(N) > 0` for all sufficiently large even integers `N`, even assuming Alpöge's proved RH/Dirichlet GRH and even assuming full Elliott–Halberstam (`vartheta = 1`).
- **Epistemic tags:** `[T]` proved exact theorem / identity / exact `Fraction` bound · `[T*]` conditional on cited unreviewed preprint · `[N]` exact deterministic pure-Python computation · `[X]` obstruction, counterexample, or open gap.
- **Reproducibility:** `py -3 -B -I scripts/exp_s14_4_z_migration.py` (pure Python 3 stdlib, deterministic, **`EXIT=0`**, `2.415s`, **`identity_errors = 0`**, zero assertion failures; output in `results/s14_4_results.json`; UTF-8 no-BOM + LF, Zero-PII).
- **Protected paths & KB hygiene:** the read-only reference Lean repository, `dead_ends.json`, `route_barriers.json`, `sync_taste_kb.py`, `taste_entries_extra.json`, and `math_kb.sqlite` strictly untouched. Audited against `DE-Z-01..79` (no recycling of single-pair `2*theta_KS = 7/32` on averaged moduli [`DE-Z-21`, `DE-Z-24`], no `X^{1/2} L^3` frontier misquote [`DE-Z-71`], no `arXiv:2505.00653` misuse at `a = N` [`DE-Z-67`], no `Aquila`/`Jain` misuse [`DE-Z-79`], no `S^3(sqrt(N))` angular harmonics [`DE-Z-26`], no `maj_Q < 0` test [`DE-Z-01`]).

---

## 2026 Academic Context & Citation Verification (Strict `arXiv:` vs `hexagon:` Separation)

1. **Classic RH & Dirichlet GRH — PROVED `[T]` (peer review pending):** Levent Alpöge (2026-11-20, Lean 4.33.1; certified 2026-11-21 by Lean FRO & Mathlib Initiative, three standard axioms; human peer review ongoing). Never treated as open conjectures here. Current GRH Goldbach exceptional-set frontier is **Andrew D. Droll** (`hexagon:2611.01394v1`, Lean 4.33.1 importing Alpöge GRH): `E(X) <<_theta X^theta` for all `theta > 29/225 = 0.128889` (`19/150` given `eq:pkb`); **Yafu Wang** (`hexagon:2612.00686v1`, prose claim, unverified beyond `29/225`): `3087/25000 = 0.12348` (`DE-Z-71`).
2. **`openai/math` Family 007 (`OrdinaryTwoPointCorrelations.lean`, Oct 2026; unreviewed `[T*]`):** Verified via live HTTP (`lean/docs/007.md` & `ComparatorChallenges/OrdinaryTwoPointCorrelations.lean`). Proves `liouville_log_saving`: `sum_{n<=X} lambda(a_1 n + b_1) lambda(a_2 n + b_2) <<_{a_i,b_i} X / (log X)^c` for an unspecified tiny absolute `c > 0` on **fixed** nonproportional affine forms (plus `binary_corrected_elliott` / `affine_corrected_elliott`: `o(N)`, no rate).
3. **Jared Duker Lichtman (`arXiv:2611.28392v1`, 2026-11-20; unreviewed `[T*]`):** Verified via arXiv API. Improves Family 007 to `sum_{n<=x} mu(n) mu(n+1) <<_eps x / (log x)^{1-eps}` for every `eps > 0`, and `sum_{p<=x} mu(p+2) <<_eps pi(x) / (log x)^{1/2-eps}` (still **fixed** shift `+2`, not growing `N - p`).
4. **`Vlado-V/ordinary-chowla` (Dec 14, 2026; Lean 4.35 under `Chowla.DirichletGRH` `[T*]`):** Verified via GitHub API & `README.md`. Proves `OrdinaryChowla.shifts` / `patterns` / `affine` (`o(N)` for **fixed** finite shift sets and positive-slope linear forms `a_i > 0`, mixed `lambda` and odd powers of `mu`, fixed periodic weights; **no rate of convergence**, **no uniformity in growing shifts**, **linear factors only**), plus unconditional `localCriterion` / GRH-conditional `localUniformity`.
5. **AP Level & Spectral Records:**
   - **Kim & Sarnak (2003):** Appendix 2 to H. Kim, *J. Amer. Math. Soc.* 16 (2003), 139–183 (`doi:10.1090/s0894-0347-02-00410-1`): `theta_KS = 7/64 = 0.109375` for `GL_2(A_Q)` (vs **Drinfeld–Lafforgue** `theta = 0`, L. Lafforgue, *Invent. Math.* 147 (2002), 1–241, `doi:10.1007/s002220100174`).
   - **Deshouillers & Iwaniec (1982):** *Invent. Math.* 70 (1982), 219–288 (`doi:10.1007/bf01390728`).
   - **Lichtman (`arXiv:2309.08522v1`):** `66/107 = 0.616822` uncond. triply-wf primes at fixed `a` (`5/8` under Selberg); at unfactorable `a = N`, triply-wf primes stand at `153/256 = 0.597656` (`RB-Z-32`, `DE-Z-67`).
   - **Pascadi (`arXiv:2404.04239v3`, `arXiv:2505.00653v2`):** Eliminates Selberg's conjecture to reach `5/8 - o(1)` unconditionally for triply-wf primes & smooth numbers at **fixed `a`** (NOT unfactorable `a = N`, `DE-Z-67`).
   - **Runbo Li (`arXiv:2611.29075v2`, 2026-11-21):** Multilinear weights `10/19, 8/15, 13/24 -> 5/8` (fixed `a`).
   - **Sarvagya Jain (`hexagon:2611.00530v1`, 2026-11-16):** Uniform-in-`a` `5/8 - eps` for **smooth numbers** (not primes, `DE-Z-79`).
   - **Aquila (`hexagon:2612.00985v2`):** Bounds `sum mu(N-p) log p` at squarefree `k <= N^theta` saving `(log N)^{-c}` (not unweighted `EH_mu`, `DE-Z-79`).

---

## Executive Summary Table

| Vector | Weapon Migrated (`F_q[T] -> Z`) | Classification | Key Quantitative Result | Verdict (`1+1`) | Reusable Tool? |
|---|---|---|---|---|---|
| **(a1)** | `KUZ-Th(Q_0)` (`theta=0` -> `theta_KS=7/64`) | 障碍分析 + 归约对比 (`[T]`/`[N]`) | Single-pair `2*theta_KS = 7/32`; spectral-avg `X^{-2*theta_KS}` at `X=x^{1/2-vartheta}` gives `7/256 = 5/8 - 153/256` at `5/8` (fixed-`a` `2505.00653` already eliminates it!). Even at `theta=0`, `5/8` gives `f(5/4)=0`, and `EH=1` gives `f(2)=0, F(2)=e^gamma` (exact parity tie). | **`DEAD_ON_ARRIVAL_Z`** | Minor (`K_0(Q_0)` blueprint; subsumed by DI82/Pascadi) |
| **(a2)** | `Theorem S5.2-1` reciprocity (`alpha_M * A_smooth`) | 新归约迁移 (`[T]`/`[N]`) | Bézout reciprocity holds identically (`3,126/3,126`, `max_err=6.91e-14`); for `a=N~X`, archimedean phase `|ell N (Q_2-Q_1)/(CK)| = O(1)` (smooth, separable!). Reaches `c < min(1-x/2, 2-3x)` (`4/5` at `x=2/5`, `5/6` at `x=1/3`). **Blocked for `1+1`:** demands `A` smooth & `Var_C` erases `mu(C)`. | **`DEAD_ON_ARRIVAL_Z`** | **`ALIVE_TOOL_Z`** (Type-I `L^2`-BDH up to `4/5` / `5/6`) |
| **(b)** | `S2R-1` `1/L(s, chi)` + shifted zero-sum under proven GRH | 障碍证明 (`[T]`/`[N]`) | Dirichlet recon `max_err=1.67e-14` (`9/9`). Under Alpöge GRH, `|1/L(1/2+eps+it,chi)| << (M(1+|t|))^eps` yields exact ceiling **`x + delta < 1/2`** (same as BV `1/2`, deficit **`+1/6`** vs `HB(3)` `2/3`, deficit **`11/50 = 0.22`** vs `P_A` Vaughan at `x=0.44`). `1/L` cannot cancel `1/2`-line zeros or beat Droll's `E(X) << X^{29/225+eps}`. | **`DEAD_ON_ARRIVAL_Z`** | No (strictly matches BV/GRH `1/2`) |
| **(c)** | Spark C `I_1=(1-mu)/2-I_3^*+S_2` + `lem:short-divisor-peeling` + 2026 Chowla | 新归约 (`[T]`) + 障碍证明 (`[T]`/`[N]`) | Caught exact `Z` dyadic correction terms (`-S_3`: `35/17,807` fails without it; `-I_3^{hi}`: `12/8,901`; `m`-dependent cutoff: `0/9,254` errs!). Peeling exact (`58,925/58,925`). **Decay gaps vs `X/(log X)^2`:** `007` misses by `(log X)^{2-c}`; `2611.28392` by `(log X)^{1+eps}` (Chowla) / `(log X)^{1/2+eps}` (fixed shift `+2`); `Vlado-V` has zero rate & positive-slope fixed shifts. **New `[T]` rigidity lemma:** `D=60, mp=16` (`omega<=3`) proves `U_s^rough` + `1, mu` forces `p_1=0` identically (no `Z_u` needed!), while `D=50, mp=12` gives exact `DM(p_1,p_1)=2, DM(I_3^*,*)=0`. | **`DEAD_ON_ARRIVAL_Z`** | **`ALIVE_TOOL_Z`** (`I_1` reduction + `omega<=3` rigidity) |
| **(d1)** | Spark D-Z1: Single-group `(Z/p_0 Z)^*` master formula (`p_0 > 2N`) | 恒等变换 (`[T]`/`[N]`) + 障碍 (`[X]`) | Exact recon `0.0` (`N=30,60,100,160`). No Galois orbit collapses primes to one field of size `N`; Parseval gives `(1/phi) sum_{chi!=chi_0} |S_1 S_2| ~ pi(N) = N/log N`, missing `R_2(N) ~ N/(log N)^2` by **`Theta(log N)`** (`4.05x -> 6.41x` across `N=30..160`). | **`DEAD_ON_ARRIVAL_Z`** | No |
| **(d2)** | Spark D-Z2: `AS-Gauss-Z` Lagarias derivative lift `f_x(m)=prod_{p^a\|\|m} e(a x^2/p)` | 新恒等式 (`[T]`/`[N]`) + 障碍 (`[T]`/`[X]`) | **All algebraic laws migrate verbatim (`0` errs across `764` checks):** Euler–Jacobi (`311/311`, `1.60e-14`), `sum_x f_x(m) = (m'/m) eps_m sqrt(m) = i^{omega_3(m)} sqrt(m)` (`64/64`, `1.58e-14`), Fourier–Jacobi inverse (`93/93`, `2.31e-16`), `gcd`-cancelling `G(m_1,m_2)` (`220/220`, `2.22e-16`), prime-power mult (`76/76`). **Fatal kills:** (1) gives `i^{omega_3(m)}`, **not `mu(m)`** (`60/64` mismatches; misses `-1` on `p == 1 mod 4`); (2) `m'` requires factoring `m` (zero shift relation); (3) incomplete `X<m` error `~0.31-0.60 sqrt(m)/X`. | **`DEAD_ON_ARRIVAL_Z`** | Neat `[T]` structural diagnostic only |

---

## Vector (a): `KUZ-Th(Q_0)` & `Theorem S5.2-1` Reciprocity (`F_q[T] -> Z`)

### (a1) `KUZ-Th(Q_0)` Spectral Loss: Kim–Sarnak `theta_KS = 7/64` vs Drinfeld–Lafforgue `theta = 0` `[T][N]`

Over `F_q[T]`, `Theorem KUZ-Th(Q_0)` (`S8_3_REPORT.md`) uses Drinfeld–Lafforgue (`theta = 0`, zero exceptional eigenvalues, `|lambda_pi(v)| <= 2`) to achieve, for `Q_0 = r s` (`(r, s) = 1`, non-squarefree allowed), `C_mod = C s sqrt(r)`, `X = sqrt(M N |h|) / C_mod`, `T = max(1, X)`:
$$
\left\|\sum_{c \sim C,\,(c, r)=1} S(m\bar r, h n; sc)\right\|_{2\to 2} \;\ll_\varepsilon\; C_{\mathrm{mod}}^{1+\varepsilon}\, T^{-1} (T^2 + M/Q_0)^{1/2} (T^2 + N/Q_0)^{1/2}.
$$
Over `Q`, strong approximation, Atkin–Lehner cusp intertwining `w_r` cancelling `e_r(b \bar s)`, and the orthonormal `K_0(Q_0)` oldform basis (zero `tau(Q_0)` loss) all survive structurally. What degrades is `theta = 0 -> theta_KS = 7/64` (Kim–Sarnak 2003): (i) at the **archimedean place** for `X < 1`, exceptional Maass eigenvalues `lambda_j = 1/4 - theta_j^2` inject `X^{-2 theta_KS}` = `X^{-7/32}` (single-pair worst case `2*theta_KS = 7/32 = 0.21875`; DI82 mean-value scaling uses `max(1, X^{-1})^{2 theta_KS}`, honoring `DE-Z-21`/`DE-Z-24`); (ii) at **finite places** `v | h` (for moving Goldbach `h = N`), pointwise `|lambda_f(h)| <= tau(h) h^{7/64}` (no `h`-average is available for a single fixed `N`).

| Milestone | `vartheta` | Scope | `log_x(X)` | `X^{-2*theta_KS}` (avg) | `LRS (5/32)` | `Selb (1/4)` | Gap to `5/8` | Gap to `2/3` | `F(2*vartheta)` | `f(2*vartheta)` |
|---|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `BV` (1965) | `1/2` | `a=N` | `0` | `0` | `0` | `0` | `1/8` | `1/6` | `3.56214` | **`0.0`** |
| `Maynard I` (2020) | `11/21` | fixed `a` | `-1/42` | `1/192` (`0.0052`) | `0.0074` | `0.0119` | `17/168` | `1/7` | `3.40023` | **`0.0`** |
| `BFI` (1986, wf) | `4/7` | fixed `a` | `-1/14` | `1/64` (`0.0156`) | `0.0223` | `0.0357` | `3/56` | `2/21` | `3.11688` | **`0.0`** |
| `MPZ` (2015) | `7/12` | fixed `a` | `-1/12` | `7/384` (`0.0182`) | `0.0260` | `0.0417` | `1/24` | `1/12` | `3.05327` | **`0.0`** |
| `a=N` triply-wf (`RB-Z-32`) | `153/256` | `a=N` | `-25/256` | `175/8192` (`0.0214`) | `0.0305` | `0.0488` | **`7/256`** | `53/768` | `2.98010` | **`0.0`** |
| `Maynard III` (2020) | `3/5` | fixed `a` | `-1/10` | `7/320` (`0.0219`) | `0.0312` | `0.0500` | `1/40` | `1/15` | `2.96845` | **`0.0`** |
| `Lichtman` (`2309.08522`) | `66/107` | fixed `a` | `-25/214` | `175/6848` (`0.0256`) | `0.0365` | `0.0584` | **`7/856`** | `16/321` | `2.88750` | **`0.0`** |
| `Pascadi` (`2505.00653`) | `5/8` | fixed `a` uncond.* | `-1/8` | **`7/256`** (`0.0273`) | `0.0391` | `0.0625` | `0` | **`1/24`** | `2.84972` | **`0.0`** |
| `HB(3)` target | `2/3` | `Lambda*mu` | `-1/6` | `7/192` (`0.0365`) | `0.0521` | `0.0833` | `-1/24` | `0` | `2.67161` | **`0.0`** |
| Full `EH` | `1` | hypothetical | `-1/2` | `7/64` (`0.1094`) | `0.1562` | `0.2500` | `-3/8` | `-1/3` | **`1.78107 = e^gamma`** | **`0.0`** |

- *Exact identities verified (`[T]`):* `5/8 - 153/256 = 7/256 = (1/8) * (2 * 7/64)` (exact arithmetic match to `X^{-2*theta_KS}` at `X = x^{-1/8}`; note we do not claim without PDF audit that `153/256` arises purely from this factor rather than Jain's `(2,4,4)` prime-transfer gap `RB-Z-32`); `5/8 - 66/107 = 7/856 = 0.008178`; `2/3 - 5/8 = 1/24`.
- *Note `*`:* Pascadi (`arXiv:2505.00653v2`) already removes the Kim–Sarnak loss at fixed `a` unconditionally (`theta = 5/8`), and Jain (`hexagon:2611.00530v1`) reaches `5/8` for smooth numbers uniformly in `a`; the remaining wall to `2/3` (`+1/24`) is the **regular spectrum** (`RB-Z-32`), not `theta_KS`.
- *Fatal `1+1` ceiling (`[T]`):* At `z = N^{1/2}` (`s = 2 * vartheta`), the Jurkat–Richert linear sieve has **`f(2 * vartheta) == 0` for ALL `vartheta <= 1`**, and even at full `EH (vartheta = 1)`, `F(2) = e^gamma = 1.78107`, `f(2) = 0`, exact parity tie! (At `z = N^{1/3}`, `s = 3 * vartheta` gives `f(3) = 0.82303 > 0` only for Chen `1+2`, while `c_bilin^* < 0` for all `vartheta <= 66/107`, `RB-Z-07`.)
- *Exact `Z` matrix check (`[N]`):* Across `8/8` integer `KUZ-Th(Q_0)` matrices (including non-squarefree `Q_0 = 4, 12`, cusps `(r,s) = (2,3), (4,3), (3,5)`, and `h = 11, 13`), `smax / kuz_theta0 in [0.2759, 0.4877]`, while adding `ks_arch` inflates the bound by `1.1474x–1.5058x` (`1.5740x–1.8236x` including `h^{7/64}`). (At tiny `Q_0 <= 15`, no exceptional eigenvalues exist on `Gamma_0(Q_0)`, explaining why `theta = 0` holds empirically there.)

### (a2) `Theorem S5.2-1` Reciprocity in `Z` (`alpha_M * A_smooth == a mod C`) `[T][N]`

Classical Bézout reciprocity `bar(K)/C + bar(C)/K == 1/(CK) (mod 1)` replaces `F_q[T]`'s `res_inf` identically:
$$
e\!\left(\frac{\ell a (M_1^{-1} - M_2^{-1})}{C}\right) = e\!\left(-\frac{\ell a (Q_2 - Q_1)\,\overline{C}}{K}\right) \cdot e\!\left(\frac{\ell a (Q_2 - Q_1)}{CK}\right),
$$
verified across **`3,126/3,126` coprime triples (`max_err = 6.91e-14`)** for both `a = 1` and `a = 400`.
- **Crucial `Z` surprise:** For `M ~ X^x`, `A ~ X^{1-x}` (smooth), `C ~ X^c`, Poisson dual length `L = X^{c+x-1}`, `K = G Q_1 Q_2 ~ X^{2x-g}`, the archimedean phase ratio is `|ell a (Q_2 - Q_1)| / (CK) <= (L a X^{x-g}) / (X^c X^{2x-g}) = a / X` — **`O(X^{-1})` for fixed `a = 1` AND `O(1)` (smooth, separable!) even at `a = N ~ X`!** (In our small test `a = 400, C = 7, M_2 = 20, ell = 2`, the ratio hit `51.43`, confirming exact `a / (CA)` scaling when `a > X_eff`.)
- **Exact `Z` exponent region (`[T]`):** Diagonal `X^{x+c}` and Weil off-diagonal `X^{3x}` beat `Q_maj = X^{2-c}` for **`1 - x < c < min(1 - x/2, 2 - 3x)`** (`x in (0, 1/2)`): `(x, c) = (1/4, <7/8)`, `(1/3, <5/6)`, `(3/8, <13/16)`, **`(2/5, <4/5)`** (matching `S5.2-1`'s `2x = 1 - x/2 = 2 - 3x = 4/5` peak; note `k = 0` Ramanujan gives `X^{c+o(1)} << X^{x+c}` even for `2x < c < 1 - x/2`, extending `S5.2-1`'s quoted `min(2x, 2-3x)` slightly on `x < 2/5`!), `(11/25, <17/25)`, `(1/2, width 0)`.
- **Exact `Var_C` scaling witness (`[N]`):**

| `X` | `(x, c)` | `a` | `M` | `A` | `Var_C / Q_maj` | `Var_C / (L_M L_C + L_M^3)` |
|---:|---|---:|---|---|---:|---:|
| `900` | `(0.38, 0.72)` | `1` | `prime` | `smooth` | `0.1462` | `0.1805` |
| `900` | `(0.38, 0.72)` | `900` | `prime` | `smooth` | `0.1972` | `0.2435` |
| `1800` | `(0.38, 0.72)` | `1` | `prime` | `smooth` | `0.1228` | `0.1618` |
| `1800` | `(0.38, 0.72)` | `1800` | `prime` | `smooth` | `0.1861` | `0.2452` |
| `1800` | `(0.38, 0.72)` | `1800` | `mu` | `smooth` | `0.0369` | `0.0768` |
| `1800` | `(0.34, 0.78)` | `1800` | `prime` | `smooth` | `0.1839` | `0.1688` |
| `1800` | `(0.38, 0.72)` | `1800` | **`prime`** | **`prime`** | **`0.9935`** | `0.0663` |
| `1800` | `(0.38, 0.72)` | `1` | **`prime`** | **`prime`** | **`1.1021`** | `0.0735` |

- **Verdict for `1+1` (`[X]`):** `ALIVE_TOOL_Z` as an elementary Weil-only `L^2`-BDH Type-I engine (even at `a = N`!), **but `DEAD_ON_ARRIVAL_Z` for `1+1`**: replacing `A_smooth` by `A_prime` immediately destroys `Var_C / Q_maj` (`0.12–0.19 -> 0.99–1.10`), and Cauchy–Schwarz over `C` erases `mu(C)` / `1_p(C)` completely.

---

## Vector (b): `S2R-1` `1/L(s, chi)` Inversion / Shifted Zero-Sum Under Proven Dirichlet GRH

Migrating `S2R-1` (`p_1 d A' + p_J m = N`, `M = p_1 d ~ X^{x+delta}`, `p_J ~ X^u`, `m ~ X^c`, `u + c = 1`, `(N, M) = 1`) via Dirichlet orthogonality mod `M`:
$$
\sum_{\substack{p_J \sim X^u,\; m \sim X^c \\ p_J m \equiv N \pmod M}} \mu(m) = \frac{1}{\varphi(M)} \sum_{\chi \bmod M} \bar\chi(N)\, S_{p_J}(\chi)\, S_m(\chi), \qquad S_m(\chi) = \frac{1}{2\pi i} \int_{(1+1/\log X)} \frac{1}{L(s, \chi)} \frac{X_c^s}{s}\, ds.
$$
- **Exact orthogonality verification (`[N]`):** `9/9` cases (`M = 15, 21, 27, 35, 45, 55, 77`, incl. non-squarefree `M = 27, 45`, twin `h = 1` and moving `N` up to `640`) achieve **`max_recon_err = 1.67e-14`** (`0` errors).
- **Measured GRH-scale ratios (`[N]`):** `max |S_m(chi)| / sqrt(C) in [0.3162, 1.5114]`, `max |S_{p_J}(chi)| / sqrt(U) in [0.6255, 1.2761]`, `rms |S_m| / sqrt(C) in [0.2390, 0.6998]`, `CS_parseval / sqrt(UC) in [0.1068, 0.3279]`, confirming `Theta(X^{1/2})` per modulus `M` (even by Parseval CS over `chi mod M` alone!).
- **Critical-line `1/L(s, chi)` probe (`[N]`):** Evaluating `L(sigma + it, chi_quad)` for `M = 5, 7, 11, 13` on `t in [0, 15]` gives `max |1/L(0.55 + it, chi)| = 7.18` (`M=5, t=12.0`), **`15.46`** (`M=7, t=4.5`), `13.25` (`M=11, t=2.5`), `9.87` (`M=13, t=7.25`) — consistent with GRH's Littlewood bound `|1/L(1/2 + eps + it, chi)| <<_eps (M(1+|t|))^eps`, which avoids any pole past `Re(s) = 1/2` **but cannot move the contour left of `Re(s) = 1/2`**.
- **Exact quantitative ceiling under proven Dirichlet GRH (`[T]`):**
  - Summing `|S_{p_J} S_m| / phi(M) << X^{1/2 + eps}` over `M ~ X^{x+delta}` gives **`X^{x + delta + 1/2 + eps}`** (and `chi_0` gives `X^{u + c/2 + eps} << X^{1 - eps}` under proven RH for `c > 0`).
  - **Ceiling:** **`x + delta < 1/2`** — *identically* the classical Bombieri–Vinogradov / GRH `1/2` barrier!
  - Deficit vs `HB(3)` (`Lambda * mu` target `2/3`): **`+1/6 = 0.1667`**.
  - Deficit vs `P_A` Vaughan/Buchstab at `x = 0.44`: `0.06` available vs `0.28` required (**deficit `11/50 = 0.2200`**; at `x = 0.45`, `0.05` vs `11/40 = 0.275`).
  - Shifted zero-sum comparison: for binary Goldbach (`u = 0, c = 1`), `1/L` inversion leaves the `1/2`-line zeros `X^{1/2 + i gamma} / L'(rho, chi)` uncancelled. Droll (`hexagon:2611.01394v1`, Lean 4.33.1 with Alpöge GRH) already extracts `E(X) <<_theta X^theta` for all `theta > 29/225` (far past Goldston–KPP `X^{1/2} L^3`, `DE-Z-71`), yet cannot reach `E(X) = 0` or break parity (`DEAD_ON_ARRIVAL_Z`).

---

## Vector (c): Spark C Reduction, `lem:short-divisor-peeling`, 2026 Chowla Rates, and `Z` Parity Witnesses

### (c1) Exact `Z` Transfer of `I_1 = (1 - mu)/2 - I_3^* + S_2` — Dyadic Boundary Corrections Caught! `[T][N]`

On squarefree `m > X^{1/3}` up to `X = 100,000` with `p_min >= 19` (`19^4 = 130,321 > X`, so `omega(m) <= 3`, `17,807` integers):
1. **Fixed cutoff `[p_lo, p_hi] = [18, 46]` (`(X^{1/4}, X^{1/3}]`):** Exact formula is **`I_1 = (1 - mu)/2 - I_3^* + S_2 - S_3`** (`0` errors / `17,807`). Omitting `-S_3` **fails on `35/35` triprimes** with all three factors in `[19, 43]` (e.g., `12,673 = 19 * 23 * 29`, `13,547 = 19 * 23 * 31`, `16,169 = 19 * 23 * 37` — impossible at fixed `F_q[T]` degree `D = 200` since `3 * 66 = 198 < 200`!).
2. **Dyadic `(X/2, X]` with fixed upper cutoff `(X/2)^{1/3} = 36` (`8,901` integers):** `S_3 == 0` identically, **but** `I_3^{hi}` (all three primes `> 36`, e.g., `65,231 = 37 * 41 * 43`, `71,299 = 37 * 41 * 47`) is nonzero on **`12` integers**, requiring `I_1 = (1 - mu)/2 - I_3^* + S_2 - I_3^{hi}` (`0` errors).
3. **`m`-dependent cutoff `(m^{1/4}, m^{1/3}]` (`9,254` integers in `(X/2, X]`):** Exact zero-correction mirror **`I_1 = (1 - mu)/2 - I_3^* + S_2`** (`0` errors, `|mid_ps| <= 2` always by squarefreeness). *(Also note: on `m <= X^{1/3}`, primes `p in [p_lo, p_hi]` break `I_3^*` because `mu(p/p) = mu(1) = +1`, caught & fixed during testing!)*

### (c2) Exact `Z` Transfer of `lem:short-divisor-peeling` `[T][N]`

Defining `W_{T_0}(m) := -sum_{d | m, d <= T_0} (mu * mu)(d)` (`(mu * mu)(d) = (-2)^{omega(d)}` on sqf `d`), for `t in {0.30, 0.40, 0.45}` across all squarefree `m in [1000, 50000]`: **`15,847/15,847`, `20,286/20,286`, and `22,792/22,792` exact matches (`0` errors)** whenever `P^+(m) >= m / T_0`. However, in binary Goldbach `sum_{p<=N} mu(N-p)`, the Type-I sum `W_{T_0}` hits BV/GRH at `t < 1/2` (cannot use `arXiv:2505.00653`, `DE-Z-66/67`), and the residual `mu_tilde = mu - W_{T_0}` (`P^+(m) < m^{1-t}`, max observed `0.6995, 0.5999, 0.5500`) **retains `S_2`** (`871, 474, 221` nonzero sampled hits respectively — and for `t = 1/2 - eps`, retains all balanced semiprimes `I_2` and all `S_2`!).

### (c3) Exact Decay-Rate Gap vs Binary Goldbach Main Term `X / (log X)^2` `[T][N]`

| Bound | Statement / Shift Scope | Ratio to Goldbach `MT ~ X / (log X)^2` | `10^6` | `10^{12}` | `10^{30}` | `10^{100}` |
|---|---|---|---:|---:|---:|---:|
| **`openai/math` 007** (`[T*]`) | `X/(log X)^c` (fixed nonprop. affine, `k=2`, tiny `c>0`) | `(log X)^{2-c}` (`c=0.01`) | `186x` | `739x` | `4,574x` | `50,210x` |
| **Lichtman `arXiv:2611.28392`** (`[T*]`) | `X/(log X)^{1-eps}` (binary Chowla, fixed shift `+1`) | `(log X)^{1+eps}` (`eps=0.05`) | `15.8x` | `32.6x` | `85.4x` | `302x` |
| **Lichtman `arXiv:2611.28392`** (`[T*]`) | `pi(X)/(log X)^{1/2-eps}` (prime-`mu`, fixed shift `+2`) | `(log X)^{1/2+eps}` (`eps=0.05`) | `4.24x` | `6.21x` | `10.3x` | `19.9x` |
| **`Vlado-V/ordinary-chowla`** (`[T*]`) | `o(N)` (fixed finite shifts, `a_i>0`, GRH, **no rate**) | unbounded (no rate) | `inf` | `inf` | `inf` | `inf` |
| **Aquila `hexagon:2612.00985v2`** (`[T*]`) | `X/(log X)^c` on `mu(N-p) log p` vs `N/log N` (`DE-Z-79`) | `(log X)^{1-c}` (`c=0.10`) | `10.6x` | `19.8x` | `45.2x` | `134x` |

**Three simultaneous barriers block all of them:** (1) polylog decay rate short by `0.5–2.0` full powers of `log X`; (2) **fixed** shifts only (`b_2 = N` grows linearly with `X`, and `Vlado-V` requires positive slopes `a_i > 0`, excluding `N - n`); (3) cannot separate `I_1` from `I_3` on `p = N - m`.

### (c4) Exact `Z` Rational Parity Dual Witnesses & New `omega <= 3` Rigidity Lemma `[T][N]`

1. **`D = 50, min_part = 12` exact `Fraction` dual witness (mirroring Spark C, `41` partitions, `mid = [13, 16]`, `u = (19, 22)`):** `phi_1` (`7` nonzeros) and `phi_2` (`13` nonzeros) satisfy **`DM(p_1, p_1) = 2`**, `DM(1, 1) = DM(mu, mu) = 0`, `DM(U_s, *) = 0` for ALL `12 <= s <= 25`, `DM(mu, Z_19) = DM(mu, Z_22) = 0`, `DM(Z_19, Z_22) = 112`, `DM(I_3, I_3) = 2`, `DM(I_1, I_3) = -2`, `DM(I_3^*, *) = 0`, `DM(S_2, *) = 0`, `DM(I_2, I_2) = DM(I_4, I_4) = 56/9` (our nullspace pick uses `I_3^{lo}` at `(12, 12, 26)` and `I_4` at `(12, 12, 12, 14)` — complementary to Spark C's pick with `DM(S_2, S_2) = 11/28`, `DM(I_4, I_4) = 1/2`, both proving no LP/Harman reweighting on `U_s <= 1/2` + `Z_u` outside `u = (19, 22)` can isolate `p_1`!).
2. **New 3-line `[T]` lemma — `omega <= 3` Parity Rigidity on `R(1/4 + eps)`:** On strictly `omega <= 3` squarefree partitions (`D = 60, min_part = 16` [`34` sqf-like pts, nullspace dim `18`] and `D = 75, min_part = 19` [`57` pts, nullspace dim `36`]), **even dropping ALL `Z_u` constraints**, vanishing on `1`, `mu`, and `U_s^rough` for all `s < D/2` **forces `phi(p_1) = 0` identically**, because `sum_{s < D/2} U_s^rough = I_2 + 3 I_3` and `phi(I_2) = phi((1 + mu)/2) = 0`! (This is tautological in `Z` because `U_s^rough` on `R(1/4+eps)` counts `p_1 p_2 + p = N`, NOT smooth-cofactor BV `U_s`; relaxing just `U_{20}^rough` at `s = 1/3` immediately restores an exact `D = 60, min_part = 16` witness with **`DM(p_1, p_1) = 2, DM(I_3, I_3) = 2, DM(S_3, S_3) = 2, DM(I_4, I_4) = 0`**!)
3. **Actual integer Bombieri–Selberg parity adversary (`X = 100,000`):** `w_even = 1 + lambda(m)` (`0` on all `9,592` primes, `2` on all `23,378` semiprimes) and `w_odd = 1 - lambda(m)` (`2` on primes, `0` on semiprimes) satisfy `sum_{m<=X} lambda(m) = -288 = -0.911 sqrt(X)` and `max_{q<=316, (a,q)=1} |sum_{m==a(q)} lambda(m)| / sqrt(X/q) = 3.8355` (worst `(q, a) = (163, 90)`).

---

## Vector (d): Two Unprompted Creative `F_q[T] -> Z` Sparks

### (d1) Spark D-Z1: Single-Group `(Z/p_0 Z)^*` Master Formula (`F_{q^n}-Twin -> Z`) `[T][N][X]`

Over `F_q[T]`, `F_{q^n}` collapses all degree-`n` moduli `Q in P_n` into one group `F_{q^n}^*` via the Frobenius orbit of minimal polynomials. Over `Z`, distinct primes `p` yield non-isomorphic fields `Z/pZ`; the closest single-group embedding takes the smallest prime `p_0 > 2N` (avoiding wrap-around for `p_1 + p_2 = N`):
$$
R_2(N) = \frac{1}{p_0 - 1} \sum_{\chi \bmod p_0} \left(\sum_{p_1 \le N} \chi(p_1)\right) \overline{\left(\sum_{p_2 \le N} \chi(N - p_2)\right)}.
$$

| `N` | `p_0` | `pi(N)` | `R_2(N)` | `recon err` | `MT = pi^2/p_0` | `gold_rms/N` | `sum \|S_chi\| / pi^2` | `max \|S_chi\| / N` | `twin err` | `twin sum \|S_chi\| / pi^2` |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `30` | `61` | `10` | `6` | `0.0` | `1.639` | `0.3151` | `4.0451` | `0.7428` | `0.0` | `3.6549` |
| `60` | `127` | `17` | `12` | `0.0` | `2.276` | `0.2709` | `5.4835` | `0.6316` | `0.0` | `4.9757` |
| `100` | `211` | `25` | `12` | `0.0` | `2.962` | `0.2300` | `6.1221` | `0.6069` | `0.0` | `5.6649` |
| `160` | `331` | `37` | `16` | `0.0` | `4.136` | `0.2168` | **`6.4107`** | `0.7842` | `0.0` | **`6.1478`** |

**Obstruction (`[T]`/`[X]`):** By Parseval, `(1/(p_0 - 1)) sum_{chi != chi_0} |S_1(chi) S_2(chi)| ~ pi(N) ~ N / log N`, exceeding the main term `pi(N)^2 / p_0 ~ N / (log N)^2` by a factor `Theta(log N)` (monotonically rising `4.05x -> 5.48x -> 6.12x -> 6.41x`, exact circle-method/GRH `L^2` tie; no Frobenius symmetry relates distinct `chi`). Verdict: **`DEAD_ON_ARRIVAL_Z`**.

### (d2) Spark D-Z2: `AS-Gauss-Z` Lagarias Arithmetic-Derivative Lift `[T][N][X]`

Define the Lagarias arithmetic derivative `m' := m sum_{p^a || m} a/p` (satisfying `(ab)' = a'b + ab'` and `m' == m/p (mod p)` for odd squarefree `m`, **verbatim** mirroring the formal derivative `C'` in `F_q[T]`!) and `f_x(m) := prod_{p^a || m} e(a x^2 / p)` (`= e(m' x^2 / m)` on odd squarefree `m`).

**Every single algebraic law of `Spark A` (`Theorem AS-Gauss`) migrates verbatim to `Z` (`764/764` checks, `0` errors):**
1. **Euler–Jacobi law (`311/311`, `max_err = 1.60e-14`):** `sum_{x mod m} e(A x^2 / m) = (A/m) eps_m sqrt(m)` (`eps_m = 1` for `m==1(4)`, `i` for `m==3(4)`).
2. **Exact arithmetic-derivative Gauss sum (`64/64`, `max_err = 1.58e-14`):** `sum_{x mod m} f_x(m) = (m'/m) eps_m sqrt(m) = i^{omega_3(m)} sqrt(m)`, where `omega_3(m)` counts primes `p == 3 (mod 4)` dividing `m` (and `(m'/m) = (-1)^{C(omega_3(m), 2)}`).
3. **Exact Fourier–Jacobi inverse (`93/93`, `max_err = 2.31e-16`):** `m^{-1} sum_{x mod m} f_x(m) e(-xi x / m) = m^{-1/2} (m'/m) eps_m e(-inv(4 m') xi^2 / m)`.
4. **Exact `gcd`-cancelling Parseval kernel (`220/220`, `max_err = 2.22e-16`):** `|lcm(m_1, m_2)^{-1} sum_{x < lcm} f_x(m_1) conj(f_x(m_2))| = gcd(m_1, m_2) / sqrt(m_1 m_2)` (identical to Spark A's `q^{-d'}` law!).
5. **Exact prime-power multiplicativity (`76/76`, `0` errors):** `f_x(ab) = f_x(a) f_x(b)` for coprime `a, b`.

**Three fatal `Z`-specific obstructions destroy any analytic parity-breaking use (`[T]`/`[N]`/`[X]`):**
1. **Wrong parity character (`60/64` mismatches vs `mu(m)`!):** In `F_q[T]`, `g(P) = (-1)^{deg P - 1} g^{deg P}` produces `(-1)^{omega(C)}` uniformly via `g^c`. In `Z`, `g(p)/sqrt(p) = eps_p` is `+1` for `p == 1(4)` and `i` for `p == 3(4)` — completely **blind to the `-1` parity sign on `p == 1(4)` primes** (`mean(mu(m) * (m'/m)) = -0.0777` across `4,055` odd sqf `m <= 10,000`).
2. **Non-computable without factoring `m`:** Although `(p'/p) = 1.0000` on primes vs `mean = 0.3706` on semiprimes (`-> 1/2`) and `-0.3024` on triprimes, `m'` is **not** a linear coefficient operator (unlike polynomial `F'`), exhibiting zero additive-shift relation (`103' = 1`, `105' = 71`, `107' = 1`, `109' = 1`, `111' = 40`; shift correlation `E[(m'/m)((m+2)'/(m+2))] = -0.1338`). Without `m'`, `sum_{x mod m} e(x^2/m) = eps_m sqrt(m)` depends only on `m mod 4`.
3. **No uniform period `q^c`:** For fixed cutoff `X = 200` and `m in [250, 950]`, incomplete Gauss sum error `|est - target| * X / sqrt(m)` averages `0.3137` (`max = 0.5960`), vs exact `0` in `F_q[T]`. Verdict: **`DEAD_ON_ARRIVAL_Z`**.

---

## Final First-Principles Assessment

Even in the post-Alpöge world where classic RH and Dirichlet GRH are proved, **no weapon imported from `F_q[T]` in Wave S14-4 crosses the integer parity barrier to `1+1`**:
- **Spectral/automorphic upgrades (`KUZ-Th(Q_0)`, `theta = 0`)** are blocked well before `1+1`: even if the regular spectrum past `5/8` and `a = N` (`153/256 -> 2/3`) fell tomorrow, `f(2 * vartheta) = 0` locks the linear sieve through `vartheta = 1`.
- **GRH `1/L(s, chi)` inversion (`S2R-1`)** stops at `x + delta < 1/2` (BV/GRH line); the strongest GRH circle-method output (`hexagon:2611.01394v1`, `E(X) << X^{29/225+eps}`) still cannot eliminate `E(X)`.
- **Parity-isolation identities (`Spark C`) & 2026 Chowla theorems (`007`, `arXiv:2611.28392`, `Vlado-V`)** miss `X / (log X)^2` by `0.5–2.0` log powers (or have no rate) and apply only to fixed shifts; the `D = 50` dual witness confirms `U_s <= 1/2` + `Z_u` outside `u = (19, 22)` cannot move `p_1`, while `omega <= 3` rigidity clarifies that removing `I_4` turns `U_s^rough` tautological.
- **Global algebraic lifts (`(Z/p_0 Z)^*`, `AS-Gauss-Z`)** cleanly expose the exact structural features of `F_q[T]` missing in `Z`: Frobenius-orbit field collapse, coefficient-level derivation `F'`, uniform degree `c`, and unique quadratic-extension Pellet parity.
