# Obstruction Atlas & Retired Corridors (Waves S1–S14: `F_q[T]` and `Z`)

**Author:** `nap` (`@CappuChira`)  
**Scope:** Compact, Zero-PII synthesis of the newest `50` finite-field (`fq`) and `40` integer (`z`) dead-end / erratum records from the project knowledge base, consolidated with Wave S14 hostile audits.  
**Epistemic Tags:** `[T]` rigorously proved theorem / algebraic obstruction · `[T*]` conditional on cited unreviewed preprint · `[N]` exact deterministic pure-Python computation · `[X]` refuted claim, counterexample, or structural barrier.

> **2026 Academic Calibration:** Classical RH and Dirichlet GRH over `Z` are treated as established results (L. Alpöge, Nov 2026; Lean FRO / Mathlib Initiative confirmed compilation under standard axioms; formal journal peer review pending). None of the finite-field theorems in this module depends on RH/GRH over `Z`. Identifiers strictly separate `arXiv:` (e.g., `arXiv:1402.0811`, `arXiv:2505.00653`, `arXiv:2607.24311`, `arXiv:2610.20242v2`, `arXiv:2611.28392v1`, `arXiv:2611.29075v2`) from `hexagon:` (e.g., `hexagon:2611.00530v1`, `hexagon:2611.01394v1`, `hexagon:2612.00686v1`, `hexagon:2612.00985v2`, `hexagon:2612.01695v1`, `hexagon:2612.01824v1`, `hexagon:2612.02251v1`, `hexagon:2612.02389`).

---

## 1. Wave S14 Headline Verdicts & Retained Tools

| Sub-Wave | Target | Verdict | End-State Ceiling (`q=5,7` / `134` open odd fields / `Z` `1+1`) | Retained Tool / Fix |
|---|---|---|---|---|
| **S14-1** | Single-group `F_{q^n}^*` twin master formula (`Spark D`) | **`RETIRE_FQN_MASTER`** (`[T][N][X]`) | **NO** — Parseval oracle (`F(z)=1`) still loses `g sqrt(n)` (`63.0x` at `q=5,n=100`, `199.2x` at `n=1000`, `26.6x` at `q=7,n=100`) | Exact `nqg \| c(x)` symmetry, vanishing subgroup `H`, `n=2` closed form, subfield-norm coherence, dual `t`-sum & `Kl_n` duality |
| **S14-2** | `Theorem AS-Gauss` & Round 5 companions | **`ERRATUM_FOUND` / `ALIVE_TOOL`** (`[T][N][X]`, Lean 4.36.0) | **NO** — `L^1 = q^{c/2}`, constant rows force `\|\|U\|\|_{2->2} >= sqrt(q)` (`> sqrt(q)` for `p \| c`) | Standalone Lean 4.36.0 `ASGauss` (`25` files, `135/135` standard axioms); fixed `f_{x^p}` (`Frob_p`-inv `psi_0`), `S2R-2` `deg h` / `det H_w != 0`, and Euler-trace sharp boundary |
| **S14-3** | Hostile referee of `KUZ-Th(Q_0)`, Branch-I rigidity, `S_Mob`, `S5.2-1` | **`DOWNGRADES_ISSUED` → 4 repaired `[T]`** (`[T][T*][N][X]`) | **NO** (unconditional `E(q)=0` still open on `134` fields `< 719`) | Repaired LaTeX pack `paper/main.tex` + `main.pdf` (`17` pp., `0` undefined refs/citations) |
| **S14-4** | `F_q[T] -> Z` `1+1` migration under proved RH/GRH (`KUZ`, `S5.2-1`, `S2R-1`, `Spark C`, `D-Z1`, `D-Z2`) | **`DEAD_ON_ARRIVAL_Z`** (`[T][T*][N][X]`) | **NO** — none crosses the integer parity barrier even under Alpöge GRH and `vartheta = 1` | `ALIVE_TOOL_Z`: classical Weil-only Type-I `L^2`-BDH up to `4/5`/`5/6` (even `a = N`) and `I_1` dyadic reduction + `omega <= 3` rigidity |

---

## 2. Finite-Field (`fq`) Obstruction Ledger (`kb.py banlist --domain fq --last 50`)

### 2.1 Wave S14 Errata & Newly Retired Corridors

| KB ID | Status | Summary & Why Retired / Fixed |
|---|---|---|
| `DE-FQ-S2R2-SCHUR-DEGH` | `[X]` REFUTED | `S2R-2` Schur compression fails for non-constant `h` (`39/39` at `F_5, h=T+1`), unequal degrees, or degenerate `det H_w = 0` (`13/59` at `F_5 n=7,c=5`; `M_i' = 0` when `p \| deg M_i`). |
| `DE-FQ-S14-3-02` | `[X]` REFUTED (fixed) | `KUZ-Th(Q_0)` `Lemma A3` erratum: removing `b_0 \| (e, sc)` produces `Kl_{sc}(m bar(r) h, n)`, not `Kl_{sc}(m bar(r), h n)` (counterexample `Kl_{T^2}(T^2, 1) = 0 != q Kl_T(1,1)`). Fixed by pulling `e_{r_0}(n bar(s_0))` outside and removing `b_0 \| (a', s_0 c)`. |
| `DE-FQ-S14-3-01` | `[X]` REFUTED (fixed) | `S5.2-1` erratum: subtracting `q^{y_0}/phi(M)` instead of `q^{y_0}/\|M\|` is **false** at `(alpha, gamma) = (2/5, 3/4)` (gap `+1/20`); `S5-2` `u + 6 alpha <= 3` deleted `s_2`, inflating `min(2 - 3 alpha - gamma)` from **`1/40`** to `1/16`. |
| `DE-FQ-ASGAUSS-FROB-P` | `[X]` REFUTED (fixed) | Unqualified `f_{x^p} = f_x` fails for arbitrary additive characters `psi_c` with `c notin F_p` over non-prime `F_{p^r}` (`r >= 2`: `30/60` `F_9`, `24/60` `F_25`, `19/60` `F_49`). Exact fix: `Frob_p`-invariance (`c in F_p^*`) or twisted law `f_{x^p, psi_c} = f_{x, psi_{c^{q/p}}}`. |
| `DE-FQ-107` | `[X]` BLOCKED | `RETIRE_FQN_MASTER`: `F_{q^n}^*` single-group twin master formula hits `g sqrt(n)` Parseval barrier (even with `F(z) = 1` oracle), circle-method tautology, `Kl_n` `q^{n(n-3)/2}` blowup, and `vartheta = 1` parity wall. |

### 2.2 Waves S8–S13 Retired Corridors (`DE-FQ-106` .. `DE-FQ-62`)

| KB ID | Retired Corridor / Obstruction (Avoid Rule) |
|---|---|
| `DE-FQ-106` | `RETIRE_VH_FIXED_H`: Fixed-`h` `V_{Q_0}(h)` via `Q_0`-avg collision, mod-`C` reciprocity + `KUZ-Th(Q_0)`/AL, or Schatten-4/6/`M_6`/`H_avg`. |
| `DE-FQ-105` | Round 5 kills: `eq:double-empty` `k`-shift lifts to `DeltaRem`, standalone `AS-Gauss` `L^1`/CS, Harman LP floor on single-row parity witness, `chi_3(Disc)`. |
| `DE-FQ-104` | `RETIRE_V1_V2`: Standard Fourier / Large-Sieve / Hankel / `(E,J)` / `(E,D,C)` attacks on Frontiers V1 and V2. |
| `DE-FQ-103` | `RETIRE_E_OFF`: Bagshaw reciprocal energy on `E_off(A_1, A_2)` cannot cross `1.5 L` to `2 L + delta_req` (`-29/148` gap; `16/64` CS splits blocked). |
| `DE-FQ-102` | `BRANCH_I_RIGIDLY_LOCKED`: Cartier towers / `p^e`-HS / `Q^p \| K`-inside / partial-Cartier cannot beat `r_max = m/(p-1)` (needs `p`-independent `E/D`-variance control). |
| `DE-FQ-101` | `RETIRE_K_H_CIRC`: `K_h^circ` spectral gap / 4th moment / `GL_2` horocycle / Diophantine dual. |
| `DE-FQ-100` | `Form 5` direct shifted-convolution attacks (`FLMS` Thm. 1.1, DFI `delta` + `KUZ`, `J`-Voronoi, Poisson-shift). |
| `DE-FQ-99` | Bagshaw §16 (`8v + 5u >= 6` / `[.4188, .502]`) intersection with `S_Mob` `T_p^{surv}` (`p = 5..23`; `max = 11/2 < 6`) & Witt/Cartier tweaks. |
| `DE-FQ-98` | `CS(J, M_0, A)` at `o(n^{-1})` / `o_kappa(n^{-3})` via positivity-free `W_j`, `KMT`, `SS`, or `openai/math` 007 analogies. |
| `DE-FQ-97` | `E(Q_0, P_0)` coprime `(A_1, A_2)` via bare `CS-M`, `CS-u_0`, `M`-comp, or BC18 (`arXiv:1502.00769`). |
| `DE-FQ-96` | Jensen–Gaussian Hölder split on `sum_psi bar(psi)(h) U(psi) T_off` & `g \| h` truncation. |
| `DE-FQ-95` | Direct plug-in of BP (`arXiv:2607.24311`, Thm. 1.2/5.2/5.4/5.6, Lem. 3.3) or FLMS (`arXiv:2502.160...`). |
| `DE-FQ-94` | Pointwise-in-`psi` `T_off(psi; M) << q^{rho/2 + L - delta n}`. |
| `DE-FQ-93` | `S_4`-free `CS(J, M_0, A)` with generic Weil RH / `CS(M)` / Riesz–Thorin / `D = 1` Prop moment. |
| `DE-FQ-92` | Quantitative push of `hexagon:2612.02251v1` to `o(n^{-1})` / `o(n^{-4})` / `o_kappa(n^{-8})`. |
| `DE-FQ-91` | `S_M(r)` pointwise Weil `2/3`-barrier & `C_M^{(3)}` `D_{2+1}/D_{1+1+1}` gap. |
| `DE-FQ-90` | `M_6` via Ramanujan `tau(N)`, `k = 3` Poisson unsigned, or `chi`-6th Weil/HY. |
| `DE-FQ-89` | `S2R-2` Angle 3: `tilde(E)` Type-I LS & bare `S_det(D)` / `chi_2(C(0))` kills (needs non-pretentiousness of `mu`). |
| `DE-FQ-88` | `S2R-2` Angle 2: `lem:row-third-origin` (§15) Balog–Ruzsa `b_i^p F` translates on coupled `M_1, M_2`. |
| `DE-FQ-87` | `S2R-2` Angle 1: `lem:row-car-dual` (§11.4) high-rank Hankel failure without beating `r_max = m/(p-1)`. |
| `DE-FQ-86` | Multiplicative large sieve / DI / `S_dual` `B_2-Char` on coupled `K_2`. |
| `DE-FQ-85` | Circulant / Jacobi-sum / CS-over-`chi` / unsigned Poisson `(P, Q)` on coupled `K_2` `S_raw`. |
| `DE-FQ-84` | CF Hankel truncation for moving `deg h = n` & metaplectic Salié sums for `(C'/C)`. |
| `DE-FQ-83` | `F_{p^2}` base-change / norm descent for the `9` open proper odd prime powers `< 719`. |
| `DE-FQ-82` | `B_1` CRT Kloosterman matrix alone on coupled `K_2`. |
| `DE-FQ-81` | `S_raw` `K_2` coupling decoupling via `chi_1, chi_2`, `xi`-separation, or `Q_0 = A_1 A_2` DI. |
| `DE-FQ-80` | `S2R-2` via higher Schatten `S_{2k}`, circle-method CS on `M_2 C_1 - M_1 C_2`, or BSZ / entropy decrement. |
| `DE-FQ-79` | Generic-Weil-RH / non-pretentiousness-blind attack on `S2R-2` `E(J) = o(n^{-8})`. |
| `DE-FQ-78` | `S2R-2` + Chen §18 `m_B(z)` hits `T_p^{surv}` defining Branch-I wall. |
| `DE-FQ-77` | `HB(k)` / `DI12` / `eq:model` CS tuning on Case 3 `(5/16, 5/16)` and `(5/24)^3` for `h = 1`. |
| `DE-FQ-76` | `S6-2` Case 1 `[T*]` silent drop of `1_{J in P_u}` and `Q_0 = 1` vs `K_0(rs)` mismatch. |
| `DE-FQ-75` | Rough-`A` Type `I_1` `mu(A)`-part via Vaughan + CRT + `KUZ-Th` or Method B2b at `rho_2 = rho/2`. |
| `DE-FQ-74` | Level-1 `KUZ-Th` or naive level-`Q` spectral large sieve on `K_2` bilinear `w_0 = A_1 A_2`. |
| `DE-FQ-73` | Coding-theory Berlekamp kernel `q^{omega(C)}` / MacWilliams dual / `d_1..d_6` collapse (`Spark 9`). |
| `DE-FQ-72` | Linear `r`-slice Pellet resultant `Res(C_0 + r P_M, W_0 + r' P_M^2)` Betti bound (`Spark 8`). |
| `DE-FQ-71` | Case 3 via `S2R-1` / Hooley–Weil / `d_2`-BDH / direct `KUZ-Th` / circle method (`Spark 7`). |
| `DE-FQ-70` | `chi mod J` + neg-moments of `1/L(z, chi)` to erase `q^{c/2}` (`Spark 6C`). |
| `DE-FQ-69` | Reciprocal mod `T^n` 4-factor `L`-moment fixed-`q` Weil tie (`Spark 6B`). |
| `DE-FQ-68` | `S6-2` Case 3 smooth `d_2/d_3` `(5/16, 5/16)` & `(5/24)^3` gap at `h = 1`. |
| `DE-FQ-67` | Erratum: `S3-1`/`S5-1` Type `I_1` slips (`bar(E_1)` & rough `gamma(A)`) and `DeltaBreach = 0` under `KUZ-Th`. |
| `DE-FQ-66` | `KUZ-Th` for `K_4` `ell != 0` or `K_2` `B'`-retained `ell != 0`. |
| `DE-FQ-65` | Theorem `SP-KL-s` alone for Type `I_1` at `deg h = n`. |
| `DE-FQ-64` | `Spark 5` `Q_J` via LWW `SL_2` or naive `L^2` Large Sieve. |
| `DE-FQ-63` | `Spark 1` bilinear Jacobi large sieve & `M = A s^p` closure (keep algebraic identities only). |
| `DE-FQ-62` | Porting char-2 `3! = 6 = 0 mod 2` annihilator to odd `p >= 5`. |

---

## 3. Integer Goldbach (`1+1`) Obstruction Ledger (`kb.py banlist --domain z --last 40`)

### 3.1 Wave S14 Cross-Domain Kills

| KB ID | Status | Summary & Why Blocked for `1+1` |
|---|---|---|
| `DE-Z-S14-4-S2R1` | `[X]` BLOCKED | `S2R-1` `1/L(s, chi)` inversion under proved Dirichlet GRH stops at `x + delta < 1/2` (BV/GRH line; deficit `+1/6` vs `HB(3)`, `11/50` vs `P_A` at `x = 0.44`); cannot beat Droll `hexagon:2611.01394v1` (`29/225`) to `E(X) = 0`. |
| `DE-Z-S14-4-CHOWLA` | `[X]` BLOCKED | 2026 Chowla theorems (`openai/math` 007, `arXiv:2611.28392v1`, `Vlado-V/ordinary-chowla`) + `Spark C` `I_1` reduction fail on (1) polylog power gap `0.5–2.0` vs `X/(log X)^2` (or no rate), (2) fixed shifts / positive slopes vs growing `b_2 = N`, and (3) `D = 50` parity dual witness. |
| `DE-Z-S14-4-ASGAUSS-DZ1` | `[X]` REFUTED | `AS-Gauss-Z` (Lagarias derivative `m'` lift) computes `i^{omega_3(m)} sqrt(m)`, **not** `mu(m)` (`60/64` mismatches; misses `p == 1 mod 4`), requires factoring `m`, and has `O(sqrt(m)/X)` incomplete error. Single-group `(Z/p_0 Z)^*` misses `R_2(N)` by `Theta(log N)`. |

### 3.2 Prior Integer Retired Corridors (`DE-Z-79` .. `DE-Z-43`)

| KB ID | Retired Corridor / Calibration Rule |
|---|---|
| `DE-Z-79` | Confusing Aquila `hexagon:2612.00985v2` or Jain `hexagon:2611.00530v1` with unweighted `EH_mu` or uniform-in-`a` primes. |
| `DE-Z-78` | Treating `HB(k)` plain-integer `r_1 ~ x^rho` as triply-well-factorable in `arXiv:2309.08522v1` for `rho >= ...`. |
| `DE-Z-77` | Closing Case 3 at `theta > 1/2`, `rho <= 1/2` via Bettin–Chandee + hyperbola swap alone. |
| `DE-Z-76` | Citing Maynard I (`arXiv:2006.06572`, `11/21`) or BFI (1986 Thm. 10, `4/7`) at moving residue `a = N`. |
| `DE-Z-75` | Pushing `goldbach-chowla` past `b = exp(c (log N)^{1/2})` or uncond. `rad(N) <= R_0` past `log N`. |
| `DE-Z-74` | Using Blomer–Pascadi (`arXiv:2607.24311`) Thm. 1.3 to raise Droll `eq:pkb` `y = 1/4` cutoff. |
| `DE-Z-73` | Beating Goldston–KPP `X^{1/2} L^3` via `int_m |S_w^{np}|^4` under RH+GRH alone. |
| `DE-Z-72` | General-coefficient `S_II` 4th moment or shifted-conv DI82 below `X^{5/2}` on sliver `S`. |
| `DE-Z-71` | Targeting Goldston `X^{1/2} L^3` as the current GRH Goldbach exceptional-set barrier (current Lean frontier: Droll `hexagon:2611.01394v1`, `29/225`). |
| `DE-Z-70` | Quadruply-well-factorable primes or 4-factor smooth numbers beating `5/8` in Linnik dispersion. |
| `DE-Z-69` | BP26 (`c^{-1/32}` / `thm:large-sieve`) or GRH pushing `arXiv:2505.00653` past `5/8`. |
| `DE-Z-68` | Confusing `hexagon:2612.01824v1` with `arXiv:2612.01824` (Runbo Li). |
| `DE-Z-67` | Citing `arXiv:2505.00653` (`5/8`) for unfactorable `a = N` or plain-integer `r_1`. |
| `DE-Z-66` | Direct `HB(k)` -> Pascadi `5/8` / Lichtman `153/256` closure for unweighted `mu(q)`-AP past `1/2`. |
| `DE-Z-65` | `GL_2` spectral reciprocity on single-`N` `I_sliver^{np}(S_II, S_II)` & unguarded `S_B/V_B/S_4` diagonals. |
| `DE-Z-64` | Matomäki–Radziwiłł / KMT / MRSTT transfer on `mu(a)` inside fixed-`N` `S_B(N)`. |
| `DE-Z-63` | Quaternary `d_1 d_2 + ab = N` via Poisson-`b` + BC or `delta` + Voronoi + CS-`a` + Weil. |
| `DE-Z-62` | Delta-method + Voronoi + Kuznetsov on shifted bilinear `c(N - b_1 a) c(N - b_2 a)` for parity correlations. |
| `DE-Z-61` | Triangle-inequality rough cutoff `E_theta(N-p)` past `gamma = 1` and reweighted `M_tilde_b` decoupling. |
| `DE-Z-60` | Tuning `goldbach-chowla` `H`-adic engine past `gamma = 1/2` or `exp(c L^{eps/16})` `b`-range. |
| `DE-Z-59` | Naive `h' = a*h` substitution in DI82 / Kuznetsov at growing residue `a = N`. |
| `DE-Z-58` | Full-dyadic `[x^{1/2}, x^{1/2+eta}]` Wave 6 `T(x,a) = o(x)` and unsigned/non-mult `mu(q) lambda_q`. |
| `DE-Z-57` | BP26 `c^{-1/32}` and GRH + 6th-moment Lindelöf on `(1/3, 1/3, 1/3)` ternary convolutions. |
| `DE-Z-56` | Bettin–Chandee (2018) Type-I reaching `5/8` or `2/3` at `a = N`. |
| `DE-Z-55` | Bare GRH or `CS(m, q_1)` + Weil pushing prime AP level past `5/8`. |
| `DE-Z-54` | Covering full dyadic `b ~ N^c` with Wave 6 Theorem 2 narrow slivers. |
| `DE-Z-53` | Pointwise fixed-residue variance `V(N, N^{1-c}; N) = o(N^{1+c})` via BDH / GRH / sieves. |
| `DE-Z-52` | Smooth-`b` Bettin–Chandee + combined-modulus Ramaré on `Lambda`-Type-II. |
| `DE-Z-51` | Beating `E(X) << X^{1/2} (log X)^3` via character 4th-moment AM–GM, Young/BFKMM CS, or Vaughan splits. |
| `DE-Z-50` | Joint 2-variable bilinear mollifiers `M_X(s_1, s_2; chi_1, chi_2)` & Rankin–Selberg / `GL_2` twists. |
| `DE-Z-49` | Narrow-sliver `Q_2/Q_1 = (log N)^2` saving for Bettin–Chandee / Kuznetsov / Poisson on `S_II`. |
| `DE-Z-48` | Anchored `Q_2 = N^{1/2+eta}` & Route 2 / Term II via Anatomical–Selberg–Möbius `L^2`. |
| `DE-Z-47` | Red-team Selberg/Perron implementation traps (`y_e` sign, `mu^2(h)`, `chi_0` outside Perron). |
| `DE-Z-46` | Naive PNT/RH Möbius-sum decay & primorial Dickman bias in Selberg-weighted `L^2` sums. |
| `DE-Z-45` | Hausdorff–Young `2k`-th moment bounds for sliver exceptional set `E(X) = 0`. |
| `DE-Z-44` | Naive `m = 0`-only CFZ prediction & DPR (2023) 1-level density for Term I / Jacobi `(2,2)` 2-level. |
| `DE-Z-43` | Single-`N_0` `N`-independence via Autonne–Takagi vectors & target-dilation Hecke averages `R(dN)`. |

---

## 4. Exact Residual Open Problems (Non-Retired Frontiers)

1. **Odd finite fields `F_q[T]` (`q = 5, 7`, `134` open odd fields `< 719`):**
   - Closing Branch-I unconditionally requires a **`p`-independent** `E/D`-variance mechanism bypassing `r_max = m/(p-1)` (uniform `r = 3/7` closes `134/134` with `u >= 3/8`; uniform `r = 1/2` closes `134/134` without `u >= 3/8`).
   - Reviving the `F_{q^n}^*` master formula requires an unconditional **cross-`chi`** cancellation saving `omega(g sqrt(n))` directly on `sum_{chi in H_0 \ {chi_0}} S(chi)`.
   - Extending `Theorem S5.2-1` to moving Goldbach (`deg h = n`) or prime `A_2, J` requires breaking the `Res_inf != 0` / Cauchy–Schwarz barriers.
2. **Integer binary Goldbach (`1+1`):**
   - Even with Alpöge's RH/Dirichlet GRH and even assuming full `EH (vartheta = 1)`, linear-sieve lower bounds vanish identically (`f(2) = 0`). Crossing parity requires genuine **moving-shift** (`b_2 = N`) parity-sensitive cancellation saving `omega((log N)^{-2})` over trivial, well beyond current 2026 fixed-shift Chowla rates.
