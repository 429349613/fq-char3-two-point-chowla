# Wave S15-1: Hostile Audit of `hexagon:2612.01695v1` (§§15–17, §19, Appendix A) & Equal-Degree Positivity Transfer (`q = 5, 7`, All Odd Prime Powers)

- **Author:** `nap`
- **Track:** `tracks/fq_odd_sprint/wave_s15/s15_1_chen2026_equal_deg_positivity`
- **Primary source fetched & read verbatim:** Sihan Chen, *Critical polynomials and factorization patterns*, `hexagon:2612.01695v1` (`critical_polynomials.tex`, 7,349 lines, posted Dec 13, 2026, CC BY 4.0; **strictly `hexagon:` ID, NOT `arXiv:`**). Scratch archive fetched to `scratch_src/` during audit and removed afterward for Zero-PII hygiene.
- **Provenance banner verified on `https://hexagonmath.org/abs/2612.01695`:** *"Primarily AI-generated text / Human understanding: no parts"* (*"Declared AI tools: OpenAI ChatGPT 6.3 Astra"*). Resolves to **`v1` only** (no `v2`, no Lean formalization, no peer review).
- **Zero overlap with `S8-2`:** `S8-2` audited §§11–14, §18.1–18.3, and Appendix B (`SOUND_WITH_MINOR_FIXES`, logging `[BUG-GAP-1]`, `[BUG-GAP-2]`, `[NOTE-1]`–`[NOTE-7]`). `S15-1` audits the remaining **§§15–17, §18.4, §19 (`sec:odd-pos`), and Appendix A (`app:strip`)** — completing Part II coverage — and performs the **equal-degree transfer test** across all Part II degree/leading-coefficient/target hooks.
- **Tags:** `[T]` = rigorously proved theorem / exact algebraic identity / exact `Fraction` bound (classical textbook dependencies: function-field RH / Hayes characters `[Goro, Lemma 3.1]`, Weil 1948, elementary linear algebra & PNT); `[T*]` = proof transfer complete up to independent human/Lean verification of the unreviewed AI-generated base preprint + noted minor writeup fixes; `[N]` = deterministic pure-stdlib Python check (`py -3 -B -I`, `exit 0`, `total_violations = 0`); `[X]` = wording slip / gap / out-of-scope or excluded case.
- **Epistemic classification:** `新归约 / 条件性突破` — mathematically unconditional (no unproven conjectures; classic RH and Dirichlet GRH are proved by Alpöge Nov 2026, Lean FRO verified, peer review pending, and Chen Part II uses only function-field RH + Weil 1948), but **conditionally relying on independent human/Lean verification of `hexagon:2612.01695v1` Part II** plus the minor fixes `[BUG-GAP-1]`, `[BUG-GAP-2]`, `[NOTE-5]`, `[NOTE-8]`, and `[EQ-PATCH-1..4]`. **Does NOT replace the `T_5^{surv}` program for the full asymptotic `1 + o(1)`** — it transfers the **qualitative positive lower bound `liminf >= 22/125 = 0.176 > 1/6`** (unrounded `> 0.2011`) at **fixed `q`**, with **ineffective `n_0(q)`** and **no uniformity in `q`**.
- **Reproducibility:** `py -3 -B -I scripts/exp_s15_1_chen_equal_deg.py` (`exit 0`, `8.718s`, `total_violations = 0`, payload in `results/s15_1_results.json`).

---

## 1. Executive Verdict

**Verdict: `BREAKTHROUGH_EQUAL_DEG_POSITIVITY`**

1. **Part A (`hexagon:2612.01695v1` §§15–17, §18.4, §19, Appendix A):** **Zero fatal bugs found (`[T][N]`).** Every exact identity, inequality, cutoff margin, Selberg sieve constant, and rational rounding in `sec:odd-pos` and `app:strip` checks out verbatim to the 4th decimal place via exact Python `Fraction` arithmetic (e.g., all 5 middle-square groups match `0, 0.0059, 0.0569, 0.0617, 0.1256`, total `0.24986348 < 0.251`; Appendix A `I_0^*..I_3^*` satisfy `2.8599 < 2.861`, `6.0262 < 6.027`, `3.0760 < 3.077`, `5.5587 < 5.560`, sum `17.52077933 < 17.525 < 18`; final bound `1 - 2(0.011 + 0.251 + 0.15) = 22/125 = 0.176 > 1/6`, unrounded `0.20112836 > 1/5`). One new minor writeup slip is logged as **`[NOTE-8]`** (§15.1 `lem:row-third-origin`, 1-line fix).
2. **Part B (Equal-degree transfer, `q = 5, 7`, all `134/134` listed open odd fields + `625` + char `3`):** **NO structural obstruction separates unequal-degree `P + Q = F` (`deg P = n - 1, deg Q = n`) from equal-degree `P + lam Q = h` (`deg P = deg Q = n`, `lam in F_q^*`)!** Rather, eliminating `d_Y - d_X = 1` **simplifies** §§12, 14, 16, 17, 18 by removing the `iota = 0` extra leading-coefficient constraint (`h_0 = R_0 - j'`, `h' = h_j`, group ratio `q^{-Delta}`). With four explicit, elementary patches **`[EQ-PATCH-1..4]`** — most notably handling `p | n - s` top-term cancellation in §15.1 `lem:row-third-origin` across Subcases `T1`, `T2`, `G` — the **exact same `22/125 = 0.176 > 1/6` positivity lower bound** transfers to:
   - **Equal-degree twin primes:** `Q = P + h`, `P, Q in P_n`, `h != 0`, `deg h < n` (i.e., `lam = -1`, `F = -h`), uniform in `h`:
     $$\liminf_{n \to \infty} \inf_{\substack{0 \neq h \in V_n}} \frac{n^2 \, G_q^{\mathrm{twin}}(n; h)}{q^n \mathfrak{S}_q(h)} \ge \frac{22}{125} = 0.176 > \frac{1}{6}.$$
   - **Equal-degree Goldbach:** `P + lam Q = h`, `P, Q in P_n`, `lam in F_q^* \ {-1}`, `h in (1 + lam) t^n + V_n` (monicity forces `lc(h) = 1 + lam != 0`; `deg h < n` is trivially empty when `lam != -1`), uniform in `h`:
     $$\liminf_{n \to \infty} \inf_{h \in (1+\lambda)t^n + V_n} \frac{n^2 \, G_q^{\mathrm{eq}}(n; \lambda, h)}{q^n \mathfrak{S}_q(h)} \ge \frac{22}{125} = 0.176 > \frac{1}{6}.$$
   - **Immediate consequence (pending independent full verification/formalization of Part II):** Existence of equal-degree twin primes (for all `0 != h in V_n`, including `h = 1` and moving `deg h = n - 1`) and equal-degree Goldbach pairs for all sufficiently large `n >= n_0(q)` across **every fixed odd prime power `q = p^r >= 3`**, covering `q = 5, 7`, all `125` primes in `[5, 709]`, all `9` listed proper odd prime powers `[25, 49, 121, 125, 169, 289, 343, 361, 529]`, plus **`625 = 5^4`** (which is also `< 719`, making `135` odd prime powers in `[5, 718]`), plus char `3` (`[3, 9, 27, 81, 243]`).
   - **What this does NOT solve:** Full asymptotic `1 + o(1)` (still requires cancelling `T_5^{surv}`), uniformity in `q`/`p`, or an effective `n_0(q)`.

---

## 2. Part A — Hostile Line-by-Line Audit of §§15–17, §18.4, §19 & Appendix A

### 2.1 How `>= 1/6` Works Without Cancelling `T_5^{surv}` (`[T]`)

Write `p` (`\onepart`) for the one-part pattern indicator, `M_F` for the counting measure with weight `Nn/(q^N S_q(F))` on rough squarefree coprime pairs `(X, Y)` (`y = floor(kappa n)`), `lambda_{d_X} otimes lambda_{d_Y}` for the restricted random-permutation cycle measure (`lambda_d(p) = 1`), and `D_F = M_F - lambda_{d_X} otimes lambda_{d_Y}`. The order of limits is strictly `liminf_{n -> inf} inf_F` at fixed `kappa`, then `kappa -> 0^+`.

1. **Exact prime-indicator split (§19.1, L6381–6398):** With `c = 0.46`, `Z = -mu sum'_{s <= 1/2} mu(S)(c - s)` (half-weight at `s = 1/2`), and `T = sum'_{s <= 1/2} mu(S)`:
   - `p = (1 - mu) sum'_{s <= 1/2} mu(S)(1/2 - s)` holds identically for all squarefree `X` of degree `>= 1` (odd `k >= 3` vanishes by pairing `S` with `X \ S` since `mu(S^c) = -mu(S)` and `1/2 - m(S^c) = -(1/2 - s)`; `s = 1/2` gives `0`; `k = 1` gives `2 * 1/2 = 1`; even `k` has `1 - mu = 0`).
   - `mu T = -T` (even `k`: `2 T = sum_S mu(S) = 0`; odd `k`: tautology).
   - `p - Z = sum'_{s <= 1/2} mu(S)(c - s) + (1 - 2c) T` (exact scalar unsigned test through `1/2`).
   - Verified identically on `15` patterns including `s = 1/2` ties (`Suite 2`, `95/95` checks, `0` violations `[N]`).
   - Pairing `U = p - Z = U_{[0, .499]} + U_{(.499, 1/2]}` with `Z = Z_{[0, .45]} + Z_{(.45, 1/2]}` and `U` kills `D_F(p, p) - D_F(Z, Z) = o_*(1)` via **Rule 1** (`sec:row-positive` + `lem:row-tworows-half`) and **Rule 4** (`prop:row-res-edge` + `sub:edge-extension`, noting `mu(S) = mu(X) mu(X \ S)` converts `U_{(.499, 1/2]}` into exterior `E = X \ S` of mass in `[.5, .501)` with cofactor `b_2(A) = mu(A) f(...)`; swapping `X, Y` when `deg J = deg E + 1` is permitted because `prop:row-res-edge` holds for either ordering and `|b_2|, |mu| <= 1`).
2. **Decomposition at `.24, .49` (`L = [0, .24)`, `M = [.24, .49)`, `H = [.49, 1/2]`):**
   - `L x L = o_*(1)` by **Rule 2** (`th:odd-band` + `lem:row-third-origin` at `(0, 0)`).
   - `H x H = o_*(1)` by **Rule 4** (`8*.49 + 5*.49 = 6.37 > 6`).
   - `p x L` and `L x p` (`§19.2`, L6412–6506): Eliminates `#X != 4` via `Q = 2/3 - mu/3 - (N_1 + N_2)/3` (`Q + 2 D_4 = p` for `min X >= b_0 = .238`, verified incl. ties `(1/4)^4` and `(.25, .25, .50)` `[T][N]`), kills `D_4` on `[.024, .24)` by Rule 3 (`1/4 < (1+.024)/4 = .256`, `1/4 + .48 = .73 < 1`), and majorizes `[0, .024]` by the nonnegative square `W(Y) = c A(Y)^2 + sum_{x <= .024} x A(Y \ {x})^2` (`supp <= 2H + l = .184`, exact coefficient `mu(U)(c - m(U))` on `m(U) <= .024` verified in `Suite 2` `[N]`). `D_4` bound `<= 0.00023936 < 0.00024`, `W` bound `<= 20.60359336 < 20.61`, product `2 * D_4 * W <= 0.00986339 < 0.011` (`[T][N]`).
   - `M x M` (`§19.3`, L6508–6666): `257` retained `0.01 x 0.01` rectangles (`24 <= j <= i <= 48`, `8i + 5j <= 600`, `e > d_Y'`). All safety inequalities (`d_Y', R_1, H, d_X' > 0`, `H < d_Y'`, `e + R_1 < 1/2`, `d_X' < l`, `d_X' + 2(e + R_1) < 1`, `d_Y' < (1+a)/4`, `d_Y' + 2b < 1`) verified across every rectangle (`Suite 1`, `[N]`). Crucially, the square `W_H(Y \ U) = (sum_{T <= Y \ U} mu(T)(1 - m(T)/H)_+)^2` is `1` when `min Y >= d_Y'` and `>= 0` everywhere, letting Rule 1 convert `-mu(X)` to `1 - mu(X)` and **reverse the testing order** to delete `X` with parts `< d_X'` via `th:row-tworows`. Exact `rho(s)rho(1-s) - rho_-(s)rho_-(1-s) <= rho(s)rho(1-s)` holds because `rho_- <= 0` on `[d_X', inf)`. The `W_H` comparison integral gives `e^{gamma_0} * (H e^{-gamma_0})/H^2 = 1/H = 2/R_1` cleanly.
   - `H x M` and `M x H` (`§19.4`, L6668–6735 & `app:strip`, L6780–7118): `[.417, .49)` dies by Rule 4 (`8*.49 + 5*.417 = 6.005 > 6`); `[.24, .36]` dies by `lem:row-tworows-half` + Rule 3 at `d = .26` (odd patterns with `min >= .26` have length `1` or `3`, max part `<= .48 < .49`, min pair `>= .52 > .5`). The 4-uniform ramp `w(t)` matches `c - t` on `[.36, .417]`, is supported on `[.254, .440]`, satisfies `w >= 0`, `int w = H_1 = 41687/4000000`, `int_x^inf w <= H_2(x)` (verified exactly via Simpson's rule on quadratic segments `[T][N]`). Three successive cutoffs (`z = .0199, alpha = 2, beta = 1.21`) feed Selberg upper sieve `M_0 = 1/G_0` with total modulus `s_0 d_Y + 2H <= .4998 d_Y` and `2z = .0398 < d = .119`. Every bound `I_0^*..I_3^*`, `16(1 - log 2)^2 < 1.51`, `M_0(3/2) < .73`, `2 m_1 >= c - B`, `J_1`, `J_2`, and `L(z, r') - L(z/2, r') = log 2` is mathematically exact (`[T][N]`).

### 2.2 Exact `Fraction` Recomputation Summary (`Suite 1`, `2,233` Checks, `0` Violations `[T][N]`)

| Component | Exact `Fraction` / Rigorous Upper Bound | Paper Claim (`§19` / `app:strip`) | Match |
|---|---:|---:|:---:|
| `omega_0(u) < .568` (`u >= 2`) | `v_test * log_hi(v_test) < 1` at `v_test = 1/.568`; `1 + ln2_hi < 3(.568)` | `< .568` | Exact |
| `§19.2`: `D_4` / `W` / `2 D_4 W` | `0.00023936` / `20.60359336` / **`0.00986339`** | `< .00024` / `< 20.61` / `< .011` | Exact |
| `§19.3` group `i = 24–28` | `0.00000000` (`ceil = 0`) | `0` | Exact |
| `§19.3` group `i = 29–33` | `0.00582027` (`ceil = 59/10000`) | `.0059` | Exact |
| `§19.3` group `i = 34–38` | `0.05684233` (`ceil = 569/10000`) | `.0569` | Exact |
| `§19.3` group `i = 39–43` | `0.06169633` (`ceil = 617/10000`) | `.0617` | Exact |
| `§19.3` group `i = 44–48` | `0.12550455` (`ceil = 157/1250`) | `.1256` | Exact |
| `§19.3` total (`257` rects) | **`0.24986348`** | `< .251` | Exact |
| `app:strip`: `16(1 - log 2)^2` | `1.50653844` | `< 1.51` | Exact |
| `app:strip`: `M_0(3/2)` | `0.71849283` | `< .73` | Exact |
| `app:strip`: `I_0^*` / `I_1^*` | `2.85992583` / `6.02621817` | `2.861` / `6.027` | Exact |
| `app:strip`: `I_2^*` / `I_3^*` | `3.07596331` / `5.55867201` | `3.077` / `5.560` | Exact |
| `app:strip`: `sum I_k^*` | **`17.52077933`** (`< 18`) | `17.525 < 18` | Exact |
| `app:strip`: strip bound | `0.14353020` (with `18`); `0.13970894` (exact) | `< .15` | Exact |
| **Final lower bound** | **`22/125 = 0.176`** (paper); **`0.20112836`** (unrounded) | `.176 > 1/6` | **Exact** |

### 2.3 Section-by-Section Audit of §§15–17, §18.4 & New Slip `[NOTE-8]`

- **§15 (`sec:row-third`, `lem:row-third-origin` + `sub:Reciprocal masses`):** Balog–Ruzsa translates `b_{a+1} = b_a + t^{h+3} M L_a`, `Z = (U + b_i^p F)/d^p`, `P = Z + D z_0^p`, `H = H_i/d^p`, `K = -H_l/d^p`, `D`'s density `a_{il} <= 2`, orbit shift `P -> P + D I^p Y^p` with simple prime `pi || H`, `pi nmid D F K`, rank-separation tail `eq:row-third-origin-tail`, and iteration `(1 - b_0)^b <= kappa^B` are all mathematically sound (`[T]`). Reciprocal bounds `eq:row-third-recip` and `eq:row-third-moment` check out (`[T]`).
  - **`[NOTE-8]` (Minor writeup slip, 1-line fix `[T][N]`):** In §15.1 `lem:row-third-origin`:
    1. L4947 says *"uniform prime `D` with one residue mod `I` and one block of `h'` top digits"* — in fact `U/d^p` touches the lowest `h` digits of `P`'s next-`h'` block (verified in `Suite 3.4b` over `F_3`: `P_sub` fixes `h' - h = 2` digits `D_3, D_2` uniquely while `D_1` varies freely over `F_3`, and every `P` in `C` occurs with exact multiplicity `q^{s - ell} = 9`). Thus `D` has `h` (from `C`) + `h' - h` (from `P`'s block) = **`h'` total top digits** (matching L5051 `D' in V_{s - ell}`!).
    2. L5050 writes `X in V_{N - ell}` omitting the `h` already fixed in `C` (`X in V_{N - h - ell}`), and L5036 writes `h_+ = (p + 1) p deg L + h_{j+a}` (needs `h_{j+a} >= h_j + h`, i.e., `a >= ceil(h/p)`, which holds for the *"sufficiently large fixed integer `a`"* of L5038, absorbed into `C_1 q^{j+a}`!).
    3. L5062 writes `(1 + r)|I|/phi(I)` while `eq:row-multiple-affine` gives `(1 + r)^2`; both are absorbed into `(1 + j)^{C_2} q^{-j/3}`.
- **§16 (`sec:large-marks`, `lem:row-res-energy`, `prop:row-res-edge`, `sub:edge-extension`):**
  - `lem:row-res-energy` (`[T]`): Concavity of rank increments via surjective multiplication by `t: W_H/W_{H-1} ->> W_{H+1}/W_H` gives `rk >= Hl/D`, hence `q^{l + 2k_0 H - Hl/D} <= q^{k_0(D+H)}`. Completely airtight.
  - `prop:row-res-edge` (`[T]`, applying `S8-2`'s `[NOTE-5]` `+ 2 mu_s` typo fix on L5321, re-verified across all monics of deg `<= 4` in `F_5`): `|alpha(u)| <= q^{o(N)} nu_B(u)` cleanly eliminates `psi_{GH'}` in CS; `4 s_1 = min(h + y_1, m + Delta + x)` and `4 s_2 = min(y_1, 2m + Delta + x - g)` hold identically on `8v + 5u >= 6` (`Suite 1.6` `[N]`); `h_0 = m + 1 + deg W + deg D'`, `l - h_0 = N - a - deg T - deg W`, and `O(q^{-h_0 + o(N)})` are all exact.
  - `sub:edge-extension` (`[T][N]`): Minimum margins of `(c_0 - 6m, c_0 + Delta - 7m, c_0/3 - m - Delta, v - max(a/2, c_0 - a + m))` over the rectangle `.4188 <= u <= v <= .502, v >= .498` are **`(0.082, 0.078, 0.031333, 0.247) > 0`**. When `m < 0` and `h_0 <= 0`, fiber size is exactly `q^{-h_0}` (`0` non-zero frequencies).
- **§17 (`sec:row-positive`):** Unsigned tests (`deg(EM) < eps N/2`, `q^{N/2 + o(N)}`), `[z^l] exp(sum_{j>y} z^j/j) = sum_{j<=l} [z^j] exp(-sum_{i<=y} z^i/i)`, `rho(x; z) = omega_0(x/z)/z`, `rho_-(x; z) = -varrho(x/z - 1)/x` — all exact (`[T]`).
- **§18.4 (`cor:row-tworows-small`, `lem:row-tworows-half`):** Both sound (`[T]`), using `kappa_X = kappa^{10}`, `d_0 < 1/(10p)`, and `X equiv F mod J` upper sieve on `Y/J`. Note `cor:row-tworows-small` depends on `th:odd-band` (`§13–14`) and `th:row-tworows` (`§18`).
- **Appendix A (`app:strip`):** Selberg weight `w(pi)/(1 - w(pi)) = 1/(|pi| - 2)` (`|pi| - 2 >= 1` even at `q = 3, deg pi = 1`!), Euler factor `(1 - |pi|^{-1})(1 + (|pi|-2)^{-1}) = (1 - |pi|^{-1})^2 / (1 - 2|pi|^{-1}) = S_q(F)` local inverse (`Suite 6`, `196` checks, `0` violations `[N]`), `G_0(5/2) > 1.70927317`, `1 - log(5/2) > 0`, and `s_0 d_Y + 2H <= .4998 d_Y` giving Hayes error `q^{-.0002 d_Y + o_kappa(N)}`. **Zero flaws found (`[T][N]`).**
- **Note on `BUG-GAP-1` & `BUG-GAP-2` from `S8-2`:** Still required (3-line coset vdC fix in §12.4 L3856; 2-line `eps(C_1, delta, kappa)` fix in §11.5 L3090).

---

## 3. Part B — Equal-Degree Transfer Proof Outline (`[EQ-PATCH-1..4]`, `[T*][N]`)

Unify both targets as **`X + lam Y = F`** with **`X, Y in M_n`** (`d_X = d_Y = n`), **`lam in F_q^*`**, and:
- **Case T (Equal-degree twin primes, `lam = -1`):** `F = -h` with `0 != h in V_n` (`0 <= deg F < n`, including `h = 1` and moving `deg h = n - 1`).
- **Case G (Equal-degree Goldbach, `lam in F_q^* \ {-1}`):** `F = h in (1 + lam) t^n + V_n` (`deg F = n, lc(F) = 1 + lam != 0`). *(Note: `deg h < n` with `lam != -1` has `0` monic solutions because `lc(P + lam Q) = 1 + lam != 0`.)*

### 3.1 Exact Localization of Every Unequal-Degree Hook in Part II

| Section / Lemma | Unequal-degree hook (`P in M_N, Q in M_n`) | Equal-degree replacement (`X + lam Y = F`, `X, Y in M_n`) | Status |
|---|---|---|---|
| `§11.1` `eq:row-res-rows` (L2731–2748) | `deg A = N+iota-v, deg C = n-iota-u, m = N-u-v`, `iota in {0,1}` | `deg A = n-v, deg C = n-u, m = n-u-v`, `A = A_0 + J(t^m + x_0)`, `C = C_0 - lam^{-1} E x_0` (`x_0 in V_m`); **both `A, C` automatically monic!** | **Simplifies** `[T][N]` |
| `§11.1` `eq:row-res-twojets` (L2779) | `K equiv -E' D F / J mod E` | `K equiv -lam^{-1} E' D F / J mod E` (`lam^{-1} in F_q^*` unit) | **Exact** `[T][N]` |
| `§11.3–11.5` Cartier/Hankel | No `F, iota` dependence | Unchanged; apply `S8-2` `[BUG-GAP-2]` | **Unchanged** `[T]` |
| `§12.1–12.4` `th:row-multiple` (L3458–3837) | `h' = h_j + 1 - iota`; `R F/J mod E`; `C - E D_* z^p`; `K(t_1)` | `h' = h_j` (no extra digit!); `lam^{-1} R F/J mod E`; `z -> lam^{-1/p} z` (unique in perfect `F_q`); `K(t_1) = K(0) + K_1 t_1 - lam^{-1} H t_1^2 - lam^{-1} D R F t_1'`; apply `S8-2` `[BUG-GAP-1]` | **Simplifies** `[T][N]` |
| `§13–14` `th:odd-band`, `prop:odd-variance` | `h_0 = h_j + 1 - iota`, `4v <= N+u-delta N`, `d_0 = m+1-iota+r-s` | `h_0 = h_j`, `4v <= n+u-delta n`, `d_0 = m+r-s`, `lam^{-1} F R/J mod E` | **Simplifies** `[T][N]` |
| `§15.1` `lem:row-third-origin` (L4866–5114) | `F in M_{N+1}`, `U in V_N`, `N+1+p deg b_i - s equiv 1 mod p` | **`[EQ-PATCH-2]`** (3 subcases `T1, T2, G` below — handles `p \| n - s` top-term cancellation cleanly!) | **Exact w/ patch** `[T][N]` |
| `§16` `prop:row-res-edge`, `sub:edge-extension` | `iota = 0` top-digit split, `h_0 = R_0 - j' + 1 - iota` | **No top-digit split!** `h_0 = R_0 - j' = m + deg W + deg D'`, `l - h_0 = n - a - deg T - deg W`, `b_0 = lam^{-1} F/T mod B`; apply `[NOTE-5]` | **Simplifies** `[T][N]` |
| `§17` `sec:row-positive` | `M_F` weight `Nn/(q^N S_q(F))`, `q^{-1}` top-digit when `d_Y = n` | Weight `n^2/(q^n S_q(F))`, `Y equiv lam^{-1} F mod EM`, **no `q^{-1}` lost digit** (cancels `q^{-n}` directly!) | **Simplifies** `[T]` |
| `§18` `th:row-tworows` (L5772–6132) | `B'C_2 - BC_1 = F(E_1 - E_2)`, `P_0 q^{1-iota-Delta}`, `iota=1` top-digit match | `B'C_2 - BC_1 = lam^{-1} F(E_1 - E_2)`, `zeta = lam^{-1} F(E_1 - E_2)/(E_1 J_2) mod B`, **no top-digit match**, groups `= P_0 q^{-Delta}`, `nu_pi` identical (`3` for `pi nmid F(E_1-E_2)`, `2` for `pi \| E_1-E_2`, `1` for `pi \| F`), no `F_3` deletion for `q >= 5` | **Simplifies** `[T][N]` |
| `App B` `prop:odd-transfer` | Uniform in any nonzero `H` | `H = lam^{-1} F != 0` (`deg F = 0, 1, ..., n` all valid!) | **Unchanged** `[T][N]` |
| `§19` `sec:odd-pos` & `App A` `app:strip` | `P, Q` coprime automatically (`N != n`) | **`[EQ-PATCH-3]`**: `P = Q` count is `0` (`lam = -1, h != 0`) or `<= 1` (`lam != -1`, contributing `<= n^2/(q^n S_q(F)) = o(1)`); `App A` uses `X equiv lam^{-1} F mod JM` (no extra leading digit) | **Exact w/ patch** `[T][N]` |

### 3.2 Detail of `[EQ-PATCH-2]` — Equal-Degree `lem:row-third-origin` (§15.1)

Choose `s = n/5 + O(p)` with `p | n - s` and `c = (n - s)/p`, so `P = Z + D z_0^p in M_n` and `Q = lam^{-1}(F - P) in M_n` (`Z = (U + b_i^p F)/d^p`, `d = b_i - b_l`, `i < l <= k`, `deg d = deg b_l`). Then `W(D, P) = H_i/d^p` and `W(D, Q) = -lam^{-1} H_l/d^p` where `H_i = W(D, U + b_i^p F)`. Note `D equiv P - F = -lam Q mod M` is a unit mod `M` (since `(PQ, M) = 1`), and `Z equiv F mod M`, `P equiv F + D mod M`. Rename `C`'s top-digit count `h_C` (to avoid clashing with shift `h`). Three subcases exhaust all targets `F`:

1. **Subcase T1 (`lam = -1`, `0 <= deg F < n - 1 - p deg b_k`, incl. twin primes `h = 1`):** Draw `U in M_{n - 1}` (`U equiv -b_k^p F mod M L^p`). For every `i`, `deg(U + b_i^p F) = n - 1`, `lc = 1`, leading `W`-multiplier `n - 1 - s equiv -1 mod p != 0`, so `d = n - 2 - s equiv -2 mod p not equiv -1 mod p`. Also `deg Z = n - 1 - p deg d < n - h_C`. For `F = -1`, `H_i = W(D, U) + D' b_i^p` satisfies `H - K = D'`, and `pi || H, pi nmid D F K` reduces to `pi nmid D' = -W(D, -1)`.
2. **Subcase T2 (`lam = -1`, `n - 1 - p deg b_k <= deg F <= n - 1`):** Fix `c_u in F_q^* \ {-lc(F)}` (always exists since `q >= 3`) and draw `U in c_u t^{n-1} + V_{n-1}` (`U equiv -b_k^p F mod M L^p`). For every `i`, `lc(U + b_i^p F) != 0` (at most one `i` hits `p deg b_i + deg F = n - 1`), and `deg Z <= max(n - 1, p deg b_i + deg F) - p deg b_l < n - h_C`. When `p deg b_i + deg F >= n`, any cancelled top fixed term drops to the first nonzero fixed term (automatically `d not equiv -1 mod p` by exactness `Car(H_i/D^2) = 0`) or to `u_{n-2}` / `u_{n-1}` (multiplier `-1 mod p != 0`).
3. **Subcase G (`lam in F_q^* \ {-1}`, `F in (1 + lam) t^n + V_n`, `deg F = n`):** Draw `U in V_n` (`U equiv -b_k^p F mod M L^p`). For every `i`, `deg(U + b_i^p F) = n + p deg b_i`, `lc = 1 + lam != 0`, and `deg Z = n + p deg b_i - p deg b_l < n - h_C`. Because `p | n - s`, the top fixed term `t^{n + p deg b_i}` cancels in `W(D, U + b_i^p F)` (leaving `deg H_i <= n + p deg b_i + s - 2`). Either some lower fixed term in `[n + s - 1, n + p deg b_i + s - 2]` is nonzero (automatically `d not equiv -1 mod p` by `Car(H_i/D^2) = 0`), or all vanish and requiring the `t^{n + s - 2}` coefficient (`u_{n-1}` has multiplier `-1 mod p != 0`) to be nonzero costs `<= q/(q - 1)`, giving `d = n - 2 - s equiv -2 mod p not equiv -1 mod p`.

*All 3 subcases verified in `Suite 3.4` across `F_3, F_5, F_7, F_9` (`24/24` algebraic checks, `0` violations `[N]`), including `d_rel % p != p - 1`, `P -> P + D I^p Y^p` orbit invariance, and `k = 3` nontrivial `L_k/d_{il}` on `F_3, F_9`. Toy joint-smoothness check `Suite 5` confirmed nonzero simultaneous smoothness of `H_i = W(D, U - b_i^p)` for twin primes `F = -1` (`F_3: 58/150`, `F_5: 18/150`, `F_7: 1/150` pairs `[N]`).*

### 3.3 Coverage of `q = 5, 7`, All `134/134` Listed Open Odd Fields `< 719`, `625`, and Prime Powers (`Suite 4`, `[T][N]`)

- **Field census note:** `[5, 718]` contains **`125` odd primes** (`5` to `709`) and **`10` proper odd prime powers**: the `9` listed (`[25, 49, 121, 125, 169, 289, 343, 361, 529]`) plus **`625 = 5^4 < 719`**, plus `5` char-`3` fields (`[3, 9, 27, 81, 243]`). All **`140`** odd prime powers `< 719` (in fact every fixed odd prime power `q = p^r >= 3`) pass every `p`-dependent inequality:
  - `prop:row-car-marginal` (`p >= 5` Hankel): `2/p - 1/2 <= -1/10 < 0` and `1/p - 0.22 <= -1/50 < 0` (`p = 3` uses ternary branch).
  - `th:odd-band` `eq:odd-size1..3` (at `delta = 1/100`, across `u = 0` and `u = u_max/4 .. u_max` for all `125` odd primes `p = 5..709`): `min(b - p G_lo) = 1.567e-5 > 0`, `min(z_hi - z_lo) = 0.0100 > 0`, `min(c_1) = 0.0346875 > 0`, `min(c_2) = 0.01036469 > 0` (`p = 3` lies inside `th:row-multiple`).
  - `lem:row-tworows-half`: `d_0 = 1/(11p) in (0, 1/(10p))` positive for all fixed `p`.
  - `th:row-tworows`, `lem:row-third-origin`: `r = delta/(8p) > 0`, `c = 4/(5p) > 0` for all fixed `p`.
  - `prop:row-res-edge`, `sub:edge-extension`, `sec:row-positive`, `sec:odd-pos`, `app:strip`: **100% `p`-independent.**
  - **Proper prime powers `q = p^r` (`r >= 2`):** Only perfectness of `F_q` (unique `lam^{-1/p} in F_q^*`), nondegenerate `Tr_{F_q/F_p}` in `e_B`, Hayes RH `eq:hayes`, Weil 1948, and Stickelberger/Pellet `chi_2` over `F_{q^{deg pi}}` are used — all hold for every odd `q = p^r` (verified on `F_9 = F_3[w]/(w^2 + 1)` in `Suite 3` and `Suite 6`, complementing `S8-2`'s `F_9, F_25` checks `[N]`).

---

## 4. Verification Summary (`py -3 -B -I scripts/exp_s15_1_chen_equal_deg.py`, `exit 0`, `8.718s`, `0` Violations)

| Suite | Scope | Checks | Violations |
|---|---|---:|---:|
| `suite_1_app_strip_and_sec19_exact_fraction` | `omega_0`, `§19.2`, `§19.3` (257 rects, 5 groups), `§19.4` + `app:strip` `I_0^*..I_3^*`, `w(t)` exact Simpson, `§16` margins & `[NOTE-5]` | **2,233** | **0** |
| `suite_2_pattern_identities_exact` | `p = (1-mu) sum' mu(S)(1/2-s)`, `mu T = -T`, `p - Z`, `Q + 2 D_4`, `W(Y)`, `W_H(Y \ U)` | **95** | **0** |
| `suite_3_gf_equal_deg_algebra` | `F_3, F_5, F_7, F_9`: row param (`1,228`), `§18` cross/forb (`120`), `prop:odd-transfer` (`6`), `§15.1` T1/T2/G (`24`), `[NOTE-8]` bijection (`1`), `§16` `h_0/m<0` (`48`), diag/`S_q` (`8`) | **1,435** | **0** |
| `suite_4_open_odd_fields_coverage` | `134` listed open odd fields + `625` + `5` char-`3` fields (`140` total `< 719`) | **140 fields** | **0** |
| `suite_5_third_origin_joint_smooth_toy` | Twin-prime `H_i = W(D, U - b_i^p)` joint smoothness (`F_3: 58/150`, `F_5: 18/150`, `F_7: 1/150`) | **450 trials** | **0** |
| `suite_6_app_strip_selberg_identities` | `w/(1-w) = 1/(|pi|-2)`, Euler factor `S_q(F)^{-1}`, `G_0` continuity/monotonicity (`F_3, F_5, F_7, F_9`) | **196** | **0** |

---

## 5. Honest Strategic Implications & Recommended Next Steps

1. **Major strategic pivot check:** For **existence / positive lower density `>= 22/125 = 0.176 > 1/6`** of equal-degree twin primes `Q = P + h` (`deg h < n`, `h != 0`) and equal-degree Goldbach `P + lam Q = h` (`lam in F_q^* \ {-1}`, `h in (1 + lam) t^n + V_n`) at **every fixed odd `q = p^r >= 3`**, the `>= 1/6` positivity machinery of `hexagon:2612.01695v1` transfers cleanly — **no `T_5^{surv}` cancellation is needed for `>= 1/6`!**
2. **Do NOT overclaim:**
   - `hexagon:2612.01695v1` is **unreviewed, primarily AI-generated (`Human understanding: no parts`, `v1` only), and unformalized in Lean**. Before declaring the `134/134` odd-field **existence** problem definitively solved, our team must execute either (a) a clean, standalone human-readable paper writeup incorporating `[BUG-GAP-1]`, `[BUG-GAP-2]`, `[NOTE-5]`, `[NOTE-8]`, and `[EQ-PATCH-1..4]`, or (b) a Lean 4.36 formalization — and **explicitly note `625 = 5^4 < 719`**.
   - **Full asymptotic `1 + o(1)`** (`G_q^{eq} ~ q^n S_q(h)/n^2`), **uniformity in `q`/`p`**, and **effective `n_0(q)`** remain **completely open** — `T_5^{surv}` stays essential if the goal is `1 + o(1)` rather than `>= 1/6`!
3. **Zero-overlap radar note:** Re-confirm `S8-2`'s `[NOTE-7]` that `frontier_radar/radar_state.json` should list `hexagon:2612.01695v1` as `unrefereed_ai_assisted` (NOT `unrefereed_human`). Do not edit KB/radar files inside this wave.
