# Wave S16-1: Hostile Red-Team Audit of `S15-1` (`BREAKTHROUGH_EQUAL_DEG_POSITIVITY`) & `hexagon:2612.01695v1` Part II

- **Author:** `nap`
- **Role:** Hostile *Annals of Mathematics* referee audit (zero shared helper code with `S15-1`).
- **Primary source fetched live & verified verbatim:** Sihan Chen, *Critical polynomials and factorization patterns*, `hexagon:2612.01695v1` (`critical_polynomials.tex`, 7,349 lines, 318,086 bytes, zip source archive fetched live from `https://hexagonmath.org/src/2612.01695v1` via `/abs/2612.01695`; **strictly `hexagon:` ID, NOT `arXiv:`**). Landing page banner confirmed: *"Primarily AI-generated text / Human understanding: no parts"* (*"Declared AI tools: OpenAI ChatGPT 6.3 Astra"*). Temporary `scratch_src/` deleted before completion.
- **Tags:** `[T]` = rigorously verified proof/identity/exact rational bound (classical dependencies: function-field RH / Hayes characters `[Goro, Lemma 3.1]`, Weil 1948, elementary linear algebra, PNT); `[T*]` = transfer/theorem intact pending independent human review or Lean formalization of the unreviewed AI-generated `hexagon:2612.01695v1` Part II plus the documented minor patches; `[N]` = fresh pure-stdlib Python 3 check (`py -3 -B -I scripts/redteam_s16_1_equal_deg.py`, `exit 0`, `20.914s`, `1,266/1,266` checks, `0` violations); `[X]` = minor defect/wording slip caught by this audit (with exact 1-line fix).
- **Epistemic classification:** `新归约 / 条件性突破` — mathematically unconditional (no unproven conjectures; classic RH and Dirichlet GRH are proved by Alpöge Nov 2026, Lean FRO verified, peer review pending; Chen Part II uses only function-field RH + Weil 1948), but **`[T*]` conditionally awaiting full human/Lean verification of `hexagon:2612.01695v1` Part II** and the minor patches listed below. **Does NOT give `1 + o(1)`**, uniformity in `q`/`p`, or effective `n_0(q)`.
- **Reproducibility:** `py -3 -B -I scripts/redteam_s16_1_equal_deg.py` (fresh standalone script, `0` shared code with `exp_s15_1_chen_equal_deg.py`; output in `results/s16_1_results.json`; after `scratch_src/` cleanup the raw-TeX line scan skips gracefully while all algebraic, enumeration, and `Fraction` suites still run and exit `0`).

---

## 1. Executive Verdict

**Verdict: `CONFIRMED_EQUAL_DEG_POSITIVITY`**

All **10 hostile attack checkpoints** survive with **zero fatal bugs** in `hexagon:2612.01695v1` Part II and **zero structural obstructions** to the equal-degree positivity transfer (`liminf >= 22/125 = 0.176 > 1/6`, unrounded `0.20112836`) for both:
- **Equal-degree twin primes:** `Q = P + h`, `P, Q in P_n`, `0 != h in V_n` (`lam = -1`, `F = -h`), uniform in `h` (incl. `h = 1` and moving `deg h = n - 1`).
- **Equal-degree Goldbach:** `P + lam Q = h`, `P, Q in P_n`, `lam in F_q^* \ {-1}`, `h in (1 + lam) t^n + V_n`, uniform in `h`.

However, our hostile audit **DID catch real minor defects in `S15-1`'s writeup** (all trivially fixable in 1 line, zero structural damage) and **refined `S15-1`'s `[NOTE-8]`**:

| ID | Severity | Location | Exact Defect Found | Fix | Tag |
|---|---|---|---|---|---|
| **`[EQ-PATCH-2a]`** | **Real minor bug in `S15-1`** | `S15-1` `[EQ-PATCH-2]`, Subcases `T1` & `T2` | Draws `U in M_{n-1}` (`T1`) or `U in c_u t^{n-1} + V_{n-1}` (`T2`) while keeping `h' = p deg d`. Then `U_1 - U_2 in V_{n-1}` yields `Z_1 - Z_2 in I V_{n-1-ell}`, **1 dimension short** of `I V_{n-ell}`! Explicit `F_3` toy enumeration (`n=9, s=3, c=2, d=-t, h'=3`): hits only **`243/729` (`1/3`)** of each `h'=3` subclass because `[t^{n-1-p deg d}] P` is rigidly fixed to `lc(Z) + [t^{n-1-p deg d}](D z_0^p)`. | Set **`h' = p deg d + 1`** and **`h_+ = (p+1)(p deg L + 1) + h_{j+a}`** in `T1` & `T2` (verified **`243/243` exact mult `1`** in `F_3`!) — OR draw `U in V_n` in all 3 subcases with `u_{n-1} != 0` / `!= -lc(F)` costing `<= q/(q-1)`. | `[X][T][N]` |
| **`[EQ-PATCH-2b]`** | **Minor wording slip in `S15-1`** | `S15-1` line 113 (`T2`) | Claims fallback to `u_{n-2}/u_{n-1}` has *"multiplier `-1 mod p != 0`"*, and says top term cancels when `p | deg F`. Actually in `T2`, `u_{n-1} = c_u` is fixed; when `[t^{n+s-2}] W(D, b_i^p F) = c_u` (constructed explicitly in `F_3`!), fallback hits **`u_{n-2}`** with multiplier **`n - 2 - s ≡ -2 mod p != 0`**, giving **`d = n - 3 - s ≡ -3 mod p != -1 mod p`** (valid for ALL odd `p >= 3`, incl. `p = 3` where `-3 ≡ 0 != 2 mod 3`). Also top fixed term cancels iff **`deg F ≡ s ≡ n mod p`** (not `p | deg F`). | Replace wording: `deg F ≡ s mod p`; fallback `u_{n-2}` has multiplier `-2 mod p != 0`, `d ≡ -3 mod p != -1 mod p`. | `[X][T][N]` |
| **`[NOTE-8-REFINE]`** | **Precision correction to `S15-1` `[NOTE-8]`** | `critical_polynomials.tex` `L4943, L4947, L5036, L5050, L5063` | `[NOTE-8](1)` (`L4947`: `h'` includes `C`'s `h_C` digits) and `[NOTE-8](3)` (`L5063`, cited as `L5062` in `S15-1`: prints `(1+r)|I|/phi(I)`, missing one `(1+r)` factor vs `eq:row-multiple-affine`) are **CONFIRMED**. However `[NOTE-8](2)` (`L5050` `X in V_{N-ell}` and `L5036` `h_+`) is **NOT a bug in Chen**: `L4943` specifies *"the first `h'` digits"* (total, since `p deg d >= p(h_C+3) > h_C`), so `L5050`, `L5074`, and `L5036` are internally consistent as written in `2612.01695v1`. | Keep `L4947` & `L5063` wording fixes; drop unnecessary `-h` / `a >= ceil(h/p)` patch for Chen's original proof (keep `+(p+1)` only for `T1/T2` via `[EQ-PATCH-2a]`). | `[T][N]` |
| **`[NOTE-9]`** | **Minor wording nuance (non-bug)** | `L6163` (`cor:row-tworows-small`) vs `L6322` (Rule 3) & `L6512` (`§19.3`) | `cor:row-tworows-small` (`L6163`) is stated for `0 <= u <= .45`, whereas `§19.3` (`L6512, L6531`) applies deletion up to `b = .49`. Safe because `§19.3` invokes **Rule 3** (`L6322–6341`), which drops `.45` and calls `th:row-tworows` (`L5681`) and `th:odd-band` (`L3887`) directly (both valid through `1/2 - margin`; comparison signed tail valid through `.51` at `L5631`). | Document explicitly in any clean writeup/Lean spec that Rule 3 holds for `0 <= u <= .49` (or `<= 1/2 - margin`). | `[T]` |
| **`[NOTE-10]`** | **Sign/associate precision (non-bug)** | `L4923` (`lem:row-third-origin`) | For `i < l`, `d = b_i - b_l` has `lc = -1` (hence `lc(Z) = -1` in `T1`); `P = Z + D z_0^p` remains monic of degree `n` since `deg Z < n - h_C`, and `Z ≡ F mod M` still holds since `(b_i^p - b_l^p)/d^p = 1`. | None required (cf. `L4901` *"monic associates understood"*). | `[T][N]` |

*Status of `S8-2`'s patches in `2612.01695v1`:* `[BUG-GAP-1]` (`L3856`), `[BUG-GAP-2]` (`L3090`), and `[NOTE-5]` (`L5321`) are all re-verified verbatim and remain strictly required, fixable in 1–3 lines, with **zero cascading breakage**.

---

## 2. Ten-Point Hostile Attack Audit

### Attack 1 — `F = -1` (`h = 1`), `F' = 0`, `F = (-1)^p` across ALL 7,349 lines (`[T][N]`)
- **Full-text scan of `critical_polynomials.tex` (7,349 lines):**
  - `F'` in Part II (`L2719–7349`): **`0` hits**. (Single hit in Part I is `L1594`, explicitly noting *"remains true even for `F' = 0`"*.)
  - `\deg F` in Part II: **`0` hits**. `F(0), F(1)`, `squarefree F`, `nonconstant F` in Part II: **`0` hits**.
  - `W(\cdot, F)` in Part II: **2 hits** (`L4909`: `H_i = W(D, U + b_i^p F)`; `L4979`: `K != 0 mod pi <=> W(D, F) != 0 mod pi`). When `F' = 0` (e.g., `F = -1`, `F = t^p`, `F = (t+1)^p`, `F = (1+w) t^p`), `W(D, F) = -D' F != 0` for prime `D` (`D' != 0`), and at `pi nmid F`, `W(D, F) != 0 mod pi <=> D' != 0 mod pi` (exact probability `1 - |pi|^{-1}`).
  - All `18` `F/` uses (`K ≡ -lam^{-1} E' D F / J mod E`, `F/J mod E`, `F/A mod J`, `F/T mod M`) and all `6` `F(E_1 - E_2)` uses require only `F != 0` and `(EJ, F) = 1` (or `T | F`).
  - Verified across **`107/107`** algebraic checks over `F_3, F_5, F_7, F_9, F_25` (`0` violations).

### Attack 2 — Shared top `h_C` digits of `P` and `Q = P + h` when `deg h < n - h_C` (`[T][N]`)
- When `lam = -1` and `deg F < n - h_C`, `P` and `Q = P - F` indeed share identical top `h_C` digits.
- **§§11.1, 12:** `A = A_0 + J x, C = C_0 + E x` (`x in V_m`, `m = n - u - v`) keeps both `A, C` automatically monic; `K = W(ED, CR)` only inspects `C`'s digits (never `A`'s); `J |-> F/J mod E` stays injective for `F = -1` (since `deg J = u <= v = deg E`); `K(t_1) = K(0) + K_1 t_1 - lam^{-1} H t_1^2 - lam^{-1} D R F t_1'` holds identically.
- **§15.1:** `D ≡ P_C - F = -lam Q_C mod M` is a unit; `pi` in `[rho N, tau N]` has `6 tau N < s/3` while `h_C` is fixed, so `P` and `D` jets mod `pi_1^3 pi_2^3` remain uniform. `D nmid PQ` costs `<= 2 q^{-s}`.
- **§16, §17, §18, §19, App A:** `J' C' ≡ -lam^{-1}(F/T) mod M` has no top-digit split (`iota` eliminated); `M_F` weight `n^2/(q^n S_q(F))` loses no `q^{-1}` digit; `B' C_2 - B C_1 = lam^{-1} F(E_1 - E_2)` and `zeta = lam^{-1} F(E_1 - E_2)/(E_1 J_2) mod B` hold verbatim; `X ≡ lam^{-1} F mod JM` has no extra leading digit.
- Verified across **`332/332`** finite-field checks on `F_3, F_5, F_9` (`0` violations).

### Attack 3 — Hostile attack on `[EQ-PATCH-2]` (`§15.1` `lem:row-third-origin`) (`[X][T][N]`)
- **`p deg d >= h_C` for all `i < l <= k`:** `b_1 = 1, b_{a+1} = b_a + t^{h_C + 3} M L_a` implies `deg(b_l - b_i) = deg b_l >= h_C + 3 + deg M`, so `p deg d >= 3(h_C + 3) > h_C` for every pair `i < l` (`24/24` checks, `0` violations).
- **`H_i - H_l = d^p W(D, F)` shared top digits:** For `F = -1`, `H - K = D'` (degree `<= s - 1` vs `deg H = n + s - 2`), so `H_i, H_l` share their top `n - 1 - p deg d` digits. This breaks **nothing**:
  - `L4937–4939` uses only linearity of expectation `E[N_smooth] >= k delta_0 > 2` (completely immune to correlation!).
  - `L5016–5022` keeps a simple prime `pi || H` with `pi nmid D F K` (so `pi nmid D'`, hence `pi nmid K`); shared primes `varpi | gcd(H, K)` give bounded `<= 1` functions of `Y mod varpi`, safely absorbed into `Q_i`.
  - `eq:row-third-origin-tail` (`L5045–5094`) depends only on `1`-boundedness and `P -> P + D I^p Y^p` invariance, never on `H_i - H_l`.
  - `a_{il} <= 2` holds identically on unit subclasses of `D mod I` (with `a_{il} = 0` off units) since `deg I <<_{k, C_1} q^j` and new primes have `deg pi > j`.
- **Caught `[EQ-PATCH-2a]` (1-digit shortfall in `S15-1`'s `T1`/`T2`):** With `U in M_{n-1}` (`T1`) or `U in c_u t^{n-1} + V_{n-1}` (`T2`) and `h' = p deg d`, `dim(Z_diff) = n - 1 - deg(ML^p) = 23` vs `dim(P_subclass) = n - ell = 24` (at `n=36, h_C=1, M=1, deg d=4`). Explicit `F_3` enumeration (`n=9, s=3, c=2, d=-t`): `h'=3` hits **`243/729`** (`1/3`), whereas **`h'=4` (`p deg d + 1`) hits `243/243` with uniform multiplicity `1`**! Chen's original (`U in V_N`) and `S15-1`'s `G` (`U in V_n`) both have `gap = 0`.
- **Caught `[EQ-PATCH-2b]` (`T2` wording slip):** Explicit `F_3` collision (`n=9, s=3, b_2 = 1+t, F = t^6 + 2 t^5`) cancels `[t^{11}]` and `[t^{10}]`, confirming `u_{n-2}` multiplier `n - 2 - s ≡ -2 mod p != 0` and `d = n - 3 - s ≡ -3 mod p != -1 mod p` (even at `p = 3`). Also confirmed `deg F ≡ s mod p` is the exact cancellation criterion (not `p | deg F`).
- **Exact `G` edge cases (`F = (1+lam) t^n` with `p | n` so `F' = 0`, `F = (1+lam) t^n + 1`, `lam = w` in `F_9, F_25`):** Top fixed term cancels (`deg H_i <= n + p deg b_i + s - 2`), `d_rel % p != p - 1`, `rk(W(D, V_{n-i})) - 1 = L - i - s - a_*` matches identically (`6 == 6` in `G`, `5 == 5` in `T2` over `F_3`).
- **`228/228` checks, `0` violations** (defects logged explicitly in `s15_1_defects_found`).

### Attack 4 — `§17` `M_F` & `S_q(h)` normalization vs exact small-`(q, n)` enumeration (`[T][N]`)
- Exact weight is `w_F = n^2 / (q^n S_q(h))` — **zero hidden factor of `2` or `q`** (no norm-`2` prime at odd `q >= 3`, and `Y in M_n` eliminates the `q^{-1}` top-digit factor).
- `S_q(h) >= S_q(1) > 0` certified with explicit tail lower bound (`d > s_max`):
  - `F_3`: `S_3(1) = 0.39610524` (tail LB `0.39610428`, `s_max = 9`)
  - `F_5`: `S_5(1) = 0.70954590` (tail LB `0.70954433`, `s_max = 6`)
  - `F_7`: `S_7(1) = 0.81270731` (tail LB `0.81270600`, `s_max = 5`)
  - `F_9`: `S_9(1) = 0.86255950` (tail LB `0.86255628`, `s_max = 4`)
- Brute-force exact counts `G_q^{twin}(n; h)` and `G_q^{eq}(n; lam, h)` divided by `q^n S_q(h)/n^2` (`74/74` checks, `0` violations; mean ratios at largest `n`):
  - `F_3` (`n = 8`): mean ratio **`0.9707`** (e.g., `h = 1`: `36 / 40.607 = 0.8865`; `lam = 1, h = 2 t^8 + t + 1`: `246 / 242.458 = 1.0146`)
  - `F_5` (`n = 6`): mean ratio **`0.9939`** (note `diag_P_eq_Q = 1` observed at `lam = 1`, confirming `[EQ-PATCH-3]`)
  - `F_7` (`n = 5`): mean ratio **`1.0304`**
  - `F_9` (`n = 4`, incl. `lam = w` non-`F_p` unit): mean ratio **`0.9556`** (note `diag_P_eq_Q = 1` observed at `lam = w`)
- `diag_P_eq_Q` is identically `0` for all `lam = -1, h != 0` and `<= 1` for all `lam != -1` (`<= n^2/(q^n S_q(h)) = o(1)`).

### Attack 5 — `X <-> Y` symmetry in `§19` (`sec:odd-pos`) (`[T][N]`)
- `X + lam Y = F <=> Y + lam^{-1} X = lam^{-1} F` maps Case T to Case T (`lam^{-1} = -1`, `-F = h in V_n`) and Case G to Case G (`lam^{-1} != -1`, `lam^{-1}(1 + lam) = 1 + lam^{-1} != 0`), leaving `S_q(F)` invariant.
- All 4 Rules (`§19.1`), `U_{(.499, 1/2]}` complementation (`b_2(A) = mu(A) f(1 - m(E))`, `|b_2| <= 1`), `M x M`, and `H x M` hold identically for either ordering (`d_X = d_Y = n` removes the `iota` asymmetry completely).

### Attack 6 — `S8-2` `[BUG-GAP-1]`, `[BUG-GAP-2]`, `[NOTE-5]` & `S15-1` `[NOTE-8]` (`[T][N]`)
- **`[BUG-GAP-1]` (`L3856`):** Confirmed verbatim (`exceeds the sum of their degrees` across `L3856–3857`). Coset-decomposition vdC tested directly on `F_3` with **`M = 5 < d_1 + d_2 = 6`** (`d_1 = d_2 = 3, deg pi_0 = 2`), additive twist `psi(w)`, and quadratic character `chi_2(w mod pi_0)`: `|E|^4 = 6.6e-7 <= 0.44993141 = RHS_vdC`, exact 4-shift distinctness **`48/81 = 16/27`**, and Step 1 eliminates `psi(w)` immediately. Margins `M - max d_i >= 0.93 c >> deg pi_0` hold at all 4 call sites (`th:row-multiple`, `th:odd-band`, `lem:row-third-origin`, `th:row-tworows`).
- **`[BUG-GAP-2]` (`L3090`):** Confirmed verbatim (`q^{-(h - deg G)/2 + o(N)}`). Fixing `eps = (z - eta_0)/(4 C_1) > 0` before `N -> inf` gives exponent `<= -(z - eta_0)/4 < 0` for every fixed `C_1`, with zero cascading breakage into `lem:row-multiple-jets` or `lem:odd-proj` (which uses `eq:odd-pattern` `L4035`, already letting `eta -> 0`).
- **`[NOTE-5]` (`L5321`):** Confirmed verbatim (`\mu = -\mu_s * \mu_s * 1 + \mu_l * \mu_l * 1` omits `+ 2 \mu_s`). Verified over `F_5` exact for all `deg > floor(l/3)`, failing by `2 mu_s(t) = -2` at `deg = 1, l = 3`.
- **`[NOTE-8]`:** See `[NOTE-8-REFINE]` above. Also verified `L3808–3812` (`th:row-multiple`): polynomial zero bound `2 q^{-min(ell, d)} <= 2 q^{-T/2}` holds even when `deg pi > ell = floor(Delta/p) - 1` and even when `H ≡ K_1 ≡ 0 mod pi` (since `pi nmid DRF`).

### Attack 7 — `§19.1` full `[0, 1/2]^2` partition & `kappa` limit order (`[T][N]`)
- `L = [0, .24)`, `M = [.24, .49)`, `H = [.49, 1/2]` partition `[0, 1/2]` exactly; all 9 boxes of `[0, 1/2]^2` are covered with zero boundary slivers: `L x L` (Rule 2), `H x H` (Rule 4: `6.37 > 6`), `L x (M ∪ H)` & `(M ∪ H) x L` (Rule 1 + `lem:row-tworows-half`), `M x M` (exact union of `i, j in {24..48}`, diagonal `i = j` conservatively double-counted in upper bound), `H x M` & `M x H` (Rule 4 on `[.417, .49)`, Rule 3 + `lem:row-tworows-half` on `[.24, .36]`, `app:strip` on `[.36, .417]`).
- `U_{(.499, 1/2]} x Z_{(.45, 1/2]}` and `U_{(.499, 1/2]}^2` map to `[.45, .5] x [.5, .501)` and `[.5, .501)^2`, strictly inside `sub:edge-extension`'s `[.4188, .502]^2` with `v >= .498` (exact min margins `(0.082, 0.078, 0.031333, 0.247) > 0`).
- Limit order is strictly `liminf_{n -> inf} inf_F` at fixed `kappa`, then `kappa -> 0^+`; `M_F(p, p)` is independent of `kappa` for `0 < kappa < 1/2` (`n >= 3`).
- `p = (1 - mu) sum' mu(S)(1/2 - s)`, `mu T = -T`, `p - Z`, and `Q + 2 D_4 = p` (incl. `s = 1/2` ties and `(.24, .24, .52)`, `(.25, .25, .50)`, `(1/4)^4`) all verified identically (`0` violations).

### Attack 8 — Independent exact `Fraction` recomputation (`365/365` checks, `0` violations `[T][N]`)
All logarithms certified via the 20-term rational series with remainder `2 w^{41}/(41(1 - w^2))` (`app:strip` `L7090–7098`). Exact match to `S15-1` and `hexagon:2612.01695v1`:

| Quantity | Independent `Fraction` Bound | Paper Claim | Match |
|---|---:|---:|:---:|
| `omega_0(u)` (`u >= 2`) | `v*ln_hi(v) < 1` at `v=1/.568`; `(1+ln2_hi)/3 < .568` | `< .568` | Exact |
| `§19.2`: `D_4` / `W` / `2 D_4 W` | `0.00023936` / `20.60359336` / **`0.00986339`** | `< .00024` / `< 20.61` / `< .011` | Exact |
| `§19.3`: `24–28` / `29–33` / `34–38` | `0` / `0.00582027` / `0.05684233` | `0` / `.0059` / `.0569` | Exact |
| `§19.3`: `39–43` / `44–48` / total (`257/325` rects) | `0.06169633` / `0.12550455` / **`0.24986348`** | `.0617` / `.1256` / `< .251` | Exact |
| `app:strip`: `16(1 - log 2)^2` / `M_0(3/2)` | `1.50653844` / `0.71849283` | `< 1.51` / `< .73` | Exact |
| `app:strip`: `I_0^*` / `I_1^*` / `I_2^*` / `I_3^*` | `2.85992583` / `6.02621817` / `3.07596331` / `5.55867201` | `2.861` / `6.027` / `3.077` / `5.560` | Exact |
| `app:strip`: `sum I_k^*` / strip (`18` / exact) | **`17.52077933`** / `0.14353020` / `0.13970894` | `17.525 < 18` / `< .15` | Exact |
| **Final lower bound** | **`22/125 = 0.176`** (unrounded **`0.20112836`**) | **`.176 > 1/6`** | **Exact** |

Also confirmed exact `w(t) >= 0`, `w(t) = c - t` on `[.36, .417]`, exact Simpson integral `int w = H_1 = 41687/4000000`, exact tail `int_x^A w = ((c-x)^2 + D + (r')^2/12)/2 <= H_2(x)` (`D < 0`), `G_0(5/2) > 1.709`, `log(5/2) < 1`, and all `§19.3` minimum safety margins (`>= 0.0001`).

### Attack 9 — `q = 3` (`§18.1`), proper odd prime powers (`F_9, F_25`), `q = 625` census (`[T][N]`)
- **`q = 3` (`§18.1 eq:row-tworows-V`):** Degree-4 `E_1 != E_2` enumeration confirms exact retention rule (`pi | E_1 - E_2` for all linear `pi nmid F`): `twin F = -1` retains `30/306` pairs (`t(t+1)(t+2) | E_1 - E_2`); `lam = 1, F = 2 t^4` retains `66/306` pairs (`(t+1)(t+2) | E_1 - E_2`). Both leave positive density and `V >= 3^{-3} (1 + y_Y)^{-3}`.
- **Proper odd prime powers `F_9 = F_3[w]/(w^2 + 1)`, `F_25 = F_5[w]/(w^2 - 2)` with non-`F_p` unit `lam = w`:** Unique `lam^{-1/p} in F_q^*`, semilinear `Car(w Z) = w^{1/p} Car(Z)`, `W(E D_*, C - lam^{-1} E D_* z^p) = R^{p-2} K`, and constant-sign Pellet identity `chi_2(Res(pi, C_z)) = const * chi_2(Norm(z(alpha) - beta))` over `F_{q^2}` all verified with `0` violations.
- **Census `< 719`:** `[5, 718]` has **`125` odd primes** (`5..709`) + **`10` proper odd prime powers** (`[25, 49, 121, 125, 169, 289, 343, 361, 529, 625]`, i.e., `9` listed + `625 = 5^4`) + `5` char-`3` fields (`[3, 9, 27, 81, 243]`) = `140` total odd prime powers `< 719`. All `125` odd primes `p = 5..709` pass `prop:row-car-marginal` (`min = 1/10, 1/50`) and `eq:odd-size1..3` at `delta = 1/100` (`min(b - p G_lo) = 1.566976e-5 > 0`, `min(z_hi - z_lo) = 0.01 > 0`).

### Attack 10 — Final Binary Verdict & Remaining Risk
- **Verdict:** **`CONFIRMED_EQUAL_DEG_POSITIVITY`** (`[T*][N]`).
- **What IS confirmed:** Equal-degree twin primes and equal-degree Goldbach inherit the exact `22/125 = 0.176 > 1/6` positivity lower bound at every fixed odd prime power `q = p^r >= 3` (including `q = 3, 5, 7`, all `125` primes in `[5, 709]`, the `9` listed powers, `625`, and char `3`), once `[BUG-GAP-1]`, `[BUG-GAP-2]`, `[NOTE-5]`, `[NOTE-8-REFINE]`, `[EQ-PATCH-1..4]`, and **`[EQ-PATCH-2a/2b]`** are applied.
- **What is NOT confirmed yet:** `hexagon:2612.01695v1` remains an unreviewed, unformalized AI-generated `v1` preprint (`Human understanding: no parts`). Do **not** upgrade `[T*]` to `[T]` until a clean standalone human-verified manuscript or Lean 4.36 formalization closes Part II. Moreover, **full asymptotic `1 + o(1)`**, **uniformity in `q`/`p`**, and **effective `n_0(q)`** remain open (requiring `T_5^{surv}`).
