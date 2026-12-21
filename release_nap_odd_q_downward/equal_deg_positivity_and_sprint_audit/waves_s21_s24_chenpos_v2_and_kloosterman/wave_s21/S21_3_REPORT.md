# S21-3 Hostile Primary-Source Audit: `arXiv:2610.20242v2` (Lü–Wang–Wu) and `zenodo:25208409` (Richard Xu)

- **Author:** `nap`
- **Verdict:** **`SOUND_BUT_A1_BLOCKED`**
- **Epistemic Tags:** `[T]` rigorously proved / machine-verified statement checked directly; `[T*]` heuristic / unformalized structural derivation requiring dedicated verification; `[N]` exact or numerical pure-Python stdlib verification (`scripts/exp_s21_3_lww_xu_audit.py` -> `results/s21_3_results.json`); `[X]` open / unverified / blocked.
- **Academic Baseline (2026-12):** Classical RH and Dirichlet GRH over `Z` are established via Levent Alpöge's Lean 4 proof (2026-11-20, Lean FRO verified 2026-11-21; journal peer review and Mathlib integration pending). Identifier systems are strictly separated (`arXiv:` vs `zenodo:` vs `hexagon:`).
- **Artifacts Audited Live via HTTP (Zero Memory Recall; Temp Copies Deleted After Audit):**
  - `arXiv:2610.20242v2` (`20261119.tex`, 4,588 lines; G. Lü, Z. Wang, J. Wu, revised 2026-11-19).
  - `zenodo:25208409` (`draft-2026-12-12.pdf`, 74 pages; R. Xu, 2026-12-14) and its linked Lean 4.36.0 repository `sx349/goldbach-small-cofactor-asymptotic-lean` (496 `.lean` files total; 480 reachable modules, 118,857 lines).

---

## 1. Executive Summary (Bottom Line Up Front)

1. **No fatal bug found in either preprint.** `[T]`/`[N]` The core parity-breaking engine in `arXiv:2610.20242v2` (Lü–Wang–Wu, **LWW**) and its moving-shift adaptation in `zenodo:25208409` (Xu) **genuinely bypass the Selberg parity barrier** on `sum_{p <= x} mu(p + 2) = o(pi(x))` and on `N = p + a*q` (`a = p_1 ... p_K <= exp(2K (log N)^{1/5}) = N^{o(1)}`). Three minor, easily repairable presentation slips were found in `arXiv:2610.20242v2` (none fatal); none affect Xu's Lean formalization.
2. **Independent Lean 4.36.0 static audit of `zenodo:25208409` passed cleanly** (`0` `sorry`/`admit`/`axiom`/`unsafe`/`native_decide`/`extern`/`implemented_by` across all 480 reachable modules, 118,857 lines). `[T]` However, per Xu §14.3, independent human review of the Lean statements against informal prose is still pending, and local `lake build` was not re-executed during this Gate-0 audit.
3. **Hard Block at Binary Goldbach `1+1` (`a = 1`, `K = 0`) — and even at `K = 1, 2`.** `[T]`/`[N]` The mechanism **cannot** reach `N = p_1 + p_2` for three independent structural reasons: (i) Cauchy–Schwarz dispersion becomes pure diagonal (`Q_1 >= c X L^2`) when `|A| = 1`; (ii) Ramaré cofactor removal (`prop:rem`) fails identically on primes `q` because `omega_i(q) = 0`; (iii) the operator-moment inequality system admits no solution for `K = 1` or `K = 2` at any prime scale.
4. **Two Positive `[T*]` Spin-Off Leads Found:**
   - **(Z, `[T*]`):** Under established Dirichlet GRH, replacing LWW/Xu's prime bands `(exp(L^{a_i}), exp(2L^{a_i})]` by `(L^{C_i}, L^{2 C_i}]` (fixed large geometric exponents `C_1 < ... < C_K`) appears to satisfy every inequality in Xu's proof, suggesting a tightening from `a <= exp(2K (log N)^{1/5})` to **polylogarithmic cofactor `a <= (log N)^{C_tot}`** (still huge `K >= 300+`, NOT `a = 1`).
   - **(`F_5[T]`, `[T*]`):** The exact same `SL_2(F_5[T])` determinant engine (`bMA - aM'A' = a - b`, shift `1`, zero conjugation needed, unconditional Weil RH!) transfers structurally to `S_core = sum_{JC-MA=1} w(J) w(M) mu(A) mu(C)` in `hexagon:2612.03481v3` **if and only if** `C` (or `A`) is NOT `q^{0.01 n}`-rough. That support condition must be verified in `hexagon:2612.03481v3` before launching any wave.

---

## 2. Exact Parity-Breaking Mechanism & Gate-1 Selberg Parity Mimic Test

### 2.1 How LWW and Xu Actually Bypass Selberg's Parity Barrier `[T]`

Both papers factor the shifted integer (`p + 2` in LWW, `N - p` in Xu) through a multiplicative family of squarefree **marked products**
$$a = p_1 \cdots p_K \in \mathcal{A}, \qquad p_i \in \mathcal{P}_i = (\exp(L^{a_i}),\, \exp(2 L^{a_i})], \qquad \tfrac{1}{10} < a_1 < \cdots < a_K < \tfrac{1}{5},$$
with $V_i = \sum_{p \in \mathcal{P}_i} p^{-1} = \log 2 + o(1)$ (excluding $p \mid N$ in Xu).

1. **Vaughan's identity (twisted by $R_Z$, $Z = \exp(L^{0.24})$, $U = V = x^{1/5}$):**
   Splits $\sum_{x < n \le 2x} \Lambda(n) F(n) = T_1(F) - T_2(F) + T_3(F) + O(\|F\|_\infty Z)$.
   - In LWW: $F(n) = \mu(n+2) \mathcal{W}(n+2)$, where $\mathcal{W}(m) = \prod_{i=1}^K \rho^{\omega_i(m)-1}\omega_i(m)/V_i$ selects factorizations $mn+2 = ah$.
   - In Xu: $F(n) = \mathbf{1}_{(n,N)=1} \sum_{a \in \mathcal{A}, a \mid N-n} c((N-n)/a)$ for $c = c_P - c^*$ (prime indicator minus $Z$-rough sieve model).
2. **Type II Cauchy–Schwarz elimination of the cofactor $h$ (LWW eq. (4.7); Xu §6):**
   Write $mn + 2 = ah$ (resp. $N - mn = ah$), pull $\mu(h)$ (resp. $c(h)$) **outside**, and apply Cauchy–Schwarz over $h$:
   $$|T_Y|^2 \ll \frac{X}{Y}\, Q_Y, \qquad Q_Y = V^{-2} \sum_{a, b \in \mathcal{A}} \eta\!\left(\frac{a}{Y}\right)\eta\!\left(\frac{b}{Y}\right) \sum_{\frac{mn+2}{a}=\frac{rs+2}{b}} \alpha_m \overline{\alpha_r} \beta_n \overline{\beta_s}$$
   (with $N - mn, N - rs$ in Xu). **Crucial insight:** Cauchy–Schwarz discards the cofactor weight $f(h)$ completely! Only $|f(h)| \le 1$ is used.
3. **Circle-method split $Q_Y = Q_Y^{\mathrm{maj}} + (Q_Y - Q_Y^{\mathrm{maj}})$:**
   - **Major arcs $Q_Y^{\mathrm{maj}}$:** Controlled using cancellation of $\alpha_m = \mu(m) R_Z(m) m^{-s}$ against characters $\chi$ of modulus $k \le 2L^{A_0}$ (LWW, unconditionally via `[MSTT]` Lemma 3.9(ii) + `[MR16]` Lemma 8 sparse mean square) or modulus $kN$ (Xu, via Dirichlet GRH consequences `(E1)` and `(E2)`). Note: **this is where `mu(m)` from Vaughan's identity provides genuine cancellation.**
   - **Minor arcs $Q_Y - Q_Y^{\mathrm{maj}}$:** Uses the Helfgott–Radziwiłł / Pilatte / OpenAI `PD` **operator-moment method** on primitive vectors $P = (Dbm, s)^T$, $Q = (Dar, n)^T$ (with $D = \prod_{i=1}^K \prod_{j=1}^J p_{i,j}$, $J = \lfloor L^{0.01}\rfloor$), moment order $R = \lceil L^{1/2}/2 \rceil$. Does **not** use any arithmetic property of $\alpha_m, \beta_n$ beyond $|\alpha_m|, |\beta_n| \le L^C R_Z(\cdot)$ (and coprimality to $N$ in Xu).
   - LWW conjugates $t = 2(a-b)$ to $t' = b - a$ via $T = \bigl(\begin{smallmatrix}1 & 0 \\ 1/2 & -1/2\end{smallmatrix}\bigr)$ (`det T = -1/2`); Xu works directly with the determinant-$N$ lattice $g_P = \bigl(\begin{smallmatrix}u & c \\ v & d\end{smallmatrix}\bigr)$ (`vc ≡ -N mod u`, `det g_P = N`) and removes primes $p \mid N$ globally above $\exp(c_1 L^{0.85})$ via Lemma 7.2 + 4-layer Bonferroni.
4. **Where the parity is actually broken (LWW `prop:rem` vs Xu §4–§5):**
   - Because $T_3(F)$ vanishes for **every** bounded cofactor weight $f(h)$, the **Type I sums $T_1(F) - T_2(F)$** (evaluated via Bombieri–Vinogradov on moduli $qr \le x^{2/5+o(1)}$) do **100%** of the work distinguishing $f(h) = \mu(h)$ (main term `0`), $f(h) = \mathbf{1}_{h\text{ prime}}$ (main term $\mathfrak{S}(N)(\log 2)^K N/(\log N)^2$), and $f(h) = 1 \pm \lambda(h)$ (same main term as $1$).

### 2.2 Gate-1 Selberg Parity Mimic Test `[T]`/`[N]`

| Mimic / Test Substitution | Effect on $T_3(F)$ | Effect on $T_1(F) - T_2(F)$ | Verdict |
|---|---|---|---|
| **Mimic A:** Replace $\mu(h)$ by Selberg parity mimic $f_{\mathrm{sel}}(h) = (1 \pm \lambda(h))R_Z(h)$ (or $\mathbf{1}_{h\text{ prime}}$) | **Still $O(x L^{-A})$!** Cauchy–Schwarz discards $f(h)$ completely. | Distinguishes $\mu(h)$ (`0`) from $f_{\mathrm{sel}}(h)$ and $\mathbf{1}_{h\text{ prime}}$ (positive main term via BV mod $qr \le x^{2/5+o(1)}$). | **Parity bypassed** whenever $|\mathcal{A}| \ge Y$ is large. |
| **Mimic B:** Replace $\Lambda(n)$ by $\tilde{\Lambda}(n) = (1 \pm \lambda(n)) w_{\mathrm{sieve}}(n)$ in $\sum_n \tilde{\Lambda}(n)\mu(n+2)\mathcal{W}(n+2)$ | The $\lambda(n)$ piece cancels on $Q_Y^{\mathrm{maj}}$ just like $\mu(m)$; $w_{\mathrm{sieve}}(n)$ is pure Type I. | $T_1, T_2$ kill $\mu(n+2)$ in APs. | Consistently gives $o(x)$ (true theorem!). |
| **Mimic C (Adversarial):** Replace $f(h)$ by **worst-case** $c_{\mathrm{adv}}(h) = \operatorname{sgn}(S_Y(h))$ | Bounded by $\sqrt{(X/Y) Q_Y} = O(X L^{-A/2})$ when $a \in \mathcal{A}$ ($|\mathcal{A}| \gg L^{A'}$). | Not needed — even worst-case $c_{\mathrm{adv}}(h)$ is crushed by averaging over $a \in \mathcal{A}$! | **Crushed for large $|\mathcal{A}|$; WINS 100% at $a=1$!** |
| **Mimic D ($a = 1$, Goldbach `1+1`):** Force $K=0, Y=1, \mathcal{A}=\{1\}$ | $Q_1 = \sum_h |S_1(h)|^2$ is **pure diagonal** ($\ge c X L^2$); `CS_bound` $= \sqrt{X Q_1} \gg X$ is trivial, and $c_{\mathrm{adv}}(h) = \operatorname{sgn}(S_1(h))$ achieves 100% of $\sum_h |S_1(h)|$. | Type I alone hits Selberg's exact `U_1 - L_1 = 0` parity tie. | **Hard blocked.** |

Pure-Python verification (`scripts/exp_s21_3_lww_xu_audit.py`, exact stdlib):
- **`a = 1, Y = 1` (`X in (120k, 240k], U=V=16, Z_cut=13`, genuine `mu(m)` sign balance `209` vs `544` for `m <= 4000`):**
  `Q1_mu = 1,910,199.67`, `L1_mu_worst_adv = 158,115.00`, `CS_bound_a1_mu = 478,773.39` (`CS/L1 = 3.028x`, completely trivial!).
  Even with a **single fixed cofactor `a = 35` (`|A| = 1`)**: `CS/L1 = 2.4836x` (still pure diagonal, still trivial — confirming it is **multiplicity `|A|`**, not size of `a`, that creates cancellation!).
- **Marked `|A| = 6` (`P_1={3,5}, P_2={7,11,13}`, `X in (120k, 240k]`):**
  `CS_mu_A = 286,661.17` vs `CS_pos_A = 394,722.91` (`0.7262x`).
- **Dense `|A| = 20` (`P_1={3,5,7,11}, P_2={13,17,19,23,29}`, `X in (10k, 30k]`, unrestricted `m, n >= 10`):**
  - Positive control (`alpha = 1`): `Q_tot = 20,706,366.88`, `Q_off / Q_diag = +2.0802`, `L1_adv / unavg = 1.0000`.
  - Möbius (`alpha = mu`): `Q_tot = 197,618.51` (**`104.8x` reduction**), `Q_off` drops **`150.4x`** (`9.47M -> 63.0k`), `Q_off / Q_diag = 0.7279`, and **`L1_adv / unavg = 0.8032`** — even the worst-case adversary `sgn(S_Y(h))` already loses `19.7%` at tiny `X = 30k, |A| = 20`!

---

## 3. Line-by-Line Hostile Audit Findings

### 3.1 `arXiv:2610.20242v2` (`20261119.tex`, 4,588 lines)

| Section / Eq. | Audit Status | Exact Detail & Verification |
|---|---|---|
| §2.2 `prop:mel` (eq. 394–524) | `[T]` Sound | Reduces `mu(d) R_Z(d) chi(d) d^{it}` to `[MSTT]` Lemma 3.9(ii) + Rankin tail at `a > D^{1/2}` (`exp(-c_delta L^{0.76})`). |
| §2.3 `prop:rem` (eq. 586–719) | `[T]` Sound | Exact identity `u rho^{u-1} = sum_{l=1}^u l(rho-1)^{l-1} binom(u,l)`; BV applies with `d <= exp(4KRL^{0.2}) = x^{o(1)}`. `m_j = 2^{K(rho-1)} + o(1) >> 1`. |
| §3 `prop:typeI` eq. (811) | `[N]` Exact | Verified zero-float with `Fraction`: **0 violations** across `u in [0,25], R_0 in [0,11], rho in {0.01..0.99}` (`max |err|/rhs = 1.0`). |
| §3 `prop:typeI` eq. (818) | **Minor slip (fixable)** | Writes `(1-rho)^{-2(K-i)}` to bound `prod_{h>i} A_h` where `A_h = u rho^{u-1}/V_h`. For `rho < 1 - sqrt(log 2) = 0.167445`, at `rho=0.1, u=1`, `A_h = 1.442695 > 1.234568 = (1-0.1)^{-2}`. Trivial fix: `(2/(1-rho))^{K-i}` (valid for all `0 < rho < 1`; holds as written for `rho in [0.2, 1)`). |
| §4.1 `eq:T3-T` (line 1013) | **Typo (harmless)** | Missing `|...|` bars around `T(M, N)`; restored at eq. (1067). |
| §4.1 `lem:shared` eq. (1085) | **Minor slip (fixable)** | Claims `sum_{h <= X/Y, lh>2} tau(lh-2)^2 <= (X/Y) sum_{d <= X^{3/4}} tau_3(d)/d`. False pointwise on primes (`tau(101)^2 = 4 > 1`) and globally without an implied constant (`221,340 > 183,070.45` at `l=5, X=6000, Y=3`). Asymptotic `<< (X/Y) L^3` IS true (Shiu/Nair), and Xu avoids divisor bounds in APs entirely. |
| §4.3 `prop:parity-conjugacy` | `[N]` Exact | **289/289** exact zero-error checks of `T = [[1,0],[1/2,-1/2]]`, `det(TP,TQ) = -t/2`, and `r_{TP} === -2 r_P (mod 1)`. Factor-of-2 match between `M_1` (eq. 1128) and `M_{-2}` (eq. 3921) verified exact. |
| §4.4–4.5 `prop:position-integrals` | `[T]` Sound | `log S <<_K L^{0.96}`, `#R <= exp(O_K(L^{0.21}))`, truncation `B = ceil(L^{3/4})` gives `exp(-c L^{3/4})`, dominating `exp(O(L^{0.71}))`. |
| §4.6 `O_j^{(0)}, O_j^{(ind)}, O_j^{(arc)}` | `[T]` Sound | `T_{A',B'}(xi)` tensor product gives `1/d + Y^{-0.1} log Y + d log(2d)/Y`; linked `goodtwo` gives `eps_K = C_{K,rho}(ceil(L^2)(J+1)^{-K} + ceil(L^2)^K exp(-c L^{0.1}))`, forcing `K > 200(A+3)`. |
| §4.7 `eq (3457)` partition Möbius | `[N]` Exact | Exhaustive check over all set partitions for `m = 2, 3, 4, 5` (Bell numbers `2, 5, 15, 52`): **100% exact**, rank bound `sum prod(|C|-1)! <= m^{2 kappa}` holds for all `m, kappa`. |
| §5.1 `lem:sparse` eq. (3842) | **Minor slip (fixable)** | Range `N <= |u| <= X^2` fixes `k` with `k*delta > 2` and cites `[IK04, Thm 8.4]` directly for `(|u|/N^k + 1/|u|)^{4/(k 2^k)} log(3N)`. At `delta = 0.35, k = 6, u = N`, the literal second term of `[IK04, Thm 8.4]` has positive exponent **`+0.01815 > 0`** (also positive at `u = N^{1.5}, N^2`). Fix: apply `k'`-th derivative test with `k' = ceil(log|u|/log N) + 2 <= k + 1`; actual `|S_N(u)|/N << N^{-eta_delta}` IS true (and Xu replaces `lem:sparse` by GRH `(E2)`). |
| §5.2 `prop:maj` & §5.3 proof | `[T]` Sound | All Fourier/Mellin cutoffs and Cauchy–Schwarz steps consistent; `|t| <= 2XL^{B_1}` covered by `prop:mel` and `lem:sparse`. |

*Minor note on `eq (1085)` & `eq (3842)`:* Both are textbook-citation sloppiness rather than mathematical defects; note LWW's acknowledgements explicitly credit ChatGPT for understanding `[PD]`, writing Appendix A, and checking the manuscript, and Xu independently notes finding no error in LWW §§4.6–4.8 during formalization.

### 3.2 `zenodo:25208409` (`draft-2026-12-12.pdf`, 74 pages) & Lean 4.36.0 Repo Audit

- **Metadata & Source:** `draft-2026-12-12.pdf` (1.11 MB, CC-BY-4.0) + `sx349/goldbach-small-cofactor-asymptotic-lean` (Apache-2.0, `leanprover/lean4:v4.36.0`, Mathlib `fc4f59e5...`). AI-written by Claude Fable 5.2 / Claude Opus 5.5 under human direction.
- **Full Import-Aware Comment-Stripped Static Audit** (following `import`, `public import`, `private import`, `meta import` from `Target2`, `Target2.Statement`, `Target2.Sanity`):
  - **480 reachable `.lean` modules** totaling **118,857 lines** (`69,906` `Target2` + `48,951` `Vendor` across 171 modules).
  - **`0` hits** for `axiom`, `sorry`, `sorryAx`, `admit`, `unsafe`, `implemented_by`, `extern`, `opaque`, `native_decide`, `ofReduceBool`, `trustCompiler`, `elab`, `macro`, `initialize`, `builtin_initialize`, `register_simp_attr` across all 480 reachable files (and `0` suspicious hits across all **496** `.lean` files in the repo!).
  - The 4 `axiom qc` lines flagged by naive grep live purely inside Markdown docstring code blocks in `Vendor/GoldbachLean/.../Tactic/{AdditiveCombination,LinearCombinationPrime}.lean` (also the only 2 `partial` hits, both meta-level `TermElabM` tactic helpers).
- **Statement-Faithfulness Check (Manual Read of `Target2/{Defs,Conclusion,Hypotheses,Statement,Sanity}.lean`):**
  - `GRH`: quantifies over all `q >= 1`, all `χ : DirichletCharacter ℂ q`, all `0 < Re(s) < 1`, concluding `Re(s) = 1/2`. Exact; matches Alpöge (2026-11).
  - `markedPrimes N a`, `markedProducts N a`, `representations N a`, `repCount N a`: exact match to informal Theorem 2.1 (`p + m*q = N`, `p, q` prime, `m = prod p_i`, `p_i nmid N`, `exp(L^{a_i}) < p_i <= exp(2 L^{a_i})`).
  - `twinPrimeConst` & `singularSeries`: convergence explicitly proved (`twin_bounds`), with `C_2 >= 1/4` and `singularSeries N >= 1/2` proved in `Target2/Sanity.lean`.
  - `even_eq_prime_add_small_cofactor_of_GRH`: exact plain-language corollary `2n = p + a*q` with `a <= exp(2K (log 2n)^{1/5})`.
  - Relative coordinates `§7.3` (`det g_P = N`, coprimality criterion (v), `r^{(N)}_Q === tau(w)/tau(z) mod 1`): verified **260/260** exact zero-error integer checks.
  - Note on `Vendor/`: pulls Bombieri–Vinogradov (`sthubbar/goldbach-lean`), Mertens & zeta strip bound (`PrimeNumberTheoremAnd`), Weil Kloosterman bound (`LeanPool/lean-pool` / Charlie Dorsey), and 3 exponential-sum files (`CGandGameEngineLearner/goldbach-proofs`). Zero unproved axioms in any reachable module.
- **Explicit Audit of `zenodo:25208409` §14.3 ("What is not checked"):**
  Section 14.3 states verbatim that (i) Lean only guarantees the formal conclusion follows from the formal hypothesis, not that the formal definitions match informal intent; (ii) the short definitions in §14.1 had not yet been reviewed by anyone independent of the project; and (iii) the PDF prose itself is not machine-checked (the formal proof is authoritative). Additionally, §14.4 transparently records 5 earlier draft bugs caught and repaired during formalization (e.g., upper integration limit `N - 2` -> `N - sqrt(N)`, cell-by-cell vs global removal of primes of `N > exp(c_1 L^{0.85})`, conjugation `-v`, coprimality carried on cofactor in Type I, elementary Case B in counting lemma).
  *Honest audit gap:* We performed exhaustive static + statement review, **not** a local 30-minute `lake build` (Mathlib `.olean` cache not fetched). Thus Lean kernel soundness depends on Xu's reported Lean 4.36.0 rebuild (plus future independent statement verification).

---

## 4. The `a -> 1` Goldbach `1+1` Transfer Analysis

### 4.1 Exact No-Go for `K = 0` (`a = 1`), `K = 1`, and `K = 2` `[T]`/`[N]`

Let $\log p_i \sim L^{a_{\mathrm{exp}}}$ (or $C_i \log L$ for $a_{\mathrm{exp}} = 0^+$), $J = L^j$, $R = L^r$, $B = L^b$, memory cutoff $M_{\mathrm{cut}} = L^m$, target saving $L^{-A}$. The LWW/Xu operator-moment system imposes five simultaneous inequalities:
- `(C1)` Counting modulus $\log S \ll \max(r+j, b) \log p_{\max} = o(L) \implies \max(r+j, b) + a_{\mathrm{exp}} < 1$.
- `(C2)` Memory tail vs loop count: $m > r + j + a_{\mathrm{exp}}$.
- `(C3)` Linked operator $\mathscr{O}_j^{(\mathrm{ind})}$ saving $M_{\mathrm{cut}}(J+1)^{-K} \ll L^{-2A} \implies K j > m + 2A$.
- `(C4)` Hölder $(d_0 Y)^{1/(2R)} = O(1) \implies r \ge j + a_{\mathrm{exp}}$.
- `(C5)` Line-truncation error $\exp(-c L^b)$ beats $\exp(O(RKJ \log p_{\max})) \implies b > r + j + a_{\mathrm{exp}}$.

From these alone:
- **`K = 0` (`a = 1`):** Cauchy–Schwarz `Q_1` collapses to the pure diagonal (`>= c X L^2`), and `W_j(q) = 0` identically on every prime `q` (blocking `prop:rem`). Even Buchstab `S(A, N^{1/2}) = S(A, z_0) - sum S(A_{p_1}, p_1)` cannot remove `a`, because `W` never fires on the prime `q` inside `S(A, N^{1/2})`.
- **`K = 1`:** `(C2) + (C3)` gives $r + j + a_{\mathrm{exp}} < m < j - 2A \implies r + a_{\mathrm{exp}} + 2A < 0$, **impossible** for all $J, R, a_{\mathrm{exp}}, A > 0$.
- **`K = 2`:** `(C2) + (C3) + (C4)` gives $2j + 2a_{\mathrm{exp}} < r + j + a_{\mathrm{exp}} < m < 2j - 2A \implies 2a_{\mathrm{exp}} + 2A < 0$, **impossible** for all $J, R, a_{\mathrm{exp}}, A > 0$.
- **`K = 3`:** `(C1) + (C2) + (C3) + (C4)` forces $A < 1/4$, far below the required $E_0 > A + 4C + 2 > 7$. Unmodified LWW/Xu requires $K > 4A + O(1)$.

### 4.2 `[T*]` Tightening Lead: Polylogarithmic Cofactor `a <= (log N)^{C_tot}` (NOT `a = 1`)

Using Xu's GRH major-arc engine (avoiding LWW's `lem:sparse` range `T_* = exp(L/(log L)^2)`!), consider setting $\mathcal{P}_i = (L^{C_i}, L^{2C_i}]$ (so $V_i = \log 2 + o(1)$ is preserved!) with `r = 0.5, j = 0.1, b = 0.75, m = 0.65` (keeping Xu's `Prop 7.3` Layer 0 completely unchanged!), `K = 360`, `A_0 = 20`, `A_Q = 10`, `E_0 = 10`, `A_op = 15`, `A_1 = 59.5`:
- `(C1..C5)` margins are all strictly positive (`+0.25, +0.05, +2.35, +0.40, +0.15` even at `K = 230, A = 10`).
- Xu Step 5 gives $\log|\mathcal{X}| \le (2A_1 + 3)L/C_1 + o(L) < 0.08L$ for $C_1 > 25(A_1+2)$.
- Minor-arc collision rank (`Delta <= 2 L^{-C_1}`) and `goodtwo` (`C_{i+1} = 9 C_i + 2K + 10`) hold for $C_1 \ge 3.89 \times 10^6$, yielding a fixed (gigantic, $\log_{10} C_{\mathrm{tot}} \approx 350.4$) constant `C_tot` with **`a <= (log N)^{C_tot}`**.
- **Strict caveat `[T*]`:** This is an unformalized parameter sketch — it does **not** cross `a = 1`, and `C_tot ~ 10^{350}` is astronomically far from `1`, though conceptually it shrinks `exp(2K (log N)^{1/5})` to `(log N)^{O(1)}`.

---

## 5. Conditional Transfer to $\mathbb{F}_5[T]$ $S_{\mathrm{core}}$ (`[T*]`/`[N]`)

On the remaining pocket of `hexagon:2612.03481v3`:
$$S_{\mathrm{core}} = \sum_{JC - MA = 1} w(J) w(M) \mu(A) \mu(C) \qquad (u \in [\tfrac{3}{8}, \tfrac{2}{5}]n,\; v \in [\tfrac{7}{17}, \tfrac{5}{11}]n,\; 2u+5v \le 3n).$$
- Factor $C = aH$ with $a = P_1 \cdots P_K$, $P_i$ monic irreducible of degree in $(n^{a_i}, 2n^{a_i}]$ ($V_i = \log 2 + o(1)$). Then $JC - MA = 1 \iff MA + 1 = a(JH)$.
- Setting $H' = JH$ (`|sum_{JH=H'} w(J) mu(H)| <= tau(H')`, $L^2$ loss only $n^3$!) and applying Cauchy–Schwarz over $H'$ yields the exact $\mathbb{F}_5[T]$ analogue of LWW's `Q_Y`:
  $$Q_Y = V^{-2} \sum_{a, b \in \mathcal{A}} \eta(a/Y)\eta(b/Y) \sum_{bMA - aM'A' = a - b} w(M)\overline{w(M')}\mu(A)\mu(A').$$
- **Advantages over `Z`:** Shift is `1` (no `T = [[1,0],[1/2,-1/2]]` conjugation needed!), Weil RH for `L(s, chi)` over `F_5[T]` is **unconditional**, lattice reduction in `F_5[T]^2` is exact/ultrametric, and function-field Kloosterman–Weil bounds are unconditional.
- Exact miniature `F_5[T]` test (`deg M = deg A = 2`, `|P_1| = 10` monic irreducibles of deg 2): **500/500** exact zero-error identity checks; `Q_tot(mu) = 530` (`off/diag = 0.7097`) vs `Q_tot(1) = 2500` (`off/diag = 2.7879`).
- **DECISIVE GATE TO CHECK NEXT (`[X]`):** Does `hexagon:2612.03481v3` impose $q^{0.01 n}$-roughness on **`C` and `A`**, or only on **`w(J), w(M)`**?
  - If `C` and `A` are **$q^{0.01 n}$-rough**: `W_j(C) = 0` identically (blocked just like `W_j(q) = 0` on primes!).
  - If `C` (or `A`) is **unrestricted** (or only `Z`-rough with $Z = q^{n^{0.24}}$): `prop:rem` removes `W_j(C)` to yield `S_core = o(sum w(J) w(M)) = o(q^n / n^2)` unconditionally!

---

## 6. Reproducibility & Hygiene

- Script: `scripts/exp_s21_3_lww_xu_audit.py` (pure Python 3 stdlib, run via `py -3 -B -I`).
- Output: `results/s21_3_results.json`.
- Zero temporary downloaded files retained (scratch folder deleted upon completion).
- Zero-PII verified, UTF-8 no-BOM + LF, author `nap`.
