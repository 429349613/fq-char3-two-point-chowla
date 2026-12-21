# Wave S22-3 Report: Hostile Audit of Polylog Cofactor `a <= (log N)^{C_tot}` (Track 3A) and `F_5[T]` `S_core` at Fixed `kappa > 0` (Track 3B)

- **Author:** `nap`
- **Date:** 2026-12-21
- **Epistemic Tags:** `[T]` proved; `[T*]` unformalized structural derivation / parameter transfer (not Lean-checked); `[N]` exact pure-Python computation; `[X]` open / blocked.
- **Academic Baseline:** Classical RH and Dirichlet GRH over $\mathbb{Z}$ are established (Levent Alpöge, Lean 4 proof 2026-11-20, Lean FRO verified 2026-11-21; journal peer review pending).
- **ID Separation:** `zenodo:25208409` (Xu, `sx349/goldbach-small-cofactor-asymptotic-lean`, Lean 4.36.0 `Target2/*`); `hexagon:2612.03481v3` (companion `429349613/fq-char3-two-point-chowla`, `paper/all-finite-fields-twin-goldbach/`). No `arXiv:` ID is conflated with either.
- **Primary-Source Note:** The Zenodo PDF endpoint for `draft-2026-12-12.pdf` returned HTTP `504 Gateway Time-out` during this session; every line-by-line check in Track 3A was therefore audited directly against the authoritative Lean 4.36.0 repository `sx349/goldbach-small-cofactor-asymptotic-lean` (`Target2/*`, per Xu §14.3, the formal proof is authoritative over prose).
- **Companion Artifacts:** `scripts/exp_s22_3_polylog_and_score.py` (pure Python 3 stdlib, `py -3 -B -I`, deterministic dual-run SHA-256 `65CA937278F4D7482291F3722A97C3FF37795D75B5F9AADF718A669261BE9B48`) and `results/s22_3_results.json`.

---

## 1. Executive Verdicts

| Track | Target Question | Verdict | Epistemic Class | One-Line Outcome |
| :--- | :--- | :--- | :--- | :--- |
| **3A** ($\mathbb{Z}$, under established Dirichlet GRH) | Replace Xu `zenodo:25208409` bands $(\exp(L^{a_i}), \exp(2L^{a_i})]$ by polylog bands $\mathcal{P}_i = (L^{C_i}, L^{(1+\varepsilon)C_i}]$ (or $(L^{C_i}, 2L^{C_i}]$) to obtain $N = p + a q$, $a \le (\log N)^{C_{\mathrm{tot}}}$ | **`SURVIVES_TSTAR_TIGHTENED`** (and **`NO_GO`** for $(L^{C_i}, 2L^{C_i}]$ and for $C_{\mathrm{tot}} < 10^6$) | `[T*]` / `[N]` (positive tightening); `[T]` / `[N]` (No-Go bounds) | Every module in Xu's `Target2/*` survives verbatim with $\mathcal{P}_i = (L^{C_i}, L^{(1+\varepsilon)C_i}]$ and `Z = exp(L^{0.24})` unchanged; optimizing $(r, j, m, K, \gamma, \varepsilon)$ slashes $\log_{10} C_{\mathrm{tot}}$ from **`349.515`** (S21-3 sketch) to **`22.784`** ($\varepsilon = 1, K = 24$) and **`17.451`** ($\varepsilon = 0.01, K = 24$). Fixed-ratio $(L^{C_i}, 2L^{C_i}]$ fails fatally (`V_i ~ log 2 / (C_i log L)`), and $C_{\mathrm{tot}} < 10^6$ is provably impossible without replacing the `Bad2` union bound ($\gamma > 3$) and $\mathscr{O}_j^{(\mathrm{ind})}$. |
| **3B** ($\mathbb{F}_5[T]$, `S_core`) | Apply LWW/Xu `SL_2` operator-moment engine to `S_core` over `y = floor(kappa n)`-rough polynomials with arbitrarily small fixed $\kappa > 0$ (`n -> inf` first, then `kappa -> 0^+`) | **`NO_GO_QUANTIFIER_ORDER`** (plus secondary complement wall at `y = floor(n^{0.1})`) | `[T]` / `[N]` | `main.tex` confirms arbitrarily small fixed $\kappa > 0$ and `V_y -> log 2`. Yet linear prime degrees ($a_{\mathrm{exp}} = 1$) force Hölder $R = \Omega_\kappa(n)$, breaking `(C1)` ($\deg S = \Theta_\kappa(n^2) \gg n$), `LayMain` Class 5, and `prop:rem`, and driving $M_{\mathrm{cut}}/(J+1)^K \to +\infty$ as $n \to \infty$ under every lower bound on $M_{\mathrm{cut}}$ (intrinsic walk $\Omega_\kappa(n)$, optimal `cb=2RK` $\Omega_\kappa(n \log n)$, Xu `cb=|allP|` $\Omega_\kappa(n^2)$). Switching to `y = floor(n^{0.1})` escapes the quantifier-order trap on $Q_Y$ but hits a second wall: `S_core` requires cancellation to $0$, leaving missing-band mass $1 - 2^{-K}$ (fixed-ratio) or $\ge 3.33\,n^{-0.00385}$ (wide gapped bands). |

*Note on ultimate goals:* Neither track crosses $a = 1$ (binary Goldbach `1+1`) nor closes `S_core` on $\mathbb{F}_5[T]$. Track 3A is a genuine conceptual tightening from stretched-exponential $\exp(2K(\log N)^{1/5})$ to polylogarithmic $(\log N)^{O(1)}$ (`[T*]`, unformalized, still $C_{\mathrm{tot}} \ge 10^{17.45}$). Track 3B closes a tempting blind alley cleanly, while leaving the analogous **unconditional** $\mathbb{F}_5[T]$ Goldbach/twin-prime cofactor statement $f = P + a Q$ with $\deg a \le C_{\mathrm{tot}} \log_5 n$ ($|a| \le n^{C_{\mathrm{tot}}}$) viable (`[T*]`, via unconditional Weil RH).

---

## 2. Track 3A: Line-by-Line Hostile Audit of Polylog Cofactor `a <= (log N)^{C_tot}`

Setup: $L = \log N$, roughness level kept unchanged at $Z = \exp(L^{0.24})$, bands
$$\mathcal{P}_i = \bigl(L^{C_i},\, L^{(1+\varepsilon) C_i}\bigr] \qquad (1 \le i \le K,\; \varepsilon \in (0, 1]),$$
with geometric gap $C_{i+1} = \gamma C_i$ ($\gamma > 3 + 2\varepsilon$), $Y = \prod_{i=1}^K L^{C_i} = L^{C_{\mathrm{sum}}}$ (dyadic scale $Y \asymp \prod p_i$), $J = \lfloor L^j \rfloor$, $R = \lceil L^r / 2 \rceil$, memory cutoff $\mathrm{cut} = \lceil L^m \rceil$, weighted error $X L^{-A_w}$, `QYBound` exponent $A_Q = 3 A_w + 4$, $B = A_w + 2$, and operator-bound exponent $A_{\mathrm{op}} \ge A_Q + 4$.

### 2.1 Mertens Band Check `V_i` and Hard No-Go for `(L^{C_i}, 2 L^{C_i}]` (`[T]`/`[N]`)

1. **Band $(L^{C_i}, L^{(1+\varepsilon) C_i}]$ survives cleanly (`Reduction1/MertensV.lean`).**
   By Mertens' theorem, summing $1/p$ over $(L^{C_i}, L^{(1+\varepsilon) C_i}]$ gives $\log(1 + \varepsilon) + O((C_i \log L)^{-1})$. Since $\omega(N) \le L / \log 2$ (sharper: $(1 + o(1)) L / \log L$), primes dividing $N$ inside $\mathcal{P}_i$ remove at most $(L / \log 2) / L^{C_i} = O(L^{1 - C_i}) \to 0$ for every $C_i > 1$.
   - Exact prime sieve check (`primes <= 2,000,000`):
     - $\varepsilon = 1.0$, $L = 100, C = 1.5$: `(1000, 10^6]` contains `78,330` primes, `V_i = 0.689248` vs `log 2 = 0.693147` (`abs_err = 0.003899`).
     - $\varepsilon = 0.2$, $L = 100, C = 2.5$: `(10^5, 10^6]` contains `68,906` primes, `V_i = 0.182056` vs `log 1.2 = 0.182322` (`abs_err = 0.000266`).
2. **Band $(L^{C_i}, 2 L^{C_i}]$ is a HARD NO-GO (`[T]`/`[N]`).**
   The prompt hypothesized $V_i \sim 1/C_i$; in reality there is an extra **$1 / \log L$** factor:
   $$V_i = \sum_{L^{C_i} < p \le 2 L^{C_i}} \frac{1}{p} = \frac{\log 2}{C_i \log L} + O\!\left(\frac{1}{(C_i \log L)^2}\right).$$
   Exact sieve check at $L = 100, C = 2.8$: `V_i = 0.052325` vs $\log 2 / (C \log L) = 0.053755$ (ratio **`0.97338`**; ratio to $1/C$ is only `0.14651` and decays as $1/\log L$).
   - **Consequence:** $\prod_{i=1}^K V_i = \Theta_C(L^{-K})$, so the main term of `repCount` shrinks to $\Theta_C(N / L^{K+2})$ (weighted count $\Theta_C(N / L^{K+1})$). Thus `WeightedAsymptotic` requires $A_w > K + 1$, forcing $A_Q = 3 A_w + 4 > 3K + 7$ (even with hypothetical $B = 0$, Cauchy–Schwarz requires $A_Q > 2K + 2$) and $A_{\mathrm{op}} > 3K + 11$ (or $> 2K + 6$).
   - Meanwhile `ccl_pow_le` ($j < r$) + `LayMain` Class 5 ($r + j < 1$) force $j < 1/2$, so $\mathscr{O}_j^{(\mathrm{ind})}$ ($K j > m + A_{\mathrm{op}}$) demands $K/2 > 3K + 11$ (or $K/2 > 2K + 6$) — **impossible for every $K \ge 1$**. Moreover, `IndSum`/`ArcTable` inject an additional $(1/V_i)^K = \Theta_C(L^K)$ loss, breaking `hV3` ($V_i \ge 1/3$).
3. **Shrinking $\varepsilon \in (0, 1)$ beats $\varepsilon = 1$.**
   Using $(L^{C_i}, L^{(1+\varepsilon) C_i}]$ keeps $V_i = \log(1+\varepsilon) + o(1) = \Theta_\varepsilon(1)$ (merely shifting the $L$-independent constant `Ci`, `Ca` by $(2/\log(1+\varepsilon))^K$) while shrinking $|\mathcal{P}_j|^2$ from $L^{4 C_j}$ to $L^{2(1+\varepsilon) C_j}$ and dropping the `Bad2` ratio threshold from $\gamma > 5$ to $\gamma > 3 + 2\varepsilon$.

### 2.2 Step-by-Step Audit Matrix Against Xu Lean 4.36.0 (`Target2/*`)

| Xu Module / Step | Original $\exp(L^{a_i})$ Mechanism | Polylog $\mathcal{P}_i = (L^{C_i}, L^{(1+\varepsilon) C_i}]$ Audit | Required Condition | Status |
| :--- | :--- | :--- | :--- | :--- |
| `Reduction1/MertensV.lean` | $V_i = \log 2 + o(1)$ | $\|V_i - \log(1+\varepsilon)\| \le \frac{2 C_{\mathrm{M}}}{C_i \log L} + \frac{L/\log 2}{L^{C_i}} \to 0$ | $C_i > 1$, fixed $\varepsilon > 0$ | `[T]` Survives |
| `GRHConsequences/{E1,E2}.lean` & $R_Z$ tail | `Z = exp(L^{0.24})`; `E1` saves $\exp(-\frac{1}{280} L^{0.76})$ | **Unchanged** ($Z$ stays stretched-exponential) | None | `[T]` Survives |
| `Reduction1/TypeI/Final.lean` & `prop:rem` | $\max b \le \exp(2KL^{0.2}) \ll \exp(L^{0.8})$; BV $qr \le x^{2/5+o(1)}$ | Stronger: $\max b \le L^{C_{\mathrm{tot}}} \ll \exp(L^{0.8})$, $\#\mathcal{A} \le L^{C_{\mathrm{tot}}} \ll J_{\mathrm{TI}}$, $\sum 1/b \le (\log(1+\varepsilon)+o(1))^K \le 1$. `prop:rem` modulus $d \le L^{4KRC_K} = x^{o(1)}$. | Fixed $C_{\mathrm{tot}}$, $r < 1$ | `[T*]` Survives |
| `TypeII/Reduction.lean` & `Assembly.lean` (`\|T_Y\|` vs $x L^{-A}$) | Dyadic sum over $O(\log N)$ scales; $A_Q = 3A_w + 4$, $B = A_w + 2$ | Identical: $N / L^B \le x \le 4X$, $\|T_Y\| \le 2\sqrt{C'} X L^{-(A_w+1)}$, summing gives $6\sqrt{C'} X L^{-A_w}$. | $A_Q \ge 3 A_w + 4$, $B \ge A_w + 2$ | `[T*]` Survives |
| `TypeII/Major/Params.lean` (Step 5 `\|X\|`) | $\ell = \lceil 2L/L^{a_0}\rceil$; `ev_count` needs $\log\|X\| + 0.02L < 0.1L$ | $\ell = \lceil 2L / (C_1 \log L)\rceil$. **Caught Lean vs PDF difference:** PDF `S21-3` wrote $A_1 = (A_Q + 5A_0 + 9)/2$, $C_1 > 25(A_1+2)$; Lean `Params.lean` line 158 has $E = 8A_0 + 3 + A_Q$ and $(216 L^{6E+3})^\ell$, giving $\log\|X\| \le \frac{2(6E+3)}{C_1} L + o(L)$. | $C_1 > 25(6E + 3)$; also $C_{\mathrm{sum}}, C_1 > 3 A_0$ | `[T*]` Survives |
| `TypeII/Equi/Top.lean` (Lemma 7.2 global removal) | Removes primes $p \mid N$, $p > T = \exp(L^{0.8})$ via 4-layer Bonferroni | **100% independent of $\mathcal{P}_i$ and $J$** | None | `[T]` Survives |
| `TypeII/Equi/LayMain.lean` (Prop 7.3 Layers 0–5) | Class 0: $r_0 = \lceil L^{0.75}\rceil$; Classes 1–4: $p \mid N \le T$; Class 5: untruncated `allP` | Class 0: $\mathrm{cap}_0, \mathrm{cnt}_0 \le \exp(O(C_K L^{0.75}\log L)) \ll N^{1/1000}$. Classes 1–4 independent of $\mathcal{P}_i, J$. Class 5: $\|\mathrm{layF}_5\| \le (2R+1)K(J+1) = O(KL^{r+j})$, $\mathrm{cap}_5 \le \exp(O(KC_K L^{r+j}\log L)) \ll N^{1/1000}$. | $r + j < 1$ | `[T*]` Survives |
| `TypeII/Equi/{Scales,ErrMain}.lean` | $N \le UW$ ($32L^B \le 4Y$); $UW \le N^2$ | $C_{\mathrm{sum}} > B$; $O(KC_K L^j \log L) \ll L/2000$ for all $j < 1$. $U, W \ge N^{0.18}$ unchanged. | $C_{\mathrm{sum}} > B$, $j < 1$ | `[T*]` Survives |
| `TypeII/Minor/Main.lean` (`ccl_pow_le`) | $7 + 2K(J+1)L^{1/5} \le 2R$ | $7 + 2K(J+1)(1+\varepsilon)C_K \log L \le L^r$ | $j < r$ | `[T*]` Survives |
| `TypeII/GoodRem/BadAsym.lean` (`eps1`, `eps2`, `W2`, `XB`) | `eps1`: $\exp(-\frac{1}{2}L^{0.1})$; `hgap`: $16K L^{a_j} \le L^{a_i}$; `eps2`: $\exp(-\frac{1}{2}L^{0.1})$ | **SUBTLE TRAP:** `eps1` is no longer stretched-exponential! Instead `eps1` $\le 4(J+1)^K Y^{-0.3} \le 4 L^{jK - 0.3 C_{\mathrm{sum}}}$ (must beat $L^{A_Q + 3A_0 + 4}$ in `GoodRem/Main.lean` line 495). For `eps2`, balancing $\theta_2 = L^{-\alpha C_i}$ with `Bad2` gives $\alpha = \eta_2 = \frac{1}{2}(1 - \frac{2(1+\varepsilon)}{\gamma - 1})$ (matches Xu's $1/4$ exactly at $\varepsilon = 1, \gamma = 9$!). Lean's `hgap` ($16K$) is massively wasteful. `W2`/`XB` stay $o(L)$ vs $\min(U,W)^{-1/6} \le \exp(-0.03 L)$. | $0.3 C_{\mathrm{sum}} > Kj + A_Q + 3A_0 + 5$; $\gamma > 3 + 2\varepsilon$; $\alpha C_1 > 2Kj + A_Q + 3A_0 + 5$ | `[T*]` Survives (needs `hgap` tightening for small $C_{\mathrm{tot}}$) |
| `H/OPart2/{Main,Numerics}.lean` & `H/Arc/Tail.lean` ($\mathscr{O}_j^{(0)}$) | $Y^{-0.2} \log Y$, $p_{\min}^{-1}$; `Arc/Tail` gives $1/d + Y^{-0.1}\log Y + d\log(2d)/Y$ | $A B = O(Y)$, so `m = 1` in `Arc/Tail.lean` works verbatim. $\log(4Y) = O(KC_K \log L)$ absorbed by $L^{-A_0}$, $L^{-0.2 C_{\mathrm{sum}}}$, $L^{-C_1}$. | $A_0 > A_{\mathrm{op}}$, $0.2 C_{\mathrm{sum}} > A_{\mathrm{op}}$, $C_1 > 3A_0 + A_{\mathrm{op}}$ | `[T*]` Survives |
| `H/Rows/{ArcTable,Final}.lean` ($\mathscr{O}_j^{(\mathrm{arc})}$) | `ArcTable` line 255: $e^{-L^{0.1}} + Y^{-0.1}$; `Rows/Final` sets $C_a = 20496 \cdot 12^K + 3A_0 + 2K + 1$ | **Caught two details:** (i) $12^K$ in `Rows/Final` exponent is lazy slack — true exponent of $M = (L^{A_0})^3(6\,\mathrm{cut})^K$ is $3A_0 + mK$; (ii) `ArcTable` uses **$Y^{-0.1}$** (not $Y^{-0.2}$). | $C_1 > 3A_0 + mK + A_{\mathrm{op}}$; $0.1 C_{\mathrm{sum}} > 3A_0 + mK + A_{\mathrm{op}}$ | `[T*]` Survives |
| `H/Rows/{IndSum,IndTable}.lean` ($\mathscr{O}_j^{(\mathrm{ind})}$ & $\Delta$) | $100(\frac{12}{1-\vartheta})^K (\frac{L^2}{(J+1)^K} + L^{2K} e^{-L^{0.1}/4})$ | With `cut = ceil(L^m)` and `Bad2` tail $L^{-\alpha C_{i*}}$: main term is $L^{m - Kj}$, exceptional term is $L^{mK - \alpha C_1}$. | $Kj > m + A_{\mathrm{op}}$; $\alpha C_1 > mK + A_{\mathrm{op}}$ | `[T*]` Survives |
| `H/Item2/Final.lean` & `H/Abs/{MemCut,AbsPoint}.lean` & `H/Memory/Numerics.lean` | $C_s = 3\|A_0\| + 2K + 1$, $N_{\mathrm{tot}} \le L^{3.5}$ (`7`), $m = 2$, $r = 0.5$ | `Item 2`: $C_s = 3\|A_0\| + mK + 1$. `Item 4` (`MemCut`): $\log \Theta(2v, \mathrm{cutBig})^{2R+1} = O(KC_K L^r \log L)$ beaten by $2^{-(\mathrm{cut}+1)} \le \exp(-0.5 L^m)$ iff $m > r$ (Xu's $m=2$ is NOT forced!). `Item 3`: $\nu_{\mathrm{Nt}} = 2(r+m+0.01)$ (vs hardcoded `7`), $M_0 = 2(\nu_{\mathrm{Nt}} + C_s + A_{\mathrm{op}})$, $E_{\mathrm{mem}} = \nu_{\mathrm{Nt}} + M_0(3C_s + 2A_{\mathrm{op}} + 6)$; `high_term` needs $\alpha C_1 \ge E_{\mathrm{mem}}$ (the dominant $C_1$ constraint!). `low_term` needs $j \le r$. | $m > r$, $j \le r$, $\alpha C_1 \ge E_{\mathrm{mem}}$ | `[T*]` Survives |

### 2.3 Optimizing `C_tot` and Proving `C_tot < 10^6` Impossible Without Modifying `Bad2` (`[N]`/`[T]`)

All results from `results/s22_3_results.json` (note `S21-3`'s quoted `C_1 = 3.89e6, K = 360, gamma = 9` evaluates to $\log_{10} C_{\mathrm{tot}} = 349.515$; the `Item 3` formula gives $C_1 = 2.32 \times 10^6, \log_{10} C_{\mathrm{tot}} = 349.292$):

| Scenario | $\varepsilon$ | $(r, j, m)$ | $(A_w, A_Q, A_{\mathrm{op}})$ | $K$ | $\gamma$ | $\alpha_{\mathrm{eff}}$ | $C_1$ | $\log_{10} C_{\mathrm{tot}}$ | Dominant $C_1$ Bound |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :--- |
| `S21-3` sketch baseline (PDF Step 5) | `1.00` | `(0.500, 0.10, 0.650)` | `(2.00, 10.00, 15.00)` | `360` | `9.00` | `0.2500` | `2.32e6` | **`349.292`** | `Item3_high_term_alpha` |
| Verbatim Xu Lean `hgap = 16K` | `1.00` | `(0.500, 0.01, 2.000)` | `(2.00, 10.00, 15.00)` | `1701` | `27216.0` | `0.4999` | `1.46e8` | **`7547.665`** | `Item3_high_term_alpha` |
| Tightened Xu Lean, $\varepsilon = 1, A_w = 2, \nu_{\mathrm{Nt}}=7$ | `1.00` | `(0.499, 0.49, 0.505)` | `(2.00, 10.00, 15.00)` | `32` | `5.16` | `0.0192` | `1.97e6` | **`28.781`** | `Item3_high_term_alpha` |
| Tightened Xu Lean, $\varepsilon = 1, A_w = 2$, tight $\nu_{\mathrm{Nt}}$ | `1.00` | `(0.499, 0.49, 0.505)` | `(2.00, 10.00, 15.00)` | `32` | `5.16` | `0.0192` | `1.85e6` | **`28.754`** | `Item3_high_term_alpha` |
| Tightened Xu Lean, $\varepsilon = 1, A_w = 1.01, \gamma = 9$ | `1.00` | `(0.499, 0.49, 0.505)` | `(1.01, 7.03, 11.03)` | `24` | `9.00` | `0.2500` | `7.99e4` | **`27.202`** | `Item3_high_term_alpha` |
| **Tightened Xu Lean, $\varepsilon = 1, A_w = 1.01$** | **`1.00`** | `(0.499, 0.49, 0.505)` | `(1.01, 7.03, 11.03)` | **`24`** | **`5.22`** | `0.0261` | `7.66e5` | **`22.784`** | `Item3_high_term_alpha` |
| **Tightened Xu Lean, $\varepsilon = 0.05, A_w = 1.01$** | **`0.05`** | `(0.499, 0.49, 0.505)` | `(1.01, 7.03, 11.03)` | **`24`** | **`3.23`** | `0.0291` | `6.85e5` | **`17.730`** | `Item3_high_term_alpha` |
| **Tightened Xu Lean, $\varepsilon = 0.01, A_w = 1.01$** | **`0.01`** | `(0.499, 0.49, 0.505)` | `(1.01, 7.03, 11.03)` | **`24`** | **`3.15`** | `0.0302` | `6.61e5` | **`17.451`** | `Item3_high_term_alpha` |

*(Note: shrinking $\varepsilon$ to `0.01` reduces $C_{\mathrm{tot}}$ by ~332 orders of magnitude vs `S21-3` at the cost of a huge $L$-independent constant $(2/\log(1.01))^{24} \approx 10^{55.2}$ and larger $N_0$.)*

**Hard Lower Bound (No-Go for $C_{\mathrm{tot}} < 10^6$ and $< 10^3$, `[T]`/`[N]`):**
Without modifying the `Bad2` two-sided union bound ($\prod_{j<i}|\mathcal{P}_j|^2$, forcing $\gamma > 3 + 2\varepsilon > 3$), `ccl_pow_le` ($j < r$), `LayMain` Class 5 ($r + j < 1$), `MemCut` ($m > r$), and $\mathscr{O}_j^{(\mathrm{ind})}$ ($Kj > m + A_{\mathrm{op}}$):
- $j < 1/2$, $m > 1/2$ (as $j, r, m \to 1/2$), $A_w > 1 \implies A_Q = 3 A_w + 4 > 7 \implies A_{\mathrm{op}} > 11 \implies K > 11.5 / 0.5 = 23 \implies K \ge 24$.
- Even **dropping `Item 3` and Step 5 completely** ($C_1 \ge 1$) and letting $\varepsilon \downarrow 0^+$ ($\gamma \downarrow 3^+$): $C_{\mathrm{tot}} > \sum_{i=0}^{23} 3^i = (3^{24} - 1)/2 \approx 1.41 \times 10^{11}$ ($\log_{10} = \mathbf{11.150} \gg 6$).
- Including Step 5 alone ($E = 8(11) + 3 + 7 = 98$, $C_1 > 25(6E+3) = 14775$): $\log_{10} C_{\mathrm{tot}} > \mathbf{15.319}$.
- Even in a hypothetical $B = 0$ world ($A_Q > 2, A_{\mathrm{op}} > 6 \implies K \ge 14$), Step 5 alone forces $\log_{10} C_{\mathrm{tot}} > \mathbf{10.283} \gg 6$.
- Reaching $C_{\mathrm{tot}} < 10^6$ (let alone $< 10^3$) would require fundamentally replacing the `Bad2` union bound (to eliminate $\gamma > 3$) **and** shrinking $K$ below $13$ (breaking $\mathscr{O}_j^{(\mathrm{ind})}$'s $Kj > m + A_{\mathrm{op}}$).

---

## 3. Track 3B: `F_5[T]` `S_core` and the `y = floor(kappa n)` Quantifier-Order No-Go

### 3.1 Verbatim Confirmation from `429349613/fq-char3-two-point-chowla` (`[T]`/`[N]`)

Checked directly in `paper/all-finite-fields-twin-goldbach/{derivation_zh.md, claim_ledger.md, main.tex}` (companion to `hexagon:2612.03481v3`):
- **`y = floor(kappa n)` explicitly permits arbitrarily small fixed $\kappa > 0$.** `main.tex` lines 239–241 state verbatim:
  > *"first fix $q$ and all geometric margins $\delta > 0$, then fix $\kappa$ small (and any finite grid resolution), take the uniform $\limsup_{n \to \infty}$ over all $\lambda \in \mathbb{F}_q^\times$ and $0 \ne h \in (1 - \lambda)T^n + \mathbb{V}_n$, and finally let $\kappa \downarrow 0$ (and then shrink geometric boundary strips)."*
- All four factors in `prop:5v2u` (`main.tex` line 714: $X = EA, Y = JC$, $\lambda X + h = Y$; $\mathcal{T}_5^{\mathrm{red}}$ at line 1551 has $u \ge 3/8, v \ge 7/17, 5v + 2u \le 3$, matching the `S21-3` shorthand `S_core = sum_{JC-MA=1} w(J)w(M)mu(A)mu(C)`) belong to $\mathcal{R}_n(y)$, squarefree monic polynomials with all irreducible factors of degree $> y = \lfloor \kappa n \rfloor$.
- Hence bands $\mathcal{P}_i = \{P \in \mathcal{P}(\mathbb{F}_5[T]) : d_i < \deg P \le 2 d_i\}$ with $d_i = c_i \lfloor \kappa n \rfloor$ ($c_i \ge 1$) **are** inside $\mathcal{R}_n(y)$, and exact necklace-formula computation of $I_5(d) = \frac{1}{d}\sum_{k\mid d}\mu(d/k) 5^k$ confirms $V_y = \sum_{d=y+1}^{2y} I_5(d)/5^d \to \log 2$:
  - `y = 4`: `0.632448`; `y = 16`: `0.677766`; `y = 64`: `0.689256`; `y = 80`: `0.690032` (`abs_err = 0.003115`).

### 3.2 Theorem: Quantifier-Order No-Go for Fixed $\kappa > 0$ (`[T]`/`[N]`)

Fix $q = 5$, $K \ge 1$, band ratios $\varepsilon \in (0, 1]$, multipliers $1 \le c_1 < \dots < c_K$, and any fixed $\kappa > 0$. Take $n \to \infty$ **first** (per `main.tex` line 240). Write $d_i = c_i \lfloor \kappa n \rfloor$, $c_{\mathrm{sum}} = \sum_{i=1}^K c_i$, and $Y = q^{c_{\mathrm{sum}} \lfloor \kappa n \rfloor}$ (so $a_{\mathrm{exp}} = 1$ relative to $L = n \log q$).

**Claim:** *No admissible choice of $(J, R, M_{\mathrm{cut}})$ satisfies the LWW/Xu operator-moment inequalities as $n \to \infty$ at fixed $\kappa > 0$.*

**Proof (4 lines):**
1. **Degree budget caps $J$ independently of $n$:** $\deg D = \sum_{i,j} \deg p_{i,j} \asymp K J c_K \kappa n < 0.20 n$ forces $J \le J_{\max}(\kappa) := \lfloor \frac{0.20}{K c_K \kappa} \rfloor = O_\kappa(1)$ (fixed as $n \to \infty$). In particular, $(J+1)^K = O_\kappa(1)$ is constant in $n$. *(Moreover, with realistic `Bad2`-gapped $K = 26, \gamma = 3.5$, $c_K = 3.5^{25} \approx 4.00 \times 10^{13}$, so $J_{\max} = 0$ for every $\kappa \ge 1.925 \times 10^{-16}$!)* Allowing $J$ to grow with $n$ yields $\deg D \gg n$, violating `deg D < 0.20 n` and $UW \le q^{2n}$.
2. **Hölder forces $R = \Omega_\kappa(n)$:** For any fixed $R$, the Hölder factor $(d_0 Y)^{1/(2R)} \ge q^{\frac{K(J+1)c_1 \kappa}{2R} n}$ grows exponentially in $n$. Thus $(d_0 Y)^{1/(2R)} \le e$ forces
   $$R \ge R_{\min} = \tfrac{1}{2} \deg(d_0 Y) \log 5 = \Omega\bigl(K (J+1) c_1 \kappa n\bigr) = \Omega_\kappa(n).$$
3. **Simultaneous collapse of `(C1)`, `LayMain` Class 5, and `prop:rem`:** Because $a_{\mathrm{exp}} = 1$, the counting modulus degree scales as $\deg S \asymp R J c_K \kappa n = \Omega_\kappa(n^2) \gg n$. Likewise `LayMain` Class 5 (`cap_5`) and the `prop:rem` modulus $d = \prod p_r$ have degree $\Omega_\kappa(n^2) \gg n$, violating `max(r+j, b) + a_exp < 1` (`r >= 1` gives `>= 2 > 1`).
4. **Unavoidable divergence of $\mathscr{O}_j^{(\mathrm{ind})}$:** Every lower bound on the memory cutoff $M_{\mathrm{cut}}$ grows at least linearly in $n$:
   - *Intrinsic Markov-walk mean* (dropping below $\mathbb{E}[\sum |m_i|] = \Theta(RKv)$ discards most of the chain's mass): $M_{\mathrm{cut}} \ge \frac{1}{3} R K = \Omega_\kappa(n)$.
   - *Minimal chain-length cap* (`cb = 2RK` in `MemCut`): $M_{\mathrm{cut}} \ge (2R+1) K \log_2(6RK) = \Omega_\kappa(n \log n)$.
   - *Unmodified Xu cap* (`cb = |allP| ~ q^{(1+\varepsilon)c_K \kappa n}`): $M_{\mathrm{cut}} \ge (2R+1) K (1+\varepsilon) c_K \kappa n \log_2 q = \Omega_\kappa(n^2)$.

   Dividing by the $n$-independent constant $(J+1)^K = O_\kappa(1)$ gives
   $$\frac{M_{\mathrm{cut}}}{(J+1)^K} \;\ge\; \Omega_\kappa(n) \;\xrightarrow{\;n \to \infty\;}\; +\infty.$$
   *Notice the quantifier trap:* fixing a finite $n$ can make this look tiny! At $\kappa = 10^{-6}$ and even the absurdly optimistic $c_K = 1$ (ignoring `Bad2`), $J_{\max} = 7692$ gives $(J_{\max}+1)^{26} = 10^{101.038}$, so $\log_{10}(M_{\mathrm{cut}}/(J+1)^K)$ appears to be `-94.894` at $n = 10^6$, `-52.894` at $n = 10^{48}$ — before crossing `0` near $n = 10^{101}$ and diverging as $+1 \cdot \log_{10} n$ (walk) or $+2 \cdot \log_{10} n$ (Xu `cb=|allP|`). At $\kappa = 10^{-3}, c_K = 1$ it crosses from `-17.319` ($n = 10^6$) to **`+24.681`** (walk) / **`+71.126`** (`cb=|allP|`) at $n = 10^{48}$. With realistic `Bad2` ($\kappa = 10^{-18}, J_{\max} = 192$), it jumps from `-36.548` ($n = 10^{24}$) to `-0.548` ($n = 10^{60}$) and diverges past `0` for $n > 10^{61}$. $\blacksquare$

*(Note also: even if $R$ were artificially fixed, Hölder explodes exponentially; even if $M_{\mathrm{cut}}$ were artificially fixed to $O(1)$, the Markov chain truncates $> 99\%$ of its mass.)*

### 3.3 Escape-Hatch Check: Abandoning Fixed $\kappa > 0$ for `y = floor(n^{0.1})` (`[T*]`/`[T]`)

What if we replace `y = floor(kappa n)` by the sublinear cutoff `y = floor(n^{0.1})` (so $\kappa(n) = n^{-0.9}$, matching Xu's $Z = \exp(L^{0.24})$)?
- On the $Q_Y$ engine itself, `(C1..C5)`, `M_cut`, `Bad2`, $\mathscr{O}_j^{(0,\mathrm{arc},\mathrm{ind})}$, and unconditional Weil-RH major arcs **all become feasible** with `save = O(n^{-A_Q})`.
- **HOWEVER, a second structural obstruction hits `S_core` that does NOT hit Goldbach $N = p + a q$:**
  - Goldbach only needs a **positive** lower bound on the subset with $\omega_i(q_{\mathrm{tot}}) \ge 1$ for all $i = 1, \dots, K$; terms with $\omega_i = 0$ are simply dropped by positivity.
  - `S_core` demands **cancellation to $0$** of a signed sum ($\mu(A)\mu(C)$), so the missing-band complement $\bigcup_{i=1}^K \{\omega_i(C) = 0\}$ cannot be dropped!
  - With fixed-ratio bands ($V_i = \log 2$), that complement carries mass $1 - 2^{-K}$ (`> 0.99999994` for $K = 24$): virtually all of `S_core` survives.
  - Even with maximally wide `Bad2`-gapped bands inside $(n^{0.1}, n^{0.2}]$ ($K = 26, \gamma = 3.5$), $\sum_{i=1}^{26} V_i \le 0.1 \log n - 25 \log 3.5$, so
    $$e^{-V_i} \;\ge\; 3.5^{25/26}\, n^{-0.1/26} \;\approx\; 3.33\, n^{-0.00385},$$
    which does not even drop below `1` until $n > 10^{136.02}$, and diverges catastrophically when multiplied by the `n^{1.8}` (or `n^{3.6}` 2D-box) unsigned normalization gap of `y = floor(n^{0.1})` (`log10` at $n = 10^{150}$ is `+269.95` / `+539.95`).
  - Even at unrestricted $y = 0$, $\sum_{i=1}^K V_i \le \log n \implies \max_i e^{-V_i} \ge n^{-1/K} \gg n^{-2}$ for all $K \ge 1$.

### 3.4 Honest Positive Contrast on $\mathbb{F}_5[T]$ (`[T*]`)

If one asks instead for the **positivity** statement $f = P + a Q$ ($P, Q$ monic irreducible of degree $n$ / $\le n$) over $\mathbb{F}_5[T]$ with polylog-degree cofactor $\deg a \le C_{\mathrm{tot}} \log_5 n$ (i.e. $|a| \le n^{C_{\mathrm{tot}}}$), then the exact Track 3A machinery carries over unconditionally (replacing Alpöge's Dirichlet GRH by Weil's RH for curves over $\mathbb{F}_5$, and using exact ultrametric lattice reduction and unconditional Weil Kloosterman bounds). This still does not touch $a = 1$ or `S_core`.

---

## 4. Reproducibility & Hygiene

- Script: `scripts/exp_s22_3_polylog_and_score.py` (pure Python 3 stdlib, executed with `py -3 -B -I`).
- Output: `results/s22_3_results.json`.
- Zero temporary downloads retained (scratch download directory deleted upon completion).
- Zero-PII verified, UTF-8 no-BOM + LF, author `nap`.
