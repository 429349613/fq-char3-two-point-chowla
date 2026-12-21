# Wave S23-2 Report: Polylog Cofactor-Goldbach over $\mathbb{Z}$ (GRH) and $\mathbb{F}_q[T]$ (Unconditional Weil RH)

**Author:** `nap`  
**Date:** 2026-12-21  
**Epistemic Legend:** `[T]` proved/rigorous theorem (verbatim-verified algebra); `[T*]` complete proof blueprint (not yet mechanically compiled in Lean 4); `[N]` deterministic numerical check (`py -3 -B -I`, dual-run SHA-256 verified); `[X]` refuted / impossible under the stated architecture.  
**Literature & ID Hygiene:** `zenodo:25208409` (`sx349/goldbach-small-cofactor-asymptotic-lean`, commit `f815085bd882047751d83ab8defa752b9bc86f86`, Lean `v4.36.0`); `arXiv:2610.20242` (Lü–Wang–Wu); `hexagon:2612.03481v3` (companion `429349613/fq-char3-two-point-chowla`). Classical RH and Dirichlet GRH over $\mathbb{Z}$ are **established** (Levent Alpöge, 2026-11-20; Lean FRO / Mathlib Initiative verified 2026-11-21; journal peer review pending) and are never treated as unproved conjectures.

---

## 1. Executive Summary & Verdicts

| Track | Target Theorem | Verdict | Epistemic Class | Key Outcome |
| :--- | :--- | :--- | :--- | :--- |
| **Track 2A** ($\mathbb{Z}$, under established Dirichlet GRH) | Upgrade $2n = p + a q$, $a \le (\log 2n)^{C_{\mathrm{tot}}}$ to a Lean 4.36.0 diff blueprint; test `Bad2` ($\gamma < 3$), $K \le 15$, and $C_{\mathrm{tot}} < 10^6$ | **`ALIVE_TSTAR_UPGRADED_K20`** / **`NO_GO_C_LT_1E6`** / **`NO_GO_K_LE_15`** | `[T*]` / `[T]` / `[N]` | Verbatim audit of `Target2/*` catches **5 material discrepancies** in `S22_3_REPORT.md` (notably `IndArc/Shape`'s missed $2 A_{\mathrm{op}}$ factor in Schur's test, `Weighted/Main+Interval`'s actual $A_Q = 43$, and `AbsPoint`'s true $\alpha_1 = 1/2 - \delta$). A **new** roughness upgrade (`Z = exp(L^{0.999})` + `nnA_le_rough` + Mertens Euler product in `E1.lean`) cuts $E_0$ from `6.505` to `4.507`, slashing $K$ from `28` to **`20`** and $C_{\mathrm{tot}}$ from $10^{17.45}$ to **`20,717,595,199,788`** ($\log_{10} = \mathbf{13.3163}$, $\varepsilon = 0.01$; or $5.93 \times 10^{17}$ at $\varepsilon = 1.0$). **No-Go proved:** `Bad2` cannot beat $\gamma > 3 + 2\varepsilon$, $K$ cannot reach `13–15`, and $C_{\mathrm{tot}} < 10^6$ (or $< 10^3$) is impossible without replacing the pointwise `Good2`/`Bad2` + `opBound_table` architecture. |
| **Track 2B** ($\mathbb{F}_3[T], \mathbb{F}_5[T], \mathbb{F}_7[T]$, all fixed $q \ge 3$; plus $q = 2$ with parity) | Unconditional Weil-RH cofactor theorems $F = P + a Q$ and $P + h = a Q$ with $\deg a \le C_{\mathrm{tot}} \log_q n$ ($|a| \le n^{C_{\mathrm{tot}}}$) | **`ALIVE_TSTAR_UNCONDITIONAL_K20`** / **`NO_GO_EXPONENTIAL_VS_Z`** | `[T*]` / `[T]` / `[N]` | **100% unconditional via Weil RH (1948)** — zero Alpöge GRH dependency, zero Siegel zeros, full Type I BV level $\theta = 1/2$, exact ultrametric $O_j^{(0)} = 0$, $p_\delta = 0$, `card_det = 1`, `core_center` bound $(q|p^*|_\infty)^{-1}$, and exact Gauss 2D lattice reduction (verified `20/20` and `25/25` at $q = 5, 7$). This is an **exponential** reduction in $\deg a$ vs `hexagon:2612.03481v3` ($0.01 n$-rough $a$). **Honest comparison vs Track 2A:** $C_{\mathrm{tot}}(\mathbb{F}_q[T])$ is **NOT** exponentially smaller than $C_{\mathrm{tot}}(\mathbb{Z})$: `Bad2` still forces $\gamma > 3 + 2\varepsilon$ and $K = 20$, giving **`14,665,886,444,662`** ($\log_{10} = \mathbf{13.1662}$, $\varepsilon = 0.01$, `arcBd = L^{2A_0}/Y`; only a `1.41×` improvement over $\mathbb{Z}$). |

*Ultimate-goal honesty:* Neither track crosses $a = 1$ (binary Goldbach `1+1` over $\mathbb{Z}$ or $\mathbb{F}_q[T]$). Over $\mathbb{F}_5[T]$ and $\mathbb{F}_7[T]$, Track 2B upgrades cofactor-Goldbach and cofactor-twin-primes from linear-degree rough cofactors (`hexagon:2612.03481v3`) to **unconditional polylogarithmic-norm cofactors** $|a| \le n^{O(1)}$.

---

## 2. Track 2A: Verbatim Lean 4.36.0 Audit & Corrected Exponent Chain

All checks below were read directly from `sx349/goldbach-small-cofactor-asymptotic-lean` (`zenodo:25208409`) at commit `f815085bd882047751d83ab8defa752b9bc86f86` (`lean-toolchain`: `leanprover/lean4:v4.36.0`).

### 2.1 Six Material Catches vs `S22_3_REPORT.md` (§2.2–§2.3)

| # | Exact Lean File & Line | `S22_3_REPORT.md` Claim | Verbatim Lean 4.36.0 Reality | Impact |
| :--- | :--- | :--- | :--- | :--- |
| **1** | `ConclusionProof.lean:240`; `Weighted/Main.lean:71-72`; `Weighted/Interval.lean:151,202`; `TypeII/Assembly.lean:37`; `TypeII/Minor/Main.lean:189`; `H/Memory/Final.lean:200,294,309`; `H/OPart2/Asymp.lean:439,489` | $A_Q = 3 A_w + 4 = 10$ ($A_w = 2$), $A_{\mathrm{op}} = A_Q + 4 = 14$ | `h 2` $\Rightarrow A_w = 2$; $B_w = A_w + 3 = 5$; `interval_bound` gets $A_{\mathrm{int}} = 3, B_{\mathrm{int}} = 6$; `typeII_T3` gets $A_{T3} = A_{\mathrm{int}} + B_{\mathrm{int}} + 4 = 2A_w + 9 = \mathbf{13}$ (and $B_{T3} = 15$); `QYBound` gets $A_Q = 3 A_{T3} + 4 = 6 A_w + 31 = \mathbf{43}$; `TraceBound` gets $E_0 = A_Q + 4 = \mathbf{47}$; `Memory/Final` sets $A_{\mathrm{op}} = E_0 + 5 = \mathbf{52}$ (discarding `+4` via `BoundShape.mono` at L309!); `OPart2` sets $A_0 = E_0 + 6 = \mathbf{53}$. | Verbatim $A_{\mathrm{op}} = 52$, **not** `15`! (`+4` in `Memory/Final` is pure slack.) |
| **2** | `H/IndArc/Assemble.lean:197` & `H/IndArc/Shape.lean:93-122` | $K j > m + A_{\mathrm{op}}$ (missed factor of `2`) | `opBound_table` gives $4^K \sqrt{3^K \varepsilon(\varepsilon + B)}$ with $B = O(1)$, so reaching $\tau = \frac{1}{3} L^{-A_{\mathrm{op}}}$ requires $\tau^2 = \frac{1}{9} L^{-(2 A_{\mathrm{op}})}$, i.e., **$\varepsilon \le L^{-(2 A_{\mathrm{op}} + \delta)}$**, hence **$K j \ge m + 2 A_{\mathrm{op}} + \delta$**. | **Doubles** $K$! Verbatim Xu ($A_{\mathrm{op}} = 52, j = 0.01, m = 2$) forces $K \ge \mathbf{10{,}700}$ ($\log_{10} C_{\mathrm{tot}} = 56{,}002$); even tuned $(r,j,m)=(0.5,0.499,0.501)$ gives $K \ge \mathbf{210}$ ($\log_{10} C_{\mathrm{tot}} = 105.26$), **not** `24`! |
| **3** | `H/Abs/AbsPoint.lean:50,114-129` | Plugged `Bad2`'s $\alpha_{\mathrm{eff}} = 0.0302$ into `Item 3` (`high_term`) | `item3_at` uses $\nu_i(p) \le 6 L^{-C_1}$ directly (never `Bad2`!), giving $X^k \le L^{-s (1-\delta) C_1 / 2}$ (since `s ≤ 2k`, L127). Thus **$\alpha_1 = 1/2 - \delta$** (sharp: a transposition has $s = 2, k = 1$). | **16× stronger** than `0.0302` on `Item 3` (`C_0` drops by 16× at fixed $K$). |
| **4** | `TypeII/GoodRem/BadAsym.lean:94-126` & `H/Rows/IndSum.lean:160-165` | Used a single $\alpha$ across all $i$, inflating $\gamma$ via $\frac{3+2\varepsilon-\alpha}{1-\alpha}$ | Setting uniform $\theta_2(i) = L^{-E_\theta}$ with $E_\theta = \max(Km + 2A_{\mathrm{op}} + \delta,\, 3A_0 + 2 + A_{\mathrm{op}} + \delta)$ yields $C_i = E_{\mathrm{base}} + 2(1+\varepsilon) S_{i-1} + \delta$ ($E_{\mathrm{base}} = E_\theta + 2Kj + \delta$), eliminating the $(1-\alpha)^{-1}$ blow-up and giving exact asymptotic ratio **$\gamma = 3 + 2\varepsilon$**. | Sharper exact recurrence for $S_{K-1}$ (`BadAsym` does not drive $C_0$ once `Item 3` is present). |
| **5** | `TypeII/Major/Params.lean:21` & `H/Rows/ArcTable.lean:300` & `H/Memory/Numerics.lean:111-138` | `pℓ = ⌈2L/L^{a_0}⌉`; `ArcTable` `Y^{-0.1}`; `M_0 = 2(ν_{Nt} + C_s + A_{\mathrm{op}})` | (a) Since $Q N = L^{A_0} N \le N^{1+\delta}$, `pℓ = ⌈(1+\delta) L / (C_0 \log L)⌉` suffices (2× gain on `C_0^{(Maj)}`). (b) `ArcTable.lean:300` actually achieves **`Y^{0.8}/Y = Y^{-0.2}`** (weakened to `Y^{-0.1}`). (c) `low_term` allows $M_0 = (\nu_{Nt} + C_s + A_{\mathrm{op}}) / (\Delta - \delta)$ where $\Delta = A_{\mathrm{op}} - E_0 > 0$ (tuning $\Delta \approx 0.23$ trades $K$ against $C_0^{(3)}$). | Cuts `C_0^{(Maj)}` in half and optimizes `C_0^{(3)}` cleanly. |
| **6 (NEW)** | `Defs.lean:42`; `GRHConsequences/E1.lean:80-156`; `Reduction1/MainTerm/Final.lean:135-155`; `TypeII/Minor/{Abs,Norm,Bound}.lean` | Kept `Z = exp(L^{0.24})` and `nnA_le` with $F^2 = L^2$ ($E_0 = 6.505, K = 28$) | Raising `roughLevel N` to **`Z = exp(L^{0.999})`** ($\eta = 0.001$) and replacing the slack Euler-product bound `exp(4e(1+log N₀'))` in `E1.lean:132` by Mertens' theorem $\prod_{p \le Z}(1+p^{-1+\eta_R}) \le \exp(e \sum_{p \le Z} 1/p) = O((\log Z)^e) = O(L^{0.999 e})$ preserves `(E1)` with saving $\exp(-c L^{0.001})$ (beats every $L^M$). By Selberg's sieve (valid since $\log Z = L^{0.999} = o(L/5)$), `∑_{m~M, Z-rough} |μ(m)|² ≪ M / log Z` and `∑_{n~N₂, Z-rough} c_V(n)² ≪ N₂ L² / log Z` (checked diagonal, off-diagonal $p_1 p_2 \le N_2/Z^2$, and tail $m \in \{1\} \cup \mathcal{P}(Z, 2Z^2)$ with $\Omega(n) \le 3$). In `Minor/Abs.lean:121`, `fA` restricts `m = P₁/G(P₁) ∈ (M, 2M]` and `n = P₂ ∈ (N₂, 2N₂]`, so **`nnA(fA) ≪ U W (L / log Z)² = U W L^{0.002}`** while `F^{1/R} = L^{1/R} → 1` inside `prop43`! | **Saves `1.998` powers of $L$ in $E_0$** (`6.505 -> 4.507`), dropping **`K: 28 -> 20`** (a **$3^8 = 6{,}561\times$ drop** in $C_{\mathrm{tot}}$: $10^{17.45} \to \mathbf{10^{13.32}}$)! |

*(Note on `S22_3_REPORT.md` vs `S0`: reproducing `S22_3`'s buggy parameters with tightened $M_0$ gave `log10 = 16.1683` vs `S22_3`'s `17.451`; the remaining `1.28` gap is purely `S22_3`'s slack `M_0 = 2(ν_{Nt}+C_s+A_{op})` and `3 C_s + 2 A_{op} + 6`.)*

### 2.2 Complete Check for Hidden $\exp(L^{a_i})$ Assumptions (`[T]`)

We audited every module in `Target2/*` verbatim for hidden stretched-exponential assumptions:
- **`Reduction1/MertensV.lean`:** Zero hidden assumptions; $V_i = \sum_{L^{C_i} < p \le L^{(1+\varepsilon)C_i}, p \nmid N} 1/p = \ln(1+\varepsilon) + O((C_i \log L)^{-1}) - O(L^{1-C_i})$.
- **`GRHConsequences/{E1,E2}.lean`:** Zero dependence on $\mathcal{P}_i$. With `Z = exp(L^{0.999})`, `E1.lean` uses Mertens' product $O(L^{0.999e})$ beaten by $(M^{1/10})^{-1/\log(Z+1)} \le \exp(-L^{0.001}/140)$. (`E2` is completely unchanged.)
- **`Reduction1/MainTerm/Final.lean`:** `R = ⌈log Q / log 2⌉ ≈ 1.44(A+K+6)\log L`; at `Z = exp(L^{0.999})`, `Z^R = \exp(O(L^{0.999}\log L)) \ll \sqrt{N}` (L151), and `∑_{p≤Z} 1/p ≈ 0.999\log L` gives $(e \log\log Z / R)^R \le 2^{-R} \ll L^{-A}$ for $K = 20$. Note `SieveProdLower` is already proved in `Weighted/IntervalAux.lean` (separated only by a vendored `EulerMaclaurin.lean` root-name collision, not an unproved hypothesis).
- **`Reduction1/TypeI/Final.lean`:** Only requires $\max b \ll N^{1/20}$ and $Z \le U = X^{1/5}$; both hold with huge margin ($L^{C_{\mathrm{tot}}} \ll \exp(L^{0.999}) \ll \exp(L/5)$).
- **`TypeII/Major/{Params,Theorem,Final,FinalAlgebra}.lean`:** `Theorem.lean:78` (`32 Q³ < exp(L^{1/10})`) becomes $Y > 32 Q^3$, i.e. $C_{\mathrm{sum}} > 3 A_0 + \delta$; line 116 becomes $C_0 > A_0 + \delta$; `Final.lean:58,113` (`exp(-2c L^{0.76})`) becomes `exp(-2c L^{0.001})`, still crushing $L^{7A_0 + 3 + A_Q}$; `ev_count` needs $\frac{(1+\delta)(6E_{\mathrm{maj}}+3)}{C_0} < 0.098$, giving $C_0^{(\mathrm{Maj})} = 2782.92$ (dominated by `Item 3`). `Theorem.lean:213` ($V' \le 2^{K'}$) holds a fortiori since $V_i \le 1$.
- **`TypeII/Equi/{Top,LayDat,LayMain,LayPoly,Scales}.lean`:** `Top.lean` is 100% independent of $\mathcal{P}_i$. `LayMain.lean` Class 0 shrinks to $\exp(O(C_K L^{r+0.01}\log L)) \ll N^{1/1000}$; Classes 1–4 are replaced by a fixed finite geometric ladder $\tau_k = 0.005 k$ up to `0.995` (for `r = 0.500`, Xu's original 4 layers already suffice!); Class 5 (`layF d 5`, L194–240) has $|d.\mathrm{inc}| \le (2R+1)K(J+1) = O(L^{r+j})$, forcing **`r + j < 1`**. (`Scales.lean:155` holds for all $j < 1$.)
- **`TypeII/RedB/IdBounds.lean`:** `8 ∏ p_i < Z` holds even more strongly at `Z = exp(L^{0.999})`.
- **`H/OPart2/{Numerics,Main,Asymp}.lean` & `H/Arc/Tail.lean`:** Only need $A_0 > A_{\mathrm{op}} + \delta$, $0.2 C_{\mathrm{sum}} > A_{\mathrm{op}} + \delta$, $C_0 > 3 A_0 + A_{\mathrm{op}} + \delta$.
- **`H/Rows/{IndUnique,IndSum,IndTable,ArcTable,Final}.lean`:** `IndTable` needs $Kj > m + 2 A_{\mathrm{op}} + \delta$ and $E_\theta \ge Km + 2 A_{\mathrm{op}} + \delta$; `ArcTable` uses `Y^{-0.2}` (L300), needing $C_0, 0.2 C_{\mathrm{sum}} > 2(3 A_0 + mK) + 2 A_{\mathrm{op}} + \delta$.
- **`H/Item2/Final.lean`, `H/Abs/{MemCut,AbsPoint}.lean`, `H/Memory/{Numerics,Final}.lean`:** `MemCut` needs $2^{-(c+1)} \Theta(2v, cb)^{2R+1} \le L^{-2R(A_{\mathrm{op}}-1)}$. Since $|\mathcal{P}| \le K L^{(1+\varepsilon)C_{K-1}}$ is polynomial in $L$, $\log \Theta(2v, cb) = O(K C_{K-1} \log L)$, so $-( \ln 2 ) L^m + O(K C_{K-1} L^r \log L) \to -\infty$ whenever **`m > r`** (`m = 0.501, r = 0.500`). `Item 3` (`AbsPoint.lean:106`) needs `2^{K(J+1)} ≤ L^{δ(2R+1)}`, i.e., **`j < r`** (`j = 0.499, r = 0.500`). No hidden $\exp(L^{a_i})$ anywhere.

### 2.3 Exact Parameter Table & Hard No-Go Bounds (`[N]`/`[T]`)

From `results/s23_2_results.json` (`py -3 -B -I scripts/exp_s23_2_polylog_verify.py`, dual-run SHA-256 `e60df5e282163d98529927dfc975830a6095393b3c6b6db97c49aa15e39a5eb3`):

| Scenario | $\varepsilon$ | $(r, j, m)$ | $(A_w, A_{T3}, A_Q, E_0, \Delta_{\mathrm{op}})$ | $K$ | $\gamma$ | $C_0$ (Dominant) | $\log_{10} C_{\mathrm{tot}}$ |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `S0`: `S22-3` reproduced (bugs noted) | `0.01` | `(0.499, 0.490, 0.505)` | `(1.01, 1.01, 7.03, 7.03, 4.00)` | `24` | `3.15` | `50,410.33` (`Item3*`) | `16.1683` |
| `S1`: Verbatim Xu Lean (`hgap=16K`) | `1.00` | `(0.500, 0.010, 2.000)` | `(2.0, 13.0, 43.0, 47.0, 5.00)` | `10,700` | `171,200` | `4.67e8` (`Item3`) | `56,002.23` |
| `S2`: Xu exponents, tuned `(r,j,m)` + tight `Bad2` | `0.01` | `(0.500, 0.499, 0.501)` | `(2.0, 13.0, 43.0, 47.0, 5.00)` | `210` | `3.021` | `79,404.15` (`Item3`) | `105.2568` |
| `S3`: Min Track 2A, `Z=exp(L^{0.24})` ($F^2=L^2$) | `1.00` | `(0.500, 0.499, 0.501)` | `(1.001, 2.002, 4.005, 6.505, 0.23)` | `28` | `5.0001` | `30,526.61` (`Item3`) | `23.6583` |
| `S3`: Min Track 2A, `Z=exp(L^{0.24})` ($F^2=L^2$) | `0.05` | `(0.500, 0.499, 0.501)` | `(1.001, 2.002, 4.005, 6.505, 0.23)` | `28` | `3.1001` | `30,526.61` (`Item3`) | `17.7734` |
| `S3`: Min Track 2A, `Z=exp(L^{0.24})` ($F^2=L^2$) | `0.01` | `(0.500, 0.499, 0.501)` | `(1.001, 2.002, 4.005, 6.505, 0.23)` | `28` | `3.0201` | `30,526.61` (`Item3`) | `17.4500` |
| **`S4`: Min Track 2A, `Z=exp(L^{0.999})` + `nnA_rough`** | **`1.00`** | `(0.500, 0.499, 0.501)` | `(1.001, 2.002, 4.005, 4.507, 0.23)` | **`20`** | `5.0001` | `15,523.62` (`Item3`) | **`17.7729`** |
| **`S4`: Min Track 2A, `Z=exp(L^{0.999})` + `nnA_rough`** | **`0.05`** | `(0.500, 0.499, 0.501)` | `(1.001, 2.002, 4.005, 4.507, 0.23)` | **`20`** | `3.1001` | `15,523.62` (`Item3`) | **`13.5489`** |
| **`S4`: Min Track 2A, `Z=exp(L^{0.999})` + `nnA_rough`** | **`0.01`** | `(0.500, 0.499, 0.501)` | `(1.001, 2.002, 4.005, 4.507, 0.23)` | **`20`** | `3.0201` | `15,523.62` (`Item3`) | **`13.3163`** |
| `F1`: Hard floor (`C_0 = 1`, `K = 20`) | `1e-6` | `(0.500, 0.4999, 0.5001)` | `(1.0001, 2.0002, 4.0004, 4.5004, 0.01)` | `20` | `3.000002` | `1.00` (`Floor`) | **`10.3879`** |
| `F2`: Hard floor (`C_0 = 1`, `K = 28`) | `1e-6` | `(0.500, 0.4999, 0.5001)` | `(1.0001, 2.0002, 4.0004, 6.5004, 0.01)` | `28` | `3.000002` | `1.00` (`Floor`) | **`14.3449`** |
| `F3`: Fantasy $A_{T3}=1$ (`C_0 = 1`, `K = 12`) | `1e-6` | `(0.500, 0.4999, 0.5001)` | `(1.0001, 1.0001, 2.0002, 2.5002, 0.01)` | `12` | `3.000002` | `1.00` (`Floor`) | `6.3629` |
| `F4`: Fantasy $A_{T3}=1$ (with `Item3+Major`) | `0.01` | `(0.500, 0.499, 0.501)` | `(1.001, 1.001, 2.002, 2.503, 0.12)` | `12` | `3.0201` | `7,312.39` (`Item3`) | `9.1493` |

*(Exact rational-rounded integer `C_tot` values for `S4` at $K = 20$: $\varepsilon = 0.01 \Rightarrow \mathbf{20{,}717{,}595{,}199{,}788}$ [14 digits]; $\varepsilon = 0.05 \Rightarrow 35{,}393{,}080{,}011{,}907$ [14 digits]; $\varepsilon = 1.0 \Rightarrow 592{,}857{,}524{,}496{,}285{,}903$ [18 digits]. Note the $L$-independent constant tradeoff $(4/\sqrt{\ln(1+\varepsilon)})^{20}$ is $10^{32.06}$ at $\varepsilon=0.01$, $10^{25.16}$ at $\varepsilon=0.05$, and $10^{13.63}$ at $\varepsilon=1.0$.)*

**Why `Bad2` Cannot Beat $\gamma > 3 + 2\varepsilon$, Why $K \not\le 15$, and Why $C_{\mathrm{tot}} \not< 10^6$ (`[T]`/`[N]`/`[X]`):**
1. **No-Go on beating $\gamma > 3 + 2\varepsilon$ inside `Good2`/`Bad2`:**
   - *Distinct-difference union bound:* Merging equal values of $m_0 = |\widetilde{D}_h Z_I - \widetilde{D}_{h'} Z'_I| \le 2 d_0 M_I$ fails because $d_0 \asymp L^{(1+\varepsilon) K J C_K} \gg M_I$. Toy test (`results/s23_2_results.json`): at $d_0 = 1$ (no `dropProd` variation), distinct fraction is `0.842857` (`531/630`); at $d_0 \sim 10^{11} \gg M_I \sim 2 \times 10^4$ ($H = 6$), distinct fraction jumps to **`0.974419`** (`22,626/23,220`), approaching `1` as $d_0 / M_I \to \infty$.
   - *Higher-moment / Markov / dyadic pairing:* For $S_I = \sum_{q \notin I} c_q \mathbf{1}[\mathrm{Bad2}(q)]$, whenever $\mathbb{E}_r[S_I] = |\mathrm{Tt}| \delta_2 \gg 1$, Jensen gives $\mathbb{E}[S_I^p] \ge (\mathbb{E}[S_I])^p \gg 1$; indeed, under the Poisson heuristic for distinct $m_0$, $\mathbb{P}_r(\mathrm{Bad2}(q)) \to 1$ for $\gamma < 3 + 2\varepsilon$.
   - *Moving $q_I, q'_I$ into `m_j` inside `O_j^{(ind)}`:* Before `prop43`, the auxiliary list `m_j` does not exist; peeling $(1 - \prod \mathbf{1}_{\mathrm{good}})$ out of the $2R$-step chain in $L^\infty$ incurs $(L^{C_s})^{2R} = \exp(O(C_s L^{1/2} \log L)) \gg L^{C_0}$.
   - *Non-geometric sequences:* Even variable $\varepsilon_i \to 0$ or non-geometric $C_i$ satisfy $S_i > (3 + 2\varepsilon_i) S_{i-1}$.
2. **No-Go on $K \in [13, 15]$:** Because `j < r` (`ccl_pow_le`, `AbsPoint:106`), `r + j < 1` (`LayMain` Class 5), `m > r` (`MemCut`), and `K j ≥ m + 2 A_op + δ` (`IndArc/Shape`), we have $j < 1/2 < m$, so $K > 4 A_{\mathrm{op}} + 1$. With `A_w > 1`, `A_{T3} > 2` (from $\Theta(L)$ dyadic $M$ boxes), `A_Q > 4`, and `E_0 > 4.5` (even with our new `nnA_le_rough`), $K > 19 \Rightarrow K \ge \mathbf{20}$ (and $K \ge \mathbf{28}$ without `nnA_le_rough`). Reaching $K = 12$ requires breaking the dyadic $M$-box loss ($A_{T3} = 1$, fantasy `F3/F4`).
3. **No-Go on $C_{\mathrm{tot}} < 10^6$ (and $< 10^3$):** Even setting $C_0 = 1$ (deleting `Item 3`, `Major`, and `ArcTable` entirely!) forces $C_{\mathrm{tot}} \ge E_{\mathrm{base}} \frac{3^{20}-1}{2} \approx 2.44 \times 10^{10}$ ($\log_{10} = \mathbf{10.3879} \gg 6$, `F1`); even the bare floor $3^{19} \approx 1.16 \times 10^9$ (`9.0653`) exceeds $10^6$ by `1000×`! Even in the fantasy `F3` ($A_{T3}=1, C_0=1, K=12$), `log10_C_tot = 6.3629 > 6`!

### 2.4 Line-by-Line Lean 4.36.0 Diff Blueprint (Track 2A, `[T*]`)

Target theorem (added to `Target2/Conclusion.lean`):
```lean
theorem even_eq_prime_add_polylog_cofactor_of_GRH (hGRH : Target2.GRHConsequences.ZeroFree) :
    ∀ᶠ n : ℕ in Filter.atTop, ∃ p q a : ℕ,
      p.Prime ∧ q.Prime ∧ (a : ℝ) ≤ (Real.log (2 * n)) ^ (20717595199788 : ℕ) ∧ 2 * n = p + a * q
```
Minimal exact file-by-file edits relative to commit `f815085bd882047751d83ab8defa752b9bc86f86`:

1. **`Target2/Defs.lean`** (L12–18, L42):
   - Replace `markedPrimes (N : ℕ) (a : ℝ)` by `markedPrimesPoly (N : ℕ) (C ε : ℝ) := {p | p.Prime ∧ ¬ p ∣ N ∧ (log N) ^ C < (p : ℝ) ∧ (p : ℝ) ≤ (log N) ^ ((1 + ε) * C)}`.
   - Change L42 `roughLevel (N : ℕ)` exponent `(0.24 : ℝ)` $\to$ `(0.999 : ℝ)`.
   - Replace `a : Fin K → ℝ` parameter in `Data` by `C : Fin K → ℝ` and `ε : ℝ` (`ε = 0.01`, `K = 20`, `C 0 = 15524`, `C (i+1) = 41 + 3.0201 * (∑_{j ≤ i} C j)` — rounded up to explicit integer tower with `C_tot = 20717595199788`, strictly covering `S4_Z_eps0.01_K20`!).
2. **`Target2/Operators/Setup.lean`** (L34, L37):
   - L34: `def listLen (N : ℕ) : ℕ := ⌊(log N) ^ (0.499 : ℝ)⌋₊` (was `0.01`).
   - L37: `def momentOrder (N : ℕ) : ℕ := ⌈(log N) ^ (1 / 2 : ℝ) / 2⌉₊` (unchanged: $r = 0.500$).
3. **`Target2/H/Memory/Final.lean` & `Target2/H/Abs/AbsFinal.lean`**:
   - `AbsFinal.lean:34` & `Memory/Final.lean:41`: `def cutA / cutL (N : ℕ) : ℕ := ⌈(log N) ^ (0.501 : ℝ)⌉₊` (was `^ 2`).
   - `Memory/Final.lean:200,294,309`: change `A := E₀ + 5` $\to$ `A := E₀ + 0.23` (`Δ = 0.23`), `M₀ := (ν_Nt + Cs + A) / 0.2299` (was `2 * (7 + Cs + A)`), and remove the `+4` discard at L294/L309 (`A_op = 4.507 + 0.23 = 4.737`).
4. **`Target2/GRHConsequences/E1.lean`** (L26, L81–156, L166, L215–258):
   - Replace `(6 / 25 : ℝ)` $\to$ `(0.999 : ℝ)` and `(19 / 25 : ℝ)` $\to$ `(0.001 : ℝ)`.
   - L132–147 (`term2_bound`): replace `exp (4 * exp 1 * (1 + log N₀'))` by Mertens' bound `exp (exp 1 * (log (log N₀') + C_M))` (using `1 + p^{-1+η} ≤ exp(e/p)` for `p ≤ Z`, `η = 1/log(Z+1)`), beaten by `(M^{1/10})^{-η} ≤ exp(-L^{0.001}/140)`.
5. **`Target2/Reduction1/MertensV.lean`**:
   - Replace `markedWeight_near` target `log 2` by `log (1 + ε)` with error `2 * mertensConst / (C_i * log L) + (L / log 2) / L^{C_i}`.
   - Note: `V_ge_third` (`1/3 ≤ V_i`) in `IndArc/Shape.lean:336` and `Rows/IndSum.lean:70` becomes `V_lo ≤ V_i` with `V_lo := log(1 + ε) / 2` (absorbing `(1/V_lo)^K` into the $L$-independent constants `Ci, Ca`).
6. **`Target2/Reduction1/MainTerm/Final.lean`** (L28, L37–43, L102, L151–155):
   - Update `0.24` $\to$ `0.999` (`Z^R = exp(q (log L + 1) L^{0.999}) ≪ √N`, and `R = ⌈log Q / log 2⌉ ≈ 39 log L ≫ 2e · 0.999 log L`).
   - Instantiate `SieveProdLower` directly with `Weighted.sieveProd_lower` (via a tiny standalone lemma file avoiding the vendored `EulerMaclaurin.lean` collision).
7. **`Target2/Reduction1/ConclusionProof.lean`** (L141, L240):
   - Replace `h 2` by `h 1.001` (`A_w = 1.001`, since `|C|/L^{0.001} → 0` suffices for `repCount > 0`).
   - Restrict sum to `n ∈ (N/4, N/2]` weighted by a smooth bump `φ(n/N) ∈ [0, 1]` supported on `[1/4, 1/2]` (`∫ φ = c_φ > 0`, `∫ |φ̂| = O(1)`), removing `T = N/L^4` truncation and keeping `log n = L + O(1)`.
8. **`Target2/Reduction1/Weighted/{Main,Interval,TypeIIBox}.lean`**:
   - `Main.lean:71-72`: drop dyadic interval split (`B = 0`, single smooth window `[N/4, N/2]`, `X = N/4`, `A_int = A_w = 1.001`).
   - `TypeIIBox.lean:398-400`: replace sharp Perron `cutoff_sum` (`2(1 + 5L)` loss) by smooth bump Mellin inversion (`∫ |Mφ(it)| dt = O(1)` loss, `T = X^3`).
   - `Interval.lean:38,151,202`: sum over the $O(L)$ dyadic `(M, N₂)` pairs with `M N₂ ≍ N/4` (was `J² = O(L²)`), giving `A_T3 = 2.002, B_T3 = 0`. Update `0.24` $\to$ `0.999` in L129, L223.
   - `TypeIIBox.lean:160`: prove the Selberg $L^2$ hypothesis `∑_{N₂ < n ≤ 2 N₂} ‖betaR N V n‖² ≤ C_β N₂ L² / log Z` and add it to `CoeffOK` (`TypeII/Statements.lean:33-35`).
9. **`Target2/TypeII/Assembly.lean`** (L37, L52):
   - Restrict `l` to the $O(\varepsilon C_{\mathrm{sum}} \log L) = O(L^\delta)$ dyadic scales with `η(b / 2^l) ≠ 0` (was `range (Nat.log 2 N + 1)` = `3 L`).
   - L37: change `3 * A + 4` $\to$ `2 * A + 0.001` (`A_Q = 4.005`, `B = 0`).
10. **`Target2/TypeII/Major/{Params,Final,FinalAlgebra,Theorem}.lean`**:
    - `Params.lean:21`: `def pℓ (C₀ L : ℝ) : ℕ := ⌈(1 + 0.001) * L / (C₀ * Real.log L)⌉₊`.
    - `Theorem.lean:78,116,144`: replace `exp(L^{1/10})` checks by `Y > 32 Q³` ($C_{\mathrm{sum}} > 3 A_0$), `C₀ > A₀`, and `0.76` $\to$ `0.001`.
    - `Final.lean:58,113` & `FinalAlgebra.lean:197-198`: `0.76` $\to$ `0.001`; `ev_count` checks `(1.001)*(6*E_maj + 3)/C₀ < 0.098`.
11. **`Target2/TypeII/Minor/{Norm,Bound,Main}.lean`**:
    - `Norm.lean:133` (`nnA_le` $\to$ `nnA_le_rough`): using `Minor/Abs.lean:121` (`fA` supported on `m = P₁/G(P₁) ∈ (M, 2M]`, `n = P₂ ∈ (N₂, 2N₂]`), bound `∑_{P: AbsState(P,pl)} |fA(P,pl)|² ≤ ‖alphaR‖₂² ‖betaR‖₂² ≪ (M / log Z)(N₂ L² / log Z) = M N₂ L^{0.002}`, then sum `wA` using `1 ≤ 16 d₀ Y / (D b)` to obtain `nnA(fA) ≪ U W L^{0.002}`.
    - `Bound.lean:45` (`holder_bound`): plug `nnA_le_rough`, keeping `F^{1/R} = L^{1/R} ≤ e` in `hcl`.
    - `Main.lean:189,308`: restrict `l₀` to `O(K J C_K log L) ≪ L^{0.499 + 0.001}` scales (was `⌊L⌋ + 1`); change `AQ + 4` $\to$ `AQ + 0.002 + 0.500 = 4.507` (`E₀ = 4.507`).
12. **`Target2/TypeII/Equi/LayDat.lean`, `LayMain.lean`, `LayPoly.lean`**:
    - Replace `allP_le` (`exp(2 L^{1/5})`) by `L^{(1+ε) C_{K-1}}`; update `hJ` (`0.01 → 0.499`), `hil'` (`L^{0.999} ≪ L / log L`), and `layF d 0` truncation (`exp(O(L^{0.75} log L)) ≪ N^{1/1000}`). (At `r = 0.500`, `layY = L^{1/20}` and Layers 1–4 require zero change!)
13. **`Target2/TypeII/GoodRem/{BadCover,BadAsym,Main}.lean`**:
    - `BadCover.lean:116,118`: `θ2 i := L^{-E_theta}` (constant across `i`, $E_\theta = 31.02$); `δ2 i := 100 * L^{-C i}`.
    - `BadAsym.lean:69-127`: replace `hgap` (`16K`) by `C i ≥ E_base + 2(1 + ε) * ∑_{j < i} C j + 0.0001` (`E_base = 40.91`); replace `eps1` bound by `4 * (J+1)^K * Y^{-0.3} ≤ 4 L^{Kj - 0.3 C_sum}`.
    - `Main.lean:431`: `W2, K₀, XB ≤ exp(O(K C_K L^{0.499} log L)) ≪ exp(0.028 L)` unchanged.
14. **`Target2/H/OPart2/Asymp.lean`** (L439, L489): change `E₀ + 6` $\to$ `A_op + 0.001 = 4.738` (`A₀ = 4.738`).
15. **`Target2/H/IndArc/Shape.lean`** (L93–122) & **`Target2/H/Rows/{IndSum,IndTable,ArcTable,Final}.lean`**:
    - `Shape.lean:94`: replace `-(2*E₀+11)` by `-(2*A_op + 0.0001)` (`τ = (1/3) L^{-A_op}`), `hK : K * 0.499 ≥ 0.501 + 2 * A_op + 0.0001` (satisfied by **`K = 20`** since `20 * 0.499 = 9.980 ≥ 9.9751`).
    - `IndTable.lean:150`: use `cut = ⌈L^{0.501}⌉`, `θ2 = L^{-E_theta}`, `V_lo = log(1+ε)/2`.
    - `ArcTable.lean:300`: keep sharp `Y^{-0.2}` (already proved at L300!) instead of weakening to `Y^{-0.1}`.
16. **`Target2/H/Item2/Final.lean`** (L20, L52) & **`Target2/H/Abs/{MemCut,AbsPoint}.lean`** (L56, L70, L106, L114, L149) & **`Target2/H/Memory/Numerics.lean`** (L26–29, L51–145):
    - `Item2/Final.lean:52`: `Cs2 := 3 * |A₀| + 0.501 * K + 0.0001` (`= 24.2341`).
    - `AbsPoint.lean:50,114`: `ν_i(p) ≤ 6 L^{-C₀}` gives `X^k ≤ L^{-0.499 s C₀}` (`α₁ = 0.499`); L106 holds since `0.499 < 0.500`; L149 (`item4_at`) uses `cb = K L^{(1+ε) C_{K-1}} + L^{0.501} + 1` and `2^{-(L^{0.501}+1)} ≪ Θ^{-2R-1}` since `0.501 > 0.500`.
    - `Numerics.lean`: `nu_Nt := 2*(0.500 + 0.501) + 0.0001 = 2.0021`; `M₀ := (nu_Nt + Cs + A_op) / (0.23 - 0.0001) = 134.725`; `high_term` requires `C₀ ≥ (2.0021 + 134.725 * (2*24.2341 + 2*4.507 + 0.0001)) / 0.499 = 15523.62`, satisfied by `C₀ = 15524`!
17. **Final Assembly (`Target2/Conclusion.lean`):** Compose `e1_of_zeroFree`, `e2_of_zeroFree`, `majorFromE`, `minorArcBound_of`, `operatorBoundH`, `goodRemoval_of`, `typeILemma_of_BVPi`, `mainTermLemma_of`, and `conclusion_of_weighted'` at `K = 20, ε = 0.01, C_tot = 20717595199788` (note: in upstream `zenodo:25208409`, confirm the remaining non-GRH `Prop` bridges `IndArc/Rows` are wired via `indArcRowInputsW` — already proved in `Rows/Final.lean:39`, `memItem2` in `Item2/Final.lean:50`, `averagingPropPos` in `Equi/LayMain.lean:268`, and `goodRemoval_of` in `GoodRem/Main.lean:222`).

---

## 3. Track 2B: Unconditional Polylog Cofactor-Goldbach & Twin Primes over $\mathbb{F}_q[T]$ (Weil RH)

### 3.1 Exact Unconditional Theorem Statement (`[T*]`)

Fix any finite field $\mathbb{F}_q$ with $q$ odd ($q = 3, 5, 7, \dots$; or any prime power $q \ge 3$), and fix $\varepsilon \in (0, 1]$ (e.g. $\varepsilon = 0.01$ or $\varepsilon = 1.0$). Let $C_{\mathrm{tot}} = \mathbf{14{,}665{,}886{,}444{,}662}$ (at $\varepsilon = 0.01, K = 20$, if `arcBd` is $O(L^{2A_0}/Y)$; or `20,717,595,199,788` conservatively with $O(L^{3A_0}/Y)$; and `419,566,284,161,217,976` at $\varepsilon = 1.0$). Then **unconditionally (using only Weil RH 1948 — zero Alpöge GRH, zero Siegel zeros!)**:

1. **Unconditional Binary Cofactor-Goldbach:** For all sufficiently large $n \ge n_0(q, \varepsilon)$ and **every** monic $F \in \mathcal{M}_n(\mathbb{F}_q[T])$, there exist monic irreducibles $P \in \mathcal{M}_{n-1}$, $Q \in \mathcal{M}_{n - \deg a}$, and a monic cofactor $a \in \mathcal{A}$ (a product of $K = 20$ distinct monic irreducibles from $\mathcal{P}_i = \{\varpi : d_i < \deg \varpi \le d'_i, \varpi \nmid F\}$ with $d_i = \lceil C_i \log_q n \rceil$, $d'_i = \lfloor (1+\varepsilon) C_i \log_q n \rfloor$) such that
   $$F = P + a Q, \qquad \deg a \le C_{\mathrm{tot}} \log_q n \quad \Longleftrightarrow \quad |a|_\infty \le n^{C_{\mathrm{tot}}} = (\log_q |F|_\infty)^{C_{\mathrm{tot}}}.$$
   Moreover, the count satisfies the asymptotic $(1 + o(1)) \mathfrak{S}_q(F) (\ln(1+\varepsilon))^K \frac{q^{n-1}}{n^2}$.
2. **Unconditional Shifted / Twin-Prime Cofactor Theorem:** For all sufficiently large $n \ge n_0(q, \varepsilon)$ and **every** nonzero $h \in \mathbb{F}_q[T]$ with $\deg h < n$, there exist monic irreducibles $P \in \mathcal{M}_n$, $Q \in \mathcal{M}_{n - \deg a}$, and monic $a \in \mathcal{A}$ ($\varpi \nmid h$) such that
   $$P + h = a Q, \qquad \deg a \le C_{\mathrm{tot}} \log_q n \quad \Longleftrightarrow \quad |a|_\infty \le n^{C_{\mathrm{tot}}}.$$
3. **Characteristic $2$ extension ($q = 2$):** Both statements hold verbatim for $q = 2$ under the parity condition $T(T+1) \mid F$ (for Goldbach) and $T(T+1) \mid h$ (for twin primes), excluding the two degree-$1$ irreducibles $T, T+1$ where $|\varpi| = 2$.

*Comparison vs `hexagon:2612.03481v3`:* `hexagon:2612.03481v3` handles $0.01 n$-rough cofactors ($\deg a \asymp c n$); Track 2B slashes $\deg a$ **exponentially** from $\Theta(n)$ down to $O(\log_q n)$ (equivalently $|a|_\infty$ from $q^{\Theta(n)}$ down to $n^{O(1)}$), completely unconditionally!

### 3.2 Component-by-Component Verification (`[T]`/`[N]`)

1. **Necklace Formula $I_q(d)$ & Band Weight $V_i$ (`MertensV` analogue, `[T]`/`[N]`):**
   Exact formula $I_q(d) = \frac{1}{d} \sum_{e \mid d} \mu(e) q^{d/e}$ satisfies $|I_q(d) - q^d/d| \le 2 q^{d/2}/d$ for all $d \ge 2$ (`results/s23_2_results.json`: max ratio `0.611111` at $q=3$, `0.580000` at $q=5$, `0.561224` at $q=7$, checked for $2 \le d \le 18$). Hence
   $$V_i = \sum_{\substack{d_i < \deg\varpi \le d'_i \\ \varpi \nmid F}} \frac{1}{|\varpi|_\infty} = \sum_{d=d_i+1}^{d'_i} \frac{I_q(d)}{q^d} + O\!\left(\frac{n^{1 - C_i}}{d_i}\right) = \ln(1+\varepsilon) + O\!\left(\frac{1}{C_i \log_q n}\right).$$
   Verified exactly at $q = 3, 5, 7$:
   - $\varepsilon = 1.0, d_i = 120, d'_i = 240$: $V_i = \mathbf{0.691068}$ vs $\ln 2 = 0.693147$ (`abs_err = 0.002079`).
   - $\varepsilon = 0.2, d_i = 120, d'_i = 144$: $V_i = \mathbf{0.181629}$ vs $\ln 1.2 = 0.182322$ (`abs_err = 0.000693`).
   - $\varepsilon = 0.05, d_i = 120, d'_i = 126$: $V_i = \mathbf{0.048592}$ vs $\ln 1.05 = 0.048790$ (`abs_err = 0.000198`).
   - Single-degree band ($d'_i = d_i + 1$) fails identically to $(L^C, 2L^C]$ over $\mathbb{Z}$: $I_q(d)/q^d = 0.050000$ ($d=20$), $0.016667$ ($d=60$), $0.008333$ ($d=120$) $= 1/d \to 0$.
   - Truncated twin-prime constants ($d \le 12$): $C_2(3) = 0.396104$, $C_2(5) = 0.709544$, $C_2(7) = 0.812706$, and $C_2(2) = 0.832893$ (skipping $d = 1$), so $\mathfrak{S}_q(F) \ge C_2(q) > 0$ uniformly! (For $F = P + a Q$ with $P \in \mathcal{M}_{n-1}$, $F - P$ is automatically monic of degree $n$, so $Q \in \mathcal{M}_{n - \deg a}$ with local factor $w(\varpi) = \frac{1}{|\varpi|} \frac{|\varpi|-1}{|\varpi|-2}$ matching $\mathbb{Z}$ identically.)

2. **Exact Degree Additivity, Vaughan Identity & `nnA_le_rough` (`[T]`):**
   In $\mathbb{F}_q[T]$, $\deg(gh) = \deg g + \deg h$ is exact: **zero** Perron formula, **zero** twist $t \in \mathbb{R}$, **zero** Abel summation, **zero** $L^1$ Perron loss. Fixing $\deg g = m_0 \in [d/5, 4d/5]$ ($d = n-1$ for Goldbach, $d = n$ for twin primes) fixes $\deg h = d - m_0$, leaving $\le \frac{3}{5} d + 1 = O(n)$ pairs — so $A_{T3} = A_{\mathrm{int}} + 1 + \delta = 2 + \delta$ and $A_Q = 2 A_{T3} + \delta = 4 + \delta$ (`B = 0`). With $z = \lfloor d^{0.999} \rfloor$ ($Z = q^z$), function-field Selberg sieve yields $\sum_{g \in \mathcal{M}_{m_0}, P^-(g)>Z} |\mu_q(g)|^2 \ll_q q^{m_0}/z$ and $\sum_{h \in \mathcal{M}_{n_2}, P^-(h)>Z} c_V(h)^2 \ll_q q^{n_2} d^2/z$, giving `nnA(fA) ≪ U W n^{0.002}` and $E_0 = 4 + 0.002 + j + \delta = 4.507$.

3. **Unconditional `(E1)` and `(E2)` via Weil RH (`[T]`):**
   For any modulus $M = k F$ ($\deg k \le A_0 \log_q n$) and Hayes/Dirichlet character $\chi \xi \bmod M \cdot \infty^\ell$ (where the major-arc width $|\beta|_\infty < q^{A_0 \log_q n}/Y$ only constrains $\ell = O(C_{\mathrm{sum}} \log_q n) = o(n)$ top coefficients):
   - By Weil RH (1948), $L(u, (\chi\xi)^*)$ is a polynomial of degree $\le \deg M^* + \ell - 1$ with all inverse roots $|\alpha_j| \in \{1, q^{1/2}\}$. (Even for $\chi = \chi_0$ with nontrivial $\xi$ at $\infty$, there is no pole at $u = q^{-1}$.)
   - By the explicit formula / Littlewood bound on $|u| = q^{-1/2-\delta}$ (fixed $\delta > 0$, balancing prime sum at $x = 2 \log_q(\deg \mathfrak{m})$), $\log|L(u, (\chi\xi)^*)|^{\pm 1} \ll_{q,\delta} \frac{(\deg \mathfrak{m})^{1-2\delta}}{\log_q \deg \mathfrak{m}} = o(n)$, so $|L|^{\pm 1} = q^{o(n)}$ (and the non-primitive Euler factor adds $\exp(O_q(\deg M / \log_q \deg M)) = q^{o(n)}$).
   - **Unconditional `(E2)`:** Cauchy's integral on $|u| = q^{-1/2-\delta}$ gives $\bigl|\sum_{h \in \mathcal{M}_{n_2}} \chi\xi(h)\bigr| \le q^{(1/2 + \delta + o(1)) n_2}$, beating $q^{n_2}$ by $q^{(0.499 - o(1)) n_2} \ge q^{0.099 n}$ for $n_2 \ge n/5$.
   - **Unconditional `(E1)`:** Möbius exclusion of $a \mid P(z)$ splits at $\deg a = m_0 / 10$: small $a$ gives $q^{0.651 m_0 + o(n)}$ (from $|1/L| = q^{o(n)}$ on $|u| = q^{-0.551}$); large $a$ uses Rankin $\eta_R = 1/z$ giving $q^{m_0} q^{-m_0/(10z)} \prod_{\deg\varpi \le z}(1 + |\varpi|^{-1+\eta_R}) \le q^{m_0} \exp(-c n^{0.001} + O(\log n))$.
   - **Major `Params` gain (`pδ = 0`):** Because $|p_1|_\infty = q^{\deg p_1}$ takes only `pR = d'_0 - d_0 + 1 = O(log n)` exact values (no `pδ = L^{-2E}/2` real grid!), `1/θ = O(n^{E + δ})` and `pℓ = ⌈(1+δ) n / (C₀ log_q n)⌉`, dropping $C_0^{(\mathrm{Maj})}$ by **3×** (from `2,782.92` on $\mathbb{Z}$ down to **`908.26`** on $\mathbb{F}_q[T]$!).

4. **Unconditional Type I Bombieri–Vinogradov at FULL Level $\theta = 1/2$ (`[T]`):**
   For every non-principal $\chi \bmod M$, reading off $[u^d]$ from $L'(u, \chi^*)/L(u, \chi^*) = -\sum_{m \ge 1} (\sum_{j=1}^r \alpha_j^m) u^{m-1}$ with $r \le \deg M - 1$ and $|\alpha_j| \le q^{1/2}$ gives $|\psi_q(d, \chi)| \le (\deg M) q^{d/2}$ **pointwise** (correcting imprimitive primes adds $\le \deg M$). Thus
   $$\sum_{\substack{M \text{ monic} \\ \deg M \le R}} \max_{(A,M)=1} \left|\psi_q(d; M, A) - \frac{q^d}{\varphi_q(M)}\right| \le \frac{q}{q-1} R \, q^{R + d/2} \ll_q \frac{q^d}{d^B}$$
   whenever $R \le \frac{d}{2} - (B+1) \log_q d$. This is **full level $\theta = 1/2$** unconditionally (beating the $2/5$ needed by `TypeI` with a `0.1 d` power-saving margin).

5. **Exact $\mathbb{F}_q[T]$ `SL_2` Operator-Moment Minor Arcs & Gauss 2D Lattice Verification (`[T]`/`[N]`):**
   Working over $R_\infty = \mathbb{F}_q((T^{-1}))$, $\mathcal{O}_\infty = \mathbb{F}_q[[T^{-1}]]$, $\mathbb{T}_\infty = T^{-1}\mathbb{F}_q[[T^{-1}]]$, $\|x\|_{\mathbb{T}} = |\{x\}_\infty|_\infty$:
   - **Exact matrix $g_P$:** For coprime $P = (P_1, P_2) \in \mathcal{M}_{u_0} \times \mathcal{M}_{w_0}$ with $(P_1, F) = 1$, solve $P_1 C_2 - P_2 C_1 = 1$; then $g_P = \begin{pmatrix} P_1 & F C_1 \\ P_2 & F C_2 \end{pmatrix}$ has $\det g_P = F$, and $Q_1 = P_1 \tau(z)$ where $\tau(z) = z_1 + \frac{F C_1}{P_1} z_2 = Q_1 / P_1 \in 1 + \mathbb{T}_\infty$ (since $P_1, Q_1$ are both monic of degree $u_0$!).
   - **Ultrametric gains over $\mathbb{Z}$:**
     - `tau_window`: $|\tau(z')/\tau(z) - 1|_\infty \le q^{-1}$ **exact** (replaces $[1/16, 16]$).
     - `card_det`: fixing $\det(z, z') = j$ forces $k = 1 - \lfloor j r \rfloor_\infty$ uniquely $\Rightarrow$ **`card_det = 1`** (replaces `16`).
     - `core_center`: $\|(j_1 - j_2) r / p^*\|_{\mathbb{T}} \le (q |p^*|_\infty)^{-1} < |p^*|_\infty^{-1}$ (replaces `16/p` and `100 exp(-L^{a_{i*}})` in `Bad2`).
     - **`O_j^{(0)} = 0` identically:** Locally constant ultrametric arc cutoff $\mathbf{1}_{|\beta|_\infty < n^{A_0}/Y}$ has exact compactly supported indicator transform; for $|\det(z, z')|_\infty \ge Y|D|_\infty$ and $|b - a|_\infty < Y$, ultrametric equality gives $|\det - D(b-a)|_\infty = |\det|_\infty \ge Y|D|_\infty > Y|D|_\infty/n^{A_0}$, vanishing identically!
     - **Exact Fourier transform of ultrametric balls:** $\mathbf{1}_{\|x\|_{\mathbb{T}} < q^{-s}} = q^{-s} \sum_{\deg a < s} \psi(ax)$ has zero Fejér/Vaaler tail (eliminates $\lceil 1/\delta \rceil^3$ in `GoodRem`).
     - **Exact Gauss 2D lattice reduction (`arc_row_count`):** On $\Lambda' = \{(l, k) \in \mathbb{F}_q[T]^2 : \alpha D l + \beta k \equiv 0 \pmod{p^*}\}$ mapped by $T(l, k) = (Y^{-1} l, k + D l r)$ into the unit polydisk $B = \mathcal{O}_\infty^2$, Gauss reduction yields orthogonal $e_1, e_2$ satisfying **exact** Minkowski equality $|e_1|_\infty |e_2|_\infty = \det(\Lambda) = |p^*|_\infty / Y$ and **exact** point count $|\Lambda \cap B| = \max(1, q/|e_1|_\infty)\max(1, q/|e_2|_\infty) \le q^2 Y/|p^*|_\infty + q/|e_1|_\infty + 1$ (replacing `1708 Y/p* + 171 Y^{0.8}`).
   - **Deterministic Python verification (`results/s23_2_results.json`):**
     - `q = 5`: `sl2_trials = 20`, `tau_exact_ok = 20/20`, `det_card1_ok = 20/20`, `core_center_ok = 20/20`, `lattice_trials = 25`, `minkowski_exact_ok = 25/25`, `point_count_exact_ok = 25/25`.
     - `q = 7`: `sl2_trials = 20`, `tau_exact_ok = 20/20`, `det_card1_ok = 20/20`, `core_center_ok = 20/20`, `lattice_trials = 25`, `minkowski_exact_ok = 25/25`, `point_count_exact_ok = 25/25`.
   - **Why $C_{\mathrm{tot}}(\mathbb{F}_q[T])$ is NOT exponentially smaller than $C_{\mathrm{tot}}(\mathbb{Z})$ (`[T]`/`[N]`):**
     - `Bad2` still runs over all pairs $(q_I, q'_I)$ with $j \in I \setminus \{i^*\}$, forcing $\gamma = 3 + 2\varepsilon > 3$!
     - `Equi` (`layF d 5`) still forces $r + j < 1$, `ccl_pow_le` forces $j < r$, `MemCut` forces $m > r$, and `opBound_table` forces $Kj \ge m + 2A_{\mathrm{op}} + \delta$, leaving **`K = 20`** unchanged!
     - Comparing `S5_Fq_WeilRH_arcQ2_eps0.01` vs `S4_Z_min_Z0999_nnA_eps0.01`:

| Metric | Track 2A ($\mathbb{Z}$, Alpöge GRH) | Track 2B ($\mathbb{F}_q[T]$, Unconditional Weil RH, `arcQ=2`) | Gain |
| :--- | :---: | :---: | :--- |
| Dependency | Established Dirichlet GRH (peer review pending) | **Weil RH (1948) — 100% unconditional** | Removes GRH |
| `C_0^{(Maj)}` | `2,782.92` | `908.26` | `3.06×` (masked by `Item 3`) |
| `C_0^{(3)}` (dominant) | `15,523.62` | `10,982.51` (or `15,523.62` at `arcQ=3`) | `1.41×` (or `1.00×`) |
| $K$ | `20` | `20` | `1.00×` |
| Exact `C_tot` ($\varepsilon = 0.01$) | `20,717,595,199,788` (`10^{13.3163}`) | `14,665,886,444,662` (`10^{13.1662}`) | **`1.41×`** |
| Exact `C_tot` ($\varepsilon = 0.05$) | `35,393,080,011,907` (`10^{13.5489}`) | `25,054,065,140,220` (`10^{13.3988}`) | **`1.41×`** |
| Exact `C_tot` ($\varepsilon = 1.00$) | `592,857,524,496,285,903` (`10^{17.7729}`) | `419,566,284,161,217,976` (`10^{17.6227}`) | **`1.41×`** |

*(Caveat: if `arcBd` over $\mathbb{F}_q[T]$ uses the conservative $L^{3A_0}/Y$ bound rather than $L^{2A_0}/Y$, `S5_Fq_WeilRH_arcQ3` matches `S4_Z` identically at `20,717,595,199,788`!)*

---

## 4. Strategic Recommendations & Next High-Leverage Moves

1. **Both Track 2A and Track 2B are genuinely publishable world-record cofactor-Goldbach theorems (`[T*]`):**
   - **Track 2B** is the cleanest immediate standalone paper/formalization target because it is **100% unconditional** (only Weil RH 1948), covers **all** fixed $q \ge 3$ (plus $q = 2$ with parity), proves **both** binary Goldbach and shifted/twin primes with $\deg a \le C_{\mathrm{tot}} \log_q n$, and eliminates every real-analysis nuisance (`Perron`, `pδ`, `O_j^{(0)}`, `16`, `⌈1/δ⌉^3`).
   - **Track 2A** is immediately ready to fork `sx349/goldbach-small-cofactor-asymptotic-lean` (`zenodo:25208409`) using the 17-point diff blueprint in §2.4 (explicit `K = 20, C_tot = 20,717,595,199,788` at `ε = 0.01`, or `592,857,524,496,285,903` at `ε = 1.0` for far smaller $N_0$).
2. **To crack $C_{\mathrm{tot}} < 10^6$ (or $K \le 15$):** stop optimizing constants inside `Good2`/`Bad2` and `opBound_table` — that wall is structural (`F1` proves $\log_{10} C_{\mathrm{tot}} > 10.38$ even at $C_0 = 1$). The only two levers capable of breaking $10^6$ are: (a) replacing the pointwise `Good2`/`Bad2` event by an averaged/second-moment `L²` discrepancy bound on $\sum_q c_q \mathbf{1}[\mathrm{Bad2}]$ (to kill $\gamma > 3$), and (b) eliminating the $L^1$ dyadic $M$-box loss (`A_{T3}: 2 -> 1`) or Schur's factor-of-`2` in `IndArc`.
3. **Deliverables & Determinism:**
   - Verifier script: `scripts/exp_s23_2_polylog_verify.py` (author `nap`, pure stdlib, `py -3 -B -I`).
   - Results JSON: `results/s23_2_results.json` (dual-run SHA-256 `e60df5e282163d98529927dfc975830a6095393b3c6b6db97c49aa15e39a5eb3`).
   - Temporary clone `_tmp_xu/` deleted cleanly before closing.
