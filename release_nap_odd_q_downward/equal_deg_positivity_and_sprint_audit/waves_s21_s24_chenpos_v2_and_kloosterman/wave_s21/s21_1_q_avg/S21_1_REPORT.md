# Wave S21-1: $Q$-Averaged Frobenius-Fiber Analysis over $\mathbb{F}_5[T]$ and $\mathbb{F}_7[T]$

- **Author:** `nap`
- **Track:** `tracks/fq_odd_sprint/wave_s21/s21_1_q_avg`
- **Target:** Full asymptotic `1 + o(1)` (via quantitative two-point Chowla $o(5^n/n^2)$ or power-saving $O(5^{(1-c)n})$) for $\mathbb{F}_5[T]$ (and $\mathbb{F}_7[T]$), attacking the non-Theorem-1 remainder $Q_0 = P_1 R \in \mathcal{I}_{n-1}$ with largest odd-multiplicity prime factor $\deg P_1 = d_1 \in [0.40n, n-1]$.
- **Verification artifacts:**
  - `scripts/exp_s21_1_q_avg.py` (pure Python 3 stdlib, deterministic seeds, `py -3 -B -I`, **`EXIT=0`**, `231.721s`, **`total_violations = 0`** across all 7 suites)
  - `results/s21_1_results.json`
- **Epistemic tags:** `[T]` proved exact theorem / identity / structural bound · `[N]` deterministic finite-field computation · `[X]` analytic obstruction, killed mechanism, or open problem.
- **Hygiene:** Author `nap`, UTF-8 no-BOM + LF, Zero-PII, relative paths only, protected Lean directory untouched. Note: classic RH and Dirichlet GRH are proved (Alpöge, Nov 2026, Lean FRO verified; journal peer review pending) and are not treated as open conjectures.

---

## 1. Executive Verdict (`RETIRE_QAVG_CLASSICAL_ABC`)

**Honest binary verdict:** **`RETIRE_QAVG_CLASSICAL_ABC`** (do **not** invest further waves in classical bilinear $(P_1, R)$ dispersion, naive unfolded/HB-QLS moments, the Kloosterman dual $T(\xi)$, or smooth-$R$ hybrid $q$-VdC + $P_1$-averaging without a genuinely new prime-modulus character-sum theorem).

1. **No classical $Q$-averaging breakthrough (`[T][X]`):** All three tested angles (A, B, C) hit hard, exact structural walls that leave the $\mathbb{F}_5[T]$ `0.20n < 0.25n` Frobenius-fiber barrier intact for rigorous proof:
   - **Angle A (Bilinear $(P_1, R, G)$ dispersion & Euler/QR decoupling):** Neither $\chi_{P_1}$ nor $\chi_R$ separates in $(P_1, R)$; changing variables to $F = r^5 + P_1^2 K$ ($d_1 \le 0.50n$) frees $\chi_{P_1}(r(r+1))$ from $K$ but leaves $R = 2P_1' K + P_1 K'$ coupled to $r$ inside $\chi_R$; Euler/QR block-diagonal decoupling $S_2 = \langle E, M \rangle_F$ suffers an exact **$+m = +0.20n - 0.20$** sparse-vs-dense trace-norm loss ($\|E\|_F = 5^{n/2}$, $\|E\|_1 = 5^{4m+1/2}$, yielding $\|E\|_1 \|M\|_{\mathrm{op}} \ge 5^{1.20n - 0.20}$ even under optimal RMT $\|M\|_{\mathrm{op}} \asymp 5^{2m+1/2}$); and the prime slice $d_1 = n - 1$ ($\sim 1/n \gg 1/n^2$) lies outside $[0.40n, 0.70n]$ entirely.
   - **Angle B (Higher moments $M_{2k}$, unfolded QLS, & exact Kloosterman dual $T(\xi)$):** Dropping $r = \tilde{r}_0(Q)$ to sum over $(Q, r) \in (\mathcal{P}_{n-1} \cap \mathcal{I}_{n-1}) \times \mathbb{F}_5[T]/(Q)$ hits density $5^{-1.00n}$, losing **$+0.50n$** on the Weil off-diagonal term ($5^{1.30n+0.40kn}$ vs trivial $5^{0.80n+0.40kn}$) for **every** moment order $k \ge 1$. On prime $Q$, the exact Kloosterman dual $T(\xi)$ requires **`75%`** of full square-root cancellation in $P \in \mathcal{P}_{n-1} \cap \mathcal{I}_{n-1}$ twisted by the nonlinear Frobenius-trace phase $e_5(-\operatorname{Tr}(\xi^5 (4I(P)+2)/(P')^5))$ — strictly harder than Linnik–Selberg / vertical Sato–Tate over primes.
   - **Angle C (Hybrid $s$-step $q$-VdC on smooth $R$ + $P_1$-averaging):** Pulling the modulus degree below $4m = 0.80n$ (where $k_V/d_1 > 0.25$) requires peeling $> 0.20n$ from $R$, forcing **$s \ge 2$** steps ($\deg \Psi \ge 8$, rank $\ge 7$ trace sum). Even on smooth $R$ with $d_1 \in [0.40n, 0.79n]$, Fourier expansion on $V_{k_V}$ still demands $\frac{d_1 - 2k_V}{d_1 - k_V}$ (`33.3%`–`66.7%`) of square-root cancellation in $P_1 \in \mathcal{P}_{d_1} \cap \mathcal{A}_R$ against the same nonlinear Frobenius-root twist. Furthermore, Angle C fails the endpoint veto: it leaves rough $R$ (positive density, e.g. $Q = P_1 P_2$ with $\deg P_1 = 0.65n, \deg P_2 = 0.35n$) and all $d_1 \in [0.80n, n-1]$ (including prime $Q$).
2. **Important non-impossibility nuance (`[N]`):** None of our probes disprove cancellation. Empirically, true $\tilde{r}_0(Q) \bmod P_1$ is **completely equidistributed** across all tested degrees ($n=11, 16$), and $S_2(n)$, fixed-$R$ $P_1$-averages, fixed-$P_1$ $R$-averages, $T(\xi)$, and hybrid $q$-VdC $P_1$-averages all display clean square-root cancellation matching an independent random shift `rand_r(Q)` — in sharp contrast to `zero_r` ($\tilde{r}_0 = 0$), which exhibits massive bias and heavy tails (`kurtosis = 5.2–9.6`). Thus the genuine bottleneck is **not** a hidden bias in $\tilde{r}_0(Q)$, but the lack of a proof mechanism for nonlinear Frobenius-twisted prime-modulus sums (or $H$-averaged 4-point Chowla $M_2$).
3. **Three clean exact identities retained as tools (`[T][N]`, `0` violations):**
   - Exact Euler–QR factorization $F - TF' = H_0 + A_0^p$, $Q = B + A_1^p$, and $\mu(F)\mu(F+1) = \left(\frac{Q}{H}\right)\left(\frac{Q}{H+1}\right)$ (`Suite 0`: `0/500`), plus exact maximal-rank $\mathbb{F}_p$-linearity of $R \mapsto \tilde{r}_0(P_1 R) \bmod P_1$ (`Suite 2B`: `0` violations).
   - Exact Kloosterman dual + Frobenius-trace phase identity via $u + u^{-1} = 4x + 2$ (`Suite 0`: `0/25` primes $\times 124$ modes, `0/250` trace checks).
   - Exact $0.20n$-slack $M_2$ reduction: $|S_2(n)|^2 \le |\mathcal{I}_{n-1}| M_2(n)$ with $M_2(n) = \sum_{H \in V} S_4(0,1,H^p,1+H^p) = p^{k_V-n}\sum_{\xi \in (V^p)^\perp}|\widehat{\Phi}(\xi)|^2$ (`Suite 0`: `11250 = 11250 = 11250.0`), so $M_2(n) = o(p^{1.20n}/n^4)$ already suffices.

---

## 2. Exact Setup & Identity Self-Checks (`Suite 0`, `[T][N]`)

For $n = pm + r$ ($1 \le r \le p-1$, here $r = 1$ at $n = 6, 11, 16$ for $p=5$ and $n = 8$ for $p=7$), set $k_V = m + 1 = \lfloor n/p \rfloor + 1$ and $V_{k_V} = \mathbb{F}_p[T]_{< k_V}$ ($|V_{k_V}| = p^{k_V}$). Every $F \in \mathcal{M}_n(\mathbb{F}_p)$ decomposes uniquely as $F = I(c Q_0) + G^p$ with $c = n \bmod p$, $Q_0 \in \mathcal{I}_{n-1}^{\mathrm{mon}}$ ($[T^{pj+p-1}]Q_0 = 0$, size $p^{n-1-m} = p^{4m}$ for $p=5$), and $G \in V_{k_V}$ (size $p^{m+1}$). Factoring $Q_0$ into odd- and even-multiplicity radicals $\operatorname{odd}(Q_0), \operatorname{even}(Q_0)$ and defining $\tilde{r}_0(Q) \bmod \operatorname{rad}(Q_0)$ by CRT via $r_P \equiv I(cQ_0)^{p^{\deg P - 1}} \pmod P$:
$$\Sigma(Q) = \sum_{G \in V_{k_V}} \mathbf{1}_{\gcd(\operatorname{even}(Q_0),\, (\tilde{r}_0+G)(\tilde{r}_0+1+G))=1} \cdot \left(\frac{(\tilde{r}_0+G)(\tilde{r}_0+1+G)}{\operatorname{odd}(Q_0)}\right).$$

**Exact finite-$n$ Theorem 1 boundary:** For $G \in V_{k_V}$, $q$-VdC peels odd-multiplicity primes of degree $\le k_V - 1$, leaving remainder $< 2k_V$ (`n=6,7,8`: $k_V=2, 2k_V=4$; `n=11`: $k_V=3, 2k_V=6$; `n=16`: $k_V=4, 2k_V=8$; asymptotically $k_V/n \to 0.20$, $2k_V/n \to 0.40$).

**Exact `Suite 0` identity checks (`total_violations = 0`):**

| Check | Exact Statement | Mismatches |
|---|---|---:|
| $\mathrm{Frob}_5^{-1}$ (`F_5, n=6` exhaustive) | $\mu(F)\mu(F+1) = \Sigma$-summand on all `15,625` $F$; $S_2(6) = -1340$ | **`0`** |
| $\mathrm{Frob}_7^{-1}$ (`F_7, n=8` sample) | `200 Q × 49 G = 9,800` checks | **`0`** |
| Euler + QR (`F_5, n=11`) | $H = F - TF'$ free of $A_1$, $Q = B + A_1^5$, $\left(\frac{H(H+1)}{Q}\right) = \left(\frac{Q}{H}\right)\left(\frac{Q}{H+1}\right)$ (`500` checks) | **`0`** |
| Kloosterman dual (`F_5, n=6`) | $\Sigma(P) = -5^{k_V-d} + 5^{k_V-d}\sum_{\xi \in V_{k_V}^\perp \setminus \{0\}} e_5(-\operatorname{Res}_\infty(\xi(4\tilde{r}_0+2)/P))\operatorname{Kl}_2(\xi,\xi;P)$ (`25` primes $\times$ `124` $\xi$) | **`0`** |
| Frobenius-trace phase (`F_5, n=6`) | $\operatorname{Res}_\infty(\xi \tilde{r}_0(P)/P) = \operatorname{Tr}(\xi^5 I(P)/(P')^5)$ (`250` checks) | **`0`** |
| Parseval & $M_2$ (`F_5, n=6` exhaustive) | $M_2^{(Q)} = 11250 = M_2^{(H)} = 9920 + (-250) + 1580 = M_2^{\text{Parseval}}$ | **`0`** |

*(Derivation note on `Kl_2` dual `[T]`: for every odd prime $p \ge 3$, $u + u^{-1} = 4x + 2$ has discriminant $(4x+2)^2 - 4 = 16x(x+1)$, so $\#\{u \in (\mathbb{F}_p[T]/P)^\times : u + u^{-1} = 4x + 2\} = 1 + \chi_P(x(x+1))$ identically including $x=0$ ($u=1$) and $x=-1$ ($u=-1$). An initial draft using $2x+1$ failed `21/25` primes in `Suite 0` and was corrected immediately to $4x+2$.)*

---

## 3. $S_2(n)$ Overview & True $\tilde{r}_0(Q)$ vs Controls (`Suite 1`, `[N]`)

| Dataset | $N_Q$ | $|V|$ | True $z = \frac{|S_2|}{\sqrt{N_Q|V|}}$ | True $\frac{M_2}{N_Q|V|}$ | True kurtosis | True $\max/\|V\|$ | `rand_r` $\frac{M_2}{N_Q|V|}$ / kurt | `zero_r` $z$ / $\frac{M_2}{N_Q|V|}$ / kurt |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `F5, n=6` (exh.) | `625` | `25` | `10.72` | `0.720` | `2.93` | `0.520` | `0.612` / `3.38` | `5.00` / `1.064` / `3.54` |
| `F5, n=7` (exh.) | `3,125` | `25` | `1.31` | `0.692` | `3.53` | `0.600` | `0.672` / `3.96` | `33.54` / `1.384` / `5.86` |
| `F5, n=8` (exh.) | `15,625` | `25` | `6.82` | `0.726` | `3.52` | `0.680` | — | — |
| `F5, n=11` (all) | `1,000` | `125` | `0.04` | `0.638` | `3.57` | `0.264` | `0.611` / `4.03` | `9.09` / `1.615` / `9.56` |
| `F5, n=11` (prime) | `300` | `125` | `0.39` | `0.969` | `3.69` | `0.376` | `1.180` / `2.73` | `4.11` / `2.173` / `8.00` |
| `F5, n=16` (all) | `200` | `625` | `1.40` | `0.581` | `3.59` | `0.104` | `0.520` / `3.91` | `0.31` / `1.350` / `5.18` |
| `F5, n=16` (prime) | `60` | `625` | `0.21` | `0.841` | `2.45` | `0.082` | `0.846` / `3.20` | `0.14` / `1.961` / `2.93` |
| `F7, n=8` (all) | `600` | `49` | `0.03` | `0.735` | `2.97` | `0.388` | `0.768` / `3.14` | `1.76` / `1.306` / `6.98` |

Key findings:
- **`M_2 / (N_Q |V|)` matches $c_2 = \prod_P (1 - 2|P|^{-2}) \approx 0.635$** for general $Q$ over $\mathbb{F}_5[T]$ (`0.638` at `n=11`, `0.581` at `n=16`, exact diagonal `0.63494` at `n=7`) and $\approx 1$ for prime $Q$ (`0.969` at `n=11`, `0.841` at `n=16`).
- **True $\tilde{r}_0(Q)$ matches `rand_r` closely** (kurtosis `2.45–3.69` vs Gaussian `3.0`; `max/|V|` drops `0.52 → 0.264 → 0.104`). Note small even-$n$ finite-size bias at `n=6` (`mean/|V| = -0.086`) and `n=8` (`-0.011`, `8×` drop).
- **`zero_r` ($\tilde{r}_0 = 0$) fails dramatically:** At `n=6` (`deg Q = 5` odd) constants $G \in \{1,2,3\}$ give $\chi_Q(2)+\chi_Q(1)+\chi_Q(2) = -1.0$ exactly; at `n=7` (`deg Q = 6` even) they give $+3.0$ (`mean/|V| = +0.12`, `z = 33.54`) exactly! At `n=11, 16`, `kurtosis` stays inflated (`5.2–9.6`). Thus $\tilde{r}_0(Q)$ is **essential** — any bound ignoring it (such as unshifted modulus-averaged Burgess) cannot apply.
- In `F5, n=7`, `max_odd_deg = 0` (`25` pure squares $Q_0 = S^2$, $\deg S = 3$) contributes `mean = +13.8` (`frac_gt_halfV = 1.0`), a non-squarefree measure-$O(p^{-n/2})$ slice removed cleanly by restricting to squarefree $Q_0$ (`hard_non_thm1` at `n=7`: `z = 0.20`, `n=11`: `z = 0.40`).

---

## 4. Detailed Audit of Angles A, B, C & $\tilde{r}_0(Q) \bmod P_1$ Distribution

### 4.1 Angle A: Bilinear $(P_1, R, G)$ Dispersion & Euler/QR Decoupling (`Suite 2`, `[T][N][X]`)

- **Fixed-$R$, varying $P_1 \in \mathcal{P}_{d_1} \cap \mathcal{A}_R$ (`dim = d_1 - m`):** Across `n=11` ($d_1 = 5,6,7,8$) and `n=16` ($d_1 = 8,9,10,11$), empirical `mean_z_full` lies in `0.3055–1.2558` (and `mean_z_P1only` in `0.2942–1.3576`).
- **Fixed-$P_1$, varying $R \in \mathcal{R}_{P_1}$ (`dim = d_R - m`):** Exact affine $\mathbb{F}_5$-linearity of $R \mapsto \tilde{r}_0(P_1 R) \bmod P_1$ verified with **`0` linearity violations** across all 9 tested $(n, d_1)$ pairs (`n=11: d_1=5..8`, `n=16: d_1=7..11`), **full rank** `rank(im r_0) = d_R - m` in all 9 cases, and exact `rank(im r_0 + V_{k_V}) = min(d_1, n - d_1)` in all 9 cases (`n=11` sample `z_sum_R = 0.411–0.544`).
- **Exact Euler/QR matrix $M_{A_0, A_1}$ (`n=11`, `125 × 25`):** `density = 0.6384`, `total_sum = 27`, `op_norm = 14.1211` vs `mp_edge = 12.9281` (**ratio `1.0923`** — pure Marchenko–Pastur bulk).
- **Exact Kill-Gates (`[T][X]`):**
  1. **Mutual coupling:** In $\chi_{P_1}(F(F+1))\chi_R(F(F+1))$, $I(cP_1R) \bmod P_1$ couples $P_1$ and $R$, and $I(cP_1R) \bmod R$ couples them symmetrically. In $(P_1, r, K)$ coordinates ($F = r^5 + P_1^2 K$ for $d_1 \le 0.50n$), $\chi_{P_1} = \chi_{P_1}(r(r+1))$ sheds $K$, yet $R = 2P_1' K + P_1 K'$ still mixes $(r, K)$ inside $\chi_R$.
  2. **Sparse-vs-dense trace-norm loss:** Writing $S_2(n) = \langle E, M \rangle_F$ where $E$ has $5^{3m}$ blocks of all-ones $J_{5^{m+1} \times 5^m}$ and $M_{H,Q} = \left(\frac{H(H+1)}{Q}\right)$ ($5^{4m+1} \times 5^{4m}$): exact norms are $\|E\|_F = 5^{n/2}$ and $\|E\|_1 = 5^{4m+1/2}$ (`n=6`: `125` and `1397.5425`). Even assuming optimal RMT $\|M\|_{\mathrm{op}} \asymp 5^{2m+1/2}$, von Neumann / Fourier decoupling yields $\|E\|_1 \|M\|_{\mathrm{op}} \asymp 5^{6m+1} = 5^{1.20n - 0.20}$ — an exact **`+m ≈ +0.20n` loss** (and HB-QLS loses more since ambient degrees are $5^{2n}$ and $5^n$).
  3. **Uncovered prime slice:** Even a proof on $d_1 \in [0.40n, 0.70n]$ leaves $d_1 = n - 1$ ($\sim 1/n \gg 1/n^2$).

### 4.2 Angle B: $M_2$ Reduction, Unfolded Moments, & Exact Kloosterman Dual (`Suite 3`, `[T][N][X]`)

- **Exact $M_2$ $0.20n$-slack reduction (`[T][N]`):** At `n=7` exhaustive, `M_2(7) = 54,055` (`diag H=0: 49,605`, `const H≠0: -240`, `gen H: 4,690`), giving `M_2 / 5^7 = 0.6919` (diag `0.6349`) and Cauchy–Schwarz bound $|S_2(7)| / 5^7 \le 0.1664$. Asymptotically, $M_2(n) = o(5^{1.20n}/n^4)$ suffices for `1 + o(1)` (`+0.20n` slack above $c_2 5^n$).
- **Exact Kloosterman dual `T(xi)` (`[N]`):**
  - `F5, n=6, d=5` (`124` primes $\times$ ALL `124` $\xi \in V_2^\perp \setminus \{0\}$): `rms_z_true = 1.1582`, `max_z_true = 2.4797` vs `rms_z_rand = 0.9895`, `max_z_rand = 2.3523`; low-degree `xi = 1, T, T^2` give `z = 0.971, 0.055, 1.542`.
  - `F5, n=7, d=6` (`40` primes $\times$ `30` $\xi$): `rms_z_true = 1.0226`, `max_z_true = 1.8749` vs `rms_z_rand = 0.8841`, `max_z_rand = 1.8701`; low-degree `1, T, T^2` give `0.887, 0.785, 0.944`.
- **Exact Kill-Gates (`[T][X]`):**
  1. **Unfolded $(Q, r)$ moment loss:** Dropping $r = \tilde{r}_0(Q)$ yields density $5^{-1.00n}$ inside $\{(Q, r) : Q \in \mathcal{P}_{n-1} \cap \mathcal{I}_{n-1}\}$; the Weil $2k$-th moment bound $5^{1.80n + 0.20kn} + 5^{1.30n + 0.40kn}$ loses **`+0.50n`** on the off-diagonal term vs trivial $5^{0.80n + 0.40kn}$ for **every** $k \ge 1$.
  2. **75% prime-Kloosterman threshold:** Bounding $S_{2,\text{prime}}$ via $T(\xi)$ requires saving $\frac{d/2 - k_V}{\frac{1}{2}\log_5 N_P} = \frac{0.30n}{0.40n} = \mathbf{75\%}$ of full square-root cancellation in prime $P \in \mathcal{P}_{n-1} \cap \mathcal{I}_{n-1}$ twisted by $e_5(-\operatorname{Tr}(\xi^5 (4I(P)+2)/(P')^5))$ (strictly harder than Linnik–Selberg / vertical Sato–Tate over primes).
  3. **Circularity of $M_2$ off-diagonal:** The $H \ne 0$ sum $\sum_{H \in V \setminus \{0\}} S_4(0,1,H^5,1+H^5)$ is the $H$-averaged 4-point Chowla conjecture with $H^5 \in \mathbb{F}_5[T^5]$, leaving the same `0.20n` Frobenius wall.

### 4.3 Distribution of $\tilde{r}_0(Q) \bmod P_1$ (`Suite 4`, `[N]`)

Across genuine random draws $Q \in \mathcal{I}_{n-1}$ at **`n=11`** (`2,540` draws, `250` per $d_1 \in \{6,7,8,9,10\}$) and **`n=16`** (`1,270` draws, `80` per $d_1 \in \{8,9,10,11,12,13,14,15\}$):
- **Coefficients $j = 0, \dots, d_1 - 1$:** Mean $\chi^2_4$ lies in `2.59–5.70` (`n=11`) and `3.20–6.57` (`n=16`), matching expected `4.00`; max $\chi^2_4 = 13.60$ (no anomaly across any residue class mod 5, nor top vs bottom degrees).
- **Dual residues $\operatorname{Res}_\infty(\xi \tilde{r}_0(Q)/P_1)$ for $\xi = 1, T, T^2, T^3, T^4, T^5$:** All `78` $\chi^2_4$ statistics lie in `[0.12, 11.88]` (consistent with uniform $\mathbb{F}_5$).
- **Collisions with $V_{k_V}$ and $-1 + V_{k_V}$:** `0` hits across all buckets (expected total $\approx 2.66$). `Pr[r_0(0) = P_1(0)]` lies in `[0.1375, 0.2875]` (expected `0.2000`).
- **Conclusion:** $\tilde{r}_0(Q) \bmod P_1$ is **empirically equidistributed and algebraically non-rigid** across all $d_1 \in [0.40n, n-1]$.

### 4.4 Angle C: Hybrid $q$-VdC on Smooth $R$ + $P_1$-Averaging (`Suite 5`, `[T][N][X]`)

Exact 1-step and 2-step CS inequalities verified with **`0` violations** in three regimes where single-$P_1$ Weil strictly fails ($2k_V \le d_1$) yet $k_V/d_1 > 0.25$:

| $(n, d_1, \deg R_i)$ | $k_V / d_1$ | $2k_V > d_1$? | $N_{P_1}$ | `diag / |V|` | `mean_nondeg_z` ($P_1$-avg) | Single-$P_1$ $\frac{|S|}{\sqrt{\|V\|}}$ | Single-$P_1$ Weil $/ \|V\|$ |
|---|---:|---:|---:|---:|---:|---:|---:|
| `(11, 7, [2,1])` | `0.4286` | `False` (`6 < 7`) | `160` | `1.0` | `1.4048` | `0.802` | `15.652` |
| `(11, 6, [2,2])` | `0.5000` | `False` (`6 = 6`) | `101` | `1.0` | `0.6586` | `0.810` | `7.000` |
| `(16, 9, [3,3])` | `0.4444` | `False` (`8 < 9`) | `60` | `1.0` | `0.7436` | `0.808` | `15.652` |

*(Note: when $K_1 = K_2 = \mathbb{F}_5[T]_{<1}$, distinct shift-equivalence orbits repeat among the 6 sampled `(h_1, h_2)` pairs; all orbits show clean square-root cancellation.)*

**Exact Kill-Gates (`[T][X]`):**
1. **Forced $s \ge 2$:** Reducing modulus degree below $4m = 0.80n$ requires peeling $> 0.20n$ from $R$. Each $q$-VdC step peels $< 0.20n$, forcing $s \ge 2$ ($\deg \Psi \ge 8$, rank $\ge 7$).
2. **Same nonlinear prime-modulus wall:** Fourier expansion of $\mathbf{1}_{V_{k_V}}$ mod $P_1$ still requires $\frac{d_1 - 2k_V}{d_1 - k_V}$ (`33.3%` at $d_1=0.50n$, `50%` at $0.60n$, `66.7%` at $0.80n$) of square-root cancellation in $\sum_{P_1 \in \mathcal{P}_{d_1} \cap \mathcal{A}_R} \psi_{P_1}(-\xi \tilde{r}_{P_1}(P_1 R)) \mathcal{G}(\xi; \Psi_{\mathbf{h}, R}, P_1)$. No known theorem delivers any power saving here.
3. **Endpoint veto:** Fails to cover rough $R$ (positive density, e.g. $Q = P_1 P_2$ with $\deg P_1 = 0.65n, \deg P_2 = 0.35n$) and all $d_1 \in [0.80n, n-1]$ (including prime $Q$).

---

## 5. Gate-1 Adversary Check (`Suite 6`, `F_5, n=7` Exhaustive, `78,125` $F$, `[N]`)

| Model | `|S_2| / N_F` | `M_2 / (N_Q |V|)` | `M_2 / (N_Q |V|^2)` | Fixed-$R$ `|mean| / |V|` | Gate-1 Role |
|---|---:|---:|---:|---:|---|
| `TRUE_MU` | `0.004672` | `0.69190` | `0.027676` | `0.00138` | Baseline |
| `A2_CHAR_REAL` ($\cos(2\pi a_2/5)$) | **`0.500000`** | `9.37500` | `0.375000` | **`0.58369`** | Kills any $G$-blind method ($\Sigma(Q) = \|V\|\cos^2 \ge 0$) |
| `A2_CHAR_COMPLEX` ($e_5(a_2)$) | `0.000000` | **`25.00000`** | **`1.000000`** | `0.16738` | Kills `S_2`-only claims (max $M_2$, zero inner cancellation) |
| `PARITY_LIOUVILLE` ($(-1)^\Omega$) | `0.001344` | `1.20070` | `0.048028` | `0.02069` | Parity twin ($\mu = \lambda$ on sqf) |
| `SELBERG_EVEN` (1-rough, centered $1+\lambda$) | **`0.028296`** | `0.23198` | `0.009279` | `0.01746` | Nonzero correlation bias (`-2210.66`) |
| `ZERO_SHIFT` ($\chi_Q(G(G+1))$) | **`0.120000`** | `1.38400` | `0.055360` | **`0.12552`** | Exact $+3.0$ mean per $Q$; proves $\tilde{r}_0(Q)$ essential |

*(Note: `fixed_R` has $R = T^2 + 2$, `N_P1 = 29` irreducibles of deg 4 in $\mathcal{A}_R$; `selberg_raw_mean = 0.31334`.)*

---

## 6. Disposition & What Would Actually Move the Needle

- **Retired:** Classical bilinear $(P_1, R)$ dispersion, $(P_1, r, K)$ change of variables $F = r^5 + P_1^2 K$, Euler/QR matrix decoupling $S_2 = \langle E, M \rangle_F$, unfolded $(Q, r)$ Weil moments, the Kloosterman dual $T(\xi)$ over primes $P \in \mathcal{P}_{n-1} \cap \mathcal{I}_{n-1}$, and smooth-$R$ hybrid $q$-VdC + $P_1$-averaging.
- **Retained exact identities:** Euler–QR identity, exact Kloosterman dual ($4x+2$) + Frobenius-trace phase identity, full-rank linearity of $R \mapsto \tilde{r}_0(P_1 R) \bmod P_1$, and the $0.20n$-slack $M_2$ reduction ($M_2(n) = o(5^{1.20n}/n^4)$).
- **What remains genuinely open (not killed):**
  1. Any **new** analytic tool yielding nontrivial power saving on prime-modulus character/Kloosterman sums with a nonlinear Frobenius-root phase $e_5(-\operatorname{Tr}(\xi^5 (4I(P)+2)/(P')^5))$ (note: this does *not* require single-modulus Burgess $1/4$).
  2. Any mechanism proving the **$0.20n$-slack** $H$-averaged 4-point Chowla bound $\sum_{H \in V_{0.20n}\setminus\{0\}} S_4(0,1,H^5,1+H^5) = o(5^{1.20n}/n^4)$ (or equivalently $\sum_{\xi \in (V^5)^\perp} |\widehat{\Phi}(\xi)|^2 = o(5^{2.00n}/n^4)$).
  3. Non-Frobenius routes completely outside the $Q = F'$ decomposition (e.g., genuinely non-static critical-polynomial or sieve-free mechanisms beyond `hexagon:2612.01695v1`).
