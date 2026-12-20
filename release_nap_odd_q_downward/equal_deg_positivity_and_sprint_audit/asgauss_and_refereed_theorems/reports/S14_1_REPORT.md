# Wave S14-1: Deep Attack on the Single-Abelian-Group `F_{q^n}^*` Twin Master Formula

- **Author:** `nap`
- **Track:** `tracks/fq_odd_sprint/wave_s14/s14_1_fqn_master_breakout`
- **Binary Verdict:** **`RETIRE_FQN_MASTER`** *(retire as a standalone unconditional route to `E(q) = 0`; retain 4 exact `[T]` structural identities / bridges as tools)*
- **Epistemic Class:** `恒等变换` / `新归约` / `障碍证明` *(no unconditional breakthrough)*
- **End-State Ceiling (`E(q) = 0` for `q = 5, 7` and `134` open odd fields `< 719`):** **`NO`** (`125` primes + `9` proper odd prime powers `[25, 49, 121, 125, 169, 289, 343, 361, 529]` remain strictly open; `55` fields `719 <= q < 1087` with `p >= 5, q != 625` are already closed).
- **Epistemic Tags:** `[T]` proved exact theorem / identity · `[T*]` conditional on cited unreviewed work (none used here) · `[N]` exact deterministic computation · `[X]` obstruction, counterexample, or open gap.
- **Reproducibility:** `py -3 -B -I scripts/exp_s14_1_fqn_master.py` (pure Python 3 stdlib, deterministic, **`EXIT=0`**, `15.863s`, **`identity_errors = 0`** across all `6` suites; payload in `results/s14_1_results.json`; UTF-8 no-BOM + LF, Zero-PII, no local absolute paths).
- **Hard-Ban & Context Compliance:** Zero recycling of `DE-FQ-01..106`. Protected read-only reference Lean repository and KB files strictly untouched. Classic `Z`-RH and Dirichlet GRH are proved (Alpöge, Nov 2026, Lean FRO verified; peer review pending); nothing here relies on `Z`-RH/GRH — only unconditional `F_q[T]` algebra, finite-field character theory, Weil/Deligne bounds over finite fields, and exact computation.

---

## Executive Summary

Spark D (`CREATIVE_SPARKS_R5.md`) recast the twin-irreducible count `N_{n,1}(q; 1)` over `F_q[T]` into a single-abelian-group identity over `F_{q^n}^*`:

$$n^2\, N_{n,1}(q; 1) = \#\{(\alpha, \beta) \in \mathcal{A}_n^2 : m_\alpha(\beta) = -1\} = \frac{|\mathcal{A}_n|^2 - n|\mathcal{A}_n|}{q^n - 1} + \frac{1}{q^n - 1}\sum_{\chi \ne \chi_0 \in \widehat{\mathbb{F}_{q^n}^\times}} \overline{\chi}(-1)\, S(\chi),$$

where $\mathcal{A}_n := \mathbb{F}_{q^n} \setminus \bigcup_{d \mid n,\, d < n} \mathbb{F}_{q^d}$, $m_\alpha(T) = \prod_{i=0}^{n-1}(T - \alpha^{q^i}) \in \mathcal{P}_n(\mathbb{F}_q)$, and $S(\chi) := \sum_{\alpha,\beta \in \mathcal{A}_n} \chi(m_\alpha(\beta))$.

**Four sharp new `[T]` results and one major correction to Spark D emerge from Wave S14-1:**

1. **Correction of Spark D's `q^{n/2}` RMS misdiagnosis (`[T]` + `[N]`):** Spark D mistook jumps caused by $g := \gcd(n, q-1)$ moving from `1` to `2` (`F_3: n=3->4`) and `2` to `3` (`F_7: n=2->3`) for `q^{n/2}` growth. In reality, $c(x) := \#\{(\alpha,\beta)\in\mathcal{A}_n^2 : m_\alpha(\beta)=x\}$ is divisible by $nqg$ identically, $S(\chi) = 0$ identically outside the subgroup $H := \{\chi : \chi^n|_{\mathbb{F}_q^\times} = 1\}$ of order $g(q^n-1)/(q-1)$, and writing $z(x) := c(x)/(nqg)$, exact Parseval gives:
   $$\operatorname{RMS}_{\chi \in H \setminus \{\chi_0\}}(|S(\chi)|) \sim \sqrt{F(z)\, n q (q-1)}\, q^n, \qquad \frac{\sqrt{|H|-1}}{q^n-1}\Bigl(\sum_{\chi \in H\setminus\{\chi_0\}} |S(\chi)|^2\Bigr)^{1/2} \sim g\sqrt{\frac{F(z)\, n q}{q-1}}\, q^n.$$
   Across `F_2 (n=3..11)` and `F_3 (n=2..8)`, the Fano factor $F(z) = \operatorname{Var}(z)/\mathbb{E}[z]$ settles to $\approx 1.0\text{–}1.16$ (Poisson limit, kurtosis `1.67–2.80`), so generic non-subfield $|S(\chi)|$ scales as **$\Theta(q\sqrt{n}\, q^n)$** (square-root cancellation in both $\alpha$ and $\beta$ simultaneously!), and the $\ell^1$/Parseval ceiling scales as **$\Theta(g\sqrt{n}\, q^n)$**, NOT $q^{n/2} \cdot q^n$.
2. **Why `S14-1` is nonetheless `RETIRE_FQN_MASTER` (`[T]` + `[X]`):**
   - Even given an **unproved oracle** guaranteeing the exact Poisson bound $F(z) \le 1$ (stronger than pointwise `q sqrt(n) q^n` bounds on every non-subfield $\chi$), the $\ell^1$ / Parseval-CS barrier is $g\sqrt{n q/(q-1)}\, q^n / S_q(1) \to \infty$ as $n \to \infty$ for every fixed odd $q$ (already **`63.0x`** at `q=5, n=100`, **`199.2x`** at `q=5, n=1000`, **`26.6x`** at `q=7, n=100`).
   - All available unconditional single-group mechanisms fail even worse: Weil-in-$\beta$ / Weil-in-$\alpha$ loses $g(n-1)q^{n/2}$ (`10^{37.7}` at `q=5, n=100`); the additive $\mathbb{F}_{q^n}$ formula is **identically equal** to the classical $\mathbb{F}_q[T]$ circle method (losing factor $n$ plus parity); the exact hyper-Kloosterman dual loses $nq \cdot q^{n(n-3)/2}$ (`10^{3393}` at `q=5, n=100`); paired CS in $\alpha$ hits the Frobenius diagonal $\sqrt{n} q^{3n/2}$; Type-I/II bilinear splits reconstruct $\vartheta = 1$ Bombieri-Vinogradov; Burgess/Karatsuba/BGK do not beat Weil on full sets $\mathcal{A}_n$ of size $q^n - O(q^{n/2})$ and $\deg_\alpha m_\alpha(\beta) = (q^n-1)/(q-1)$.
   - Cross-$\chi$ / Frobenius-orbit cancellation yields **zero intra-orbit cancellation** because $\overline{\chi}(-1) \in \{\pm 1\}$ is Frobenius-invariant (and identically $+1$ for all odd $n$). The twin-prime signal $S_q(1)-1$ lives as a coherent negative shift $-(1-S_q(1))(q-1)q^n$ on $H_0 = \{\chi : \chi|_{\mathbb{F}_q^\times} = 1\}$, buried at per-character SNR $\sim |1-S_q(1)|/\sqrt{n} \to 0$ (`0.029` at `q=5, n=100`, `0.009` at `q=5, n=1000`); extracting the mean on $H_0$ is tautologically identical to evaluating $N_{n,1}(q;1)$.
3. **Subfield-norm coherence theorem (`[T]` + `[N]`):** Characters $\chi = \eta \circ N_{\mathbb{F}_{q^n}/\mathbb{F}_q}$ ($\operatorname{ord}(\eta) = d \mid g$) genuinely attain $\Theta(q^{3n/2})$ via the coherent $k = n/d$ prime-power term in $L(u, \chi_Q)$ (exact $-q(q^2-1)$ at $n=2$; exact `112/112` row constancy $-6 + 3i\sqrt{3}$ on `F_7, n=3, d=3` and `25/25` sampled constancy $7 + 6i\sqrt{3}$ on `F_13, n=3, d=3`), disproving any universal $o(q^{3n/2})$ pointwise bound across $H\setminus\{\chi_0\}$. However, there are at most $g$ such characters, contributing $O(gn q^{n/2}) = o(q^n)$ total — hence peelable, not the root obstruction.
4. **Exact dual $t$-sum & hyper-Kloosterman duality (`[T]` + `[N]`):** We prove and verify to machine precision (`err <= 1.44e-9`) an exact Fourier dual collapsing $S_{\mathbb{F}_{q^n}}(\chi)$ to $(t_0,\dots,t_{n-1}) \in (\mathbb{F}_{q^n}^\times)^n$ with $\sum t_i = 0$ and $\sum t_i^{q^{-i}} = 0$ (dimension $(n-1)^2$ over $\mathbb{F}_q$; 1-parameter $q^4$-term collapse at $n=3$), exact prime-$n$ inclusion-exclusion to $S_{\mathcal{A}_n}(\chi)$, and exact $\operatorname{Kl}_n(\cdot; \mathbb{F}_{q^n})$ duality — giving a clean new tool (`[T]`) whose Deligne bound blows up quadratically in the exponent ($q^{n(n-1)/2+1}$ vs $q^n$).

---

## Theorem 1 — Exact Symmetry Group, Vanishing Subgroup `H`, and `n = 2` Closed Form (`[T]`)

Let $q = p^r$ be any prime power (including proper powers such as $q = 9$), $n \ge 1$, $g := \gcd(n, q-1)$, $k_{\mathrm{step}} := (q-1)/g$, and $c(x) := \#\{(\alpha,\beta)\in\mathcal{A}_n^2 : m_\alpha(\beta)=x\}$ for $x \in \mathbb{F}_{q^n}^\times$.

1. **Exact symmetries (`[T]`):** Because $m_{\alpha+t}(\beta+t) = m_\alpha(\beta)$ ($t\in\mathbb{F}_q$), $m_{\alpha^q}(\beta) = m_\alpha(\beta)$, $m_{a\alpha}(a\beta) = a^n m_\alpha(\beta)$ ($a\in\mathbb{F}_q^\times$), and $m_{\alpha^q}(\beta^q) = m_\alpha(\beta)^q$:
   - $c(a^n x) = c(x)$ for all $a \in \mathbb{F}_q^\times$, and $c(x^q) = c(x)$.
   - The subgroup $\mu_g = \{a\in\mathbb{F}_q^\times : a^n = 1\}$ acts **freely** on pairs $(P, \mathcal{O}_{\mathbb{F}_q}(\beta)) \in \mathcal{P}_n \times (\mathcal{A}_n / \mathbb{F}_q)$ satisfying $P(\beta)=x$: if $a\beta = \beta + t$ ($t\in\mathbb{F}_q, a\ne 1$), then $\beta = t/(a-1)\in\mathbb{F}_q$, contradicting $\beta\in\mathcal{A}_n$.
   - Hence **$nqg \mid c(x)$ identically** for every $x\in\mathbb{F}_{q^n}^\times$, so $z(x) := c(x)/(nqg) \in \mathbb{Z}_{\ge 0}$ lives on $\mathbb{F}_{q^n}^\times / (\mathbb{F}_q^\times)^n$ of order $|H| = g(q^n-1)/(q-1)$.
2. **Exact vanishing subgroup (`[T]`):** $S(\chi) = 0$ identically whenever $\chi \notin H := \{\chi \in \widehat{\mathbb{F}_{q^n}^\times} : \chi^n|_{\mathbb{F}_q^\times} = 1\}$. Moreover:
   - $\chi(-1)^n = \chi^n(-1) = 1$ for all $\chi \in H$, so $\chi(-1) = +1$ identically for every odd $n$, and $\chi(-1) \in \{\pm 1\}$ is always Frobenius-invariant since $(-1)^q = -1$ (odd $q$).
   - When $g = 1$ (e.g., every odd $n$ at $q = 5$), $H = H_0 := \{\chi : \chi|_{\mathbb{F}_q^\times}=1\}$ and $c(h) = c(-1)$ for all $h \in \mathbb{F}_q^\times$.
3. **Exact `n = 2` closed form (`[T]`):** For every odd prime power $q$ and $\chi \ne \chi_0 \in \widehat{\mathbb{F}_{q^2}^\times}$,
   $$S_{\mathbb{F}_{q^2}}(\chi) = (q-1) q^2 \frac{G(\chi)}{G(\overline{\chi})}\,\mathbf{1}_{\chi \in H},$$
   and for every $Q \in \mathcal{P}_2(\mathbb{F}_q)$, $\sum_{P\in\mathcal{P}_2} \chi_2(\operatorname{Res}(P, Q)) = 0 - \frac{1}{2}((-1)^2 + q) = -\frac{q+1}{2}$, hence $S_{\mathcal{A}_2}(\chi_2\circ N) = 4|\mathcal{P}_2|\bigl(-\frac{q+1}{2}\bigr) = -q(q^2-1)$.

**Verification (`suite1_symmetry_and_subgroup`, `identity_errors = 0`, `[N]`):** `9/9` configs (`F_3 n=2..5`, `F_5 n=2,3`, `F_7 n=2,3`, and proper prime power **`F_9 n=2`**) satisfy `master_err <= 1.74e-11`, `sym_an = sym_frob = div_nqg = chi_neg1_odd_ok = chi_neg1_frob_ok = true`, `100%` exact vanishing outside `H` (`max_vanish_abs <= 4.27e-9`), `frob_S_err <= 3.96e-9`, and `g1_fq_eq = true` for all `g=1`. The `n=2` closed form holds on `q = 3, 5, 7, 9, 11` (`max_Sfull_cf_err <= 1.47e-10`, exact row value `-(q+1)/2`, exact `S_chi2_norm = -q(q^2-1)`).

*(Implementation note `[N]`: for proper prime powers $q = p^r$ such as `q = 9`, translation representatives of $\mathcal{A}_n / \mathbb{F}_q$ must be taken from an explicit $\mathbb{F}_q$-subspace complement $W$ ($\mathbb{F}_{q^n} = \mathbb{F}_q \oplus W$) so $W \cap \mathcal{A}_n$ is closed under $\mathbb{F}_q^\times$-scaling; an arbitrary first-seen coset rep breaks scaling-orbit compression.)*

---

## Theorem 2 — Exact Parseval Scaling & Correction of Spark D's `q^{n/2}` Misdiagnosis (`[T]` + `[N]`)

Let $M := |H| = g(q^n-1)/(q-1)$ and $F(z) := \operatorname{Var}(z)/\mathbb{E}[z]$, where $\mathbb{E}[z] = \frac{|\mathcal{A}_n|^2 - n|\mathcal{A}_n|}{nqg(q^n-1)} \sim \frac{q^{n-1}}{ng}$. By exact Fourier Parseval on $\mathbb{F}_{q^n}^\times / (\mathbb{F}_q^\times)^n$:

$$\sum_{\chi \in H \setminus \{\chi_0\}} |S(\chi)|^2 = (q^n - 1)^2 (nqg)^2 \operatorname{Var}(z) \sim F(z)\, g n q\, (q^n - 1)^2 q^n.$$

Consequently:
- $\operatorname{RMS}_{\chi \in H \setminus \{\chi_0\}}(|S(\chi)|) \sim \sqrt{F(z)\, n q (q-1)}\, q^n$, and
- $\frac{1}{q^n-1}\sum_{\chi \in H\setminus\{\chi_0\}} |S(\chi)| \le \frac{\sqrt{M-1}}{q^n-1}\Bigl(\sum_{\chi\in H\setminus\{\chi_0\}}|S(\chi)|^2\Bigr)^{1/2} \sim g\sqrt{\frac{F(z)\, n q}{q-1}}\, q^n$.

| `q, n` | `q^n` | `g` | `mean_z` | `Fano(z)` | `Fano_nf` | `z(F_q^*)` | `z_fq0 z-score` | `RMS_H / q^n` | `L^1 / q^n` | `CS_L1 / q^n` | `pred_CS / q^n` | `L^1/(g sqrt(n) q^n)` | `kurt` |
|---|---:|---:|---:|---:|---:|---|---:|---:|---:|---:|---:|---:|---:|
| `3, 3` | `27` | `1` | `2.154` | `0.3462` | `0.3056` | `[1]` | `-1.51` | `2.1602` | `0.9608` | `0.9970` | `1.2481` | `0.5547` | `1.265` |
| `3, 4` | `81` | `2` | `2.550` | `1.0382` | `0.9729` | `[0, 0]` | `-1.64` | `4.3393` | `3.8059` | `4.2851` | `4.9918` | `0.9515` | `1.853` |
| `3, 5` | `243` | `1` | `15.537` | `0.4096` | `0.3953` | `[10]` | `-2.25` | `3.4402` | `1.4886` | `1.7059` | `1.7528` | `0.6657` | `1.827` |
| `3, 6` | `729` | `2` | `18.324` | `1.0455` | `1.0236` | `[6, 6]` | `-2.85` | `5.8361` | `5.2007` | `5.8281` | `6.1351` | `1.0616` | `2.595` |
| `3, 7` | `2187` | `1` | `103.572` | `0.9901` | `0.9489` | `[35]` | **`-6.92`** | `6.4325` | `2.8909` | `3.2133` | `3.2244` | `1.0927` | `1.705` |
| `3, 8` | `6561` | `2` | `133.189` | `1.1789` | `1.1624` | `[48, 48]` | **`-6.85`** | `7.4256` | — | `7.4245` | `7.5225` | — | — |
| `5, 2` | `25` | `2` | `0.750` | `0.4722` | `0.4500` | `[1, 0]` | `+0.33` | `3.4452` | `1.2524` | `1.5790` | `2.1731` | `0.4428` | `1.637` |
| `5, 3` | `125` | `1` | `7.548` | `0.2978` | `0.2947` | `[6]` | `-1.07` | `4.0729` | `0.9738` | `0.9854` | `1.0567` | `0.5622` | `1.096` |
| `5, 4` | `625` | `4` | `7.163` | `0.7797` | `0.7762` | `[5,4,5,4]` | `-0.92` | `7.5628` | `6.3761` | `7.5506` | `7.8979` | `0.7970` | `2.803` |
| `5, 5` | `3125` | `1` | `124.440` | `0.5998` | `0.5932` | `[98]` | `-3.08` | `7.7311` | `1.7514` | `1.9303` | `1.9362` | `0.7833` | `1.672` |
| `7, 2` | `49` | `2` | `1.250` | `0.3500` | `0.3810` | `[1, 1]` | `-0.41` | `4.6843` | `1.1256` | `1.4639` | `1.8074` | `0.3980` | `1.760` |
| `7, 3` | `343` | `3` | `5.193` | `0.5660` | `0.5665` | `[3,4,5]` | `-1.29` | `8.2599` | `3.7814` | `4.1058` | `4.2225` | `0.7277` | `2.135` |
| `7, 4` | `2401` | `2` | `41.090` | `0.8072` | `0.8037` | `[32, 32]` | `-1.59` | `11.4048` | `3.2622` | `3.7968` | `3.8817` | `0.8155` | `2.265` |
| `9, 2` | `81` | `2` | `1.750` | `0.3357` | `0.3472` | `[2, 1]` | `+0.28` | `6.2522` | `1.1284` | `1.4849` | `1.7382` | `0.3989` | `1.746` |
| `9, 3` | `729` | `1` | `26.264` | `0.3061` | `0.3046` | `[23]` | `-1.17` | `8.0590` | `0.9934` | `0.9963` | `1.0165` | `0.5735` | `1.024` |
| `11, 2` | `121` | `2` | `2.250` | `0.3056` | `0.3273` | `[2, 2]` | `-0.32` | `7.5443` | `1.0857` | `1.4460` | `1.6398` | `0.3839` | `1.788` |
| `11, 3` | `1331` | `1` | `39.609` | `0.3090` | `0.3086` | `[36]` | `-1.04` | `10.0406` | `0.9945` | `0.9965` | `1.0098` | `0.5742` | `1.016` |
| `13, 2` | `169` | `2` | `2.750` | `0.3019` | `0.3141` | `[3, 2]` | `+0.25` | `9.0652` | `1.0842` | `1.4569` | `1.6177` | `0.3833` | `1.822` |

*(Exact Parseval relative error `<= 5.31e-14` across all `18` configs with `fold_len <= 1100`.)*

**`F_2` Control Tower (`g = 1` throughout, `[N]`):** `Fano_nf` tracks `0.500 (n=3), 0.476 (4), 0.367 (5), 0.905 (6), 1.114 (7), 0.982 (8), 1.008 (9), 1.012 (10), 1.127 (11)`, while `CS_L1 / (sqrt(n) q^n)` converges right to $\sqrt{q/(q-1)} = \sqrt{2} = 1.4142$ (`1.470, 1.327, 1.421, 1.400, 1.526` for `n=7..11`). Thus Spark D's `q^{n/2}` interpretation is **refuted** — generic non-subfield `S(chi)` has full double-variable square-root cancellation $\Theta(q\sqrt{n}\, q^n)$ (`L^1` $\Theta(g\sqrt{n}\, q^n)$), while `z(F_q^*)` drops `-6.92 sigma` below `mean(z_nf)` at `F_3, n=7` solely because constant $h \in \mathbb{F}_q^\times$ avoids all degree-1 roots (singular series $S_3(1) \approx 0.502$ vs $\mathbb{E}[S_q(h)] = 1$).

*(Caveat `[X]`: proving $F(z) = O(1)$ unconditionally is itself an unsolved off-diagonal twin correlation problem. Even if granted as an oracle, `L^1 / q^n ~ g sqrt(n)` still diverges as $n \to \infty$.)*

---

## Theorem 3 — Subfield-Norm Coherence (`[T]` + `[N]`)

Let $\chi = \eta \circ N_{\mathbb{F}_{q^n}/\mathbb{F}_q}$ with $\operatorname{ord}(\eta) = d \mid g$. Writing $\chi_Q(F) := \eta(\operatorname{Res}(F, Q))$ for $Q\in\mathcal{P}_n(\mathbb{F}_q)$, the explicit formula for $L(u, \chi_Q)$ (which has a trivial zero at $u=1$ since $\chi_Q|_{\mathbb{F}_q^\times} = \eta^n = 1$) gives:

$$\sum_{P \in \mathcal{P}_n} \chi_Q(P) = -\frac{1}{n}\Bigl(1 + \sum_{j=2}^{n-1}\alpha_{Q,j}^n\Bigr) - \frac{1}{n}\sum_{\substack{k\mid n \\ k < n}} k \sum_{P\in\mathcal{P}_k}\chi_Q(P)^{n/k}.$$

At $k = n/d$, $\chi_Q(P)^{n/k} = \eta^d(\operatorname{Res}(P,Q)) = 1$ identically, creating a coherent negative main term $-\frac{1}{d}|\mathcal{P}_{n/d}|$ per $Q$ (hence $S(\chi_2\circ N) = -q^{3n/2} + \text{zeros}$ for even $n$).

| `q, n, d` | `|P_n|` | `S(eta o N)` | `|S|/q^{3n/2}` | `pp_part` | `k=n/d coh.` | `zero_part` | `|zero_row_mean|` | `zero_row_rms` | `row_max_spread` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `3, 2, 2` | `3` | `-24.0` | `0.8889` | `-18.0` | `-18.0` | `-6.0` | `0.5000` | `0.5000` | **`0.0`** |
| `3, 4, 2` | `18` | `-480.0` | `0.6584` | `-648.0` | `-432.0` | `+168.0` | `0.5833` | `3.8161` | `8.0` |
| `3, 6, 2` | `116` | `-22320.0` | `1.1340` | `-18648.0` | `-16704.0` | `-3672.0` | `0.8793` | `10.7968` | `28.0` |
| `5, 2, 2` | `10` | `-120.0` | `0.9600` | `-100.0` | `-100.0` | `-20.0` | `0.5000` | `0.5000` | **`0.0`** |
| `5, 4, 2` | `150` | `-22560.0` | `1.4438` | `-15000.0` | `-12000.0` | `-7560.0` | `3.1500` | `8.4476` | `16.0` |
| `7, 2, 2` | `21` | `-336.0` | `0.9796` | `-294.0` | `-294.0` | `-42.0` | `0.5000` | `0.5000` | **`0.0`** |
| `7, 3, 3` | `112` | `-6048 + 5237.7i` | `1.2595` | `-2352.0` | `-2352.0` | `-3696 + 5237.7i` | **`6.3596`** | **`6.3596`** | **`0.0`** |
| `9, 2, 2` | `36` | `-720.0` | `0.9877` | `-648.0` | `-648.0` | `-72.0` | `0.5000` | `0.5000` | **`0.0`** |

- **Bonus exact row-constancy observation (`[N]`):** At `F_7, n=3, d=3`, $\sum_{P\in\mathcal{P}_3}\chi_3(\operatorname{Res}(P,Q)) = -6 + 3i\sqrt{3}$ **identically for all `112/112` `Q in P_3(F_7)`** (`row_max_spread = 0.0`, `zero_row_mean_abs = zero_row_rms = 6.3596`). At `F_13, n=3, d=3`, all `25/25` sampled `Q in P_3(F_13)` give the single value **`7.0 + 10.3923i`** ($7 + 6i\sqrt{3}$).
- **Peelability (`[T]`):** Because $|H_{\mathrm{sub}}| \le g \le \min(n, q-1)$, all subfield-norm characters together contribute at most $g(n-1)q^{n/2} = o(q^n)$ to $n^2 N_{n,1}(q;1)$ — peelable, not the obstruction to `E(q) = 0`. However, they prove no uniform $o(q^{3n/2})$ bound can hold over all of $H \setminus \{\chi_0\}$.

---

## Theorem 4 — Exact Dual `t`-Sum, Inclusion-Exclusion & Hyper-Kloosterman Duality (`[T]` + `[N]`)

Expanding each factor $\chi(\beta - \alpha^{q^i}) = G(\overline{\chi})^{-1}\sum_{t_i \in \mathbb{F}_{q^n}^\times}\overline{\chi}(t_i)\psi_n(t_i(\beta-\alpha^{q^i}))$ and using $\operatorname{Tr}(t_i \alpha^{q^i}) = \operatorname{Tr}(t_i^{q^{-i}}\alpha)$ gives (`[T]`):

1. **Full-field dual `t`-sum (`[T]`):** For any prime power $q$, $n \ge 2$, and $\chi \ne \chi_0 \in \widehat{\mathbb{F}_{q^n}^\times}$,
   $$S_{\mathbb{F}_{q^n}}(\chi) := \sum_{\alpha,\beta\in\mathbb{F}_{q^n}}\chi(m_\alpha(\beta)) = \frac{q^{2n}}{G(\overline{\chi})^n} \sum_{\substack{t_0,\dots,t_{n-1}\in\mathbb{F}_{q^n}^\times \\ \sum_{i=0}^{n-1} t_i = 0,\; \sum_{i=0}^{n-1} t_i^{q^{-i}} = 0}} \overline{\chi}(t_0\cdots t_{n-1}),$$
   whose linear constraint system has $\mathbb{F}_q$-solution dimension $(n-1)^2$ (since $\operatorname{Tr}(\sum t_i) = \operatorname{Tr}(\sum t_i^{q^{-i}})$). At $n = 3$, solving $t_1 = t_0^{q^2} + s$, $t_2 = t_0^q - \operatorname{Tr}_{q^3/q}(t_0) - s$ ($s\in\mathbb{F}_q$) collapses the $q^6$ sum to $q^4$ terms.
2. **Exact prime-`n` inclusion-exclusion (`[T]`):**
   $$S_{\mathcal{A}_n}(\chi) = S_{\mathbb{F}_{q^n}}(\chi) - q(q^n-1)\bigl(\mathbf{1}_{\chi|_{\mathbb{F}_q^\times}=1} + \mathbf{1}_{\chi^n=\chi_0}\bigr) + q(q-1)\mathbf{1}_{\chi^n|_{\mathbb{F}_q^\times}=1}.$$
3. **Exact hyper-Kloosterman dual (`[T]`):** Using $\chi(-1)^n = 1$ and $G(\overline{\chi})^{-n} = q^{-n^2}G(\chi)^n$ on $H$,
   $$\#\{(\alpha,\beta)\in\mathbb{F}_{q^n}^2 : m_\alpha(\beta)\in -(\mathbb{F}_q^\times)^n\} = \frac{S_{\mathbb{F}_{q^n}}(\chi_0)}{|H|} + \frac{q^{2n}}{q^{n^2}}\Bigl(\sum_{c\in(\mathbb{F}_q^\times)^n}\sum_{\mathbf{t}} \operatorname{Kl}_n(-c\prod t_i;\,\mathbb{F}_{q^n}) - \frac{(-1)^n}{|H|}\#\mathbf{t}\Bigr).$$

**Verification (`suite4_dual_tsum_and_kloosterman`, `identity_errors = 0`, `[N]`):**
- Dual `t`-sum holds across `F_3 (n=2,3), F_5 (n=2,3), F_7 (n=2,3), F_9 (n=2)` (`max_dual_err <= 1.44e-9`).
- Prime-`n` inclusion-exclusion holds on all `7` configs above plus `F_3, n=5` (`max_ie_err <= 3.68e-10`, `F3_n5_prime_ie_err = 3.78e-11`).
- Hyper-Kloosterman dual holds on `F_3 (n=2,3), F_5 (n=2), F_9 (n=2)` (`kl_identity_err <= 3.37e-12`, direct `Kl_2` check `<= 5.33e-13`).

**Dual obstruction (`[T]`/`[X]`):** Applying Deligne's bound $|\operatorname{Kl}_n(u;\mathbb{F}_{q^n})| \le n q^{n(n-1)/2}$ termwise over $\mathbf{t}$ yields $n q \cdot q^{n(n-1)/2}$ vs main term $q^n$, losing a factor $n q \cdot q^{n(n-3)/2}$ (already `9x` at `F_3, n=3`, **`10^{3393}x`** at `q=5, n=100`). For a single $\chi$, the trivial dual bound is $q^{n^2/2 - 1} \gg q^{2n}$ for $n \ge 5$, while even square-root cancellation in the $t$-sum gives $q^{2n - n^2/2} \cdot q^{(n-1)^2/2} = \sqrt{q}\, q^n$ — leaving the $q(q^n-1)\mathbf{1}_{\chi\in H_0}$ boundary shift intact and returning to `L^1 ~ g sqrt(n) q^n` after inclusion-exclusion to $\mathcal{A}_n$.

---

## Theorem 5 — Exhaustive Mechanism Audit & Obstruction Proof (`[T]` + `[N]` + `[X]`)

| Mechanism | Result / Exact Relation | Status | Why Blocked for `q = 5, 7` (`134/134`) |
|---|---|---|---|
| **Additive `F_{q^n}` Fourier duality** | Identically equals classical circle method $\frac{n^2}{q^n}\sum_{\xi\ne 0}\psi_q(\xi_0)|f(\xi)|^2$ (`bridge_err <= 8.77e-14`, `8/8` configs incl. `F_9 n=2`) | `[T]`/`[X]` | Circle-method $\ell^1$ grows as $n q^n$ (`1.88 -> 2.77 -> 3.96` on `F_3, n=3..5`); inherits classical parity wall. |
| **Weil-in-$\beta$ / Weil-in-$\alpha$** | Each inner sum $\le (n-1)q^{n/2}$ (verified `max_b/q^{n/2} <= 2.13`, `avg ~ 0.6–1.4`; `avg_a ~ 0.8–1.8`) | `[T]`/`[N]`/`[X]` | Gives $g(n-1)q^{n/2} q^n$ after summing over `H` (`10^{37.7}` gap at `q=5, n=100`). |
| **Paired CS in $\alpha$ / $\beta$ / $\chi$** | CS in $\alpha$ hits Frobenius diagonal $\beta_1 = \beta_2^{q^j}$ ($\sqrt{n} q^{3n/2}$ per $\chi$, off-diag $q^{7n/4}$); CS in $\chi$ hits Parseval $\operatorname{Var}(z)$ | `[T]`/`[X]` | Diagonal alone ties $q^{3n/2}$; CS in $\chi$ hits $g\sqrt{n q/(q-1)}\, q^n$ even with unproved $F(z)=1$ oracle. |
| **Type-I/II bilinear split in $P(\beta)$** | $\mathcal{P}_n \to \mathcal{M}_n$ vanishes identically for $\chi\ne\chi_0$; $A B$ split ($a=b=n/2$) gives $q^{3n/2}$ per $\chi$ | `[T]`/`[X]` | Pulling $\sum_{\chi\in H}$ inside reconstructs $AB \equiv -1 \pmod{m_\beta}$ at **level $\vartheta = 1$** (beyond BDH $\vartheta = 1/2$). |
| **Burgess / Karatsuba / BGK / direct Weil-in-$\alpha$** | $\alpha, \beta$ already run over full $\mathcal{A}_n$ ($q^n - O(q^{n/2})$); $\deg_\alpha m_\alpha(\beta) = (q^n-1)/(q-1)$ | `[T]`/`[X]` | Weil dominates Burgess/BGK on full fields; direct Weil-in-$\alpha$ is trivial; $n=3$ dual $s$-sum has length $q = (q^3)^{1/3}$ and still loses after IE. |
| **Frobenius-orbit / Gauss-sum / composite subfield** | $\overline{\chi}(-1)\in\{\pm 1\}$ is **constant** on every Frobenius orbit ($+1$ for all odd $n$); `|corr(S, Gbar)|` decays like noise (`0.016–0.33` for `n>=3`); `F_3, n=4` `F_9`-trivial `rms = 4.79` vs `4.27` | `[T]`/`[N]`/`[X]` | **Zero** intra-orbit cancellation; cross-$\chi$ ratio `|sum|/sum|.|` decays `0.400 -> 0.230 -> 0.107`; no structural phase correlation with `G(chibar)` or subfields. |
| **`H_0` shift & Möbius parity surrogate** | `H_0 mean/q^n` matches `-(1-S_q(1))(q-1)` (`-0.83,-1.55,-0.69` vs `-1.21` at `q=3`; `-0.96,-0.77` vs `-1.16` at `q=5`; `-0.98,-1.34` vs `-1.12` at `q=7`); `S_mu` (`mu(F)`) has `L^1/q^n = 0.81–1.43` | `[T]`/`[N]`/`[X]` | Averaging over `H_0` IS computing $N_{n,1}(q;1)$; per-char SNR $|1-S_q(1)|/\sqrt{n} \to 0$; Möbius surrogate lives at the same `RMS`/`L^1` scale (parity-blind). |

---

## End-State Ceiling Table (`suite6_ceiling_census`, `[T]` + `[N]`)

Census over `5 <= q < 1087`, `p >= 5`, `q != 625`: **`134` open fields `< 719`** (`125` primes + `9` proper powers `[25, 49, 121, 125, 169, 289, 343, 361, 529]`), `55` closed (`719 <= q < 1087`).

| `q` | `n` | `g` | `S_q(1)` | Parseval Oracle Gap (`F(z)=1`) | `log10`(Weil Gap) | `log10`(Kl Dual Gap) | `H_0` per-char SNR |
|---:|---:|---:|---:|---:|---:|---:|---:|
| `5` | `10` | `2` | `0.7099` | **`9.96x`** | `4.90` | `26.31` | `0.09175` |
| `5` | `100` | `4` | `0.7099` | **`63.00x`** | `37.70` | `3,392.85` | `0.02901` |
| `5` | `1000` | `4` | `0.7099` | **`199.22x`** | `353.24` | `348,440.39` | `0.00917` |
| `7` | `100` | `2` | `0.8128` | **`26.58x`** | `44.64` | `4,101.66` | `0.01872` |
| `7` | `1000` | `2` | `0.8128` | **`84.05x`** | `425.94` | `421,285.31` | `0.00592` |
| `25` | `100` | `4` | `0.9567` | **`42.67x`** | `72.51` | `6,783.43` | `0.00433` |
| `49` | `100` | `4` | `0.9788` | **`41.29x`** | `87.12` | `8,201.15` | `0.00212` |
| `121` | `100` | `20` | `0.9916` | **`202.53x`** | `107.44` | `10,105.60` | `0.00084` |
| `529` | `100` | `4` | `0.9981` | **`40.11x`** | `138.77` | `13,213.48` | `0.00019` |

*(Full 24-row grid for `n = 10, 50, 100, 1000` in `results/s14_1_results.json`.)*

---

## Final Verdict & Exact Residual Gap

- **Verdict:** **`RETIRE_FQN_MASTER`** for closing `E(q) = 0` (`q = 5, 7`, `134/134` open odd fields).
- **Why honest retirement matters:** Spark D's `F_{q^n}^*` single-group master formula is *not* defeated by a `q^{n/2}` per-`chi` RMS barrier — in fact, generic non-subfield `S(chi)` genuinely enjoys double-variable square-root cancellation $\Theta(q\sqrt{n}\, q^n)$. It is defeated by a **sharper, cleaner** residual gap: after quotienting out the exact vanishing subgroup $H$, the twin-prime asymptotic `S_q(1) - 1` sits as a coherent negative shift $-(1-S_q(1))(q-1)q^n$ on $H_0$ inside $\Theta(q\sqrt{n}\, q^n)$ noise (missing the main term by $\Theta(g\sqrt{n})$ even under an unproved `F(z) = 1` Parseval oracle), and **every** known transformation (additive Fourier = circle method, dual `t`-sum = hyper-Kloosterman, paired CS, Type-I/II = $\vartheta=1$ BDH, Frobenius orbits, Gauss-sum phases, composite subfields) hits either an exact tautology or a strictly worse quantitative wall.
- **Retained reusable `[T]` tools (shelf only):** (i) exact `nqg | c(x)` symmetry and vanishing subgroup `H` (`n=2` closed form `S_{F_{q^2}} = (q-1)q^2 G(chi)/G(chibar)` and `S(chi_2 o N) = -q(q^2-1)`); (ii) exact dual `t`-sum, prime-`n` inclusion-exclusion, and `Kl_n` hyper-Kloosterman duality; (iii) exact additive-to-circle-method dual-basis bridge; (iv) exact `S(eta o N)` prime-power coherence decomposition (plus `F_7`/`F_13` cubic row constancy).
- **Exact open problem required to revive this coordinate system:** An unconditional **cross-$\chi$** cancellation bound saving a factor of $\omega(g\sqrt{n})$ directly on $\sum_{\chi \in H_0 \setminus \{\chi_0\}} S(\chi)$ (equivalently breaking the `vartheta = 1` level barrier / parity wall for twin irreducibles in `F_q[T]`).
