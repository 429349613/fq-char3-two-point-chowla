# Wave C1-3 Report: Deep Alien Attack on $\mathbb{Z}$ Binary Goldbach `1+1` and the Bad2 $\gamma > 3$ Wall

**Author:** `nap`  
**Date:** 2026-12-21  
**Job:** `job_c1_3_z_goldbach_1p1_alien_engine` (contract rev 1)  
**Epistemic legend:** `[T]` proved (complete argument given here or verbatim-verified algebra); `[T*]` complete proof blueprint with the gap named explicitly (not mechanically compiled); `[N]` deterministic numerical evidence (`py -3 -B -I`, dual-run SHA-256 identical, 0 violations); `[X]` refuted / impossible as stated.  
**Literature and ID hygiene:** `arXiv:2610.20242` = Lü–Wang–Wu (LWW), *On the Hardy–Littlewood–Chowla conjecture* (v2, preprint). `zenodo:25208409` = `sx349/goldbach-small-cofactor-asymptotic-lean` (Xu), audited at commit `f815085bd882047751d83ab8defa752b9bc86f86`, Lean `v4.36.0`. Its `proof-notes.md` §7 is the human-readable form of LWW §4. No `hexagon:` identifier is used in this report. Classical RH and Dirichlet GRH over $\mathbb{Z}$ are **established**: Levent Alpöge, 2026-11-20; Lean FRO / Mathlib Initiative verified 2026-11-21; journal peer review pending. They are used here as theorems.  
**Inputs:** `S24_3_REPORT.md` (Wave S24-3 hostile audit). It is the baseline for every exponent below: $K = 20$, $C_{\mathrm{tot}} = 7{,}365{,}322{,}096{,}325$ (`arcQ = 2.001`, $\varepsilon = 0.01$).

---

## 0. Executive Verdicts

| # | Item | Verdict | Class |
| :---: | :--- | :--- | :---: |
| **A1** | Anatomy of Bad2: LWW (4.27) is a **pairwise-separation (uniqueness) condition**. Its only semantic consumer is `ind_unique_of_not_bad2`, which supplies the $(J+1)^{-K}$ saving. The γ = 3 + 2ε recursion is exactly the **birthday bound** $X_I^2/p$. | CONFIRMED (sharpens the S23-2/S24-3 picture) | `[T]` |
| **A2** | **Pigeonhole Floor Theorem:** every state-level Good2 (depending only on `(pl, r)`) that certifies multiplicity $\le L^{o(1)}$ forces $C_{i^*} \ge Kj + (1+\varepsilon)S_{i^*-1} - o(1)$, hence **γ ≥ 2 + ε**. At $K = 20$, $C_{\mathrm{tot}} \ge 3.204\times 10^{9}$; even with $C_0 = 1$, $C_{\mathrm{tot}} \ge 6.33\times10^{6} > 10^6$. | NEW NO-GO | `[T]` (+ `[T*]` identification, §2.3) |
| **A3** | **Max-load (Bohr-cluster) Good2$_\mu$:** replace "no two candidates in one $32/p$-arc" by "no μ+1 candidates in one arc". The cost is an $L$-independent factor μ in the `ind` row table. The gain is **γ$_\mu$ = 2 + ε + (1+ε)/μ → 2 + ε**, which attains the floor of A2. | **LIVE** (exponent base 3 → 2) | `[T*]` + `[N]` |
| **A4** | Exact chain (ε = 0.01, `arcQ` = 2.001): **$C_{\mathrm{tot}}$ = 7,365,322,096,325 → 3,232,605,622** (2,278× smaller; $\log_{10}$ 12.8672 → 9.5096), within 0.9% of the floor. Under a pessimistic loss in the open part of Lemma B it is ≤ 4,066,144,926. It carries over verbatim to the unconditional $\mathbb{F}_q[T]$ Track 3B. | NEW TARGET CONSTANT | `[N]` on top of `[T*]` |
| **A5** | "Multiplicative-energy / overlap" coupling of the pair events: the union bound over pairs is already tight (distinct differences 99.67%; $P/\text{bound}$ matches random sets within 0.09). | KILLED | `[N]` |
| **A6** | Zero-density / explicit-formula (GRH) coupling across bands: the floor of A2 is pure pigeonhole and does not depend on how primes are distributed, so no distribution input can beat γ = 2 + ε. GRH equidistribution can at most certify A3's line lemma. | CANNOT BEAT FLOOR | `[T]` |
| **A7** | $K \le 10$, $K \le 3$, or $a \le (\log N)^{10}$ inside the LWW/Xu architecture. | IMPOSSIBLE | `[T]` / `[X]` |
| **B1** | Bohr / nilsequence / residue / approximate-group **label lifts** of `1+1` | KILLED (label-collapse sandwich) | `[T]` + `[N]` |
| **B2** | **Self-decoding / dummy-marked dispersion** at $a = 1$ (Möbius-twisted prime-pair dispersion) | KILLED: zero conditional entropy. The real off-diagonal cancellation is **verified** for genuine cofactor sets. | `[T]` + `[N]` |
| **B3** | **Multiplicative–additive hybrid energy** rigidity of $\{N - p\}$ | KILLED (unique-factorisation cap) | `[T]` + `[N]` |
| — | **Binary Goldbach `1+1` over $\mathbb{Z}$** | **NOT BREACHED** | — |

**Bottom line.**
- **Front A** found one genuine structural improvement. The Bad2 wall γ = 3 + 2ε is not intrinsic to LWW's decoding argument; it is an artefact of demanding *uniqueness* of the decoded product. Relaxing uniqueness to bounded multiplicity lowers the exponential base of the cofactor exponent from 3 to 2. That costs nothing in $K$ and only an $L$-independent constant elsewhere. The intrinsic floor for every condition of this type is γ = 2 + ε, and the max-load version reaches it.
- The S23-2 claim "Bad2 cannot beat γ > 3 + 2ε" is correct for uniqueness-type conditions and only for those.
- $K = 20$ is untouched, because $K$ is fixed by the `IndArc/Shape` Schur test and not by Bad2. So $C_{\mathrm{tot}} < 10^6$ and $a \le (\log N)^{10}$ remain impossible in this architecture.
- **Front B:** all three alien `1+1` mechanisms die, each with an exact obstruction. B2 also shows numerically that the arithmetic cancellation the cofactor engine exploits is already present with **one** band. The $K \ge 20$ requirement is a feature of the proof, not of the sums.

---

## 1. Front A: Anatomy of the Bad2 Wall (verbatim Lean)

### 1.1 The definitions (`Target2/Operators/GoodStates.lean`)

Notation: a prime list `pl` has $J+1$ distinct primes $p_{i,0},\dots,p_{i,J}$ in each band $\mathcal{P}_i$; `h : Fin K → Fin (J+1)` chooses one omitted entry per band; $\widetilde{D}_h$ = `dropProd pl h` $= \prod_i \prod_{j \ne h_i} p_{i,j}$.

- **`Good1` (LWW (4.26)):** $\forall h$ with $\widetilde D_h \in [d_0, 2d_0)$ and $\forall\, 1 \le l \le Y^{0.2}$: $\|l\,\widetilde D_h\, r\| > Y^{-0.7}$.
- **`Bad2 pl r I i* q` (inside (4.27)):** there exist $h, h'$ and primes $q_j, q'_j \in \mathcal P_j$ ($j \in I\setminus\{i^*\}$) such that $\widetilde D_h Z_I \ne \widetilde D_{h'} Z'_I$ and
  $$\big\|(\widetilde D_h Z_I - \widetilde D_{h'} Z'_I)\,T_f\, r\big\| < 100\, e^{-L^{a_{i^*}}}, \qquad Z_I = \prod_{j \in I\setminus\{i^*\}} q_j,\ \ T_f = \prod_{i \notin I} q_i .$$
- **`Good2` (LWW (4.27)):** for every nonempty $I$ with $i^* = \max I$:
  $$\sum_{q}\ \prod_{i\notin I}\frac{1}{q_i V_i}\ \mathbf 1[\mathrm{Bad2}(q)] \le e^{-L^{a_{i^*}}/4}.$$

So Bad2 asks whether the $X_I$ candidate numbers $P \cdot T_f\, r \bmod 1$, with $P$ ranging over
$$\mathcal{P}_I(\mathtt{pl}) = \{\widetilde D_h Z_I\},\qquad X_I := |\mathcal{P}_I| = (J+1)^K \prod_{j \in I\setminus\{i^*\}}|\mathcal P_j|,$$
are **pairwise $\delta$-separated**, with $\delta \approx 1/p_{i^*}$.

### 1.2 The only semantic consumer: a decoding-uniqueness step `[T]`

`grep Good2|Bad2` over all 321 `Target2` files gives 47 hits in 13 files.

**The semantic use.** There is exactly one: `H/Arc/Count.lean:125–151` `ind_unique_of_not_bad2`. Its content: if two products both satisfy $\|P\,T_f\,r - c\| \le 16/p$ with $p \ge e^{L^{a_{i^*}}}$, then they are equal unless Bad2 holds. It feeds:
- `H/Rows/IndUnique.lean` (`ind_unique_cfg`: two admissible `ind` configurations with the same $(p^*, \ell^*, T_f)$ have the same last entries);
- `H/Rows/IndSum.lean` (`avg_nonexc`: "outside the exceptional set of (4.27) [the σ-average] is $\le (J+1)^{-K} Y(\mathbf c)$ — at most one choice of the omitted entry in each tuple");
- `H/Rows/IndTable.lean:93–96`.

**The structural uses.** Every other occurrence only transports the condition:
- permutation invariance (`H/OPart/Reduce.lean:58,73`);
- integer-shift invariance (`TypeII/Minor/Dict.lean:137,155`);
- measurability (`TypeII/Avg/Meas.lean:41,49`);
- atom stability for the equidistribution mesh (`TypeII/Equi/ErrGood.lean:102,147`);
- the good-state definition at positions (`TypeII/Minor/Abs.lean:64`).

**Consequence.** The saving bought by Good2 is the factor $(J+1)^{-K} = L^{-Kj}$. It is the entropy of the omitted-entry choices, recovered by decoding the product from $P\,T_f\, r \bmod 1$ to precision $1/p$. This is exactly the factor `IndArc/Shape` needs: $Kj \ge m + 2A_{\mathrm{op}} + \delta$.

### 1.3 Where γ = 3 + 2ε comes from: the birthday bound `[T]`

`TypeII/GoodRem/BadCover.lean:114–130` covers the failure of (4.27) by the events
$$\{\rho : \|\,|\widetilde D Z - \widetilde D' Z'|\,T_q\,\rho\| < \delta_2\},\qquad \text{weight } \theta_2^{-1}\prod_{i \notin I} \frac{1}{q_iV_i}$$
(Markov). Each event has measure $2\delta_2$, whatever the modulus. The `BadAsym.lean` header states the resulting count verbatim: each $I$ contributes
$$e^{L^{a^*}/4}\,(J+1)^{2K}\, e^{4\sum_{j\in I\setminus i^*} L^{a_j}}\cdot 100\, e^{-L^{a^*}}.$$
Here $(J+1)^{2K} e^{4\sum L^{a_j}}$ is precisely $X_I^2$, the number of ordered pairs of candidates.

In the polylog version (S23-2 blueprint: $\theta_2 = L^{-E_\theta}$, $\delta_2 = 100L^{-C_{i^*}}$, bands $(L^{C_i}, L^{(1+\varepsilon)C_i}]$) we have $\log_L X_I = Kj + (1+\varepsilon)S_{I\setminus i^*} - o(1)$, so the requirement $\theta_2^{-1}X_I^2\delta_2 \le L^{-E_{\mathrm{bad}}}$ reads
$$C_{i^*} \ \ge\ E_\theta + E_{\mathrm{bad}} + 2Kj + 2(1+\varepsilon)S_{i^*-1} \quad\Longrightarrow\quad S_i = (3+2\varepsilon)S_{i-1} + E_{\mathrm{base}},$$
with $E_{\mathrm{base}} = 60.1724$. This is S24-3's recursion, reproduced bit-for-bit in §4.

The interpretation is elementary. $X$ random points of $\mathbb R/\mathbb Z$ are $\delta$-separated with probability $\approx 1 - X^2\delta$ (birthday paradox). Requiring separation therefore costs $p \gtrsim X^2$: the "2" in $2(1+\varepsilon)S_{i-1}$. Numerically, the LWW-shaped product sets obey exactly this law: the threshold slope is $-1.92$ to $-2.00$ in §5.1.

---

## 2. Theorem A — The Pigeonhole Floor `[T]`

### 2.1 Statement

> **Theorem A (pigeonhole floor).** Fix $I$ with $i^* = \max I$, let $p \ge e^{L^{a_{i^*}}}$ (polylog version: $p > L^{C_{i^*}}$), and let $\mathcal P_I$ be any set of $X_I$ distinct integers. For every $r \in \mathbb R$, every $T_f \in \mathbb Z\setminus\{0\}$ and every $\mu \ge 1$:
> $$X_I > \mu\,\lceil p/32\rceil \ \Longrightarrow\ \exists\, c:\ \#\{P \in \mathcal P_I : \|P\,T_f\, r - c\| \le 16/p\} \ge \mu + 1.$$
> Hence any condition on $(\mathtt{pl}, r)$ that certifies "at most μ candidates within $16/p$ of every center" fails **for every** $(r, q)$ once $X_I > \mu\lceil p/32 \rceil$. In the polylog setting, any such state-level Good2 with $\mu \le L^{\eta}$ requires
> $$C_{i^*} \ \ge\ Kj + (1+\varepsilon)\,S_{I\setminus\{i^*\}} - \eta - o(1)\qquad\text{for all } I,$$
> and therefore $S_i \ge (2+\varepsilon)S_{i-1} + Kj - \eta - o(1)$, i.e. **γ ≥ 2 + ε**.

*Proof.* Cover $\mathbb R/\mathbb Z$ by $\lceil p/32\rceil$ closed arcs of length $\le 32/p$. The $X_I$ points $P T_f r \bmod 1$ put at least $\lceil X_I/\lceil p/32\rceil\rceil \ge \mu+1$ points in one arc; take $c$ = its midpoint. For the polylog consequence, take $\log$ base $L$ with $\log_L|\mathcal P_j| = (1+\varepsilon)C_j - O(\log\log L/\log L)$ and $\log_L (J+1)^K = Kj$. The worst $I = \{0,\dots,i^*\}$ gives the recursion. ∎

The deterministic form $w_k \le (k-1)/X$ (minimal arc containing $k$ points) is checked on **every** trial of the experiments: 19,200 + 32,000 window checks, 0 violations.

### 2.2 Corollaries `[T]`

With S24-3's Item-3-dominated $C_0 = 5{,}494.1444$ (`arcQ = 2.001`, ε = 0.01), the floor recursion $S_i = (2+\varepsilon)S_{i-1} + Kj$ gives:

| Scenario | ε | $C_0$ | Floor $C_{\mathrm{tot}}$ | $\log_{10}$ |
| :--- | :---: | :---: | :---: | :---: |
| Floor at S24-3's $C_0$ | 0.01 | 5,494.14 | $3.2043\times10^{9}$ | **9.5057** |
| Floor at S24-3's $C_0$ | 0.05 | 5,494.14 | $4.8435\times10^{9}$ | 9.6852 |
| Floor at S24-3's $C_0$ | 1.00 | 5,494.14 | $1.2783\times10^{13}$ | 13.1066 |
| Floor with fantasy $C_0 = 1$ | 0.01 | 1 | $6.3346\times10^{6}$ | **6.8017** |

1. **$C_{\mathrm{tot}} < 10^6$ is impossible at $K = 20$** for every state-level decoding condition, even if Item 3, Major and ArcTable were all deleted ($C_0 = 1$). S23-2's `F1` floor ($10^{10.39}$) holds only for the pair form at γ = 3. This floor ($10^{6.80}$) is lower but holds for *every* state-level condition, including the max-load form.
2. **$a \le (\log N)^{10}$ is impossible inside the architecture.** Since $C_{\mathrm{tot}} \ge (1+\varepsilon)(2+\varepsilon)^{K-1}$, we would need $K \le 4$, contradicting $K \ge 20$ (§6).

### 2.3 Identification with the actual row-table requirement `[T*]`

In LWW (4.131), `ind_dist` puts the decoded product within $16/p$ of the center $(X r + h^*)/p$. By `line_residue` (`H/Arc/Count.lean`), the line condition at $p^*$ fixes $h^*$ modulo $p$. As the line $\ell^* \in \mathbb P^1(\mathbb F_{p^*})$ varies, the centers run over the full grid $\{(Xr + h)/p : h \bmod p\}$. The mean multiplicity over that grid is $\approx 32X_I/p$. So both the "every center" and the "average over centers" versions of the decoding bound need $p \gtrsim X_I L^{-\eta}$.

This step is `[T*]` (verbatim role of $h^*$ read from the file headers, not re-proved line by line). Theorem A itself is `[T]`.

**Escape hatch (not taken).** A configuration-aware condition, counting only candidates drawn from the auxiliary lists $\mathbf m$, would have floor $(J+1)^K\,\mathrm{cut}^{|I|-1} = L^{Kj + 0.501(|I|-1)}$ and no geometric growth at all. But it must be imposed inside the $2R$-step chain, which is exactly S23-2's no-go #3: the peeling cost $(L^{C_s})^{2R}$ beats the saving.

---

## 3. Theorem B — Max-Load (Bohr-Cluster) Good2$_\mu$ `[T*]`

### 3.1 Definition

For $\mu \ge 1$ let **`Bad2_μ pl r I i* q`** be: there exist $\mu+1$ *pairwise distinct* products $P_0,\dots,P_\mu \in \mathcal P_I(\mathtt{pl})$ with
$$\|(P_k - P_0)\,T_f\, r\| < 100\,e^{-L^{a_{i^*}}}\qquad (1 \le k \le \mu)\quad\text{(star form).}$$
`Good2_μ` is `Good2` with `Bad2_μ` in place of `Bad2`. For μ = 1 this is *exactly* the original `Bad2`.

The star form is a finite Boolean combination of the atoms $\{\|m\rho\| < \delta\}$, so permutation invariance, shift invariance, measurability and `ErrGood` atom stability carry over unchanged (§1.2 list).

### 3.2 Step 1 — bounded-multiplicity decoding `[T]`

If $\neg$`Bad2_μ`, then for every center $c$ at most μ distinct products satisfy $\|P T_f r - c\| \le 16/p$. Otherwise μ+1 of them would form a star of radius $32/p \le 32e^{-L^{a_{i^*}}} < 100e^{-L^{a_{i^*}}}$ around any one of them (the same inequality chain as in `ind_unique_of_not_bad2`). Hence `ind_unique_of_not_bad2` becomes `ind_card_le_of_not_bad2_μ` (at most μ admissible last-entry choices). `avg_nonexc` becomes
$$\le \mu\,(J+1)^{-K}\,Y(\mathbf c).$$
The `ind` row sums, and hence the linked part $\sqrt{\varepsilon_K}$ of $\mathcal O_j$, pick up the **$L$-independent** factor μ. The requirement $Kj \ge m + 2A_{\mathrm{op}} + \delta$ is unchanged for fixed μ, because $\log_L\mu \to 0$. So **$K = 20$ is unchanged**.

### 3.3 Step 2 — the cluster-measure lemma

> **Lemma B.** For $\delta < 1/4$ let $E_\mu(\delta)$ be the set of $\alpha \in \mathbb R/\mathbb Z$ for which some $\mu+1$ distinct $P \in \mathcal P_I$ satisfy $\|(P_k - P_0)\alpha\| < \delta$. Then
> $$\mathrm{meas}\,E_\mu(\delta) \ \le\ C_{K,\mu,\varepsilon}\Big(X_I^{\mu+1}\delta^{\mu} + X_I\,\delta\,(\log L)^{O(K)}\Big).$$

**Relation-free clusters `[T]`.** These are clusters whose differences admit no relation $\sum\kappa_k(P_k - P_0) = 0$ with $0 < |\kappa_k| \le K_0 := \lceil 1/\delta\rceil$. Let $F \ge \mathbf 1_{\|x\|<\delta}$ be the Beurling–Selberg majorant of degree $K_0$, with $\widehat F(0) \le 3\delta$ and $|\widehat F(k)| \le \widehat F(0)$. Then
$$\mathrm{meas}\{\alpha : \|m_k\alpha\| < \delta\ \forall k\} \ \le\ \int \prod_k F(m_k\alpha)\,d\alpha \ \le\ (3\delta)^\mu\, N_0(m),$$
where $N_0(m) = \#\{\kappa \in [-K_0,K_0]^\mu : \sum \kappa_k m_k = 0\}$. Relation-free clusters have $N_0 = 1$, and there are at most $X_I^{\mu+1}$ of them.

**Line clusters `[T]`.** These lie in one line $\{G q : q \in \mathcal P_j\}$ (all coordinates fixed except one band prime). Any $(\mu+1)$-cluster on a line contains a 3-star with differences $d_1 < d_2 \le D_j := \max\mathcal P_j - \min\mathcal P_j$. For coprime reduced differences $d_i' = d_i/g$ with $\delta(d_1' + d_2') < 1$, the Bohr set is exactly
$$\mathrm{meas}\{\beta : \|d_1\beta\| < \delta,\ \|d_2\beta\| < \delta\} = 2\delta\, g/d_2.$$
(Substitute $\beta \mapsto g\beta$; only the arc around $0$ survives.) Summing over **distinct** difference pairs, not over clusters:
$$\mathrm{meas} \le 2\delta \sum_{d_2 \le D_j} \frac{1}{d_2}\sum_{d_1<d_2}\gcd(d_1,d_2) \le 2\delta \sum_{d_2\le D_j}\tau(d_2) \le 2\delta D_j(1+\log D_j).$$
There are $X_I/|\mathcal P_j|$ lines, and $D_j/|\mathcal P_j| = O_\varepsilon(C_j\log L)$. So the total is $X_I\,\delta\,O(C_j^2\log^2 L)$: **pigeonhole order, independent of μ**. (For μ = 1 within a line the bound is $2\delta D_j$, also pigeonhole order. Pairs only become expensive *across* lines.)

**q-only sub-boxes of any dimension `[T]`.** Every cluster lies in a unique minimal sub-box: the coordinates $h_i$, $q_j$ that vary across it. If only $q$-coordinates vary ($V \subset I\setminus\{i^*\}$, $h$ fixed), the reduced elements are integers $n \le M_{\mathrm{box}} = \prod_{j\in V}\max\mathcal P_j \le L^{(1+\varepsilon)S_{i^*-1}}$. The max-load recursion itself (§3.5) guarantees $C_{i^*} > (1+\varepsilon)S_{i^*-1} + \log_L 200$, i.e. $2\delta M_{\mathrm{box}} < 1$, so the exact Bohr formula and the 3-star distinct-difference sum above apply verbatim. The box gives $\le 4\delta M_{\mathrm{box}}(2+\log M_{\mathrm{box}})$; there are $X_I/|\mathrm{box}|$ boxes; and $M_{\mathrm{box}}/|\mathrm{box}| \le \prod_{j\in V}O_\varepsilon(C_j\log L)$. Total: $X_I\,\delta\,(\log L)^{O(K)}$.

**Pure $h$-lines `[T]`.** Here a single $h_i$ varies: only $J+1$ points $\Gamma/p_{i,k}$, reduced 3-star frequencies $m_1 = p_{k_2}(p_{k_0}-p_{k_1})$, $m_2 = p_{k_1}(p_{k_0}-p_{k_2})$, at most $(J+1)^3$ stars per line. For two frequencies the relation lattice is one-dimensional, so $N_0 = 1 + 2\lfloor K_0/H\rfloor$ with $H = \max|m_k|/\gcd(m_1,m_2) \ge L^{C_i}$. Each star then has measure $\le 9\delta^2 + 18\delta L^{-C_i}$, in every regime of $C_i$ against $C_{i^*}$. The total is $\le X_I(J+1)^2\,O(\delta)$, an additive $2j$ in $\log_L$. The same one-dimensional count reproduces the exact line formula $2\delta g/d_2$ up to constants.

**Mixed $(h,q)$ boxes with relations, including the full box `[T*]` — the named gap.** For these we need a uniform count of additive relations $\sum\kappa_k(P_k-P_0)=0$ with $|\kappa_k|\le 1/\delta$ among sparse products of list primes and band primes. That is a multiplicative-box additive-energy estimate, not written out here. A heuristic merging count (enumerate the $h$-assignments, merge distinct $q$-differences) gives at most $X_I\,\delta\,(J+1)^{O(\mu|V_h|)}(\log L)^{O(K)}$. That would only raise the *additive* constant of the recursion by $O(\mu Kj)$ and **cannot change γ$_\mu$**. §4 quantifies the sensitivity: at μ = 100, a loss of $+100\,Kj = 998$ changes $C_{\mathrm{tot}}$ from $3.53\times10^9$ to $4.07\times10^9$.

### 3.4 Step 3 — the Bohr BadFamily `[T*]`

`Events.lean`'s `BadFamily` must accept multi-frequency atoms $\{\rho : \|m_k\rho\| < \delta,\ k \le \mu\}$, indexed by distinct difference vectors. Each atom is a union of at most $\min_k m_k + 1$ intervals. So `card_event_le` and the Lemma 7.1 grid count apply interval-by-interval, with the same error term: $UW N^{3\varepsilon}\min(U,W)^{-1/6}$ beats every $L^{O(C_{\mathrm{tot}})}$ factor. The measure input is Lemma B.

### 3.5 Consequence: the new recursion `[T*]`

Markov over $q$ plus Lemma B in $\theta_2^{-1}\,\mathrm{meas} \le L^{-E_{\mathrm{bad}}}$ gives
$$C_{i^*} \ \ge\ \max\Big(E' + Kj + (1+\varepsilon)S_{i^*-1},\ \ \tfrac{E'}{\mu} + \big(1+\tfrac1\mu\big)\big(Kj + (1+\varepsilon)S_{i^*-1}\big)\Big) + \delta,$$
with $E' = E_\theta + E_{\mathrm{bad}} = 19.4941 + 20.7182$. The asymptotic ratio is
$$\boxed{\gamma_\mu = 2 + \varepsilon + (1+\varepsilon)/\mu}.$$
Choosing μ as a large $L$-independent constant, or μ → ∞ slowly, gives γ → 2 + ε. The additive constant is $A_{\mathrm{line}} = E' + Kj + \delta = 50.1924$ (vs $E_{\mathrm{base}} = 60.1724$). For μ = 1 the formula collapses to S24-3's recursion exactly (regression-checked).

### 3.6 Lean 4.36 diff blueprint (relative to `f815085…`; composes with S24-3 Catches A–D)

1. `Operators/GoodStates.lean`: add `Bad2μ` (star form, μ+1 distinct products) and `Good2μ`. Keep `Good1`.
2. `H/Arc/Count.lean`: replace `ind_unique_of_not_bad2` by `ind_card_le_of_not_bad2μ` (a `Finset.card ≤ μ` statement; same `distInt_sub_le` proof).
3. `H/Rows/{IndUnique,IndSum,IndTable}.lean`: `avg_nonexc` gets the factor μ; `IndTable` constants get ×μ (L-independent).
4. `TypeII/GoodRem/{Events,BadCover,BadBound,BadAsym}.lean`: multi-frequency `Ev` atoms; `w2(I)` indexed by distinct difference vectors; the measure bound of Lemma B replaces the pair count $(J+1)^{2K}e^{4\sum L^{a_j}}$; the gap condition becomes the §3.5 recursion.
5. `TypeII/Equi/ErrGood.lean`, `Avg/Meas.lean`, `Minor/Dict.lean`, `OPart/Reduce.lean`: re-prove the four transport lemmas for `Bad2μ` (finite Boolean combinations of the same atoms).
6. `Target2/Conclusion.lean`: exponent `(3232605622 : ℕ)` at ε = 0.01, `arcQ = 2.001`. Use `4554205628` for the conservative `arcQ = 3`.

### 3.7 $\mathbb F_q[T]$ corollary (Track 3B, unconditional via Weil RH) `[T*]`

Arcs become ultrametric balls (disjoint or nested). Theorem A's pigeonhole and Lemma B's generic and line cases transfer verbatim; the line Bohr sets are again balls. Item 3 dominates $C_0$ for every $q$ (S24-3 §4). So the audit-corrected unconditional polylog cofactor theorem improves from $\deg a \le 7{,}365{,}322{,}096{,}325\,\log_q n$ to **$\deg a \le 3{,}232{,}605{,}622\,\log_q n$**, under the same `[T*]` gap.

---

## 4. Exact Exponent Chain (`[N]`, S24-3 conventions)

Conventions, verbatim from S24-3 `evaluate_chain`:
- $S_0 = \lceil C_0\rceil + 1$;
- per step $C_i = \max(\lceil A_{\mathrm{line}}\rceil + 1 + b_{\mathrm{line}}S,\ \lceil A_{\mathrm{gen}}\rceil + 1 + b_{\mathrm{gen}}S)$, with slopes $b = (1+\varepsilon)$ resp. $(1+1/\mu)(1+\varepsilon)$, each $+10^{-4}$;
- $C_{\mathrm{tot}} = \lceil (1+\varepsilon) S_{19}\rceil$, computed in exact `Fraction` arithmetic.

**μ = 1 reproduces all six S24-3 integers exactly** (6/6 regression checks).

| μ | γ$_\mu$ (ε=0.01) | $C_{\mathrm{tot}}$, ε=0.01, `arcQ`=2.001 | $\log_{10}$ | $C_{\mathrm{tot}}$, ε=0.01, `arcQ`=3 | $\log_{10}$ |
| :---: | :---: | ---: | :---: | ---: | :---: |
| **1 (S24-3)** | 3.0201 | **7,365,322,096,325** | 12.8672 | 10,387,844,769,002 | 13.0165 |
| 2 | 2.5151 | 227,427,745,831 | 11.3568 | 320,863,761,572 | 11.5063 |
| 3 | 2.3468 | 60,944,734,173 | 10.7849 | 85,999,638,155 | 10.9345 |
| 5 | 2.2121 | 19,819,392,283 | 10.2971 | 27,971,216,072 | 10.4467 |
| 10 | 2.1111 | 8,150,266,675 | 9.9112 | 11,504,797,085 | 10.0609 |
| 100 | 2.0202 | 3,530,120,563 | 9.5478 | 4,983,762,329 | 9.6976 |
| 1000 | 2.0111 | 3,255,827,070 | 9.5127 | 4,588,092,082 | 9.6616 |
| $10^6$ | 2.0101 | 3,232,612,705 | 9.5096 | 4,554,216,695 | 9.6584 |
| **∞** | **2.0101** | **3,232,605,622** | **9.5096** | **4,554,205,628** | **9.6584** |
| floor (Thm A) | 2.01 | $3.2043\times10^9$ | 9.5057 | — | — |

Other ε (`arcQ` = 2.001, μ = 1 → μ = ∞):
- ε = 0.05: 12,580,589,805,220 → **4,884,918,997** ($\log_{10}$ 13.0997 → 9.6889).
- ε = 1.0: 210,326,933,265,371,025 → **12,844,144,533,730** (17.3229 → 13.1087).

`arcQ` = 3 analogues:
- ε = 0.05: 17,744,405,204,688 → 6,882,747,552.
- ε = 1.0: 296,877,149,755,116,468 → 18,119,502,494,657.

$C_{\mathrm{tot}}$ is monotone non-increasing in μ in all six (ε, `arcQ`) settings (6/6 checks). The μ = ∞ value lies within 1% of the Theorem A floor (check passed). So **max-load is optimal among state-level conditions** up to the additive constant $E'$.

**Sensitivity to the Lemma B gap** (`A1_sensitivity_mixed_box_loss`, ε = 0.01): extra additive loss in $A_{\mathrm{line}}$, γ unchanged in every row.

| μ | `arcQ` | extra loss | $A_{\mathrm{line}}$ | $C_{\mathrm{tot}}$ | $\log_{10}$ |
| :---: | :---: | :---: | :---: | ---: | :---: |
| ∞ | 2.001 | $+2Kj = 19.96$ | 70.15 | 3,244,143,392 | 9.5111 |
| 100 | 2.001 | $+100Kj = 998$ | 1048.19 | 4,066,144,926 | 9.6092 |
| 10 | 2.001 | $+10Kj = 99.8$ | 149.99 | 8,150,266,675 (generic term binds; unchanged) | 9.9112 |
| 100 | 3 | $+100Kj = 998$ | 1048.19 | 5,490,934,012 | 9.7396 |

All rows stay below $10^{10}$ with γ ≤ 2.112 (check passed). The headline "**$C_{\mathrm{tot}} \approx 3$–$5\times10^9$**" is robust to the gap; only the exact integer depends on it.

---

## 5. Numerical Evidence `[N]`

The toy LWW-shaped set has three list bands with $J+1 = 3$ (`(101,103,107)`, `(1009,1013,1019)`, `(10007,10009,10037)`), $I = \{0,1,2\}$, $i^* = 2$, and candidates $P = \widetilde D_h\,q_0\,q_1$. Here $q_0$ ranges over the $n_0$ primes after 107 and $q_1$ over the $n_1$ primes after 1019, so $X = 27n_0n_1$, all products distinct (checked). Points are $P\alpha \bmod 1$ with $\alpha = a/(2^{127}-1)$, $a$ exactly uniform (SplitMix64 + rejection), and **all window statistics are exact integers**. Controls are $X$ uniform random points. There are 600 trials per size; $w_k$ is the minimal arc containing $k$ points.

### 5.1 Threshold scaling: structured sets obey the generic law

Log–log slope of the θ-quantile of $w_k$ against $X$, for $X \in \{324, 810, 2700, 8100\}$:

| $k$ | theory (random) $-(1+\frac1{k-1})$ | structured θ=0.05 / 0.25 / 0.5 | random θ=0.05 / 0.25 / 0.5 |
| :---: | :---: | :---: | :---: |
| 2 | −2 | −1.915 / −1.995 / −1.964 | −2.035 / −2.023 / −1.973 |
| 3 | −1.5 | −1.445 / −1.501 / −1.518 | −1.457 / −1.505 / −1.519 |
| 4 | −1.333 | −1.377 / −1.339 / −1.346 | −1.291 / −1.346 / −1.349 |
| 6 | −1.2 | −1.234 / −1.228 / −1.240 | −1.185 / −1.239 / −1.246 |

Normalized $X^{1+1/(k-1)}\,w_k$ at θ = 0.05 for $X = 8100$ (structured / random):
- $k=2$: 0.070 / 0.044
- $k=3$: 0.323 / 0.357
- $k=4$: 0.548 / 0.773
- $k=6$: 1.344 / 1.559

Readings:
- **Pairs are birthday-limited** (slope −2). This confirms that the pair-form Bad2 really forces $p \gtrsim X^2$, i.e. γ = 3 + 2ε (A1).
- **$(\mu+1)$-clusters follow the generic law** $X^{-(1+1/\mu)}$. The multiplicative structure produces no anomalous clustering at these scales. This supports γ$_\mu$ = 2 + ε + (1+ε)/μ.
- At $k = 4, 6$ the structured thresholds are slightly *smaller* than random (0.548 vs 0.773; 1.344 vs 1.559). This is the onset of the sub-box (line) contribution: it is what stops any condition from going below the pigeonhole floor.

### 5.2 Census of the tightest cluster

Each tightest $k$-cluster is classified by its varying coordinates among `h0,h1,h2,q0,q1`. Counts are out of 600 per size.

| $X$ | $k=3$: dim 1 / 2 (struct) | $k=3$ baseline (random subsets) | $k=6$: dim 1 / 2 (struct) | $k=6$ baseline |
| :---: | :---: | :---: | :---: | :---: |
| 324 | 10 / 2 | 0 / 6 | 0 / 0 | 0 / 0 |
| 810 | 11 / 1 | 1 / 3 | 5 / 0 | 0 / 0 |
| 2700 | 12 / 5 | 0 / 1 | **15 / 3** | 0 / 0 |
| 8100 | 4 / 8 | 0 / 2 | **9 / 1** | 0 / 0 |

The dimension-1 clusters are pure `q0` or `q1` lines; at $X = 8100$, $k = 3$, the most common low-dimensional pattern is the plane `q0+q1` (8 cases). Uniformly random $k$-subsets of the same index set essentially never produce them. So **the line and plane clusters predicted by Lemma B are real**, and they are the only non-generic contributors observed.

### 5.3 A single line: why the floor is pigeonhole

The line is $n = 318$ primes in $(10^6, 10^6+4200]$, with 2,044 distinct differences against 50,403 pairs; 4,000 trials on a 21-point log grid $\delta \in [10^{-6}, 10^{-1}]$.

| statistic | line | random set (same $n$) |
| :--- | :---: | :---: |
| $P(w_2 < 10^{-6})$ | 0.003 | 0.097 |
| pair law $P/(2\delta D_{\mathrm{distinct}})$ | 0.52–0.60 (≈ $6/\pi^2 = 0.608$) | — |
| tail exponent of $P(w_k<\delta)$, $k = 2,3,4,6$ | **0.93, 0.76, 0.94, 0.90** | theory $k-1$ = 1, 2, 3, 5 (empirical 1.39, 2.82 where resolvable) |
| $P(w_6 < 3.16\times10^{-4})$ | 0.005 | theory $2.7\times10^{-5}$ (≈ 183× smaller) |

The dichotomy is exactly what §3.3 predicts. Within a line, **pair** collisions are about 30× rarer than random, because only distinct differences count. But **large clusters** follow a linear-in-δ law, from rational alignment and prime arithmetic progressions, rather than $\delta^{k-1}$. Lines therefore saturate at pigeonhole order $X\delta$ for every μ. That is why max-load reaches γ = 2 + ε and nothing state-level can do better.

### 5.4 Union-bound tightness: the multiplicative-energy coupling kill (A5)

Setting: $X = 810$; 327,645 pairs; 326,565 distinct $|P - P'|$ (fraction 0.99670); 3,000 trials.

| $c$ = union-bound value | structured $P/c$ | random $P/c$ | Poisson $(1-e^{-c})/c$ |
| :---: | :---: | :---: | :---: |
| 0.05 | 0.947 | 0.860 | 0.975 |
| 0.10 | 0.877 | 0.953 | 0.952 |
| 0.20 | 0.872 | 0.927 | 0.906 |

The maximum structured–random gap is 0.087. Every gap is within 1.2σ of binomial noise (3,000 trials per arm). The pair union bound is tight: the bad sets of different pairs do not overlap beyond the Poisson level. Any "multiplicative-energy / overlap coupling" that keeps the pair event therefore gains at most a constant factor. **Killed.**

### 5.5 What the numerics do not show (honesty)

- The experiments probe quantiles θ ≥ 0.05 and toy sizes $X \le 8100$. The actual requirement $\mathrm{meas} \le L^{-E_{\mathrm{bad}}}$ lives in a regime no computer can sample.
- The evidence supports the *scaling laws* behind Lemma B. It does not prove the sub-box relation-count gap (§3.3), which stays `[T*]`.

---

## 6. Walls That Bad2 Cannot Move (`[T]` / `[X]`)

1. **$K$ is fixed by `IndArc/Shape`, not by Bad2 `[T]`.**
   - $Kj \ge m + 2A_{\mathrm{op}} + \delta$ holds with $j < r$ (`AbsPoint:106`), $r + j < 1$ (`LayMain` Class 5) and $m > r$ (`MemCut`). So $K > 4A_{\mathrm{op}} + 1$, and $A_{\mathrm{op}} > E_0 > A_Q + 0.5 > 4.5$ gives $K \ge 20$.
   - Max-load changes only an $L$-independent constant there.
   - **$K \le 10$** would need $A_{\mathrm{op}} \lesssim 2.25$, i.e. $A_Q < 2$. That means beating the Cauchy–Schwarz squaring $A_Q \ge 2A_w > 2$ of Xu §5 — the "dyadic $A_{T3}$ / Schur factor-2 wall" of `DE_Z_POLYLOG_BAD2_TUNING_LT_1E6`.
   - **$K \le 3$** would need $A_{\mathrm{op}} < 0.5$. **Impossible in this architecture.**
2. **$a \le (\log N)^{10}$ `[X]`.** By Theorem A, $C_{\mathrm{tot}} \ge (2+\varepsilon)^{K-1}$ forces $K \le 4$. Even then the base requirement $C_0 \ge E' + Kj$ makes it hopeless: $E' = E_\theta + E_{\mathrm{bad}} > 2A_{\mathrm{op}} + E_{\mathrm{bad}} \approx 30.2$ for every $K$ (40.2 at $K = 20$), and Item 3 needs $C_0 \approx 5{,}494$.
3. **Zero-density / explicit-formula coupling across bands (A6) `[T]`.** Theorem A uses only the cardinality $X_I$. No input about how primes are distributed (GRH, zero density, Bombieri–Vinogradov in the bands) can lower the floor. GRH-strength equidistribution of $q\beta \bmod 1$ over band primes is a natural tool for *certifying* Lemma B's line case in residue classes. It cannot produce γ < 2 + ε.

---

## 7. Front B: Three Alien `1+1` Mechanisms

**Pre-screen, not pursued.** A "bi-explicit formula" expands both $\Lambda(n)$ and $\Lambda(N-n)$ over zeros of $L(s,\chi)$, $\chi \bmod q \le Q$. After Gauss-sum orthogonality its zero-pair main terms are the major-arc approximations $S(a/q + \beta)$. The remainder is the minor-arc integral. It is therefore circle method + GRH, which is banned (`[T]` by orthogonality). The three mechanisms below are the genuinely different ones.

### 7.1 B1 — Bohr / nilsequence / residue / approximate-group label lifts

*Spark.* Lift $R(N) = \#\{(p,q): p+q=N\}$ to a higher-rank object by labelling each representation with $\Phi(p,q) \in \Gamma$: Bohr coordinates $\{p\theta_i\}$, a nilsequence or quadratic phase, a residue or subgroup class. Then evaluate the lifted second moment $M_2 = \sum_\gamma R(N;\gamma)^2$, a "quaternary" count, by GRH.

> **Theorem B1 (label collapse) `[T]`.** For every labelling, $\sum_\gamma R(N;\gamma) = R(N)$ and, with $\Gamma_{\neq 0} = \{\gamma : R(N;\gamma) \neq 0\}$ (Cauchy–Schwarz over the occupied labels),
> $$\frac{R(N)^2}{|\Gamma_{\neq 0}|} \le M_2 \le R(N)^2 .$$
> Hence $M_2 = 0 \iff R(N) = 0$, and an asymptotic for $M_2$ is at least as strong as $R(N) \gg \widetilde R(N)$. On the Goldbach locus every polynomial or nil phase in $(p,q)$ is a phase in $p$ alone, e.g. $p^2 - q^2 = N(2p - N)$. The lift adds no equation, only a partition of the same set.

*Numerics `[N]`.* 12 labellings × $N \in \{100000, 300030, 1048576, 1999998\}$, with $R$ = 1,620 / 8,080 / 8,478 / 43,700 ordered pairs.
- The sandwich holds in all 48 cases.
- The locus identity holds on every representation.
- Normalized dispersion $\kappa = |\Gamma_{\ne0}|M_2/R^2 - 1$ is $\le 0.0053$ for all Bohr and quadratic-phase labels (pure equidistribution). For residue labels it only records local singular-series constraints. For example, $\kappa = 1.9986$ for $p \bmod 3$ at $N = 2^{20} \equiv 1 \pmod 3$: all but the two representations with $3 \in \{p, q\}$ have $p \equiv q \equiv 2 \pmod 3$. Likewise $\kappa \approx 11/9 - 1$ for $p \bmod 11$ at $N = 10^5 \equiv -1 \pmod{11}$.

**Exact obstruction:** labels are functions of the representation, so the conditional entropy is zero. **KILLED.**

### 7.2 B2 — self-decoding / dummy-marked dispersion at $a = 1$ (Möbius-twisted prime-pair dispersion)

*Spark.* Section 1 shows the cofactor engine works by *decoding* auxiliary entropy (the omitted entries). Inject artificial entropy into `1+1` and run the same Cauchy–Schwarz dispersion. Options: dummy dilations $\ell N = \ell p + \ell q$, Bohr labels on $q$, or "self-decoding" $p$ from $p\alpha \bmod 1$.

> **Theorem B2 (conditional-entropy no-go) `[T]`.** In $|\sum_q c(q)S(q)|^2 \le \#q\sum_q|S(q)|^2$ with $S(q) = \sum_{a \in \mathcal A}\beta(N - aq)$, $|\beta| \le 1$ (the shape of Xu §5 with $mn = N - aq$),
> $$\sum_q|S(q)|^2 = \underbrace{\sum_q\sum_a|\beta(N-aq)|^2}_{\text{diagonal}} + \underbrace{\sum_{a\neq b}\sum_q \beta(N-aq)\overline{\beta(N-bq)}}_{\text{off-diagonal}} .$$
> Every saving over the trivial bound $\#q|\mathcal A|^2$ must come from the off-diagonal. The diagonal alone is $\#q\,|\mathcal A|\cdot\overline{|\beta|^2}$, so the typical (cancelling) case gives a normalized saving $\approx |\mathcal A|^{-1} = e^{-H(a\mid q)}$ for uniform $a$. For `1+1`, $\mathcal A = \{1\}$ and the off-diagonal is **empty**, so $\sum_q|S(q)|^2 = \sum_q|\beta(N-q)|^2$ exactly. The same identity holds for every lift that keeps the equation $N = p + q$ (dummy dilations $\ell N = \ell p + \ell q$, Bohr or nil labels on $q$, "self-decoding" $p$ from $p\alpha \bmod 1$): the auxiliary datum is a function of $(p,q)$, so it creates no new pairs $(a,b)$ with $a \neq b$ sharing $q$. The dispersion has nothing to save. This is DE-Z-S21-3-01 restated as a conditional-entropy identity, now covering all such lifts.

*Numerics `[N]`* ($N = 1{,}000{,}000{,}002$, $q \in [1001, 2000]$, $\beta = \mu$, exact Möbius by an AP sieve cross-checked against trial division; band primes coprime to $N$ as LWW requires):

| $\mathcal A$ | $\lvert\mathcal A\rvert$ | $D = \sum_q\lvert S\rvert^2/(\#q\lvert\mathcal A\rvert^2)$ | off-diag / diag | $\lvert\mathcal A\rvert\cdot D$ |
| :--- | :---: | :---: | :---: | :---: |
| $\{1\}$ (`1+1`) | 1 | 0.6100 | 0 | 0.610 |
| one band (primes ≥ 101) | 2 / 8 / 32 / 128 | 0.3180 / 0.07789 / 0.02084 / 0.004857 | 0.044 / 0.025 / 0.095 / 0.022 | 0.636 / 0.623 / 0.667 / 0.622 |
| one band | 64 | 0.01072 | 0.128 | 0.686 |
| two bands 8×8 | 64 | 0.00880 | −0.077 | 0.563 |
| three bands 4×4×4 | 64 | 0.00988 | 0.034 | 0.632 |
| dilation lift ($\ell \in$ 64 primes) | "64" | 0.6047 = 0.991·D(1) | — | — |

- The log–log slope of $D$ against $|\mathcal A|$ is **−0.9958**. The off-diagonal Möbius correlations $\mu(N-aq)\mu(N-bq)$, $a \ne b$, genuinely cancel: **real cancellation verified**.
- Zero-entropy lifts show none.
- **Side observation `[N]`.** The cancellation is the same with 1, 2 or 3 bands at equal $|\mathcal A|$ (0.686 / 0.563 / 0.632). So $K \ge 20$ is a feature of the operator-moment proof (`IndArc/Shape`), not of the sums. Turning this into a $K = 1$ theorem would need two-point Möbius/Λ correlations along $N - aq$, $N - bq$ with a **power-of-log** saving, uniformly in $a \ne b$ in one band. We know of no method giving that other than LWW's $K$-band moments. To our knowledge, entropy-decrement / expansion methods give only sub-power-of-log savings. **Open, not claimed.**

**Exact obstruction:** $H(a \mid q) = 0$ at $a = 1$. **KILLED.**

### 7.3 B3 — multiplicative–additive hybrid energy rigidity

*Spark.* If $N$ were exceptional, every $N - p$ would be composite. The sieve-forced semiprime part $\{N - p = q_1q_2\}$ would then have to carry anomalous multiplicative energy, contradicting sum-product rigidity.

> **Theorem B3 (unique-factorisation cap) `[T]`.** For any finite $S \subset \{n : \Omega(n) = k\}$: $E^\times(S) \le \binom{2k}{k}|S|^2$, since $t = s_1s_2$ has at most $\binom{2k}{k}$ divisors $d$ with $\Omega(d) = k$. For $S \subset \{\Omega \le k\}$ the bound is $4^k|S|^2$. For semiprimes, $E^\times(S) \le 6|S|^2$, and trivially $E^\times(S) \ge 2|S|^2 - |S|$. Also $|\mathcal P\cdot\mathcal P| = |\mathcal P|(|\mathcal P|+1)/2$ for any set of primes. Sum-product is therefore saturated on the multiplicative side by unique factorisation, unconditionally and in every hypothetical world. It yields no additive information, and no hypothesis on $R(N)$ can force $E^\times$ outside $[2|S|^2 - |S|,\ 6|S|^2]$.

*Numerics `[N]`.*
- $N = 10^4, 2\cdot10^4, 4\cdot10^4$: semiprime parts of size 508 / 839 / 1,571, with $E^\times/|S|^2$ = 2.0476 / 2.0325 / 2.0324. That is at most 2.5% above the trivial floor $2 - 1/|S|$ and far below the cap 6. The few non-trivial solutions are of the type $(p_1p_2)(p_3p_4) = (p_1p_3)(p_2p_4)$.
- $|\mathcal P\cdot\mathcal P| = 755{,}835 = 1229\cdot1230/2$ for primes $< 10^4$.

**Exact obstruction:** $E^\times$ is pinned to $\Theta(|S|^2)$ by unique factorisation. **KILLED.**

---

## 8. Exact Obstructions (one line each)

- **Bad2 pair form:** birthday bound $X_I^2\delta$ → γ = 3 + 2ε `[T]`.
- **Any state-level Good2:** pigeonhole $X_I/p$ → γ ≥ 2 + ε `[T]`. Reached by max-load `[T*]`.
- **Below γ = 2 + ε:** needs configuration-aware good conditions, which hit S23-2's peeling cost $(L^{C_s})^{2R}$ `[X]`.
- **$K = 20$:** `IndArc/Shape` Schur test plus Cauchy–Schwarz squaring ($A_Q > 2$) `[T]`.
- **B1:** labels are functions of the representation, so $R^2/|\Gamma| \le M_2 \le R^2$ `[T]`.
- **B2:** zero conditional entropy at $a = 1$, so the dispersion is pure diagonal `[T]`.
- **B3:** unique factorisation caps $E^\times \le 6|S|^2$ `[T]`.

---

## 9. Reproduction, Determinism and Hygiene

- **Script:** `scripts/exp_c1_3.py` (author `nap`, 747 lines, pure standard library, SHA-256 `4004e7157ed003ca15dcc54863244b51f2ef630c2dcd90b39b69c7e5d5eca398`).
- **Results:** `results/c1_3_results.json`, SHA-256 **`ca122d659561a0877158e17a188d3f46e956af0fb7294745db62969135b51483`**.
- **Dual run** `py -3 -B -I scripts/exp_c1_3.py`, ×2: `EXIT1=0`, `EXIT2=0`, identical SHA-256, **33 checks, 0 violations**, 55–62 s per run. The final dual run was repeated on the Attempt `out/` copy, and its results are byte-identical to the canonical file.
- **Checks:**
  - A1: 6 S24-3 regression integers; monotonicity in μ (6); max-load within 1% of the floor; $C_0 = 1$ floor > $10^6$; Lemma-B-gap sensitivity (γ unchanged, $C_{\mathrm{tot}} < 10^{10}$).
  - A2: product distinctness (4); pigeonhole on every trial.
  - A2b: pigeonhole; line tail exponent ≤ $k-2$ at $k = 4, 6$; line pairs rarer than random.
  - A3: union-bound tightness.
  - B1: sandwich; locus identity.
  - B2: AP-sieve vs trial division; band primes coprime to $N$; cancellation slope < −0.8; dilation lift ratio > 0.9.
  - B3: energy cap; $|\mathcal P\mathcal P|$ formula.
- **Determinism:** SplitMix64 seeds `0xC13A2` / `0xC13A4` / `0xC13A3`; $\alpha = a/(2^{127}-1)$ with exact-uniform $a$; all event tests are integer comparisons; JSON has sorted keys, UTF-8 without BOM, LF.
- **Source audit:** the 321 `Target2` files, `README.md` and `proof-notes.md` of `zenodo:25208409` were fetched read-only via the GitHub API into the Attempt's `cache_temp/` (auto-reclaimed). Nothing upstream was modified. `kb.py brief` and `kb.py banlist --domain z` were run first; the full `dead_ends.json` / `route_barriers.json` were not read. Dead ends were checked by ID: `DE_Z_POLYLOG_BAD2_TUNING_LT_1E6`, `DE_Z_XU_FIXED_RATIO_POLYLOG_BAND`, `DE-Z-S21-3-01`, DE-Z-01…79.
- **Relation to concurrent C1 jobs:** Theorem B composes with S24-3's Catches A–D and with any `K = 20` Lean patch work, because it touches only the GoodRem / `ind`-row files listed in §3.6.
- **Ultimate-goal honesty:** nothing here breaches $a = 1$. The live result (A3/A4) improves the *cofactor exponent* of the GRH polylog-cofactor theorem over $\mathbb Z$, and of the unconditional $\mathbb F_q[T]$ analogue, from about $7.37\times10^{12}$ to about $3.2$–$4.1\times10^{9}$ (§4 sensitivity). It is `[T*]` until two things are done: Lemma B's mixed-box relation count is written out (q-only boxes and pure $h$-lines are already `[T]`), and the §3.6 diff compiles.

---

## 10. Proposed KB Delta

- **New barrier (proved):** *State-level decoding floor.* Any Good2 depending only on `(pl, r)` with multiplicity $L^{o(1)}$ forces γ ≥ 2 + ε; at $K = 20$, $C_{\mathrm{tot}} \ge 3.20\times10^9$ (and $\ge 6.33\times10^6$ even with $C_0 = 1$).
- **New idea (live, `[T*]`):** *Max-load Good2$_\mu$.* Replace uniqueness in `ind_unique_of_not_bad2` by multiplicity ≤ μ: γ$_\mu$ = 2 + ε + (1+ε)/μ, $C_{\mathrm{tot}}$ = 3,232,605,622 (ε = 0.01, `arcQ` = 2.001; ≤ 4.07e9 under a pessimistic gap loss). The gap is the relation count for mixed $(h,q)$ boxes; q-only sub-boxes and pure $h$-lines are `[T]`.
- **Dead ends:**
  - **(a)** overlap / multiplicative-energy coupling of pair Bad2 events (union bound tight, distinct fraction 0.9967) `[N]`;
  - **(b)** label lifts of `1+1` (sandwich) `[T]`;
  - **(c)** self-decoding / dummy-marked dispersion at $a = 1$ (zero conditional entropy) `[T]`;
  - **(d)** hybrid multiplicative energy rigidity (unique-factorisation cap) `[T]`;
  - **(e)** zero-density / GRH coupling to beat γ = 2 + ε (pigeonhole is distribution-free) `[T]`.
- **Refinement of the existing entry:** `DE_Z_POLYLOG_BAD2_TUNING_LT_1E6` stays valid (tuning *inside* the pair form cannot help). Its "Bad2 cannot beat γ > 3 + 2ε" should be read as "uniqueness-type Bad2".
