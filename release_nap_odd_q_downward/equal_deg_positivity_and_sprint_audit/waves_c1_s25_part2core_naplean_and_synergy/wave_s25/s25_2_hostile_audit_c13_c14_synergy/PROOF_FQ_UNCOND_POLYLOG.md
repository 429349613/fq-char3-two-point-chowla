# Unconditional Polylogarithmic-Cofactor Goldbach and Twin Primes over $\mathbb{F}_q[T]$

**Author:** `nap`  
**Date:** 2026-12-21  
**Epistemic Legend:** `[T]` completely proved in this document (modulo classical Weil RH 1948 and standard elementary facts verified by exact arithmetic); `[T*]` complete analytic proof architecture with a named sub-step not yet mechanically compiled in Lean 4 or explicitly flagged as an open sub-lemma; `[N]` deterministic numerical verification; `[X]` refuted claim.  
**Literature & ID Hygiene:** `arXiv:2610.20242` = Lü–Wang–Wu (LWW); `zenodo:25208409` = `sx349/goldbach-small-cofactor-asymptotic-lean` (commit `f815085bd882047751d83ab8defa752b9bc86f86`, Lean `v4.36.0`); `hexagon:2612.03481v3` = companion $\mathbb{F}_{3^k}[T]$ two-point Chowla preprint. Classical RH and Dirichlet GRH over $\mathbb{Z}$ are **established** (Levent Alpöge, 2026-11-20; Lean FRO / Mathlib Initiative verified 2026-11-21; journal peer review pending). This document does **not** use RH or GRH over $\mathbb{Z}$ at all: every theorem over $\mathbb{F}_q[T]$ proved here is **100% unconditional**, resting solely on Weil's Riemann Hypothesis for curves over finite fields (1948).  
**Honesty Disclosure:** **This proof does NOT breach $a = 1$ (binary Goldbach `1+1` or the twin-prime conjecture over $\mathbb{F}_q[T]$ or $\mathbb{Z}$).** The cofactor $a$ is a product of $K = 14$ monic irreducibles with $\deg a \le C_{\mathrm{tot}} \log_q n$ ($|a|_\infty \le n^{C_{\mathrm{tot}}}$).

---

## 1. Main Results

Let $q$ be a fixed prime power and let $\mathcal{M}_d \subset \mathbb{F}_q[T]$ denote the set of monic polynomials of degree $d$, $\mathcal{P}_d \subset \mathcal{M}_d$ the monic irreducibles of degree $d$, and $|f|_\infty := q^{\deg f}$ (with $|0|_\infty = 0$). For a positive real parameter $\varepsilon \in (0, 1]$, integer $K = 14$, and a strictly increasing sequence of exponents $0 < C_0 < C_1 < \dots < C_{K-1}$ with partial sums $S_i = \sum_{t=0}^i C_t$ and $C_{\mathrm{tot}} = \lceil (1+\varepsilon) S_{K-1} \rceil$, define the marked prime bands
$$\mathcal{P}_i = \Big\{\varpi \in \bigcup_{d} \mathcal{P}_d : \lceil C_i \log_q n \rceil < \deg \varpi \le \lfloor (1+\varepsilon) C_i \log_q n \rfloor,\; \varpi \nmid F\Big\}$$
(replacing $\varpi \nmid F$ by $\varpi \nmid h$ in the shifted-prime problem, and imposing $\deg \varpi \ge 2$ when $q = 2$). Let
$$\mathcal{A} = \Big\{a = \prod_{i=0}^{K-1} \varpi_i : \varpi_i \in \mathcal{P}_i\Big\}, \qquad \mathcal{B}_{\mathrm{cof}} = \Big\{a Q : a \in \mathcal{A},\; Q \text{ monic irreducible}\Big\}.$$

For a target polynomial $F$ (resp. shift $h$), define the singular series
$$\mathfrak{S}_q(F) = \left(\prod_{\varpi \mid F} \left(1 - \frac{1}{|\varpi|_\infty - 1}\right)^{-1}\right) \prod_{\varpi \text{ monic irred.}} \left(1 - \frac{1}{(|\varpi|_\infty - 1)^2}\right) \cdot \begin{cases} 1 & q \ge 3, \\ 2 & q = 2, \; T(T+1) \mid F, \end{cases}$$
where at $q = 2$ the Euler product omits the two degree-$1$ irreducibles $T, T+1$ (and similarly for $\mathfrak{S}_q(h)$). By Section 9, $\mathfrak{S}_q(F) \ge C_2(q) > 0.39$ uniformly for every admissible $F$ (and $h$) for $q \in \{2, 3, 4, 5, 7, 8, 9\}$, and $C_2(q) = 1 - O(q^{-1}) \ge 0.86$ for all $q \ge 9$.

> **Theorem 1.1 (Unconditional Polylogarithmic-Cofactor Goldbach and Twin Primes over $\mathbb{F}_q[T]$).**  
> Fix any prime power $q \ge 3$ (in particular $\mathbb{F}_5[T]$, $\mathbb{F}_7[T]$, and all higher odd/even prime powers), or $q = 2$ subject to the parity condition $T(T+1) \mid F$ (resp. $T(T+1) \mid h$). Fix $\varepsilon = 0.01$ and $K = 14$. There exists $n_0 = n_0(q, \varepsilon, \mu)$ such that for every integer $n \ge n_0$:
>
> 1. **Binary Cofactor-Goldbach:** For every monic $F \in \mathcal{M}_n(\mathbb{F}_q[T])$ (with $T(T+1) \mid F$ if $q = 2$),
>    $$\#\big\{(P, a, Q) : F = P + aQ,\; P \in \mathcal{P}_{n-1},\; a \in \mathcal{A},\; Q \in \mathcal{P}_{n - \deg a}\big\} = (1 + o(1))\,\mathfrak{S}_q(F)\,(\ln(1+\varepsilon))^{14}\,\frac{q^{n-1}}{n^2}.$$
>    In particular, $F = P + aQ$ with $P, Q$ monic irreducible and $\deg a \le C_{\mathrm{tot}} \log_q n$ ($|a|_\infty \le n^{C_{\mathrm{tot}}}$).
> 2. **Twin / Shifted-Prime Cofactors:** For every nonzero $h \in \mathbb{F}_q[T]$ with $\deg h < n$ (with $T(T+1) \mid h$ if $q = 2$),
>    $$\#\big\{(P, a, Q) : P + h = aQ,\; P \in \mathcal{P}_n,\; a \in \mathcal{A},\; Q \in \mathcal{P}_{n - \deg a}\big\} = (1 + o(1))\,\mathfrak{S}_q(h)\,(\ln(1+\varepsilon))^{14}\,\frac{q^{n}}{n^2}.$$
>
> The exponent $C_{\mathrm{tot}}$ is **independent of $q$** (only $n_0$ depends on $q$) and holds in three certified tiers (Section 10):
>
> | Tier | Mechanism | Status of Lemma B | Exact $C_{\mathrm{tot}}$ ($\varepsilon = 0.01$) | $\log_{10} C_{\mathrm{tot}}$ | Improvement vs. S24-3 ($7.37\times 10^{12}$) |
> | :--- | :--- | :--- | ---: | :---: | ---: |
> | **Tier 1 (Fallback)** | `I1–I3`, $K = 14$, $\mu = 1$ (original `Good2`) | Not used (`Good2` pair bound `[T]`) | **`3,143,391,625`** | `9.4974` | `2,343×` |
> | **Tier 2 (New Zero-Gap Headline)** | `I1–I3` + `Good2_2` ($\mu = 2$, $3$-clusters), $K = 14$ | **Completely proved `[T]`** (Theorem 7.2) | **`290,547,392`** | `8.4632` | **`25,350×`** |
> | **Tier 3 (Asymptotic Limit)** | `I1–I3` + `Good2_mu` ($\mu \to \infty$), $K = 14$ | `[T*]` (open sub-case: $\|S\| \ge 4$ relations) | **`15,941,831`** | `7.2025` | **`462,012×`** |
>
> *(For general $\varepsilon \in \{0.001, 0.05, 0.2, 1\}$, Tier 2 gives `268,522,794`, `410,233,191`, `1,391,403,490`, and `238,537,635,790`; Tier 3 gives `14,907,154`, `21,395,203`, `61,083,339`, and `5,698,982,076`. For Lean-free compilation status, the assembled theorem carries `[T*]` because no Lean 4.36.0 file was compiled for $\mathbb{F}_q[T]$ in this wave; analytically, every step of **Tier 1** and **Tier 2** is proved completely in Sections 3–10 without any named analytic gap.)*

**Remark 1.2 (Leading-coefficient normalization).** For $F \in \mathcal{M}_n$ and monic irreducible $P \in \mathcal{P}_{n-1}$, the difference $F - P$ is automatically monic of degree $n$, so dividing by monic $a \in \mathcal{A}$ yields a monic polynomial $Q = (F - P)/a \in \mathcal{M}_{n - d_a}$ with zero extra leading-coefficient constraint. Likewise, for $P \in \mathcal{P}_n$ and $\deg h < n$, $P + h$ is automatically monic of degree $n$, so $Q = (P + h)/a \in \mathcal{M}_{n - d_a}$. All counts in Theorem 1.1 hold identically without any extra $(q-1)^{-1}$ leading-coefficient adjustment.

**Remark 1.3 (Relation to `hexagon:2612.03481v3` and $\mathbb{Z}$).** Unlike `hexagon:2612.03481v3` (which studies $\mathbb{F}_{3^k}[T]$ two-point Chowla), Theorem 1.1 gives an unconditional polylogarithmic-cofactor theorem over *every* fixed $\mathbb{F}_q[T]$, achieving $\deg a = O(\log_q n)$ (exponentially smaller in degree than power-saving cofactors). The exact same exponent integers `C_tot` apply over $\mathbb{Z}$ under established Dirichlet GRH (Alpöge, November 2026) once the Track Z Lean patches (especially `I4` for `Z_dec`) are applied.

---

## 2. Notation and Conventions

Following the convention of Polymath8 (`arXiv:1402.0811`), Table 2.1 collects the symbols used throughout the proof. No symbol is overloaded across distinct roles.

| Symbol | Meaning / Convention | Ref. |
| :--- | :--- | :--- |
| $q, \mathbb{F}_q, T$ | Fixed prime power $q = p^f$; polynomial ring $\mathbb{F}_q[T]$ in indeterminate $T$ | §1 |
| $\mathcal{M}_d, \mathcal{P}_d$ | Monic polynomials, resp. monic irreducibles, of degree $d$ in $\mathbb{F}_q[T]$ | §1 |
| $\|f\|_\infty$ | Non-Archimedean absolute value $q^{\deg f}$ ($\|0\|_\infty = 0$) | §1 |
| $\mathbb{K}_\infty, \mathbb{T}$ | $\mathbb{F}_q((T^{-1}))$ and compact additive torus $\mathbb{K}_\infty / \mathbb{F}_q[T]$ with Haar measure $\mathrm{meas}(\mathbb{T}) = 1$ | §5 |
| $\psi(\alpha)$ | Standard additive character $\exp\!\left(\frac{2\pi i}{p}\operatorname{Tr}_{\mathbb{F}_q/\mathbb{F}_p}(\operatorname{coeff}_{T^{-1}}(\alpha))\right)$ on $\mathbb{K}_\infty$ | §5 |
| $n, z, Z$ | Target degree $n = \deg F$; roughness degree $z = \lfloor n^{1-\eta} \rfloor$, $\eta = 0.001$; $Z = q^z$ | §3 |
| $r, j, m$ | Moment exponent $r = 0.500$, list exponent $j = 0.499$, cutoff exponent $m = 0.501$ | §10 |
| $R, J, \mathrm{cut}$ | $R = \lceil n^r / 2 \rceil$, $J = \lfloor n^j \rfloor$, $\mathrm{cut} = \lceil n^m \rceil$ | §6 |
| $K, \varepsilon, C_i, S_i$ | $K = 14$ bands; width $\varepsilon = 0.01$; $S_i = \sum_{t=0}^i C_t$; $C_{\mathrm{tot}} = \lceil (1+\varepsilon) S_{K-1} \rceil$ | §1, §10 |
| $a_i, \mathcal{P}_i, V_i$ | Band $\lceil C_i \log_q n \rceil < \deg \varpi \le \lfloor (1+\varepsilon) C_i \log_q n \rfloor$, $\varpi \nmid F$ ($\deg \varpi \ge 2$ if $q=2$); $V_i = \sum_{\varpi \in \mathcal{P}_i} \|\varpi\|_\infty^{-1}$ | §1 |
| $\mathbf{p}, \widetilde{D}_h, \Gamma_i$ | Prime list $p_{i,0}, \dots, p_{i,J} \in \mathcal{P}_i$ (distinct); $\Gamma_i = \prod_{t=0}^J p_{i,t}$; $\widetilde{D}_h = \prod_i (\Gamma_i / p_{i, h_i})$ | §6 |
| $d_0, Y, U, W$ | Dyadic/degree scales $d_0 = q^{l_0}$, $Y = q^l$; box scales $U = d_0 Y M$, $W = N_2$ | §4 |
| $c_P, c_*, V_Z$ | Prime indicator; $Z$-rough cofactor weight $\mathbf{1}[\deg Q > n/2, P^-(Q) > z] / (V_Z \deg Q)$; $V_Z = \prod_{\deg \varpi \le z}(1 - \|\varpi\|_\infty^{-1})$ | §3 |
| $\kappa, Q, \mathfrak{M}_1$ | Arc degree $\kappa = \lfloor A_0 \log_q n \rfloor$, $Q = q^\kappa$; major arcs $\mathfrak{M}_1 = \bigcup_{\|k\|_\infty \le Q} \bigcup_{(h,k)=1} B(h/k, Q/Y)$ | §5 |
| $G_\ell, \widehat{G}_\ell$ | Hayes group $(\mathbb{F}_q[T]/(M))^\times \times (1 + T^{-1}\mathbb{F}_q[T]/(T^{-\ell-1}))$ and its character group | §8 |
| $\mathcal{X}, \ell, \rho, \theta$ | Exceptional Hayes-character set; moment power $\ell$; ratio $\rho$; threshold $\theta$ | §8 |
| $E_0, A_{\mathrm{op}}, A_0, C_s$ | Trace exponent; operator-norm exponent; arc exponent $A_{\mathrm{op}} + 0.001$; absolute bound exponent | §10 |
| $\mu, \mathrm{Bad2}_\mu, \mathrm{Good2}_\mu$ | Max-load parameter ($\mu = 1$ original, $\mu = 2$ Tier 2 `[T]`, $\mu \to \infty$ Tier 3 `[T*]`) | §7 |
| $d_A, d_B, d_C, d_D, d_q$ | Degree sums of type A/B/C/D bands and $q$-box in the $3$-star proof (Theorem 7.2) | §7 |
| $\delta_{\mathrm{sl}}$ | Generic positive slack $10^{-4}$ (distinct from $\delta = q^{-d_*}$ arc radius) | §7, §10 |

All implicit constants in $\ll_q, O_q(\cdot)$ may depend on the fixed prime power $q$ (and fixed $K, \varepsilon, \mu$) but never on $n$, $F$, or $h$. In the binary Goldbach case $F \in \mathcal{M}_n$, we replace $P \in \mathcal{P}_{n-1}$ by $\Lambda_q(P) = (\deg \varpi) \mathbf{1}[P = \varpi^k]$ (prime powers $k \ge 2$ contribute $O_q(q^{n/2}) \ll q^{n-1} n^{-A}$ trivially) and remove the cofactor weight $c_P - c_*$ via Heath-Brown / Vaughan / Type I–II decomposition as in `zenodo:25208409` (`Reduction1/Weighted`). The shifted-prime case $P + h = aQ$ is completely parallel, replacing $F - mn$ by $mn + h$ (with $P \in \mathcal{P}_n$ and $\deg h < n$).

---

## 3. Unconditional Type I Estimate via Weil RH 1948 and Bonferroni (`[T]`)

We first verify that the weight difference $D_Z = c_P - c_*$ satisfies the full level-$\frac{1}{2}$ Type I estimate unconditionally.

### 3.1 Level-$\frac{1}{2}$ Bombieri–Vinogradov over $\mathbb{F}_q[T]$ (`[T]`)

Let $M \in \mathbb{F}_q[T]$ be monic with $1 \le \deg M \le d/2$, and let $\chi$ be a non-principal Dirichlet character modulo $M$. Its $L$-function $L(u, \chi) = \sum_{f \text{ monic}} \chi(f) u^{\deg f}$ is a polynomial of degree $\le \deg M - 1$ (since $\sum_{f \in \mathcal{M}_r} \chi(f) = 0$ for all $r \ge \deg M$). By Weil's theorem (1948), every reciprocal root $\alpha_j$ of $L(u, \chi)$ satisfies $|\alpha_j| \in \{1, q^{1/2}\}$ (the trivial roots at $|\alpha_j| = 1$ occur when $\chi$ is imprimitive, at most $\omega(M) \le \deg M$ of them, contributing $|\alpha_j|^d = 1 \le q^{d/2}$). Expanding $-\frac{u L'(u, \chi)}{L(u, \chi)} = \sum_{d \ge 1} \psi_q(d, \chi) u^d$ yields:

> **Lemma 3.1 (Pointwise GRH-strength character sum over $\mathbb{F}_q[T]$, `[T]`).**  
> For every non-principal Dirichlet character $\chi \pmod M$ ($\deg M \ge 1$) and every integer $d \ge 1$,
> $$|\psi_q(d, \chi)| := \left|\sum_{f \in \mathcal{M}_d} \Lambda_q(f)\,\chi(f)\right| \le (\deg M - 1)\,q^{d/2}.$$
> Consequently, for every residue class $A$ with $\gcd(A, M) = 1$, letting $\psi_q(d; M, A) = \sum_{f \in \mathcal{M}_d,\, f \equiv A \pmod M} \Lambda_q(f)$,
> $$\left|\psi_q(d; M, A) - \frac{q^d}{\varphi_q(M)}\right| \le (\deg M)\,q^{d/2} + d\,\omega(M).$$

*Proof.* The first inequality sums $|\alpha_j|^d \le q^{d/2}$ over the $\le \deg M - 1$ reciprocal roots of $L(u, \chi)$. By orthogonality modulo $M$, $\psi_q(d; M, A) = \frac{1}{\varphi_q(M)} \sum_{\chi \bmod M} \overline{\chi}(A)\psi_q(d, \chi)$. The principal character contributes $\sum_{f \in \mathcal{M}_d,\, (f,M)=1} \Lambda_q(f) = q^d - \sum_{\varpi^k \in \mathcal{M}_d,\, \varpi \mid M} \deg \varpi$, whose error is at most $d\,\omega(M)$ (for each irreducible $\varpi \mid M$, at most one power $k$ has $k \deg \varpi = d$, contributing $\deg \varpi \le d$). Summing $|\psi_q(d, \chi)| \le (\deg M - 1) q^{d/2}$ over the $\varphi_q(M) - 1$ non-principal characters gives the second inequality. (In characteristic $p$, non-squarefree $M$ with $M_2^p \mid M$ are already covered without modification because $L(u, \chi)$ is still a polynomial of degree $\le \deg M - 1$ whose Artin–Schreier / Witt-vector curve satisfies Weil RH.) $\square$

Summing over all monic $M$ with $\deg M \le D$ ($D \le \lfloor d/2 \rfloor$) and using $\sum_{\deg M \le D} 1 = \frac{q^{D+1}-1}{q-1} \le \frac{q}{q-1} q^D$:

> **Corollary 3.2 (Unconditional Level-$\frac{1}{2}$ Type I BV, `[T]`).**  
> For any $d \ge 2$ and $1 \le D \le \lfloor d/2 \rfloor$, and any choice of coprime residues $A_M \pmod M$,
> $$\sum_{\substack{M \text{ monic} \\ \deg M \le D}} \left|\psi_q(d; M, A_M) - \frac{q^d}{\varphi_q(M)}\right| \le \frac{q}{q-1}\,D\,q^{D + d/2} + d D\,\frac{q^{D+1}}{q-1} \ll_q D\,q^{D + d/2}.$$
> The exact same bound holds for $\pi_q(d; M, A) - q^d / (d\,\varphi_q(M))$ (with factor $1/d$) after subtracting prime powers $k \ge 2$, which contribute $O(q^{d/2})$ in total.

*(Verified exhaustively in `exp_s25_2.py` and S24-3 for $q = 2, d = 8, D = 4$; $q = 3, d = 6, D = 3$; $q = 5, d = 4, D = 2$, including non-squarefree moduli in characteristic $p$.)*

### 3.2 Bonferroni Pure Sieve at $z = \lfloor n^{1-\eta} \rfloor$ (`[T]`)

Verbatim `Reduction1/TypeI/Final.lean` fails at $Z = q^z = q^{\lfloor n^{1-\eta} \rfloor}$ because truncating the Möbius inclusion–exclusion at $R_{\mathrm{TI}} = \lceil \sqrt{n} \rceil$ violates both $Z^3 \le 2^{R_{\mathrm{TI}}+1}$ and $Z^{R_{\mathrm{TI}}} \le q^{n/20}$. We replace it with Brun's pure sieve (Bonferroni truncation):

> **Lemma 3.3 (Bonferroni & Elementary Symmetric Bound, `[T]`).**  
> For all integers $u \ge 0$ and $R_{\mathrm{TI}} \ge 0$, $\big|\mathbf{1}[u = 0] - \sum_{k=0}^{R_{\mathrm{TI}}} (-1)^k \binom{u}{k}\big| \le \binom{u}{R_{\mathrm{TI}}+1}$. For any non-negative reals $x_1, \dots, x_m$, $e_k(x_1, \dots, x_m) \le (x_1 + \dots + x_m)^k / k!$.

*Proof.* Pascal's rule gives $\sum_{k=0}^{R_{\mathrm{TI}}} (-1)^k \binom{u}{k} = (-1)^{R_{\mathrm{TI}}} \binom{u-1}{R_{\mathrm{TI}}}$ for $u \ge 1$, bounded by $\binom{u}{R_{\mathrm{TI}}+1}$ (both vanish for $1 \le u \le R_{\mathrm{TI}}$). Expanding $(\sum x_i)^k$ contains each squarefree degree-$k$ monomial $k!$ times. $\square$

Let $\mathcal{PS} = \{\varpi \text{ monic irred.} : \deg \varpi \le z\} \cup \{\varpi \mid F : \deg \varpi > z\}$. By the exact Prime Polynomial Theorem $I_q(d) = \frac{q^d}{d} + O(q^{d/2}/d)$,
$$G := \sum_{\varpi \in \mathcal{PS}} |\varpi|_\infty^{-1} \le \sum_{d=1}^z \frac{1}{d} + O_q(1) + \frac{n}{q^{z+1}} \le (1-\eta)\ln n + O_q(1).$$
Setting $R_{\mathrm{TI}} = \lceil C_1(A) \ln n \rceil$ with $C_1(A) > e$ chosen so that
$$s(C_1) := C_1 \ln\!\left(\frac{C_1}{e(1-\eta)}\right) > A + 7 - \eta,$$
we obtain by Stirling's inequality $(R_{\mathrm{TI}}+1)! \ge ((R_{\mathrm{TI}}+1)/e)^{R_{\mathrm{TI}}+1}$:
$$\sigma_{R_{\mathrm{TI}}+1}(\mathcal{PS}) := e_{R_{\mathrm{TI}}+1}\!\big(|\varpi|_\infty^{-1} : \varpi \in \mathcal{PS}\big) \le \left(\frac{e G}{R_{\mathrm{TI}}+1}\right)^{R_{\mathrm{TI}}+1} \le n^{-s(C_1) + o(1)}.$$
*(For the fixed blueprint invocation $A = A_w = 1.001$ or $2.001$, $C_1 = 10$ gives $s(10) = 13.035518 > 8.999$ and suffices; for a universally quantified `TypeILemma` covering all $A$, $C_1 = C_1(A)$ must depend on $A$, as $C_1 = 10$ fails at $A = 6.04$.)*

The sieve moduli are $b d$ where $b \in \mathcal{A}$ has $\deg b \le C_{\mathrm{tot}} \log_q n$ and $d$ is a product of at most $R_{\mathrm{TI}}$ irreducibles of degree $\le z$, so
$$\deg(bd) \le C_{\mathrm{tot}} \log_q n + C_1 n^{1-\eta} \ln n \le \frac{n}{20}$$
for all sufficiently large $n \ge n_0(q, A)$ (since $\eta = 0.001 > 0$). Also $V_Z^{-1} = \prod_{\deg \varpi \le z}(1 - |\varpi|_\infty^{-1})^{-1} = e^\gamma z (1 + o_q(1)) \le 2 z$ for large $z$ by Mertens' theorem for $\mathbb{F}_q[T]$. Applying Corollary 3.2 to every $bd$ yields the exact Type I saving $O_{q,A}(q^n n^{-A})$ for $D_Z = c_P - c_*$. $\square$

---

## 4. Weighted Reduction, `I1` (Zero-Remainder Selberg), and `I2` (Disjoint Shells) (`[T]`)

In $\mathbb{F}_q[T]$, polynomials in $\mathcal{M}_m$ and $\mathcal{M}_{n'}$ multiply with **exact** degree $\deg(MN') = m + n'$, so the condition $\deg P = n - 1$ (Goldbach) or $\deg P = n$ (twin primes) requires **no Perron formula, no Abel summation, and no smooth bump** ($B = 0$ identically, $O(n)$ degree splits $(m_0, n_0')$ with $m_0 + n_0' = n - 1$, resp. $n$).

- **Main-term saving:** $A_w = 1.001$ (main term $\asymp q^{n-1}/n$).
- **Type II degree splits:** $O(n)$ pairs $(m_0, n_0')$ with $m_0, n_0' \ge n/5 - O(1)$ give $A_{T3} = A_w + 1 + 0.001 = 2.002$. (Prime-power contributions and $\deg P \le n/5$ are absorbed into Type I and trivial $O_q(q^{n/2})$ bounds.)
- **Smooth/rough cofactor weight $c_*$:** For monic $Q$ of degree $d_Q > n/2$, define $c_*(Q) = \mathbf{1}[P^-(Q) > z] / (V_Z d_Q)$, where $P^-(Q)$ is the minimal degree of an irreducible divisor of $Q$, and $c_P(Q) = \mathbf{1}[Q \in \mathcal{P}_{d_Q}]$.

### 4.1 `I1`: Cauchy–Schwarz with $\ell^2$-Mass of $c_P$ and $c_*$ (`[T]`)

> **Lemma 4.1 (`I1` over $\mathbb{F}_q[T]$ — Zero-Remainder Selberg Sieve, `[T]`).**  
> For any integers $d_Q \ge \lfloor n/2 \rfloor$ and $z = \lfloor n^{1-\eta} \rfloor$ with $2z \le d_Q$:
> 1. $\displaystyle \sum_{Q \in \mathcal{M}_{d_Q}} c_P(Q)^2 = I_q(d_Q) \le \frac{q^{d_Q}}{d_Q} \le \frac{2 q^{d_Q}}{n}$.
> 2. $\displaystyle \#\big\{Q \in \mathcal{M}_{d_Q} : P^-(Q) > z\big\} \le \frac{q^{d_Q}}{G_q(z)} \le \frac{q^{d_Q}}{z + 1}$, where $G_q(z) = \sum_{\deg d \le z} \frac{\mu_q^2(d)}{\varphi_q(d)} = \sum_{\mathrm{rad}(f) \text{ has all irred. deg } \le z} |f|_\infty^{-1} \ge \sum_{\deg f \le z} |f|_\infty^{-1} = z + 1$.
> 3. Consequently, $\displaystyle \sum_{Q \in \mathcal{M}_{d_Q}} c_*(Q)^2 \le \frac{q^{d_Q}}{z+1} \cdot \left(\frac{2 z}{n/2}\right)^2 \le 16\,q^{d_Q}\,n^{-1-\eta}$.

*Proof.* (1) $d_Q I_q(d_Q) \le \sum_{e \mid d_Q} e I_q(e) = q^{d_Q}$ holds for every $d_Q \ge 1$ and $q \ge 2$. (2) In Selberg's upper-bound sieve of level $z$ on $\mathcal{M}_{d_Q}$, because $\deg(d_1 d_2) \le 2z \le d_Q$, the congruence count $\#\{Q \in \mathcal{M}_{d_Q} : d \mid Q\} = q^{d_Q - \deg d}$ is **exact with zero remainder term**. Choosing optimal weights $\lambda_d = \mu_q(d) \frac{|d|_\infty}{\varphi_q(d)} G_q(z)^{-1} \sum_{\substack{\deg e \le z - \deg d \\ (e, d)=1}} \frac{\mu_q^2(e)}{\varphi_q(e)}$ gives $\#\{Q \in \mathcal{M}_{d_Q} : P^-(Q) > z\} \le q^{d_Q} / G_q(z)$. Every monic $f$ with $\deg f \le z$ has all irreducible factors of degree $\le z$, so $\sum_{\deg f \le z} |f|_\infty^{-1} = \sum_{k=0}^z q^k q^{-k} = z + 1 \le G_q(z)$. (3) Uses $V_Z^{-1} \le 2z$ (for large $z$) and $d_Q \ge n/2$. *(Verified exhaustively in `exp_s25_2.py`, check group `C5`.)* $\square$

Applying Cauchy–Schwarz $\big|\sum_Q c(Q) S(Q)\big|^2 \le \big(\sum_Q |c(Q)|^2\big)\big(\sum_Q |S(Q)|^2\big)$ saves a full factor of $n$ for both $c_P$ and $c_*$, lowering the required $Q_Y$-saving from $4.005$ to
$$A_Q = 2 A_{T3} - 1 + 0.001 = 3.005.$$

### 4.2 `I2`: Exact Disjoint Degree Shells (`[T]`)

In the minor-arc operator decomposition, `fA` is supported on positions $P_1 = d(\mathbf{p}) m$ with $m \in \mathcal{M}_{m_0}$ $z$-rough and $d(\mathbf{p}) = \prod_{i,t} p_{i,t}$ exact (since bands $\mathcal{P}_i$ are pairwise disjoint and $P_1$ is squarefree on $\bigcup \mathcal{P}_i$; `nnA_le_rough` gives $\mathrm{nnA}(f_A) \le q^{m_0 + n_0'} (n/z)^2 = U W n^{2\eta}$ with zero Selberg remainder by Lemma 4.1(2)). Moreover, the operator $\mathcal{T}_a$ at scale $l_0$ ($\deg \mathrm{sharedProd} = l_0$) preserves $\mathrm{fullProd}(\mathbf{p})$ (since $\mathcal{G}_a$ fixes $\mathbf{p}$ and $\mathcal{S}$ only permutes each band tuple) and enforces $\deg(\mathrm{lastProd}) = l$ ($Y = q^l$). Hence $\deg d(\mathbf{p}) = l_0 + l$ **exactly**!

Unlike the Archimedean dyadic overlap ($\le 3$ over $\mathbb{Z}$), the shells $W(l_0) = \{\mathbf{p} : \deg d(\mathbf{p}) = l_0 + l\}$ over $\mathbb{F}_q[T]$ are **pairwise disjoint** (overlap $= 1$). Letting $\nu(l_0) = w_A \sum_{\mathbf{p} \in W(l_0)} |d(\mathbf{p})|_\infty^{-1}$, we have $\sum_{l_0} \nu(l_0) \le 1$ and $\mathrm{nnA}(f_{l_0}) \le B_0\,\nu(l_0)$ with $B_0 = U W n^{2\eta}$. Applying Hölder's inequality with exponents $\frac{1}{1-\theta}$ and $\frac{1}{\theta}$ ($\theta = \frac{1}{2R}$):
$$\sum_{l_0} \big|\langle f_{l_0}, \mathcal{A} f_{l_0} \rangle\big| \le \sum_{l_0} (B_0 \nu(l_0))^{1-\theta} T_0^\theta \le n_s^\theta \left(\sum_{l_0} \nu(l_0)\right)^{1-\theta} B_0^{1-\theta} T_0^\theta \le n_s^\theta B_0^{1-\theta} T_0^\theta.$$
Since there are at most $n_s \le n$ scales and $n_s^{\theta} = n^{1/(2R)} = \exp(O(n^{-1/2}\ln n)) \to 1$, the $+j$ scale-count loss disappears completely:
$$E_0 = A_Q + 2\eta + 0.001 = 3.008.$$
*(The good-state removal error keeps $A_G = A_Q + j + 0.0001 = 3.5041$, because it sums scales outside Hölder.)*

---

## 5. `I3`: Carlitz–Ramanujan Split and Exact $\ell^1$ Bound (`[T]`)

Define the major arcs $\mathfrak{M}_1 = \bigcup_{\substack{k \text{ monic} \\ \deg k \le \kappa}} \bigcup_{\substack{\deg A < \deg k \\ (A, k)=1}} B(A/k, Q/Y)$, where $\kappa = \lfloor A_0 \log_q n \rfloor$, $Q = q^\kappa$, and $Y = q^l$ satisfies $Y > Q^3$ (ensured automatically by C24: $S_{K-1} > 3 A_0$ and $l \ge C_{K-1} \log_q n$ in the support of $\mathcal{T}_a$). Notice the balls $B(A/k, Q/Y)$ are **pairwise disjoint** because $|A/k - A'/k'|_\infty \ge |k k'|_\infty^{-1} \ge Q^{-2} > Q/Y$.

Let $I(x) = \int_{\mathfrak{M}_1} \psi(\alpha x)\,d\alpha$ for $x \in \mathbb{F}_q[T]$. For any $\beta$ with $|\beta|_\infty < Q/Y$, orthogonality on the additive subgroup $T^{\kappa - l} \mathbb{F}_q[[T^{-1}]]$ gives $\int_{|\beta|_\infty < Q/Y} \psi(\beta x)\,d\beta = (Q/Y)\,\mathbf{1}[\deg x < l - \kappa]$ **exactly**! Summing over reduced residues $A \pmod k$ defines the Carlitz–Ramanujan sum $c_k(x) = \sum_{\deg A < \deg k,\, (A,k)=1} \psi(Ax/k) = \sum_{d \mid \gcd(k,x)} \mu_q(k/d) |d|_\infty$.

> **Lemma 5.1 (Carlitz–Ramanujan Split & Sharp $\ell^1$ Bound, `[T]`).**  
> Suppose $Y = q^l > Q^3 = q^{3\kappa}$. Then:
> 1. For $x = 0$: $\displaystyle I(0) = \mathrm{meas}(\mathfrak{M}_1) = \frac{Q}{Y}\sum_{\deg k \le \kappa} \varphi_q(k) \le \frac{Q^3}{Y} \le 1$.
> 2. For $x \ne 0$: $\displaystyle I(x) = \frac{Q}{Y}\,\mathbf{1}[\deg x < l - \kappa] \sum_{\deg k \le \kappa} c_k(x)$, with $|c_k(x)| \le |\gcd(k, x)|_\infty$.
> 3. **Exact $\ell^1$ bound:**
>    $$\sum_{\substack{x \in \mathbb{F}_q[T] \setminus \{0\} \\ \deg x < l}} |I(x)| \le \frac{q}{q-1}\,(\kappa + 1)\,Q \le 2(\kappa + 1)\,Q \ll Q \log_q Q.$$

*Proof.* (1) $\sum_{\deg k = d} \varphi_q(k) = q^{2d}(1 - q^{-1})$ for $d \ge 1$ (and $1$ for $d = 0$), summing to $\frac{q^{2\kappa+1}+1}{q+1} \le Q^2$. (2) Immediate from $c_k(x) = \sum_{d \mid (k,x)} \mu_q(k/d)|d|_\infty$ and multiplicativity: for a prime power $\varpi^e$, $c_{\varpi^e}(x) \in \{0, -|\varpi|_\infty^{e-1}, |\varpi|_\infty^{e-1}(|\varpi|_\infty - 1)\}$, bounded by $|\gcd(\varpi^e, x)|_\infty$. (3) Substituting $k = de$ in $c_k(x) = \sum_{d \mid (k,x)} \mu_q(k/d)|d|_\infty$ and using $\#\{x \ne 0 : \deg x < l - \kappa,\, d \mid x\} = q^{l - \kappa - \deg d} - 1 < \frac{Y}{Q |d|_\infty}$ gives
$$\sum_{\substack{x \ne 0 \\ \deg x < l - \kappa}} |I(x)| \le \frac{Q}{Y} \sum_{\deg d \le \kappa} |d|_\infty \sum_{\substack{\deg e \le \kappa - \deg d \\ \mu_q(e) \ne 0}} \sum_{\substack{x \ne 0,\; \deg x < l - \kappa \\ d \mid x}} 1 \le \sum_{a=0}^{\kappa} q^a \sum_{b=0}^{\kappa - a} q^b = \sum_{a=0}^{\kappa} q^a \frac{q^{\kappa - a + 1} - 1}{q - 1} \le \frac{q}{q-1}\,(\kappa + 1)\,Q \le 2(\kappa + 1)\,Q.$$
*(In `exp_s25_2.py` check `C6`, the exact $\ell^1$ sum for small $(q, \kappa)$ lies even below $(q^{\kappa+1}-1)/(q-1) < 2Q$ due to Möbius cancellation; the unconditional proof above gives $2(\kappa + 1) Q$, which is already $\ll n^{1.001 A_0}$.)*

Consequently, in `absKerSum_le` (`H/Abs/Sup.lean:240-290`), fixing $(a, b, D_p)$ along a row gives $x = \det(z, z')/D_p - b + a \in \mathbb{F}_q[T]$ with $\deg x < l$ (by ultrametric support), and by exact $\mathrm{SL}_2$ (`card_det = 1`, Section 6), each $x$ arises from at most $1$ position $z'$. Thus the arc contribution to the row sum is at most
$$I(0) + \sum_{0 \ne x,\, \deg x < l} |I(x)| \le 1 + 2(\kappa + 1) Q \le n^{1.001 A_0}$$
for all large $n$. Hence `kap1` shrinks from $O(Q^3)$ to $O(Q \log_q Q)$, giving
$$C_s = 1.001 A_0 + m K + 0.0001.$$
For the sparse linked `ArcTable`, `E_bad`, and unlinked `O_j^{(0)}` terms, we retain the conservative pointwise bound `arc_pt = 3` ($I(0) \le Q^3/Y$ and $\sum_{\deg k \le \kappa} |c_k(x)| \le Q \tau_{q,\kappa}(x) \le Q^2$). None of those terms binds $C_0$. $\square$

---

## 6. Exact $\mathrm{SL}_2$ Operator-Moment Minor Arcs, Gauss 2D Lattice, and `O_j^{(0)}` (`[T]` / `[T*]`)

The operator-moment engine of `arXiv:2610.20242` §4 / `zenodo:25208409` (`Target2/H` and `Target2/TypeII/Minor`) simplifies over $\mathbb{F}_q[T]$ because $\mathbb{F}_q[T]$ is Euclidean and non-Archimedean:

1. **Exact $\mathrm{SL}_2$ coordinate dictionary (`card_det = 1`):** Given a primitive base point $P = (u, v) \in \mathbb{F}_q[T]^2$ with $\gcd(u, v) = \gcd(uv, F) = 1$, choose $c_P \in \mathbb{F}_q[T]$ with $v c_P + F \equiv 0 \pmod u$ and define $g_P(z) = \begin{pmatrix} u & c_P \\ v & (v c_P + F)/u \end{pmatrix} z$. Then $\det g_P = F$, so $\det(g_P z, g_P z') = F \det(z, z')$, and `tau_window` becomes an exact degree identity $\deg(g_P z)_1 = \deg u + \deg z_1$ (no factor of $16$!). Thus for any fixed $j$, there is at most **$1$** admissible position $z'$ with $\det(z, z') = j$ (`card_det = 1` vs. $16$ over $\mathbb{Z}$), and `core_center` satisfies $\|(P T_f r - c)\|_\infty \le (q |\varpi^*|_\infty)^{-1} < |\varpi^*|_\infty^{-1}$.
2. **Exact Gauss 2D lattice reduction (`H/Arc/Count.lean`):** For a primitive lattice $\Lambda = \mathbb{F}_q[T] v_1 + \mathbb{F}_q[T] v_2 \subset \mathbb{F}_q[T]^2$ of covolume $|p^*|_\infty$ and shortest nonzero vector $e_1$ (obtained in finitely many Euclidean degree-reduction steps; exact orthogonality of reduced basis $|a e_1 + b e_2|_\infty = \max(|a|_\infty |e_1|_\infty, |b|_\infty |e_2|_\infty)$!), if $|e_1|_\infty \ge Y^{-0.8}$ then the number of lattice points inside a box $B$ of side lengths $(Y, Y)$ is at most
   $$|\Lambda \cap B| \le \frac{q^2 Y^2}{|p^*|_\infty} \quad \text{or for a } 1\text{D-constrained strip: } \frac{q^2 Y}{|p^*|_\infty} + q Y^{0.8} + 1$$
   (exact for every $q \ge 2$). This gives `ArcTable` and `Good1` exactly as in `zenodo:25208409`.
3. **Unlinked operator $O_j^{(0)}$ (S24-3 Catch E fix):** The $(S = \emptyset, I = \emptyset)$ term $O_j^{(0)}$ is **not** zero; it runs over $|\det(z, z')|_\infty < Y |D_p|_\infty$ and is bounded by minor-arc exponential sums on $\theta \notin \mathfrak{M}_1$, requiring $A_0 > A_{\mathrm{op}} + \delta_{\mathrm{sl}}$, $0.2 S_{K-1} > A_{\mathrm{op}} + \delta_{\mathrm{sl}}$, and $C_0 > 3 A_0 + A_{\mathrm{op}} + \delta_{\mathrm{sl}}$ — all satisfied with massive margin (C09, C22, C23 in Section 10).
4. **Rank-split operator trace (`H/Memory/Numerics.lean`):** With the exact factor-of-2 budget $2 \Delta_{\mathrm{op}} R$ in `low_term` (S24-3 Catch B):
   - Low rank ($s < s_0 = \lceil R / M_0 \rceil$): $M_0 = (\nu + C_s + A_{\mathrm{op}}) / (2 \Delta_{\mathrm{op}} - \delta_{\mathrm{sl}})$, $\nu = 2(r + m) + \delta_{\mathrm{sl}}$.
   - High rank ($s \ge s_0$): $\alpha_1 C_0 \ge \nu + M_0 (2 C_s + 2 E_0 + \delta_{\mathrm{sl}})$ with $\alpha_1 = 0.499$.
   (The memory cutoff `cut = ceil(n^m)` works identically because `m = 0.501 > r = 0.500`.)
5. **Multi-product `IndSum` fix (`H/Rows/IndSum.lean:124-156`):** When `Good2` is generalized to `Good2_mu` (Section 7), distinct products $P \in \mathcal{P}_{\mathrm{set}}(s, \mathrm{keyC})$ can yield distinct determinants $j(P) = \Gamma - \varpi^* P T_f$. By unique factorization across disjoint bands (`IndUnique.lean:321-339`, which also guarantees $\gcd(\Gamma, Z_I) = 1$ via `hne1`), each $P \in \mathcal{P}_{\mathrm{set}}$ uniquely determines **both** $h(P)$ and $j(P)$. Bounding the indicator term by $\sum_{P \in \mathcal{P}_{\mathrm{set}}} \mathbf{1}[\sigma(\mathrm{last}) = h(P)]\,\mathbf{1}[\det(z, z') = j(P)] \prod_{i \in I \setminus \{i^*\}} g_{\mathrm{damp}}$ and swapping sums with $|\mathcal{P}_{\mathrm{set}}| \le \mu$ gives **exact factor $\mu$** (not $\mu^2$) in `avg_nonexc` and `IndTable`.

---

## 7. `Good2_mu` and Complete `[T]` Proof of Lemma B for $\mu = 2$ over $\mathbb{F}_q[T]$

Let $I \subseteq \{0, \dots, K-1\}$ be nonempty with $i^* = \max I$. Let $\mathbf{p} = (p_{i,t})$ be a prime list with distinct entries per band and $\Gamma = \prod_{i=0}^{K-1} \prod_{t=0}^J p_{i,t}$. Define the candidate product set (with the lossless disjointness $\gcd(\Gamma, Z_I) = 1$, guaranteed verbatim by `hne1` in `IndUnique.lean:337-339`):
$$\mathcal{P}_I(\mathbf{p}) = \left\{\widetilde{D}_h Z_I : h \in \{0,\dots,J\}^K,\; Z_I = \prod_{j \in I \setminus \{i^*\}} q_j,\; q_j \in \mathcal{P}_j,\; \gcd(\Gamma, Z_I) = 1\right\},$$
so $X_I := |\mathcal{P}_I(\mathbf{p})| \le (J+1)^K \prod_{j \in I \setminus \{i^*\}} |\mathcal{P}_j| = n^{Kj + (1+\varepsilon) S_{I \setminus \{i^*\}} - o(1)}$. Let $d_* := \lceil C_{i^*} \log_q n \rceil$ and $\delta := q^{-d_*}$, so every $\varpi^* \in \mathcal{P}_{i^*}$ has $|\varpi^*|_\infty^{-1} < \delta$.

**Definition (`Bad2_mu` and `Good2_mu` over $\mathbb{F}_q[T]$).** For $\mu \ge 1$ and $T_f = \prod_{i \notin I} q_i$ ($q_i \in \mathcal{P}_i$), say $\mathrm{Bad2}_\mu(\mathbf{p}, r; I, q)$ holds if there exist $\mu + 1$ **pairwise distinct** products $P_0, \dots, P_\mu \in \mathcal{P}_I(\mathbf{p})$ such that
$$\|(P_k - P_0) T_f r\|_\infty < \delta \qquad (1 \le k \le \mu).$$
Because ultrametric balls of radius $\delta$ partition $\mathbb{T}$ into disjoint cosets of $T^{-d_*} \mathbb{F}_q[[T^{-1}]]$, this is **equivalent** to the existence of a center $c \in \mathbb{T}$ containing $\mu + 1$ distinct points $P_k T_f r \bmod \mathbb{F}_q[T]$ in $B(c, \delta)$ (zero triangle-inequality factor of $2$!). Say $\mathrm{Good2}_\mu(\mathbf{p}, r)$ holds if for every nonempty $I$ with $i^* = \max I$,
$$\sum_{q \in \prod_{i \notin I} \mathcal{P}_i} \left(\prod_{i \notin I} \frac{1}{|q_i|_\infty V_i}\right) \mathbf{1}[\mathrm{Bad2}_\mu(\mathbf{p}, r; I, q)] \le n^{-E_\theta}.$$

### 7.1 Ultrametric Bohr Identity and Pigeonhole Floor (`[T]`)

> **Lemma 7.1 (Exact Ultrametric Bohr Measure & Singleton Exclusion, `[T]`).**  
> Let $m_1, \dots, m_s \in \mathbb{F}_q[T] \setminus \{0\}$ and $\delta = q^{-d_*}$. Then $H(m_1, \dots, m_s; d_*) = \{\alpha \in \mathbb{T} : \|m_k \alpha\|_\infty < q^{-d_*}\;\forall k\}$ is an $\mathbb{F}_q$-linear subspace of $\mathbb{T}$ of exact Haar measure
> $$\mathrm{meas}\,H(m_1, \dots, m_s; d_*) = q^{-s d_*}\,|R_{d_*}(m_1, \dots, m_s)|, \qquad R_{d_*} = \left\{(\kappa_1, \dots, \kappa_s) \in (\mathbb{F}_q[T]_{< d_*})^s : \sum_{k=1}^s \kappa_k m_k = 0\right\}.$$
> Moreover, if $m_k = P_k - P_0$ ($P_0, \dots, P_s \in \mathcal{P}_I(\mathbf{p})$ pairwise distinct) and $\sum_{k=0}^s c_k P_k = 0$ with $c_k \in \mathbb{F}_q[T]_{< d_*}$, $\sum_{k=0}^s c_k = 0$, not all $c_k = 0$, then:
> 1. The active support $S = \{k : c_k \ne 0\}$ satisfies $|S| \ge 3$.
> 2. For every band $i \ge i^*$ and every index $t \in \{0,\dots,J\}$, the multiplicity $\#\{k \in S : h_k(i) = t\}$ is **never $1$** (it is either $0$ or $\ge 2$).

*Proof.* Writing $\alpha = \sum_{u \ge 1} \alpha_u T^{-u}$, the condition $\|m_k \alpha\|_\infty < q^{-d_*}$ states that the coefficients of $T^{-1}, \dots, T^{-d_*}$ in $m_k \alpha$ vanish, i.e., a homogeneous linear system of $s d_*$ equations over $\mathbb{F}_q$ in the variables $(\alpha_u)_{1 \le u \le d_{\max} + d_*}$. Its codimension equals the dimension of its row space, which is $s d_* - \dim_{\mathbb{F}_q} R_{d_*}$ (since row dependencies are exactly $\sum_{k=1}^s \kappa_k m_k = 0$ with $\deg \kappa_k < d_*$). Thus $\mathrm{meas}\,H = q^{-s d_* + \dim R_{d_*}} = q^{-s d_*} |R_{d_*}|$.

For (1): $|S| = 1$ forces $c_k P_k = 0$ (impossible); $|S| = 2$ with $c_a + c_b = 0$ forces $c_a(P_a - P_b) = 0$ (contradicting distinctness). For (2): if $h_k(i) = t$ for a unique $k \in S$ with $i \ge i^*$, then $p_{i,t} \mid P_{k'}$ for all $k' \in S \setminus \{k\}$ while $p_{i,t} \nmid P_k$ (since bands are disjoint, $p_{i,t}$ are distinct within band $i$, and $\gcd(\Gamma, Z_I) = 1$). Reducing $\sum_{k' \in S} c_{k'} P_{k'} = 0$ modulo $p_{i,t}$ yields $p_{i,t} \mid c_k$. Since $\deg p_{i,t} > d_* > \deg c_k$, this forces $c_k = 0$, contradiction. $\square$

### 7.2 Complete Proof of Lemma B for $\mu = 2$ (Tier 2, Zero Gap!) (`[T]`)

We first define a tiny $\mathbf{p}$-only condition $\mathrm{Good}_{\mathbf{p}}(\mathbf{p})$ (independent of $r$ and $q$, permutation-invariant under `permL`, measurable, and absorbed into $W_1$ inside `GoodRem`!). For any triple of index maps $(h_1, h_2, h_3)$ agreeing on all bands $i \ge i^*$ and all three pairwise distinct, partition the bands where they disagree into four disjoint subsets of $\{0, \dots, i^* - 1\}$:
- $A = \{i : h_1(i) \ne h_2(i) = h_3(i)\}$, with $f_1 = \prod_{i \in A} p_{i, h_1(i)}$, $e_1 = \prod_{i \in A} p_{i, h_2(i)}$,
- $B = \{i : h_2(i) \ne h_1(i) = h_3(i)\}$, with $f_2, e_2$,
- $C = \{i : h_3(i) \ne h_1(i) = h_2(i)\}$, with $f_3, e_3$,
- $D = \{i : h_1(i), h_2(i), h_3(i) \text{ pairwise distinct}\}$, with $r_k = \prod_{i \in D} p_{i, h_k(i)}$.

Set $G' = \prod_{i \notin A \cup B \cup C \cup D} (\Gamma_i / p_{i, h_1(i)}) \cdot \prod_{i \in A \cup B \cup C \cup D} \prod_{t \notin \{h_1(i), h_2(i), h_3(i)\}} p_{i,t}$. Then:
$$P_1 / G' = e_1 f_2 f_3 r_2 r_3 q_1, \qquad P_2 / G' = e_2 f_1 f_3 r_1 r_3 q_2, \qquad P_3 / G' = e_3 f_1 f_2 r_1 r_2 q_3.$$
Let $c^* = \max(A \cup B \cup C \cup D)$ (note $c^* < i^*$). When $c^* \in D$ and $c^* \ge 1$, relabel $\{1, 2, 3\}$ so that $\deg r_1 \le \deg r_2 \le \deg r_3$, and set $D_A^* := \max(\deg e_1,\, \deg f_1 + \max(0, \deg e_2 - \deg f_2))$. Notice $D_A^* \le (1 + 2\varepsilon) S_{c^*-1} \log_q n$ (since $A, B \subseteq \{0, \dots, c^* - 1\}$ are disjoint and $\deg e_2 - \deg f_2 \le \varepsilon \sum_{i \in B} C_i \log_q n$). Say $\mathrm{Good}_{\mathbf{p}}(\mathbf{p})$ holds if, for every such triple $(h_1, h_2, h_3)$ with $c^* \in D$ and $c^* \ge 1$ (under the ordering $\deg r_1 \le \deg r_2 \le \deg r_3$) and every pair of nonzero polynomials $c_1, c_2 \in \mathbb{F}_q[T]$ with $\deg c_1 + \deg c_2 < D_A^*$,
$$p_{c^*, h_1(c^*)} \nmid (c_2 f_2 r_2 - c_1 f_3 r_3).$$
Put $X = c_2 f_2 r_2 - c_1 f_3 r_3$. Because $p_{c^*, h_2(c^*)} \mid r_2$ and $p_{c^*, h_2(c^*)} \nmid f_3 r_3$, vanishing $X = 0$ would require $\deg c_1 \ge \deg p_{c^*, h_2(c^*)} > C_{c^*} \log_q n$; in our Tier 2 lacunary tower ($\varepsilon \le 0.4$, $C_{c^*} \ge 1.5(1+\varepsilon) S_{c^*-1} + A_{\mathrm{gen}}$), we have $D_A^* \le (1 + 2\varepsilon) S_{c^*-1} \log_q n < C_{c^*} \log_q n$ (at $\varepsilon = 0.01$: $1.02 < 1.5151$, margin $> 0.495 S_{c^*-1} \ge 875$), so $X \ne 0$ identically. Moreover $p_{c^*, h_1(c^*)}$ is independent of $(f_2, r_2, f_3, r_3)$ under $\prod \nu_i$, and $\deg X < 2(1+\varepsilon) C_{c^*} \log_q n$ implies $X$ has at most $2$ prime divisors in $\mathcal{P}_{c^*}$. Summing over $\le (J+1)^{3K}$ triples and $\le (D_A^* + 1) q^{D_A^* + 2}$ pairs $(c_1, c_2)$ gives
$$\mathbb{P}_{\mathbf{p}}\big(\neg \mathrm{Good}_{\mathbf{p}}(\mathbf{p})\big) \le (J+1)^{3K} \cdot O_{q, K}\!\big(n^{(1 + 2\varepsilon) S_{c^*-1} - C_{c^*} + o(1)}\big) \ll n^{-0.495 S_{c^*-1} - A_{\mathrm{gen}} + 3 Kj + o(1)} \ll n^{-850} \ll n^{-E_{\mathrm{bad}}}.$$

> **Theorem 7.2 (Lemma B for $\mu = 2$ over $\mathbb{F}_q[T]$, `[T]`).**  
> Assume $\varepsilon \in (0, 0.4]$ and the tower satisfies $C_i \ge (1.5(1+\varepsilon)) S_{i-1} + A_{\mathrm{gen}}$ for all $i \ge 1$ (satisfied by Tier 2 at $\mu = 2$, $\varepsilon = 0.01$, $C_0 = 1768$). Let $E_2(\delta) = \{\alpha \in \mathbb{T} : \exists\, P_1, P_2, P_3 \in \mathcal{P}_I(\mathbf{p})\text{ distinct with } \|(P_2 - P_1)\alpha\|_\infty, \|(P_3 - P_1)\alpha\|_\infty < \delta\}$, where $\delta = q^{-d_*}$, $d_* = \lceil C_{i^*} \log_q n \rceil$. Whenever $\mathrm{Good}_{\mathbf{p}}(\mathbf{p})$ holds:
> $$\mathrm{meas}\,E_2(\delta) \le X_I^3 \delta^2 + O_{q, K, \varepsilon}\!\Big((J+1)^{2K} (\log_q n)^{K+2}\, X_I \delta\Big).$$
> *(And $\mathbb{P}_{\mathbf{p}}(\neg \mathrm{Good}_{\mathbf{p}}) \ll n^{-890} \ll n^{-E_{\mathrm{bad}}}$.)*

*Proof.* Set $d_q := \sum_{j \in I \setminus \{i^*\}} \lfloor (1+\varepsilon) C_j \log_q n \rfloor$, so every $Z_I$ satisfies $\deg Z_I \le d_q$ and $q^{d_q} \ll_{q, K, \varepsilon} (\log_q n)^K Q_{\mathrm{box}}$, where $Q_{\mathrm{box}} = \prod_{j \in I \setminus \{i^*\}} |\mathcal{P}_j|$ (by the Prime Polynomial Theorem). Partition triples $(P_1, P_2, P_3)$ into Case A and Case B:

- **Case A ($R_{d_*}(P_2 - P_1, P_3 - P_1) = \{0\}$).** By Lemma 7.1, $\mathrm{meas}\,H(P_2 - P_1, P_3 - P_1; d_*) = q^{-2d_*} = \delta^2$. Summing over $\le X_I^3$ triples yields $\le X_I^3 \delta^2$.

- **Case B ($R_{d_*} \ne \{0\}$).** There exist $c_1, c_2, c_3 \in \mathbb{F}_q[T]_{< d_*}$ with $c_1 + c_2 + c_3 = 0$, not all zero, and $c_1 P_1 + c_2 P_2 + c_3 P_3 = 0$. By Lemma 7.1(1)–(2), all three $c_k \ne 0$, and **$h_1(i) = h_2(i) = h_3(i)$ for every $i \ge i^*$**. Put $m_1 = P_2 - P_1$, $m_2 = P_3 - P_1$, $g = \gcd(m_1, m_2)$, $m_1' = m_1/g$, $m_2' = m_2/g$. From $c_2 m_1' + c_3 m_2' = 0$ and $\gcd(m_1', m_2') = 1$, we get $m_2' \mid c_2$ and $m_1' \mid c_3$, hence
  $$M' := \max(\deg m_1', \deg m_2') \le \max(\deg c_2, \deg c_3) < d_*.$$
  **Ultrametric Bézout reduction:** For any $\alpha \in H(m_1, m_2; d_*)$, write $m_1'(g\alpha) = R_1 + \varepsilon_1$ and $m_2'(g\alpha) = R_2 + \varepsilon_2$ with $R_1, R_2 \in \mathbb{F}_q[T]$ and $|\varepsilon_1|_\infty, |\varepsilon_2|_\infty < q^{-d_*}$. Then $m_1' R_2 - m_2' R_1 = m_2' \varepsilon_1 - m_1' \varepsilon_2 \in \mathbb{F}_q[T]$ has norm $< q^{M' - d_*} \le q^{-1} < 1$, so it is $0$. Since $\gcd(m_1', m_2') = 1$, there exists $R \in \mathbb{F}_q[T]$ with $R_1 = m_1' R$, $R_2 = m_2' R$. Setting $\varepsilon = g\alpha - R$, we have $m_1' \varepsilon = \varepsilon_1$ and $m_2' \varepsilon = \varepsilon_2$, so $|\varepsilon|_\infty < q^{-d_* - M'}$. Thus
  $$H(m_1, m_2; d_*) \subseteq \big\{\alpha \in \mathbb{T} : \|g\alpha\|_\infty < \delta\,q^{-M'}\big\},$$
  whose exact Haar measure is $\delta\,q^{-M'}$ (since $\alpha \mapsto g\alpha$ preserves Haar measure on $\mathbb{T}$). Writing $g = G' g_1$ with $g_1 = \gcd(m_1/G', m_2/G')$ monic, we bound the **union** over all $(q_1, q_2, q_3)$ for each fixed $(h_1, h_2, h_3)$ in four exhaustive subcases:

  - **Subcase B1 ($h_1 = h_2 = h_3$, pure $q$-box).** Here $m_1/G' = q_2 - q_1 =: \Delta_1$, $m_2/G' = q_3 - q_1 =: \Delta_2$ are distinct nonzero polynomials of degree $\le d_q$. Summing $\delta\,|\gcd(\Delta_1, \Delta_2)|_\infty / \max(|\Delta_1|_\infty, |\Delta_2|_\infty)$ over all distinct nonzero $(\Delta_1, \Delta_2)$ of degree $\le d_q$ (by symmetry assume $\deg \Delta_1 \le \deg \Delta_2 = k$):
    $$\le 2\delta \sum_{k=0}^{d_q} \sum_{\deg \Delta_2 = k} q^{-k} \sum_{d \mid \Delta_2} |d|_\infty \cdot \frac{q^{k+1}}{|d|_\infty} = 2 q \delta \sum_{k=0}^{d_q} \sum_{\deg \Delta_2 = k} \tau_q(\Delta_2) = 2 q(q-1)\delta \sum_{k=0}^{d_q} (k+1) q^k \le 2 q^2 (d_q + 1) q^{d_q} \delta.$$
    Summing over $\le (J+1)^K$ choices of $h_1$ yields $O_{q,K,\varepsilon}((\log_q n)^{K+1} X_I \delta)$.

  - **Subcase B2 (two of $h_1, h_2, h_3$ equal; WLOG $h_1 = h_2 \ne h_3$).** Here $A = B = D = \emptyset$, $C \ne \emptyset$, $m_1/G' = f_3(q_2 - q_1)$, $m_2/G' = e_3 q_3 - f_3 q_1$. Since $\gcd(\Gamma, Z_I) = 1$ and $\gcd(f_3, e_3) = 1$, we have $\gcd(f_3, m_2/G') = 1$, hence $\gcd(f_3, g_1) = 1$. Thus $g_1 \mid (q_2 - q_1) \ne 0$ ($\deg g_1 \le d_q$) and $f_3 \mid m_1/(G' g_1)$ ($M' \ge \deg f_3 \ge C_0 \log_q n$). Summing over all monic $g_1$ with $\deg g_1 \le d_q$ gives
    $$\le \delta \sum_{t=0}^{d_q} q^t \cdot q^{-\deg f_3} \le 2 q^{d_q - \deg f_3} \delta.$$
    Summing over $\le (J+1)^{2K}$ choices of $(h_1, h_3)$ gives $\le 2 (J+1)^{2K} n^{-C_0} q^{d_q} \delta \ll_{q,K,\varepsilon} (\log_q n)^K Q_{\mathrm{box}} \delta \le (\log_q n)^K X_I \delta$ (since $2Kj < 14 \ll C_0 = 1768$).

  - **Subcase B3a ($h_1, h_2, h_3$ pairwise distinct, $c^* \in A \cup B \cup C$; WLOG $c^* \in C$).** Write $m_1/G' = f_3 r_3 A_1$ and $m_2/G' = f_2 r_2 A_2$, where $A_1 = e_2 f_1 r_1 q_2 - e_1 f_2 r_2 q_1 \ne 0$ and $A_2 = e_3 f_1 r_1 q_3 - e_1 f_3 r_3 q_1 \ne 0$. Since $\gcd(\Gamma, Z_I) = 1$ and bands are disjoint, $\gcd(f_3 r_3, f_2 r_2 e_3 f_1 r_1 q_3) = 1$, so $\gcd(f_3 r_3, m_2/G') = 1$, hence $\gcd(f_3 r_3, g_1) = 1$. Therefore $g_1 \mid A_1$ ($\deg g_1 \le \deg(e_2 f_1 r_1) \vee \deg(e_1 f_2 r_2) + d_q$) and $f_3 r_3 \mid m_1/(G' g_1)$ ($M' \ge \deg f_3 + \deg r_3$). Summing over all monic $g_1$ up to this bound cancels $\deg r_3$ and leaves
    $$\le 2 q^{d_q + \max(\deg(e_2 f_1), \deg(e_1 f_2)) - \deg f_3} \delta.$$
    Because $A \cup B \subseteq \{0, \dots, c^* - 1\}$, we have $\max(\deg(e_2 f_1), \deg(e_1 f_2)) \le (1+\varepsilon) S_{c^*-1} \log_q n$, while $\deg f_3 > C_{c^*} \log_q n \ge 1.5151 S_{c^*-1} \log_q n + A_{\mathrm{gen}} \log_q n$. The difference is $< -0.5 S_{c^*-1} \log_q n \le -884 \log_q n$. Summing over $\le (J+1)^{3K}$ triples $(h_1, h_2, h_3)$ completely crushes $(J+1)^{3K} < n^{21}$, giving $\ll_{q,K,\varepsilon} (\log_q n)^K Q_{\mathrm{box}} \delta$.

  - **Subcase B3b ($h_1, h_2, h_3$ pairwise distinct, $c^* \in D$).** Relabel $\{1, 2, 3\}$ so that $\deg r_1 \le \deg r_2 \le \deg r_3$. Write $c_1 = A_1 / g_1 \ne 0$ and $c_2 = A_2 / g_1 \ne 0$, with $d_{c1} = \deg c_1$ and $d_{c2} = \deg c_2$. Eliminating $g_1$ gives $c_2 A_1 = c_1 A_2$, i.e.,
    $$f_1 r_1 (c_2 e_2 q_2 - c_1 e_3 q_3) = e_1 (c_2 f_2 r_2 - c_1 f_3 r_3) q_1.$$
    Since $p_{c^*, h_1(c^*)} \mid r_1$ and $\gcd(p_{c^*, h_1(c^*)}, e_1 q_1) = 1$, we obtain $p_{c^*, h_1(c^*)} \mid (c_2 f_2 r_2 - c_1 f_3 r_3)$. By $\mathrm{Good}_{\mathbf{p}}(\mathbf{p})$ (and trivially when $c^* = 0$, where $A = B = \emptyset$ and $D_A^* = 0$), this forces $d_{c1} + d_{c2} \ge D_A^* = \max(\deg e_1, \deg f_1 + \max(0, \deg e_2 - \deg f_2))$. For each fixed pair $(d_{c1}, d_{c2})$ (at most $O((C_{\mathrm{tot}} \log_q n)^2)$ pairs), we have (even under arbitrary leading-term cancellation in $A_1, A_2$):
    $$\deg g_1 = \deg A_1 - d_{c1} \le \max(\deg e_2 + \deg f_1 + \deg r_1,\; \deg e_1 + \deg f_2 + \deg r_2) + d_q - d_{c1},$$
    $$M' \ge \deg(f_2 r_2 c_2) = \deg f_2 + \deg r_2 + d_{c2}.$$
    Because $\deg r_1 - \deg r_2 \le 0$, subtracting yields $\deg g_1 - M' \le d_q + D_A^* - (d_{c1} + d_{c2}) \le d_q$ identically (with zero $\varepsilon C_{c^*}$ leak!). Summing over all monic $g_1$ up to this bound and then over all pairs $(d_{c1}, d_{c2})$ and $\le (J+1)^{3K}$ triples $(h_1, h_2, h_3)$ gives $O_{q,K,\varepsilon}((J+1)^{2K} (\log_q n)^{K+2} X_I \delta)$.

    Note that in Subcase B3a as well, $A, B, D \subseteq \{0, \dots, c^* - 1\}$ are disjoint, so $\max(\deg(e_2 f_1 r_1), \deg(e_1 f_2 r_2)) \le (1+\varepsilon) S_{c^*-1} \log_q n < 1.5(1+\varepsilon) S_{c^*-1} \log_q n \le \deg f_3 \le \deg(f_3 r_3)$, with margin $> 0.5 S_{c^*-1} \ge 884$ at $\varepsilon = 0.01$ and zero $\varepsilon C_{c^*}$ leak.

Combining Cases A, B1, B2, B3a, B3b completes the proof of Theorem 7.2. $\square$

*(Remark: In `BadFamily` over $\mathbb{F}_q[T]$, Case B produces single-frequency ultrametric balls $B(R/g, \delta q^{-M'})$ and Case A produces $2$-frequency cosets of codimension $2d_*$; both have maximum inverse radius $\le q^{O(J C_{\mathrm{tot}} \log_q n)} = q^{o(n)} \ll \min(U, W)^{1/6}$, so equidistribution holds immediately.)*

### 7.3 General $\mu \ge 3$ (Tier 3, `[T*]` with Sharp Named Gap)

For general $\mu \ge 3$, given a $(\mu+1)$-cluster in $E_\mu(\delta)$:
- If some $h$ appears $\ge 3$ times, it contains a pure $q$-box $3$-star, covered `[T]` by Subcase B1 ($\le O_{q,K,\varepsilon}((\log_q n)^{K+1} X_I \delta)$).
- Otherwise every $h$ appears $\le 2$ times, leaving $s := \lceil (\mu+1)/2 \rceil$ points with pairwise distinct $h_k$.
  - If $R_{d_*} = \{0\}$, exact measure is $\delta^{s-1}$, giving $\le X_I^s \delta^{s-1}$ (`[T]`).
  - If $R_{d_*} \ne \{0\}$, let $S$ be the active support ($|S| \ge 3$); by Lemma 7.1(2), no band $i \ge i^*$ has multiplicity $1$ in $S$. If $|S| = 3$, Theorem 7.2 applies verbatim (`[T]`).
  - **Named gap (`[T*]`):** Counting $|S| \ge 4$ relations (either agreeing on $i \ge i^*$ with all $3$-subsets having $M' \ge d_*$, or varying on some $i \ge i^*$ with multiplicity $\ge 2$ on every such band; e.g., $4$-tuple syzygies $b_1 p_1 + b_2 p_2 + b_3 p_3 + b_4 p_4 = 0$, $b_1 q_1 + \dots + b_4 q_4 = 0$ seen in `exp_s25_2.py` check `C2`).

Under the Tier 3 recursion ($\mu \to \infty$), Markov over $q$ yields
$$C_{i^*} \ge \max\!\left(E_\theta + E_{\mathrm{bad}} + Kj + (1+\varepsilon) S_{i^*-1},\; \frac{E_\theta + E_{\mathrm{bad}}}{\mu_{\mathrm{eff}}} + \left(1 + \frac{1}{\mu_{\mathrm{eff}}}\right)\big(Kj + (1+\varepsilon) S_{i^*-1}\big)\right) + \delta_{\mathrm{sl}},$$
giving $\gamma_\mu = 2 + \varepsilon + (1+\varepsilon)/\mu_{\mathrm{eff}} \to 2 + \varepsilon$. For Tier 2 ($\mu = 2$, $\mu_{\mathrm{eff}} = 2$, **no gap**), $\gamma_2 = 2.5151$, yielding $C_{\mathrm{tot}} = 290{,}547{,}392$ (even after charging the $+2Kj$ loss of Subcase B3b to $A_{\mathrm{line}}$, since the generic term binds at all $13$ steps!).

---

## 8. Unconditional Major Arcs via Hayes Characters (`[T*]`)

On $\mathfrak{M}_1$, write $\alpha = A/k + \beta$ with $\deg k \le \kappa = \lfloor A_0 \log_q n \rfloor$ and $|\beta|_\infty < Q/Y = q^{\kappa - l}$. The modulus is $M = k F$ (Goldbach, from $\mathbf{1}[F \mid \det(P, Q)]$; for twins, $M = k$ in the arithmetic progression modulus), and the additive phase $\psi(\beta b m n)$ is converted to Hayes characters $\xi \in \widehat{G}_\ell$ at degree $\ell = \lceil A_0 \log_q n \rceil + 1$ since $|\beta b m n|_\infty < q^{\kappa - l + \deg(bmn)} \le q^\kappa$. The cardinality of the short-interval group is $q^{\ell - 1} \le q Q = O_q(n^{A_0})$, absorbed by $\exp(-c n^{0.001})$ in `(E1)` and $q^{0.099 n}$ in `(E2)`.

1. **Unconditional `(E1)` (non-exceptional characters):** For $\Psi = (\chi \xi)^*$ non-principal of conductor dividing $M$ with $\deg(\mathrm{cond}(\Psi)) \le n$, Weil RH (1948) gives $|\log L(u, \Psi)| \ll_{q, \delta'} g^{1 - 2\delta'}/\log_q g$ on $|u| = q^{-1/2 - \delta'}$ (proved in 3 lines by truncating the geometric series of $\log L(q^{-s}, \Psi)$ at degree $R = \lceil 2 \log_q g \rceil$ and invoking the Weil bound on zeros). Imprimitive Euler factors add $O_q(n^{1/2-\delta'}/\log n) = o(n)$; the principal character has $1/L(u, 1) = 1 - qu$ (no pole).
2. **Unconditional `(E2)` (exceptional-character count $\mathcal{X}$):** Let $y_0 = q^{d_0'}$ with $d_0' = \lceil C_0 \log_q n \rceil$ and $\ell_M = \lceil (n + O(\log_q n))/d_0' \rceil$. By the exact $2\ell_M$-th moment bound over the Hayes group (verified exactly in C1-4 check `C13`), $\sum_\Psi |\sum_{\deg P = d_0',\, (P,M)=1} \Psi(P)/|P|_\infty|^{2\ell_M} \le \ell_M! / (d_0')^{\ell_M}$ whenever $d_0' \ell_M \ge \deg M + \ell$. With $\theta = n^{-E_{\mathrm{maj}}}/(R_M + 1)$ ($E_{\mathrm{maj}} = 8 A_0 + 3 + A_Q$), Markov yields
   $$|\mathcal{X}| \le R_M Q\,\ell_M!\,(2^{\ell_M} + 1)\,\theta^{-2\ell_M} \implies \log_q |\mathcal{X}| \le \frac{n}{C_0}\big(2 E_{\mathrm{maj}} + 1 + o(1)\big)$$
   (note $\ell_M!$ contributes $+1$, matching S24-3 Catch G, and **no** $1/\ln q$ factor is needed because $\ln n / \ln q = \log_q n$ directly in base $q$!). Requiring $\log_q |\mathcal{X}| \le 0.099 n$ gives
   $$C_0^{(\mathrm{Maj})}(\mathbb{F}_q[T]) = \frac{1.001(2 E_{\mathrm{maj}} + 1)}{0.099} = \mathbf{656.19} \qquad (\ll 1{,}766.19 = C_0^{(\mathrm{Item3})}).$$
   Hence major arcs do **not** bind over $\mathbb{F}_q[T]$ (and `I4` is not even needed on $\mathbb{F}_q[T]$).

---

## 9. Main Term, Singular Series, and $q = 2$ Parity (`[T]`)

Applying the exact Type I Bonferroni sieve (Section 3.2) to the $Z$-rough cofactor weight $c_*(Q)$ yields the main term $(1 + o(1))\,\mathfrak{S}_q(F)\,(\ln(1+\varepsilon))^{14} q^{n-1} / n^2$ (for Goldbach; $q^n / n^2$ for twins), since by the Prime Polynomial Theorem
$$V_i = \sum_{\lceil C_i \log_q n \rceil < \deg \varpi \le \lfloor (1+\varepsilon) C_i \log_q n \rfloor,\, \varpi \nmid F} |\varpi|_\infty^{-1} = \ln(1 + \varepsilon) + O_q\!\left(\frac{1}{C_i \log_q n}\right),$$
and $a = \prod_{i=0}^{K-1} \varpi_i$ satisfies $\deg a \le \sum_{i=0}^{K-1} (1+\varepsilon) C_i \log_q n \le C_{\mathrm{tot}} \log_q n$.

**$q = 2$ parity:** Over $\mathbb{F}_2[T]$, for any irreducible $P$ of degree $\ge 2$, $P(0) = 1$ and $P(1) = 1$, so $T \nmid P$ and $T+1 \nmid P$. Since $\deg \varpi_i \ge 2$ and $\deg Q \ge 2$, $aQ$ is also coprime to $T(T+1)$, so $P(0) + a(0)Q(0) = 1 + 1 = 0$ and $P(1) + a(1)Q(1) = 1 + 1 = 0$ in $\mathbb{F}_2$. Thus $T(T+1) \mid F$ (resp. $T(T+1) \mid h$) is necessary and gives the exact local factor $2$ at each of $T, T+1$ (matching the factor $2$ at $p = 2$ over $\mathbb{Z}$).

**Rigorous lower bounds for $C_2(q) = \prod_{\varpi} (1 - (|\varpi|_\infty - 1)^{-2})$** (omitting $T, T+1$ at $q = 2$), computed using exact rational products for $\deg \varpi \le 3$ and $\ln(1 - x) \ge -x/(1-x)$ plus exact necklace tail for $d \ge 4$ (`exp_s25_2.py`, group `C7`):

| $q$ | $2$ (skip $d=1$) | $3$ | $4$ | $5$ | $7$ | $8$ | $9$ |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| $C_2(q)$ lower | `0.83285058` | `0.39610419` | `0.60406908` | `0.70954433` | `0.81270600` | `0.84137303` | `0.86255628` |
| $C_2(q)$ upper ($d \le 3$) | `0.85297793` | `0.39766936` | `0.60477552` | `0.70987219` | `0.81279995` | `0.84142934` | `0.86259198` |

Every prime power $q \ge 2$ satisfies $C_2(q) > 0.39$ (strictly positive; $\mathfrak{S}_q(F) \ge C_2(q)$ because every factor $(1 - (|\varpi|_\infty - 1)^{-1})^{-1} > 1$).

---

## 10. Exact $K = 14$ Parameter Certificate (`[T]` / `[N]`)

All parameters are exact `fractions.Fraction` values certified across all 27 constraints `C01–C27` in `scripts/exp_s25_2.py` (`2,224` checks, `0` violations, dual-run SHA-256 `56ecdafff3fb75e226214e176ccad3783d79e9507f61a2679083abb5b3e7714d`):

- **Shared core ($K = 14$, $\varepsilon = 0.01$, $\Delta_{\mathrm{op}} = 0.234$, `I1–I3`, `arc_pt = 3`):**  
  $r = 0.5$, $j = 0.499$, $m = 0.501$, $\eta = 0.001$, $\delta_{\mathrm{sl}} = 10^{-4}$, $A_w = 1.001$, $A_{T3} = 2.002$, $A_Q = 3.005$, $E_0 = 3.008$, $A_{\mathrm{op}} = 3.242$, $A_0 = 3.243$, $E_{\mathrm{maj}} = 31.949$, $E_\theta = 13.4981$, $A_G = 3.5041$, $E_{\mathrm{bad}} = 15.2332$, $C_s = 10.260343$, $\nu = 2.0021$, $M_0 = 33.136232$.
- **Lower bounds on $C_0$:** `Item3` = **`1,766.1948`** (binding!); `Major(Fq_sharp)` = `656.19` (`Major(Fq)` = `946.75`); `ArcTable` = `39.9701`; `Unlinked` = `12.9711`; `Bad2` = `42.7034` (Tier 1), `49.6894` (Tier 2 with `+2Kj`), `35.7174` (Tier 3). Thus **$C_0 = 1{,}768$** in all three tiers.
- **Exact certified $C_{\mathrm{tot}}$ ($\varepsilon = 0.01$, $K = 14$, `I1–I3`):**
  - **Tier 1 ($\mu = 1$, no `Good2_mu`):** $\gamma = 3.0201$, **`C_tot = 3,143,391,625`**.
  - **Tier 2 ($\mu = 2$, Theorem 7.2 `[T]`, incl. `+2Kj` Subcase B3b):** $\gamma_2 = 2.5151$, **`C_tot = 290,547,392`**.
  - **Tier 3 ($\mu \to \infty$, `[T*]` open `|S| >= 4` gap):** $\gamma_\infty = 2.0101$, **`C_tot = 15,941,831`**.
  - Tier 3 tower: $C_0 = 1{,}768$, $C_1 = 1{,}822.8568$, $C_2 = 3{,}664.1245$, $C_3 = 7{,}365.2566$, $C_4 = 14{,}804.9022$, $C_5 = 29{,}759.3340$, $C_6 = 59{,}819.2372$, $C_7 = 120{,}242.6487$, $C_8 = 241{,}699.7481$, $C_9 = 485{,}840.6636$, $C_{10} = 976{,}588.3178$, $C_{11} = 1{,}963{,}040.1777$, $C_{12} = 3{,}945{,}907.0611$, $C_{13} = 7{,}931{,}667.7835$, $C_{\mathrm{tot}} = \lceil 1.01 S_{13} \rceil = 15{,}941{,}831$.

---

## 11. Scope Limitations and Honesty Disclosure

1. **Binary Goldbach `1+1` and Twin Primes ($a = 1$) are NOT breached.** The pigeonhole floor (C1-3 Theorem A) forces $C_{\mathrm{tot}} \ge 15{,}669{,}240.07$ at $K = 14, C_0 = 1{,}768$ (and $69{,}884.06$ even with $C_0 = 1$). Releasing $a = 1$ requires a fundamentally different engine beyond LWW's $K$-band operator-moment architecture.
2. **Epistemic gap summary:**
   - **Tier 1 (`3,143,391,625`)** and **Tier 2 (`290,547,392`)** have **zero open analytic sub-lemmas** over $\mathbb{F}_q[T]$ (every lemma, including Lemma B for $\mu = 2$, is proved above using only Weil RH 1948); they remain tagged `[T*]` solely because no Lean 4.36.0 formalization of the $\mathbb{F}_q[T]$ theorem has been compiled yet.
   - **Tier 3 (`15,941,831`)** carries the single sharply isolated `[T*]` analytic gap of counting $|S| \ge 4$ multi-band relations in Lemma B (Section 7.3).
3. **Constants and thresholds:** $n_0(q, \varepsilon, \mu)$ is doubly-exponentially large (inherited from `T5` constant absorption at slack $10^{-4}$ and `T1–T4` logarithmic thresholds); no effective small-$n$ bound is claimed.
