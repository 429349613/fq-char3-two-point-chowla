# Part IV: Quantitative Two-Point Chowla Conjecture in Characteristic Three ($\mathbb{F}_{3^k}[T]$)

**Author:** Changlong Du (Independent Researcher, ORCID: [0000-0002-2506-2270](https://orcid.org/0000-0002-2506-2270))  
**Zenodo DOI:** [![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25242478.svg)](https://doi.org/10.5281/zenodo.25242478) (Concept DOI: `10.5281/zenodo.25242478`; `v0.1.0`: [`10.5281/zenodo.25242479`](https://doi.org/10.5281/zenodo.25242479))  
**Joint Preprint (Two Independent Proofs, with Zhengwang Luo & HY Wang):** [`hexagon:2612.02389`](https://hexagonmath.org/abs/2612.02389) (`paper/joint-two-proofs/main.pdf`, `paper/joint-two-proofs/main_zh.pdf`)  
**Series:** Part IV of the finite-field Chowla research series (following Part I [`CappuChira/fq-char2-full-chowla-collapse`](https://github.com/CappuChira/fq-char2-full-chowla-collapse), Part II [`CappuChira/fq-char2-chowla-monodromy`](https://github.com/CappuChira/fq-char2-chowla-monodromy), Part III [`429349613/fq-char2-superpoly-chowla`](https://github.com/429349613/fq-char2-superpoly-chowla), and odd-characteristic companion [`CappuChira/fq-char3-chowla-legendre`](https://github.com/CappuChira/fq-char3-chowla-legendre))  
**License:** MIT

## Main Results (Written Proof + Exact Rational Certificate Verified)

For every fixed finite field $\mathbb{F}_q$ of characteristic three ($q = 3^k$, $k \ge 1$) — resolving all five fields $\mathbb{F}_3, \mathbb{F}_9, \mathbb{F}_{27}, \mathbb{F}_{81}, \mathbb{F}_{243}$ left open by large-$q$ monodromy methods — every integer $n \ge 2$, and every nonzero shift $h \in \mathbb{F}_q[T] \setminus \{0\}$ with $\deg h \le 0.08 n$:

1. **Quantitative Two-Point Chowla for Möbius $\mu$ and Liouville $\lambda$ (Theorem 1.1):**
   $$\frac{1}{q^n} \left|\sum_{F \in \mathcal{M}_n} a(F)\,a(F + h)\right| \ll_q n^{-1/500} \qquad (a \in \{\mu, \lambda\}).$$

2. **Linear-Level Arithmetic Progressions for Möbius $\mu$ (Theorem 1.2):** For every squarefree monic modulus $D \in \mathbb{F}_q[T]$ with $d := \deg D \le 10^{-48} n$ and every residue class $A \bmod D$,
   $$\frac{1}{q^{n-d}} \left|\sum_{\substack{F \in \mathcal{M}_n \\ F \equiv A \pmod D}} \mu(F)\,\mu(F + h)\right| \ll_q n^{-1/500}.$$

All implied constants depend only on the fixed field size $q$ and are uniform in $h$, $D$, and $A$.

### Proof Architecture (1D Bombieri--Weil Only, Strictly Below $K = \frac{2}{3}n$)

Unlike characteristic $2$ where $\ker(\partial) = \mathbb{F}_q[T^2]$ has dimension $n/2$, in characteristic $3$ the derivative kernel $\ker(\partial) = \mathbb{F}_q[T^3]$ has dimension only $n/3$ and the derivative image $\operatorname{Im}(\partial) = \{X^3 - T Y^3\}$ has dimension $K \approx \frac{2}{3}n$. The proof closes strictly below $K$ using only classical one-dimensional mixed Bombieri--Weil bounds (no higher-dimensional cohomology and no Burgess character-moment bounds):

1. **Conic--Parseval Axis Engine with Explicit Exponent $c_1 = 1/120$:** Averaging over squarefree monic axes $\pi \in \mathcal{M}_r^{\mathrm{sf}}$ ($3 \nmid n+r$), one-step-per-bin van der Corput differencing plus 1D mixed Bombieri--Weil gives uniform exponential cancellation $O_q(q^{-c_{\mathrm{BW}} n})$ on every good fibre for $\deg h \le 0.08 n$. Three-rank cubic-slot conic classification gives an explicit collision rate $O_q(q^{-C/120})$ at growing cutoff $C = \lfloor \frac{1}{2}\log_q n \rfloor$.
2. **Fubini Subgroup Parseval Pairing (Zero Box Union Bounds):** On each cubic box $\mathcal{B}_{U_0} = U_0 + S^3(V_{k_1}^3 - T V_{k_2}^3)$ ($\deg S \le 2 \cdot 10^{-48} n$), pairing an arbitrary row-$0$ indicator $f_0$ with a single-prime row-$1$ weight $f_1$ on $J = [(\frac{1}{3}-2\delta)n, (\frac{1}{3}-\delta)n]$ squares to total modulus degree $\le (\frac{2}{3}-2\delta)n < K$. Subgroup Parseval on $\Lambda_r = S^3\{(\tilde p h)'\}$ ($\dim \Lambda_r \ge \frac{2}{3}L_r - 1$, unaffected by growing $\deg h$) gives exponential per-box concentration averaged cleanly by Fubini without multiplying by the exponential number of boxes.
3. **Exact Euler Cancellation & Low-Level Selberg Sieve:** The exact generating-function identity $H_Q(u) = L(Q)(1-u)F_Q(u)$ with $H_Q(1) = 1$ cancels the Selberg factor $L(S)$ completely up to $O_q((1+\log n)^3)$, unlocking fixed $\delta = 10^{-40}$ independent of $C$. Combined with global $V = g^3 V_1$ tail excision, exact small-modulus prime-power rank $\rho(B) \le |B|^{-3/5}$, and boxwise first-moment bounds, the 1D Selberg sieve below $K - 2H$ bounds the bad row-$1$ weight by $< \beta/4$.
4. **Exact 317-Term Rational Dual Certificate at Level $0.660 < \frac{2}{3}$:** Because $I_q(j) \sim q^j/j$ yields harmonic weights $w_j = \log(\mathrm{hi}_j/\mathrm{lo}_j)$ independent of $q$, the same explicit 317-term integer-numerator dual certificate (denominator $10^6$, verified over all $3{,}882$ relaxed partition types and $7{,}762$ endpoints, max slack $-10^{-5}$, rational main-term enclosure $(769, 771)/10^6$) certifies $\Pr(0.10 N' < P^+(\widetilde U) \le 0.330 N') \ge 7/10000$ on every box in every $\mathbb{F}_{3^k}[T]$.
5. **Liouville Cube-Completion Alignment & AP Shortened-Space Pullback:** For $\lambda$, peeling squares up to $\lceil \log_q n \rceil$ and rescaling $R_0 = A_1^3(B_1 \pi F_0)'$, $R_1 = B_1^3(A_1 \pi F_1)'$ aligns both rows onto the common cube multiplier $s^3 = (A_1 B_1)^3$ with shift $(\pi s h_1)'$ and exact CRT mass $|\operatorname{lcm}(A, B)|^{-2}$. For AP, restricting to coprime axes $(\pi, D) = 1$ yields the exact shortened pullback $\eta(D^2 Z) = \xi_D((\pi Z)')$ on $V_{n-3d}$ and uniform coprime-axis density $\gg_q (1 + \log n)^{-1}$.

## Scope & Verification Status (Honest Boundaries)

- **Written proof:** Complete, self-contained English and Chinese preprints (`paper/main.pdf`, `paper/main_zh.pdf`), standalone Chinese derivation (`paper/derivation_zh.md`), and claim-by-claim ledger (`paper/claim_ledger.md`). Uses the classical 1D mixed Bombieri--Weil character-sum bound on curves over finite fields.
- **Exact rational certificate & finite checks:** All four standalone Python 3.14 standard-library scripts in `python/` pass with `0` failures (**`98,289` total exact assertions**).
- **Lean 4.36 formalization:** **11/11 modular community tasks accepted on `goldbach.tech`** (`desk=twin-primes`, `route_id: fq-char3-conic-parseval-quant-two-point-chowla`, totaling `819,183` bytes across 11 submissions including the end-to-end main assembly `Conjectures.TwinPrimes.FqChar3ConicQuantChowlaAndApMain`, every manifest reporting axioms strictly within `{propext, Classical.choice, Quot.sound}` and `rests_on = []`; public API manifests archived in `lean_desk_manifests/part2_goldbach_desk_11_verified.json`, raw community `.lean` source files hosted on `goldbach.tech` pending archival mirror).
- **Boundaries:** Implied constants depend on fixed $q = 3^k$; uniformity in varying $q$, extensions of Theorem 1.2 to $\lambda$ or non-squarefree moduli, and optimality of $1/500$ or $10^{-48}$ are not claimed.

## Reproducing All Exact Checks

Requires only Python 3.14 standard library (no third-party packages):

```powershell
py -3.14 -I -B python/verify_conic_parseval_engine.py
py -3.14 -I -B python/verify_cubic_box_poisson.py
py -3.14 -I -B python/verify_four_link_certificate.py
py -3.14 -I -B python/verify_char3_upgrades_fq_liouville_ap.py
```

| Script | Checks | Failures | SHA-256 |
|---|---:|---:|---|
| `python/verify_conic_parseval_engine.py` | 23,134 | 0 | `78bf633da3449ea8fa626bec3f35b0b176ffa9f29579bbf23b32904ef68f37a6` |
| `python/verify_cubic_box_poisson.py` | 2,702 | 0 | `ae076015bfb6f35807387b96abd7d9399fe5a4eb118dc9d13708312f013b0312` |
| `python/verify_four_link_certificate.py` | 13,836 | 0 | `9da84a7edd9e5e7507ec9a09fe4669a0a06bdcfa8c1aa8a7122f0f41f7d4db0a` |
| `python/verify_char3_upgrades_fq_liouville_ap.py` | 58,617 | 0 | `64076e8c92aece575bbcba52a0ca206fdab6f37358a86c812871a36fbc88c1f3` |

## Repository Structure

- `paper/main.tex`, `paper/main.pdf`: English preprint (`amsart`).
- `paper/main_zh.tex`, `paper/main_zh.pdf`: Chinese mirror (`xeCJK`).
- `paper/derivation_zh.md`: Standalone Chinese derivation manuscript.
- `paper/refs.bib`: Shared BibTeX bibliography.
- `paper/claim_ledger.md`: Theorem-by-theorem verification ledger.
- `paper/joint-two-proofs/`: Bilingual joint preprint (*Two Independent Proofs of the Two-Point Chowla Conjecture in Characteristic Three*, with Zhengwang Luo and HY Wang; Hexagon Math [`2612.02389`](https://hexagonmath.org/abs/2612.02389), updated with all 19/19 accepted Lean 4.36.0 community task manifests).
- `lean_desk_manifests/`: Public Goldbach Research Platform (`goldbach.tech`) API verification manifests and SHA-256 digests for all 11 accepted Part II Lean 4.36.0 tasks (`819,183` bytes).
- `python/`: Standalone stdlib-only Python 3.14 verification scripts (`98,289` total checks).
- `.zenodo.json`: Zenodo metadata for automatic DOI archiving upon GitHub Release.
