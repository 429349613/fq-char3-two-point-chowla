# Part IV: Unconditional Two-Point Chowla Conjecture over $\mathbb{F}_3[T]$

**Author:** Changlong Du (Independent Researcher, ORCID: [0000-0002-2506-2270](https://orcid.org/0000-0002-2506-2270))  
**Series:** Part IV of the finite-field Chowla research series (following Part I [`CappuChira/fq-char2-full-chowla-collapse`](https://github.com/CappuChira/fq-char2-full-chowla-collapse), Part II [`CappuChira/fq-char2-chowla-monodromy`](https://github.com/CappuChira/fq-char2-chowla-monodromy), Part III [`429349613/fq-char2-superpoly-chowla`](https://github.com/429349613/fq-char2-superpoly-chowla), and odd-characteristic companion [`CappuChira/fq-char3-chowla-legendre`](https://github.com/CappuChira/fq-char3-chowla-legendre))  
**License:** MIT

## Main Result (Written Proof + Exact Rational Certificate Verified)

For the minimal odd finite field $\mathbb{F}_3$ and every fixed nonzero polynomial shift $h \in \mathbb{F}_3[T] \setminus \{0\}$,

$$\lim_{n \to \infty} \frac{1}{3^n} \sum_{F \in \mathcal{M}_n} \mu(F)\,\mu(F + h) = 0,$$

where $\mathcal{M}_n$ is the set of monic polynomials of degree $n$ over $\mathbb{F}_3[T]$ and $\mu$ is the polynomial Möbius function.

### Proof Mechanism (Zero-Gap Four-Link Closure below $K = \frac{2}{3}n$)

Unlike the characteristic-$2$ setting where $\ker(\partial) = \mathbb{F}_q[T^2]$ has dimension $n/2$, in characteristic $3$ the derivative kernel $\ker(\partial) = \mathbb{F}_3[T^3]$ has dimension only $n/3$ and the derivative image $\operatorname{Im}(\partial) = \{X^3 - T Y^3\}$ has dimension $K = \frac{2}{3}n$. The proof closes without crossing $K = \frac{2}{3}n$ by combining four ingredients:

1. **Conic--Parseval Axis Engine:** Averaging over monic squarefree axes $\pi \in \mathcal{M}_r^{\mathrm{sf}}$ ($3 \nmid n+r$), one-step-per-bin van der Corput differencing plus one-dimensional mixed Bombieri--Weil character-sum bounds give exponential cancellation $O_{C,h}(3^{-c(C)n})$ on every good fibre. High-complexity frequency collisions across axes satisfy $O(3^{-c_1 C})$ via a three-rank cubic-slot conic classification, prime-power conic bounds, and triangular invertibility at infinity; low-complexity frequencies pull back to fixed ray classes modulo $Q_*(C)$ and top $O(C)$ digits.
2. **Subgroup Parseval Pairing:** On each cubic box $\mathcal{B}_{U_0} = U_0 + Q_*^3(V_{k_1}^3 - T V_{k_2}^3)$, pairing an arbitrary row-$0$ indicator $f_0$ of density $\alpha$ with a single-prime row-$1$ weight $f_1$ supported on $P \in [(\frac{1}{3}-2\delta)n, (\frac{1}{3}-\delta)n]$ squares to total modulus degree $\le (\frac{2}{3}-2\delta)n < K$, yielding exponential concentration across almost all axes $\pi$ via exact average CRT.
3. **Low-Level Selberg Upper-Bound Sieve:** With row $0$ smooth below $0.330N$ and row $1$ carrying a marked prime $P$, bad giant-prime configurations force a short cofactor $W$ ($\deg W \le 3\delta n$) with a rough complement. Stripping small-modulus prime powers via exact local $v_q(X^3-TY^3)$ rank, excising high-degree $\gcd(x_0,y_0)$ tails, and applying a one-dimensional Selberg upper-bound sieve below $K - 2H$ bounds the bad weight by $O((C+1)\delta) < \beta/4$.
4. **Exact 317-Term Rational Dual Certificate at Level $0.660 < \frac{2}{3}$:** Incorporating the first moment of the small-prime degree mass $\sigma(U) = \frac{1}{N'}\sum_{\deg p \le 0.10N'} v_p(U)\deg p$ yields an explicit 317-term integer-numerator certificate (denominator $10^6$) verified in exact arithmetic over all $3{,}882$ relaxed partition types and $7{,}762$ endpoints (maximum slack $-10^{-5}$, exact rational main-term interval $(769,771)/10^6$), certifying $\mathbb{P}(0.10 N' < P^+(U/g_0) \le 0.330 N') \ge 7/10000$ on every non-empty cubic box.

## Scope & Verification Status (Honest Boundaries)

- **Written proof:** Complete, self-contained English and Chinese preprints (`paper/main.pdf`, `paper/main_zh.pdf`), standalone Chinese derivation (`paper/derivation_zh.md`), and claim-by-claim ledger (`paper/claim_ledger.md`). Uses the classical 1D mixed Bombieri--Weil character-sum bound on curves over finite fields.
- **Exact rational certificate & finite checks:** All three standalone Python 3.14 standard-library scripts in `python/` pass with `0` failures (`39,672` total exact assertions).
- **Lean 4.36 formalization:** **Not yet formalized** (planned next in `Char3Chowla2/`, starting with explicit `BombieriWeil1DInputs` and targeting eventual Stepanov--Bombieri discharge).
- **Fixed shift $h$:** Proved for each fixed nonzero $h \in \mathbb{F}_3[T] \setminus \{0\}$; extensions to general $\mathbb{F}_{3^k}[T]$, Liouville $\lambda$, and quantitative decay rates are under separate audit.

## Reproducing All Exact Checks

Requires only Python 3.14 standard library (no third-party packages):

```powershell
py -3.14 -I -B python/verify_conic_parseval_engine.py
py -3.14 -I -B python/verify_cubic_box_poisson.py
py -3.14 -I -B python/verify_four_link_certificate.py
```

| Script | Checks | Failures | SHA-256 |
|---|---:|---:|---|
| `python/verify_conic_parseval_engine.py` | 23,134 | 0 | `78bf633da3449ea8fa626bec3f35b0b176ffa9f29579bbf23b32904ef68f37a6` |
| `python/verify_cubic_box_poisson.py` | 2,702 | 0 | `ae076015bfb6f35807387b96abd7d9399fe5a4eb118dc9d13708312f013b0312` |
| `python/verify_four_link_certificate.py` | 13,836 | 0 | `9da84a7edd9e5e7507ec9a09fe4669a0a06bdcfa8c1aa8a7122f0f41f7d4db0a` |

## Repository Structure

- `paper/main.tex`, `paper/main.pdf`: English preprint (`amsart`).
- `paper/main_zh.tex`, `paper/main_zh.pdf`: Chinese mirror (`xeCJK`).
- `paper/derivation_zh.md`: Standalone Chinese derivation manuscript.
- `paper/refs.bib`: Shared BibTeX bibliography.
- `paper/claim_ledger.md`: Theorem-by-theorem verification ledger.
- `python/`: Standalone stdlib-only Python 3.14 verification scripts.
