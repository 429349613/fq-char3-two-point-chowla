# Lemma 3.2 with fixed product data

[Manuscript](../main.pdf) · [Discussion of the normalization](https://github.com/429349613/fq-char3-two-point-chowla/issues/2) · [Full replay instructions](../VERIFICATION.md)

The statement [`PaperThree.Lattice.fixed_product_selection`](src/Issue2Selection.lean) fixes the target polynomial $K$ and allows a subset of the selected left factors in each internal logarithmic-derivative class. The outer sum is over balanced classes. The right-side deviation is formed before the product restriction is imposed, so the restriction acts on the entire centered expression.

For $z=\lfloor d/3\rfloor+j$, $w=d-z$, $r=\lfloor j/240\rfloor$, $s=3\deg M+j_0$ and $a_*=\lfloor(d-s)/3\rfloor$, the moment estimate reads

$$
q^{-b-2z}\sum_{c\ {\rm balanced}} S_c\le q^{-j-16r}.
$$

There are at most $q^{b+w}$ selected rows. Cauchy–Schwarz bounds the first absolute moment by $q^{b+w/2+z-j/2-8r}$. The inequalities $w+j\ge2a_*$ and $s\le r$ leave $q^{b+w+z-s-a_*-7r}$. Finally $n\le q^r$ for all sufficiently large $n$, giving $q^{b+w+z-s-a_*}q^{-6r}/n$. This calculation includes the cost of exceptional balanced classes. The conclusion requires no pointwise moment estimate of this strength for every class.

| Source | Role |
|---|---|
| [SyzygyBasis](src/SyzygyBasis.lean), [SyzygyKernel](src/SyzygyKernel.lean), [SyzygyPairs](src/SyzygyPairs.lean) | Reduced bases, kernel sizes and independent pairs |
| [ClosedSelected](src/ClosedSelected.lean) | Selected factors, exact fibers outside the exceptional set and integrated estimates |
| [ClosedAsymptotic](src/ClosedAsymptotic.lean) | Choice of constants and large-degree quantifiers |
| [Issue2Selection](src/Issue2Selection.lean) | Fixed product and the selected first-moment scale |
| [AuditLemma32](src/AuditLemma32.lean) | Transitive axiom check of the supplementary declarations |

The supplement uses the degree intervals and weights of the formal construction. It reuses the pinned main proof build. The [module manifest](sources.json) records the required source graph hash. All 24 files compiled with Lean 4.36.0 and warnings treated as errors. The [audit](audit.txt) checked 237 declarations and found only `propext`, `Classical.choice` and `Quot.sound`.

The independent [finite check](check_finite.py) tests floor and exponent inequalities, and verifies that identical factor data produce identical product data for all 59,049 monic degree-five pairs over the field of order three, using the modulus $T^3$ and one leading digit. See the [results](finite-results.txt).
