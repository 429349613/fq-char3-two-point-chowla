# Reflection support audit

## What changed

The small-cutoff input [Prop26HonestBlockSieveBridge](../OddTwin/Core/Char3Prop26Final.lean)
and [Prop26BlockSieveBridge](../OddTwin/Core/Char3Prop26Closure.lean)
both request a rational point of a rectangle. The projections now take
`uLo ≤ uHi` and `vLo ≤ vHi` before the positivity proof for the margin.
This preserves singletons. Existing proofs *using* either resulting vanishing
theorem need no new hypotheses. Implementations *providing* an envelope must
accept the two order proofs.

In the old signatures set the first interval to [1,0], the second to [0,0],
both supports to the empty set and the margin to 1. Support and margin
conditions hold vacuously. The strong reflection estimate is available in
the project. With any permitted positive cutoff, slope 1 and shift 1,
all sufficiently large positive degrees are admissible. The output then
requires a rational number between 1 and 0. This rules out both old inputs.

The new lemma `reflection_of_ordered_support` splits before invoking the
envelope. A reversed interval forces the corresponding support to be empty.
The raw mark, its empirical pairing and the model product vanish. When the
endpoints are ordered there is a point in the box, and the analytic
estimate at a suitable point is still required.

## Comparison with the paper

In [Proposition 2.6 and its proof](../../paper/all-finite-fields-twin-goldbach/main.tex#L629)
the high region lies in 17/50 ≤ u ≤ v ≤ 11/20. An empty support contributes
zero. With R = 1−v, c = 1−u and H = 1−u−v, the four margin expressions
agree with R−3H, c−4H, 4c−3R−6H and 3R−2c, respectively.
For H > 0 the four ceilings on the reflection saving are
2(a+H)−R, 2(a+H)−(3a+H−R), 2H and a. The regression checks their
differences from a+4H−c. When the perturbed H is nonpositive, the proof
uses equal counts of monic lifts and only the zero frequency.

The restored-mark rectangle has minima 1/50, 1/50, 9/50 and 3/100.
For the upper triangle the minima are 71/1215, 7/1215, 1/270 and 49/540.
See [the exact rational checks](../OddTwin/Certs/Char3ClosureCert.lean)
and [highGrid_box_dichotomy](../OddTwin/Core/Char3UnsignedAndGrid.lean).
The latter permits a diagonal box whose two coordinates can change order.
The four margins alone do not encode the paper's full support restrictions.

The paper states a result for bounded piecewise-linear product weights.
The Lean envelope inputs quantify over arbitrary bounded weights on the
specified supports, and use only the margins to delimit the rectangles.
That additional generality needs justification when constructing these
inputs. Both entry points now share
`SmallCutoffReflectionEnvelope`, retaining the sieve tail and subexponential
slack. The older caller supplies a difference bound, while the other caller
uses the proved strong reflection estimate. Neither caller supplies the
remaining analytic input automatically.

## Why the fixed-cutoff version was retired

The former interface demanded pure exponential decay at **every** fixed κ.
It admitted the singleton supports u = 11/20 and v = 27/50 with constant
weights 1 and δ = 2/5. These pass its four margins but are outside the
ordered region of the paper. At κ = 7/20, n a positive multiple of 200
and q = 3, both raw marks are minus indicators of two-part types. The
degree pairs are (.55n, .45n) and (.54n, .46n). The minimum of the four
requested decay rates was .24.

Take slope 1 and average over nonzero shifts of degree below n, with
weight S(h)/qⁿ for the singular series S. In the empirical term this cancels
the normalization and counts pairs of monic polynomials. Dropping coprimality
can only increase their number. Each degree d has at most qᵈ/d monic
irreducibles. For the even degree d = .45n, the proper subfield gives
at most (qᵈ − q^(d/2))/d. Consequently the empirical average is at most
the positive model product times (1 − q^(-.225n)).

The sum of the averaging weights is 1 + O(q^(-n/2)). Indeed write
S(h) = C ∑_{D∣h} a(D), with C the product of the nondivisor factors
and a supported on squarefree polynomials with a(P) = 1/(|P|−2).
The Euler product gives C ∑ a(D)/|D| = 1. Omitting h = 0 and truncating
the divisor sum costs at most C q^(-n/2) ∑ a(D)/√|D|, a convergent
series. The model product has order n⁻², so the averaged discrepancy
cannot satisfy the former O(q^(-.24n)) bound. This argument motivates
the change. The Lean tests check interface compatibility and do not
formalize this counting argument.

## Other interfaces and limits

A source scan covered the main Lean suite, the additional Lean files of the
v3 verification archive and the separate Lean projects under
`release_nap_odd_q_downward`. The archive is a historical snapshot. Its
copies of the old signatures were checked separately.

- The general rational-witness limit lemmas are
  `reflection_vanishesUniformly_of_four_margin_envelope` and
  `prop26_vanishesUniformly_of_honest_envelope`. Each is a conditional
  implication for a given box. Both reflection entry points handle empty boxes first.
- `ConcretePeelingCert` and `PeelingDecomposition` choose the endpoint
  families and require their order. The single-row reduction asks for a
  bound, without extracting a point of every supplied interval.
- Coverage and bad-witness predicates can be false on empty ranges.
  Their definition alone does not require a witness for every range.

This is a targeted check for empty-domain obligations. It cannot establish
inhabitation of arbitrary analytic interfaces. In particular
`conditionalEndpoint` in the [test](ReflectionInterfaces.lean) requires
the row estimate, small-cutoff block sieve and empirical peeling inputs.
The test uses no global axioms for those inputs.

Run from the Lean project root using the commands in [the build guide](../README.md).
