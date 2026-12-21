# Signed transport on the eight retained boxes

The [paper](../../paper/all-finite-fields-twin-goldbach/main.tex#L1146-L1167)
uses a complementary sieve square before the first-variable deletion. The
[expanded square argument](../../paper/all-finite-fields-twin-goldbach/main.tex#L1233-L1240)
explains which factors carry a lower cutoff. The implementation is in
[AllOddExistenceClosure](../OddTwin/Core/AllOddExistenceClosure.lean#L4654).

## From the desk to the conditional theorem

[The regression test](EightBoxInterfaces.lean) includes the frozen
[corrected statement](https://www.goldbach.tech/api/v1/tasks/L-twin-primes-oddtwin-eight-box-first-variable-square).
Its theorem `firstVariable_of_desk` takes this statement as a hypothesis.
It proves the coefficient-vector change of variables, local Euler factors,
squarefree and rough guards, real and rational knots, and the conversion
from normalized masses to integer degrees. No accepted solution or extra
axiom is imported.

For a box I × J write X and Y for the two multisets of factor degrees.
Let Z be the signed mark with center 0.425. The steps for directed pair sums are

1. Keep Z on X and first impose min Y > dY on the full Y mark.
2. Use `first_variable_square` to impose min X > dX while replacing the Y
   test by `signedBoxSquare`. Now only the selected subset U must have
   every part above dY. Its signed complement is multiplied by the square
   of a divisor sum over subsets disjoint from U.
3. Majorize the absolute value term by term. The signed mass interval is
   half-open. Only the nonnegative majorant admits the right endpoint.
   `abs_signedBoxSquare_le` retains the exact square, so the existing
   `stratifiedSquareType` estimate applies with its original constant.
4. Swap the inputs using the inverse slope and transformed shift. Subtract
   the original, uncut model product once. The limit estimates for this
   product concern the original marks.

The desk result allows 0 ≤ w ≤ 1 and bounded degree weights λ with λ(0)=1.
The paper describes the parity switch w=1 and a linear weight. The Lean
consumer takes w=0 to reuse the absolute X bound without an extra factor of
two. It takes λ(k)=S_y(r−k)/S_y(r) for k≤r and zero otherwise, with
r=⌊Rn/2⌋. This cumulative rough-mass ratio need not equal the linear
weight at finite degree. The regression checks the allowed range directly.

The initial Y deletion is needed on the ten ordered boxes. X transport
is used only on the eight retained boxes. Reflection is required only
when the grid satisfies its four strict margins and lower support cutoff.
`allOdd_eightBox_E_and_existence_of_box_engines` still needs
`AllOddBoxEngines`, including its analytic core. The result remains conditional.

## Why two whole-side cutoffs fail

The [retired task](https://www.goldbach.tech/api/v1/tasks/L-twin-primes-oddtwin-eight-box-first-variable)
compared the initial Y deletion with a pair of whole-side truncations.
Take q=3, slope 1, I=[.309,.400), J=[.240,.309), dX=.2399, dY=.1999.
The following is an analytic check, separate from the Lean test.

Multiply the claimed difference by the singular series and average over
nonzero shifts of degree below n, dividing by qⁿ. The total averaging
weight stays bounded by the Euler product of 1+1/(|P|(|P|−1)). The series
cancels from the empirical normalization. Each pair of monic degree-n
polynomials determines its shift. Equal polynomials cannot contribute.
For fixed κ, dropping the common-prime exclusion costs exponentially little
since all primes have degree above y=⌊κn⌋ and the number of factors is bounded
by 1/κ. Counting distinct irreducibles of each degree by the prime polynomial
formula gives the partition model with exponentially small error.

Write G and A for the coefficients of exp(∑ zʲ/j) over j>m and 1≤j≤m,
respectively. The signed complement series is (1−z)A(z). At degree r>m
its coefficient is −A_{r−m−1}/r. The normalized band mean with a whole-side
cutoff m is therefore

    T_B(m) = n ∑_{k/n ∈ B} (.425−k/n) G_k A_{n−k−m−1}/(n−k).

The weighted difference is (T_I(y)−T_I(⌊dX n⌋)) T_J(⌊dY n⌋) up to a
vanishing error. The recurrences give 1/k ≤ G_k ≤ 1/(m+1) for k>m and
A_r ≤ 1/⌊r/m⌋! for m>0. Thus T_I(y) tends to zero as n tends to infinity
and then κ tends to zero. At each fixed box cutoff, the index of A is at
most 3m and A is bounded below by 6⁻⁴. Indeed the terms with j≥⌈m/2⌉ in
r A_r = ∑_{j=1}^m A_{r−j} give a factor at least 1/6 per step until r≤m.
Both truncated means stay strictly positive, contradicting uniform decay.

The corrected hypothesis does not imply this discarded equality. In
particular `minGeMark` on the entire Y type may vanish while the signed
square is nonzero. For n=1000, Y of degrees 150, 250 and 600 has precisely
one qualifying subset, the degree-250 factor. Its complement square equals
one since r=31. The signed value is −.175, whereas min Y fails the old guard.
