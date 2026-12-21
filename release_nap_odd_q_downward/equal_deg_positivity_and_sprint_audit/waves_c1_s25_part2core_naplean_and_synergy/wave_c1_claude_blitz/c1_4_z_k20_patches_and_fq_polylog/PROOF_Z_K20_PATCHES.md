# PROOF_Z_K20_PATCHES — the three S24-3 patches over Z, written out, and four tightenings

Author: nap. Wave C1-4. Companion files: `C1_4_REPORT.md`, `PROOF_FQ_UNCOND_POLYLOG.md`,
`scripts/exp_c1_4.py`, `results/c1_4_results.json`.

## 0. Scope, conventions, status tags

**Object.** The polylogarithmic-cofactor blueprint of Waves S23-2 / S24-3 for

    N = p + a q,   a = p_1 p_2 ... p_K,   p_i in P_i = { L^{C_i} < p <= L^{(1+eps) C_i} },   L = log N,

so that a <= (log N)^{C_tot} with C_tot = ceil((1+eps)(C_0 + ... + C_{K-1})). The blueprint is a
patch plan for the Lean 4.36 development `zenodo:25208409`
(`sx349/goldbach-small-cofactor-asymptotic-lean`, commit `f815085bd882047751d83ab8defa752b9bc86f86`),
which proves the K-prime cofactor theorem with marked primes in (exp(L^{a_i}), exp(2 L^{a_i})],
1/10 < a_i < 1/5, by the method of Lu-Wang-Wu (`arXiv:2610.20242`). The three identifier
namespaces `zenodo:`, `arXiv:`, `hexagon:` are kept separate throughout; `hexagon:2612.03481v3`
is only used in the function-field document.

**Standing hypothesis.** Dirichlet GRH is used as a theorem (established: Alpoge, November 2026).
Nothing in this document treats RH or GRH as open.

**What is and is not done here.** Every lemma below is proved in full and its inequalities are
machine-checked on explicit instances (`scripts/exp_c1_4.py`, 850 checks, 0 violations, 19 negative
controls refuted). No Lean was compiled in this wave: the pinned repository was read (file:line
references are to that commit), not rebuilt. Hence the status of the *assembled* theorem stays `[T*]`.

| Tag | Meaning |
|---|---|
| `[T]` | proved here in full (and machine-checked where a check is cited) |
| `[T*]` | proved modulo re-proving the listed Lean declarations in the polylog regime; statement-level verified against the source |
| `[N]` | numerical estimate, not a proof |
| `[X]` | refuted claim / negative result |

**Parameters of the program** (all exact rationals; d = 10^-4 is the generic slack):
r = 0.500, j = 0.499, m = 0.501 (R = L^r / 2 moment order, J = L^j list length, cut = L^m memory
cutoff), eta = 0.001 (Z = exp(L^{1-eta}) roughness level), eps = band width.

---

## 1. The exact program and the reproduction of the S24-3 integers

Exponents (each line cites the mechanism; "source" = pinned Lean):

    A_w   = 1 + dA                       main term is N/L
    A_T3  = A_w + 1 + dB                 O(L) Type II boxes
    A_Q   = 2 A_T3 + dY - sigma_c        Cauchy-Schwarz; sigma_c = 0 (source), 1 with I1 (Section 5.1)
    E_0   = A_Q + 2 eta + dS + s_j       F^2 = L^{2 eta}; s_j = j (source/blueprint), 0 with I2 (Section 5.2)
    A_op  = E_0 + Delta_op,  A_0 = A_op + 0.001,  E_maj = 8 A_0 + 3 + A_Q
    K j  >= m + 2 A_op + d               Schur test for the linked indicator part
    E_theta = K m + 2 A_op + d,  A_G = A_Q + j + d,  E_bad = 3 A_0 + 2 + A_G + d
    E_base  = E_theta + E_bad + 2 K j + d
    C_s   = a_abs A_0 + m K + d          a_abs = 3 (source), 2.001 (S24-3), 1.001 with I3 (Section 4.3)
    nu    = 2 (r + m) + d
    M_0   = (nu + C_s + A_op) / (2 Delta_op - d)                       low rank   (Section 4.1)
    C_0  >= (nu + M_0 (2 C_s + 2 E_0 + d)) / alpha_1,  alpha_1 = 0.499  high rank ("Item 3")
    C_0  >= 2 (3 A_0 + m K) + 2 A_op + d                                linked arc table
    C_0  >= 3 A_0 + A_op + d                                            unlinked collisions
    C_0  >= C_0^Maj                                                     exceptional characters (Section 5.3)
    C_0 := ceil(max) + 1,   C_i := (ceil(E_base) + 1) + (2 + 2 eps + d) S_{i-1},   S_i = C_0 + ... + C_i
    C_tot := ceil((1 + eps) S_{K-1})

**Reproduction `[T]` (check group `A.repro`, exact Fractions).** With the S24-3 choices
(eps = 0.01, Delta_op = 0.23, sigma_c = 0, s_j = j, K = 20) the program returns, bit for bit,

| row | C_tot |
|---|---|
| S23-2 S4 (Z; budget Delta_op R, no E_bad) | 20,717,595,199,788 |
| S23-2 S5 (F_q[T], a_abs = 2) | 14,665,886,444,662 |
| S24-3, a_abs = 3 | 10,387,844,769,002 |
| **S24-3, a_abs = 2.001** | **7,365,322,096,325** |
| S24-3, a_abs = 2.001, eps = 0.05 / eps = 1 | 12,580,589,805,220 / 210,326,933,265,371,025 |

For the row 7,365,322,096,325: A_Q = 4.005, E_0 = 4.507, A_op = 4.737, A_0 = 4.738,
E_maj = 44.909, E_theta = 19.4941, **E_bad = 20.7182**, E_base = 60.1724, C_s = 19.500838,
M_0 = 57.055747; the four lower bounds for C_0 are 5494.1444 (Item 3), 2782.9230 (major arcs),
60.1724 (Bad2), 57.9421 (arc table); C_0 = 5496.

**Remark 1.1 (what the exponent 2.001 is used for) `[T]`.** The integer 7,365,322,096,325 is
unchanged if the value 2.001 is used *only* inside C_s and every sup-times-count use of the arc
integral (arc table, E_bad, unlinked collisions) keeps the source value 3 (check
`S24-3 integer unchanged with arc_abs = 2.001, arc_pt = 3`). This matters because the pointwise
version of 2.001 is not available at reasonable N (Section 4.3, `[X]`), whereas the row-sum version
is, and is in fact better (1.001).

---

## 2. Patch (i): Type I at Z = exp(L^{1-eta})  (`Reduction1/TypeI/Final.lean`)

### 2.1 What fails verbatim `[X]`

The source truncates the inclusion-exclusion for "n has no prime factor below Z" at R = ceil(sqrt L)
and bounds the first omitted layer by Rankin's trick with weight 2^omega
(`esym_PS_le`, `Reduction1/TypeI/Bounds.lean:91-93`):

    sigma_{R+1} := e_{R+1}(1/p : p in PS) <= Z^2 exp(2 (log N / log 2) / Z) / 2^{R+1},

which is then used as `3 Z^2 / 2^{R+1}` in `TI_bound` under the condition g1: L^{c_1} Z^3 <= 2^{R+1}.
At Z = exp(L^{0.999}) this forces R >= 4.3 L^{0.999}, and then the level Z^R exceeds N. The three
verbatim conditions (g1, g3, and Z^R <= N) fail simultaneously for every large L
(negative control `B3 / verbatim TypeI/Final g1, g3`, evaluated in the log domain at
log L = 20, 200, 2*10^4).

### 2.2 The replacement lemmas

**Lemma 2.1 (Bonferroni) `[T]`.** For integers n >= 0, R >= 0:

    | 1[n = 0] - sum_{k=0}^{R} (-1)^k C(n,k) | <= C(n, R+1).

*Proof.* For n >= 1, sum_{k<=R} (-1)^k C(n,k) = (-1)^R C(n-1,R) (induction on R with Pascal's
rule), and C(n-1,R) <= C(n,R+1) for n >= R+1, while both sides vanish for 1 <= n <= R. For n = 0 the
left side is 0. (Exact check for 0 <= n, R <= 60: `B1`.) QED

Applied with n = number of primes of PS dividing an integer, Lemma 2.1 is Brun's pure sieve: the
truncated Moebius sum over d | P(Z) with omega(d) <= R differs from the indicator by at most the
number of d | (n, P(Z)) with omega(d) = R+1.

**Lemma 2.2 (elementary symmetric sums) `[T]`.** For non-negative reals x_1, ..., x_n and k >= 0,
e_k(x) <= (x_1 + ... + x_n)^k / k!.

*Proof.* (x_1 + ... + x_n)^k expanded as a sum over ordered k-tuples contains each squarefree
monomial x_{i_1}...x_{i_k} (i_1 < ... < i_k) exactly k! times, and all other terms are >= 0. QED

(Exact check against the primes up to 30, 100, 300 and k <= 8, together with the source's Rankin
bound, which is weaker by two orders of magnitude there: `B2`.)

**Lemma 2.3 (Mertens, explicit; Rosser-Schoenfeld) `[T, classical]`.** For x > 1,
sum_{p <= x} 1/p <= log log x + M + 1/log^2 x, M = 0.2614972.... (Checked for 3 <= x <= 10^6: `B5`.)

**Proposition 2.4 (the omitted layer) `[T]`.** Let Z = exp(L^{1-eta}), PS = {p <= Z} united with
{p | N, p > Z}, G = sum_{p in PS} 1/p, and R + 1 >= C_1 log L with C_1 > e. Then

    sigma_{R+1}(PS) <= G^{R+1} / (R+1)! <= (e G / (R+1))^{R+1} <= L^{-s(C_1) + o(1)},
    s(C_1) = C_1 log( C_1 / (e (1 - eta)) ).

*Proof.* Lemma 2.2, then (R+1)! >= ((R+1)/e)^{R+1}. By Lemma 2.3 and omega(N) <= L,
G <= (1-eta) log L + M + 1/log^2 Z + 2L/Z. The function t -> (eG/t)^t is decreasing for t >= G, so
it may be evaluated at t = C_1 log L:
(e ((1-eta) log L + O(1)) / (C_1 log L))^{C_1 log L} = L^{-C_1 log(C_1/(e(1-eta))) + O(1/log L)}. QED

| C_1 | 8 | 9 | 10 | 11 | 12 | 16 | 20 |
|---|---|---|---|---|---|---|---|
| s(C_1) (eta = 0.001) | 8.64 | 10.78 | **13.04** | 15.39 | 17.83 | 28.38 | 39.93 |

### 2.3 How much saving the source needs, and the verdict on R_fix = ceil(10 log L)

Reading `TI_explicit` / `PhiB_le` in the source: sigma_{R+1} enters twice, and the dominant
occurrence is the third term of `PhiB`, of the shape 32 L^6 (1/V) S sigma(PS) X, with
1/V = prod_{p<=Z}(1 - 1/p)^{-1} and S a bounded product over the marked bands. With the explicit
bound 1/V <= 2 log Z (valid for Z >= 17; checked up to 10^6 in `B5`, maximal ratio 0.9929) the
requirement for a saving L^{-A} is

    sigma_{R+1}(PS) <= L^{-(A + 7 - eta)} / (64 S).                                   (2.1)

**Theorem 2.5 (Type I patch) `[T*]`.** Fix A and choose C_1 = C_1(A) with s(C_1) > A + 7 - eta.
With R := ceil(C_1 log L) the Type I lemma of the source holds at Z = exp(L^{1-eta}) with saving
L^{-A}, for N >= N_0(A), provided the declarations listed in 2.4 are restated as indicated.

*Proof of the analytic content `[T]`.* (2.1) follows from Proposition 2.4. The level condition:
the moduli are b d with d | P(Z), omega(d) <= R, so d <= Z^R = exp(C_1 L^{1-eta} log L (1+o(1))) =
N^{o(1)}, and b <= L^{C_tot}; hence b d <= N^{1/20} as soon as

    4 (R+1) log(Z + 2L + 2) + c_2 log L <= L / 20,                                     (2.2)

i.e. L^{eta} >= 80 C_1 log L (1+o(1)). Under GRH the Bombieri-Vinogradov input `BVPi` of the source
holds at level N^{1/2 - o(1)}, so (2.2) leaves room. The main term changes by at most
sigma_{R+1} again (the truncated product versus V), which is the first occurrence. QED

**Verdict on the S24-3 statement "R_fix = ceil(10 log L)".**

* `[T]` s(10) = 13.036 > A + 6.999 holds for A <= 6.03. The program invokes the Type I lemma at
  A = A_w = 1.001 (and at most A_w + 1 = 2.001 if the box count is charged to Type I), so C_1 = 10
  is sufficient for the blueprint (check `B3`; finite-L instances at log L = 2*10^4, 5*10^4, 2*10^5).
* `[X]` "R_fix = ceil(10 log L) proves `TypeILemma` as stated (for every A)" is false: at A = 6.04
  the requirement (2.1) is L^{-13.039} (negative control `B3`). The universally quantified
  statement needs C_1 = C_1(A) as in Theorem 2.5.
* `[N]` Threshold of (2.2) with C_1 = 10: log10 L >= 7117.65 (row T1 of `B4`).

**Alternative via the Fundamental Lemma `[T*]`.** Replace the truncation by a beta-sieve pair
lambda^{+-} of level D = N^{1/20}. With s = log D / log Z = L^{eta}/20 the fundamental lemma
(dimension 1) gives sum_d lambda^{+-}_d / d = V (1 + O(e^{-s})), i.e. a relative error
exp(-L^{eta}/20), which beats every power of L and therefore serves all A at once. It needs the
sifted weights to be non-negative (they are: counts of representations) and a new proof of
`TI_sieve`. The threshold is of the same shape, L^{eta} >= 20 (A + 7) log L. Either route closes
the gap; Brun's pure sieve is the smaller diff.

### 2.4 Declarations affected `[T*]`

Restated (conclusion or hypotheses change): `roughLevel`, `Facts` / `ev_Facts` / `facts_conseq`,
`abs_fcop_le` (`SumB.lean:126-131`, uses V >= 1/Z), `prod_one_add_two_le` (`Bounds.lean:62-64`),
`TI_explicit`, `PhiB_le`, `per_b_bound`, `sum_b_le`, `E1_le`, `TI_bound`, `typeILemma_of_BVPi`,
`typeILemma`. New: Lemma 2.2 (no `esym <= G^j/j!` lemma exists in the source) and a growth lemma
for L^a log L. Unchanged: `PhiB`, `sum_m_bound`, `Sbm_bound`, `model_AP`, `TI_sieve`, `regroup`,
`bv_for_b`, and the files Basic / APSums / PerModulus / Reduce / SumM. The marked-prime size enters
through `markedWeight_le`, `sum_inv_marked_le`, `marked_bounds` and the literals
`(1 + 2 L^{1/5})^K`, `exp(2 K L^{1/5})`, all of which become powers of L. Note that patching
`TI_bound` alone, as S23-2 proposed, is not enough: the crude bound V >= 1/Z is also consumed
inside `abs_fcop_le` and `prod_one_add_two_le`.

---

## 3. Patch (ii): Rankin with Mertens' second theorem  (`GRHConsequences/Rankin.lean:38`)

### 3.1 What fails verbatim `[X]`

`smooth_rpow_sum_le` bounds the sum of n^{eta_R - 1} over N_0-smooth n by exp(4e(1 + log N_0)),
using `harmonic_le_one_add_log` on every Euler factor. In `E1.lean` (`term2_bound`) this is
multiplied by the Rankin saving (M^{1/10})^{-eta_R}, eta_R = 1/log N_0. With N_0 = Z =
exp(L^{1-eta}) the saving is exp(-L^{eta}/140) while the verbatim bound is exp(4e L^{1-eta}):
the product is never small (negative control `B5`, log L = 50, 2*10^4, 2*10^6).

### 3.2 The replacement

**Lemma 3.1 (Rankin-Mertens) `[T]`.** Let Z >= 100 and eta_R = 1/log Z. Then

    prod_{p <= Z} (1 - p^{eta_R - 1})^{-1} <= C_R (log Z)^e,
    C_R = exp( e (M + 1/log^2 Z) + 2.58 ) <= 30.6.

*Proof.* Put x_p = p^{eta_R - 1}. Since p^{eta_R} <= Z^{1/log Z} = e, x_p <= e/p; also
x_p < 1 and, as eta_R <= 1/2, x_2 <= 2^{-1/2} and x_3 <= 3^{-1/2}. For 0 <= x < 1,
-log(1 - x) <= x + x^2 / (2(1 - x)), and 1/(2(1 - x_p)) <= 1/(2(1 - 2^{-1/2})) = 1.7071. Hence

    sum_{p<=Z} -log(1 - x_p) <= e sum_{p<=Z} 1/p + 1.7071 sum_p x_p^2,
    sum_p x_p^2 <= 1/2 + 1/3 + e^2 sum_{p>=5} p^{-2} = 0.83334 + 7.38906 * 0.091137 <= 1.5068,

1.7071 * 1.5068 <= 2.58, and Lemma 2.3 bounds the first sum by log log Z + M + 1/log^2 Z. QED

(Checked against the exact product for Z = 10^2, ..., 10^6 with eta_R = 1/log(Z+1): the logarithm
of the exact product is 3.34 ... 4.48, the new bound 7.57 ... 10.44, the verbatim bound
61.1 ... 161.1; sum_p x_p^2 <= 0.75. Group `B5`.)

**Theorem 3.2 (E1 at Z = exp(L^{1-eta})) `[T*]`.** With Lemma 3.1 in place of
`smooth_rpow_sum_le`, `term2_bound` reads

    (M^{1/10})^{-eta_R} C_R (log Z)^e <= C_R L^{e(1-eta)} exp(-L^{eta}/140),

which is <= L^{-A} for every fixed A once L^{eta} >= 140 (A + e) log L (1+o(1)). `[N]` For the
blueprint's use the threshold is log10 L >= 7094.22 (row T2 of `B4`; S24-3 reported 7094.17 with a
slightly different constant). The true Euler product is of size (log Z)^{e + o(1)}: the exponent e
is the correct order for this choice of eta_R and cannot be removed without changing eta_R.

---

## 4. Patch (iii): operator numerics

### 4.1 The exact low_term budget is 2 Delta_op R (Catch B) `[T]`

In `H/Memory/Numerics.lean` the trace of the 2R-fold product is split by the memory rank s. The
two elementary inequalities needed are the following (E = E_0, A = A_op = E + Delta, nu, C_s as in
Section 1; all exponents of L).

**Lemma 4.1 (low rank).** Let M_0 = (nu + C_s + A) / (2 Delta - d) with 2 Delta > d, and
0 <= s <= R/M_0. Then

    nu s + (d/2) R + (C_s + A) s - 2 A R  <=  -2 R E - (d/2) R.

*Proof.* The left side minus the right side equals s (nu + C_s + A) - R (2 Delta - d), which is
<= 0 exactly when s <= R/M_0. QED

**Lemma 4.2 (high rank).** If alpha_1 C_0 >= nu + M_0 (2 C_s + 2 E + d) and s >= R/M_0, then

    nu s + C_s (2R + 1) - alpha_1 C_0 s  <=  -2 R E - d R + C_s.

*Proof.* s (nu - alpha_1 C_0) <= -s M_0 (2 C_s + 2E + d) <= -R (2 C_s + 2E + d). QED

Both are applied with d R >= C_s + 10, which holds for large L. Lemma 4.1 is the algebra of
`low_term`: each of the s special positions exchanges a signed factor L^{-A} for an absolute factor
L^{C_s}, there are at most L^{nu s} configurations, and 2R factors are present, so the available
budget is 2 Delta R, not Delta R as in S23-2. The S23-2 value of M_0 is therefore exactly twice
the necessary one (ratio 2.000431 in `B6`): it was wasteful, not wrong, and the correct value
*lowers* C_0. Exact checks at R = 10^5, 10^6, 10^8 for four programs, with two negative controls
each (M_0/2 breaks the low-rank inequality; 0.9 C_0 breaks the high-rank one): group `B6`.

### 4.2 Bad2: E_bad and the gap recursion (Catch C) `[T*]`

Source facts (`TypeII/GoodRem`, `BadCover.lean:116-118`): the Good2 threshold is theta2 and the
Bad2 window is delta2 = 100 / (size of the primes of the critical band i*); the set of pairs is
`card_Tt`: |Tt(s)| = (J+1)^{2K} (prod_{j in s} |P_j|)^2; `eps2_le` needs
theta2^{-1} |Tt| delta2 to be small. In the polylog regime theta2 = L^{-E_theta} (the operator side
needs theta2 <= L^{-(K m + 2 A_op + d)}), |P_j| <= L^{(1+eps) C_j}, and the removal of bad states
costs the factor 2 F^2 (1 + #Jset mu) L^{A_G} <= L^{E_bad}: F = L (the program keeps the source
value here; F = L^{eta} would lower E_bad by 2 - 2 eta, which is immaterial), #Jset <= 16Y + 3,
mu = 12 Q^3 / Y, so 1 + #Jset mu <= 1 + 228 L^{3 A_0}, and A_G = A_Q + j + d (sum over the scales
d_0). Term by term:

    C_i >= E_theta + E_bad + 2 K j + 2 (1 + eps) S_{i-1} + d      (i = 0, ..., K-1; S_{-1} = 0),
    E_bad = 3 A_0 + 2 + A_G + d.                                                       (4.1)

The constant 2 in front of S_{i-1} is exact (pairs of sub-products). (4.1) is the origin of the
growth rate gamma = 3 + 2 eps of the tower and is certified for every i (rows C14, C15 of the
certificate; minimal slack 1.4734 at i = 1 for the headline tower). S23-2 had dropped E_bad from
the recursion; S24-3 restored it; the value 20.7182 is reproduced.

### 4.3 The arc integral: x = 0 versus x != 0, and what "2.001" can mean (Catch D/F)

Major arcs of the source (`Operators/Kernel.lean:23-29`): the union over 1 <= k <= Q = L^{A_0},
(h,k) = 1, of the intervals |theta - h/k| <= w, w = 2Q/Y; I(x) is the integral of e(theta x) over
this set. The only bound ever used in the source is |I(x)| <= 12 Q^3 / Y for all real x
(`H/Arc/Brace.lean:222`), the measure of the arcs.

**Lemma 4.3 (closed form) `[T]`.** Suppose Y > 4 Q^3 (the arcs are then pairwise disjoint). For
integer x,

    I(0) = 2 w sum_{k<=Q} phi(k) <= 4 Q^3 / Y,
    I(x) = ( sum_{k<=Q} c_k(x) ) sin(2 pi w x) / (pi x)        (x != 0),

where c_k(x) = sum_{d | (k,x)} mu(k/d) d is Ramanujan's sum, |c_k(x)| <= (k,x), and

    sum_{k<=Q} |c_k(x)| <= Q tau_Q(x),    tau_Q(x) = #{ d <= Q : d | x }.

*Proof.* On the arc around h/k, e(theta x) = e(hx/k) e(beta x); integrating over |beta| <= w gives
sin(2 pi w x)/(pi x) (2w if x = 0), and the sum over h gives c_k(x). Finally
sum_{k<=Q} (k,x) <= sum_{k<=Q} sum_{d | (k,x)} phi(d) = sum_{d | x, d <= Q} phi(d) floor(Q/d)
<= Q tau_Q(x). QED

(Checks `B7`: Ramanujan's formula against the definition for k <= 40, |x| <= 60; the closed form
against direct numerical integration; the pointwise bound for seven (Q, Y).)

**Corollary 4.4 (pointwise split).** |I(0)| is of exact order Q^3/Y, while for x != 0,
|I(x)| <= Q tau_Q(x) min(2w, 1/(pi |x|)) <= 4 Q^2 tau_Q(x) / Y.

* `[X]` An unsplit bound of order Q^2/Y cannot hold: I(0) Y / Q^2 = 4 sum_{k<=Q} phi(k) / Q grows
  linearly in Q (between 1.2 Q and 2 Q in the tested range, asymptotically (12/pi^2) Q; negative
  control `B7`). The x = 0 term must be kept at Q^3/Y. In the
  kernel it sits exactly on the indicator event det = D_p (b - a), where it is harmless.
* `[X]/[N]` For x != 0 the pointwise bound is Q^{2+delta}/Y only if tau_Q(x) <= Q^{delta} for
  *all* |x| <= 11 Y. The trivial bound is tau_Q(x) <= Q, which gives nothing; the divisor bound
  tau(x) <= exp((log 2 + o(1)) log x / log log x) gives Q^{0.001} only when
  log log L >= 690 C_tot / A_0, i.e. for L beyond a double exponential of about 10^11 (N beyond a
  triple exponential). Moreover tau_Q(x) really is large: for x a product of the primes below
  C_tot log L the number of divisors below Q is Q^{1-o(1)} unless log log L >> log C_tot. So
  "a_pt = 2.001" as a pointwise statement is not available at any N relevant to the other
  thresholds.

**Lemma 4.5 (I3: the l^1 bound) `[T]`.** For Y > 4 Q^3 and X_0 = 11 Y,

    sum_{0 < |x| <= X_0} |I(x)|  <=  (2/pi) Q (1 + log Q) (2 + log(139 Q))  =: Lambda_1(Q),

independently of Y.

*Proof.* By Lemma 4.3 the sum is at most 2 Q sum_{d<=Q} sum_{1<=y<=X_0/d} min(2w, 1/(pi d y))
(write x = d y for each divisor d <= Q of x). The inner sum is (1/(pi d)) sum_y min(2 pi w d, 1/y)
<= (1/(pi d)) (2 + log(2 pi w X_0)): the terms with y <= 1/(2 pi w d) contribute at most 1, and
the remaining ones at most 1 + log(2 pi w d X_0 / d). Here 2 pi w X_0 = 44 pi Q <= 139 Q, and
sum_{d<=Q} 1/d <= 1 + log Q. QED

(Checks `B7`: the exact l^1 norm is 2.45, 4.80, 8.24, 12.78, 18.26 for Q = 2, 3, 5, 8, 12 against
Lambda_1 = 16.4, 32.2, 71.0, 141.4, 250.8, and against the source's count-times-sup value
2.1*10^3 ... 4.6*10^5: a factor 4*10^-5 at Q = 12.)

**Theorem 4.6 (the absolute kernel row sum) `[T*]`.** In `absKerSum_le` (`H/Abs/Sup.lean:240-290`)
the row sum over z' with D_p | det(z,z') is bounded by 16 (indicator part, `card_det_eq_le`) plus
16 (16 Y + 1) arcBd <= 3840 Q^3 =: kap1 - 16. Since a, b, D_p are fixed along the row, x =
det(z,z')/D_p - b + a is an integer with |x| < 11 Y, and each value of the determinant is taken by
at most 16 positions z', the arc part is in fact at most

    16 ( I(0) + sum_{0<|x|<11Y} |I(x)| ) <= 16 ( 4 Q^3 / Y + Lambda_1(Q) ) <= 16 + 16 Lambda_1(Q).

So kap1 may be replaced by 32 + 16 Lambda_1(Q) = O(Q log^2 Q) <= L^{(1+delta) A_0}, and the
exponent of the absolute operator bound becomes

    C_s = 1.001 A_0 + m K + d      (instead of 3 A_0 + m K + d).

`[T]` for the inequality, `[T*]` for its insertion (the lemma `absKerSum_le` and the definition of
`kap1` change; `Cs = max(Cs2, Cs3)` in `H/Abs/AbsFinal.lean` inherits it). The condition
32 + 16 Lambda_1(Q) <= Q^{1.001} holds for log L >= 10^4.

**Where 3 is kept.** The linked arc rows (`H/Rows/ArcTable.lean:117-124`), the Bad2 removal
(mu = 12 Q^3 / Y) and the unlinked collision term (`kerSum <= 3280 Q^3`) are sup-times-count
estimates over sparse sets of positions; the l^1 argument does not apply verbatim, so the program
keeps a_pt = 3 there. None of them is a binding constraint (Section 6).

---

## 5. Three further tightenings of valid but lossy steps

### 5.1 I1: Cauchy-Schwarz with the l^2 norm of the cofactor weight

The Type II reduction (`TypeII/Reduction.lean:278`, `norm_sum_cS_sq`) proves
|sum_q c(q) S_Y(q)|^2 <= (N/Y) Q_Y using only |c| <= 1 and the number of q.

**Lemma 5.1 `[T]`.** For any complex c(q), S(q) on a finite set,
|sum_q c(q) S(q)|^2 <= (sum_q |c(q)|^2) (sum_q |S(q)|^2). In the application q < T := N/Y with
log T >= L/2, and the two weights are c_P = indicator of primes and
c* = 1[q > sqrt N] 1[P^-(q) > Z] / (V log q), V = prod_{p<=Z}(1 - 1/p). Then

    sum_{q<T} c_P(q)^2 = pi(T) <= 1.25506 T / log T <= 2.6 T / L,
    sum_{q<T} c*(q)^2 <= (2T / log Z) (2 log Z / (L/2))^2 = 32 T L^{-1-eta}.

*Proof.* The first is Cauchy-Schwarz. pi(T) <= 1.25506 T / log T is Rosser-Schoenfeld (checked to
10^6 in `B8`). For c*: the number of integers in an interval of length T without prime factor
below Z is at most (T + Z^2)/G(Z) by the large sieve (Montgomery-Vaughan), where
G(Z) = sum_{q<=Z} mu^2(q)/phi(q) >= log Z; as Z^2 <= T this is <= 2T/log Z. On the support,
c* <= 1/(V log q) <= 2 log Z / (L/2), using 1/V <= 2 log Z. QED

(Checks `B8`: G(Z) >= log Z for Z <= 2*10^4; the interval count for T up to 4*10^5 and three
starting points, maximal ratio 0.28; the l^2 masses on q <= 10^6.)

**Consequence `[T*]`.** In `typeII_of_QYBound` (`TypeII/Assembly.lean:35`) the requirement on the
saving in Q_Y << X Y L^{-A_Q} drops by one:

    A_Q = 2 A_T3 - 1 + dY      (3.005 instead of 4.005).

Both weights save L (c* even saves L^{1+eta}); only the statement of `norm_sum_cS_sq` changes.

### 5.2 I2: the sum over the scales d_0 is weighted, not counted

In `minorArcBound_of` (`TypeII/Minor/Main.lean:186`) the forms <f_{l_0}, A f_{l_0}> are summed over
the dyadic scales l_0 of the shared product d_0, each being bounded by Proposition 4.3
(`prop43`): |<f, A f>| <= nnA(f)^{1-theta} (C_cl F^2 |trace|)^{theta}, theta = 1/(2R), with
nnA(f) <= 16 F^2 U (W+1) from `nnA_le` (`TypeII/Minor/Norm.lean:131`) *for every scale*, the
latter resting on wA sum_{pl} 1/d(pl) <= 1 over all prime lists pl. The number of scales is
L^{j+o(1)} in the polylog regime (d is a product of K(J+1) primes), which is the "+ j" in E_0.

Source facts: `fA` (`TypeII/Minor/Abs.lean:121`) vanishes unless the marked part of the position
equals d(pl), and the operator acts on scale l_0 only when d_0 <= sharedProd < 2 d_0. Hence only
lists with d(pl) in the window W(l_0) = [d_0 Y/2, 16 d_0 Y), d_0 = 2^{l_0}, contribute to scale l_0.

**Lemma 5.2 `[T]`.** Let nu(l_0) := wA sum_{pl : d(pl) in W(l_0)} 1/d(pl). Then
(a) sum_{l_0} nu(l_0) <= 5; (b) if B_0, T_0 >= 0 and, for each of n_s scales,
|<f_{l_0}, A f_{l_0}>| <= (B_0 nu(l_0))^{1-theta} T_0^{theta}, then

    sum_{l_0} |<f_{l_0}, A f_{l_0}>| <= 5 n_s^{theta} B_0^{1-theta} T_0^{theta}.

*Proof.* (a) The windows have ratio 32 = 2^5 and consecutive windows are shifted by a factor 2, so
every d lies in at most 5 of them; the total mass is <= 1. (b) Hoelder with exponents 1/(1-theta)
and 1/theta: sum nu^{1-theta} <= n_s^{theta} (sum nu)^{1-theta}. QED

Since n_s <= L and theta = 1/(2R) = L^{-1/2}, n_s^{theta} -> 1. (In the source the summand carries
the normalisation 2^{-l_0}; B_0 and T_0 are the normalised, scale-independent bounds.) (Checks `B9`: every d lies in at
most 5 windows for 4000 random exact rational (d, Y); a toy family of 116,281 lists has 13 active
scales and total mass exactly 5 against the count 13.)

**Consequence `[T*]`.** With nnA(f_{l_0}) <= 16 F^2 U (W+1) nu(l_0) (the same proof as `nnA_le`,
restricted to the window), the factor "number of scales" disappears:

    E_0 = A_Q + 2 eta + dS      (3.008 instead of 3.507; 4.008 instead of 4.507 without I1).

The good-state removal keeps A_G = A_Q + j + d: there the sum over scales is not of Hoelder type.

### 5.3 I4: the threshold exponent of the exceptional characters is half the truncation exponent

`final_algebra` (`TypeII/Major/FinalAlgebra.lean:17-31`) has three hypotheses:

    hP1:  Q^8 L^3 L^{-E}     <= L^{-A_Q}     (truncation tail, T = L^E)
    hP2:  Q^8 L^3 (L^{-E})^2 <= L^{-A_Q}     (characters outside the exceptional set X)
    hP3:  Q^7 L^3 ex^2       <= L^{-A_Q}     (characters in X; ex is the (E1) saving)

and the source uses the same E = 8 A_0 + 3 + A_Q in hP1 and hP2. The bound `boff_le` for
`majBoff = 4 Y (theta R + (1 + 4 C_eta + 16 pi Q + 2 pi T)(rho - 1)) V'` is proved with
theta R <= L^{-E} and rho - 1 = L^{-2E}/2.

**Lemma 5.3 `[T]`.** Let E_T = 8 A_0 + 3 + A_Q and E_B = E_T / 2. If T = L^{E_T},
rho - 1 = L^{-(E_T + E_B)}/2, theta R <= L^{-E_B} and Q <= L^{E_T}, then
majBoff <= 4 Y V' (2 + 4 C_eta + 18 pi) L^{-E_B}, and hP1, hP2 hold (both with equality).

*Proof.* (1 + 4 C_eta + 16 pi Q + 2 pi T)(rho - 1) <= (1 + 4 C_eta + 18 pi) L^{E_T} L^{-E_T-E_B}/2,
and Q^8 L^3 L^{-2 E_B} = L^{8 A_0 + 3 - E_T} = L^{-A_Q}. QED

**Proposition 5.4 (size of X) `[T]` given the source's moment bound.** With y_0 = L^{C_0}, band
ratio L^{eps C_0}, l = ceil(log(QN)/log y_0), R = ceil(eps C_0 log L / log rho),
theta = L^{-E_B}/(R+1), the count `majXc` = R Q l! (2^l + 1) theta^{-2l} satisfies

    log |X| <= (L / C_0) ( 2 E_T + 4 E_B + 1 + o(1) ) = (L / C_0)(4 E + 1 + o(1)),

against (6 E + 1 + o(1)) L / C_0 when E_B = E_T (the source records 6E + 3). The size condition
`ev_count` requires log |X| <= (1/10 - 2 eps') L - O(log L), where eps' is the exponent in (E2).

*Proof.* R <= 2.02 eps C_0 log L * L^{E_T + E_B}, so theta^{-2} <= L^{2 E_T + 4 E_B + o(1)};
l! (2^l + 1) <= (4 l)^l and l <= L; l = (1 + o(1)) L / (C_0 log L). QED

(Finite-L check `B10` at log L = 50, 200, 2*10^4, 2*10^6: log|X|/L = 0.0969 at
C_0 = 1.001 (6E+3)/0.098 and 0.0964 at C_0 = 1.001 (4E+3)/0.098, budget 0.098.)

**Constants of the major-arc constraint, made explicit.**

| variant | C_0^Maj | status |
|---|---|---|
| verbatim source: l = ceil(2L/log y_0), eps' = 1/100 | 2 (6E + 3) / 0.08 = 150 E + 75 | source constants |
| S23-2 / S24-3: l = ceil(log(QN)/log y_0), eps' = 1/1000 | 1.001 (6E + 3) / 0.098 | `[T*]`, two one-line changes |
| **I4: E_B = E/2** | **1.001 (4E + 3) / 0.098** | `[T*]`, Lemma 5.3 + Prop. 5.4 |
| informal notes Steps 4-5 (Mellin separation + grid in tau), E_B = E/2 | 1.001 (E + 3) / 0.098 | `[T*]`, not the formalized route |

The string 0.098 does not occur in the source: it is 1/10 - 2/1000, i.e. it presupposes (E2) with
eps' = 1/1000 instead of the source's 1/100 (admissible: (E2) holds for every eps' under GRH).
Likewise the factor 1.001 presupposes l = ceil(log(QN)/log y_0) instead of ceil(2L/log y_0).
Both changes were implicit in S23-2 / S24-3 and are stated here explicitly.

---

## 6. The certificate

### 6.1 Constraint list (exact; rows of `headline_certificates` in the results file)

C01 j < r;  C02 r < m;  C03 r + j < 1;  C04 A_w > 1;  C05 A_T3 >= A_w + 1;
C06 A_Q > 2 A_T3 - sigma_c;  C07 E_0 >= A_Q + 2 eta + s_j;  C08 2 Delta_op > d;  C09 A_0 > A_op;
C10 K j >= m + 2 A_op + d;  C11 E_theta >= K m + 2 A_op + d;  C12 A_G >= A_Q + j + d;
C13 E_bad >= 3 A_0 + 2 + A_G + d;  C14-C15 the gap recursion (4.1) for every i;
C16 C_{i+1} >= (1+eps) C_i;  C17 C_s >= a_abs A_0 + m K + d;  C18 nu >= 2(r+m) + d;
C19 Lemma 4.1;  C20 Lemma 4.2;  C21 arc table;  C22 0.2 S_{K-1} >= arc-table exponent;
C23 unlinked collisions;  C24 S_{K-1} > 3 A_0 (disjoint arcs);  C25 C_0 >= C_0^Maj;
C26 S_{K-1} >= 2 K j + 2 E_bad + d (Good1 measure);  C27 C_tot >= (1+eps) S_{K-1}.

All 27 rows are verified with exact rational arithmetic for each certified tower (group `A.cert`).

### 6.2 Results (eps = 0.01; minimised over K and Delta_op on a 0.001 grid)

| levers | K | Delta_op | C_0 (binding) | C_tot | log10 |
|---|---|---|---|---|---|
| none (S24-3 program, a_abs = 3) | 20 | 0.232 | 7700 (Item 3) | 10,302,553,123,918 | 13.013 |
| I3 | 20 | 0.232 | 3586 (Item 3) | 4,819,899,563,339 | 12.683 |
| I2 | 18 | 0.232 | 6231 (Item 3) | 914,470,058,140 | 11.961 |
| I1 | 16 | 0.234 | 4874 (Item 3) | 78,474,148,304 | 10.895 |
| I1 + I2 | 14 | 0.234 | 3725 (Item 3) | 6,580,469,742 | 9.818 |
| I1 + I2 + I3, blueprint major-arc constant | 14 | 0.208 | 1977 (Item 3 = Major) | 3,510,458,220 | 9.545 |
| **I1 + I2 + I3 + I4** | **14** | **0.234** | **1768 (Item 3)** | **3,143,391,625** | **9.497** |
| I1 + I2 + I3, verbatim source major-arc constants | 14 | 0.086 | 4691 (Major) | 8,276,185,645 | 9.918 |

Headline tower (K = 14, eps = 0.01, Delta_op = 0.234): A_Q = 3.005, E_0 = 3.008, A_op = 3.242,
A_0 = 3.243, E_maj = 31.949, E_theta = 13.4981, E_bad = 15.2332, E_base = 42.7034,
C_s = 10.260343, M_0 = 33.136232; lower bounds for C_0: 1766.1948 (Item 3), 1335.9877 (major
arcs, I4), 42.7034 (Bad2), 39.9701 (arc table), 12.9711 (unlinked); C_0 = 1768;
C_1, ..., C_13 = 3615.54, 10919.28, 32977.33, 99594.82, 300786.32, 908404.76, 2743473.23,
8285563.49, 25023230.30, 75572657.83, 228236983.90, 689298515.07, 2081750445.36;
C_tot = 3,143,391,625.

Dependence on eps (same levers): 2,882,760,184 (eps = 0.001), 3,143,391,625 (0.01),
4,588,513,098 (0.05), 17,399,450,586 (0.2), 4,344,390,430,751 (1).
Keeping K = 20 with all four levers gives 1,912,040,579,503: the gain is in K, not in C_0.

**Answer to the question of the contract.** The integer 7,365,322,096,325 is confirmed as the
exact value of the K = 20 program. Tightening valid inequalities pushes C_tot below 10^10:
3,143,391,625 `[T*]` (below 10^12 already with I1 alone or I2 alone). All four tightenings are
field-independent and apply verbatim to F_q[T].

### 6.3 The minimal K

**Proposition 6.1 `[T]` (statement about the program).** In any instance of the program with
j < 1/2 < m and positive slacks,

    K > 17 - 4 sigma_c + 2 s_j / j,      sigma_c in {0, 1},  s_j / j in {1, 0}.

Hence K >= 20 without I1, I2; K >= 16 with I1; K >= 18 with I2; **K >= 14 with I1 and I2**, and
each bound is attained.

*Proof.* K j >= m + 2 A_op + d > 1/2 + 2 E_0, and E_0 > A_Q + s_j > 2 A_T3 - sigma_c + s_j >
4 - sigma_c + s_j because A_T3 > A_w + 1 > 2. So K j > 8.5 - 2 sigma_c + 2 s_j; divide by j < 1/2.
Attainment: the certified towers. QED

So K = 13 is infeasible in this accounting even in the limit of vanishing slacks (negative
control `A.kmin`), and K = 14 is feasible. To go below 14 one must beat one of: A_w > 1,
the O(L) Type II boxes (A_T3 = A_w + 1), the exponent 1 saved by Lemma 5.1, or the square root in
the Schur test (j < 1/2 < m). The entry "K >= 20 (with Z = exp(L^{0.999}) + nnA_le_rough)" of the
knowledge base is correct for the accounting A_Q > 4, E_0 > 4.5 and is superseded by
Proposition 6.1 once Lemmas 5.1 and 5.2 are admitted.

---

## 7. Thresholds `[N]`

| condition | log10 L at least |
|---|---|
| T1 Type I level (2.2), C_1 = 10 | 7,117.65 |
| T2 (E1) with Rankin-Mertens | 7,094.22 |
| T3 `Major/Final.lean:58` (on-X term), headline / S24-3 program | 7,861.84 / 8,016.39 |
| T4 memory cutoff 2^{cut} against L^{(2R+1)(...)}, headline / S24-3 program | 15,175.74 / 18,942.47 |
| T5 absorbing the L-independent constant 36 * 48^K * C^2 into L^{d}, d = 10^-4 | 1.76*10^6 / 2.50*10^6 |

T1-T3 reproduce the S24-3 figures (6474-8016) up to modelling constants. T4 and T5 were not
listed by S24-3 and are larger: with the slack d = 10^-4 used throughout the program, the
constant of the linked indicator table (about 10^176 for K = 14, eps = 0.01, driven by
V_i^{-3K/2} with V_i = log(1+eps)/2) is absorbed only for log10 L >= 1.76*10^6, i.e.
N >= exp(10^{1.76*10^6}). Raising that single slack to 10^-2 brings T5 down to about 1.8*10^4 at
a cost below 1% in the exponents; this trade was not optimised here. The S24-3 statement
"log10 L_0 = 8016" should therefore be read as a lower bound for N_0, not as its value.
Remark: Z = exp(L / (log L)^3) in place of exp(L^{0.999}) keeps every step above (the Type I
level is N^{o(1)}, F^2 = (log L)^6) and replaces all L^{eta}-thresholds by (log L)^3-thresholds.

---

## 8. Status table

| item | status |
|---|---|
| Lemmas 2.1, 2.2, Prop. 2.4, Lemma 3.1, Lemmas 4.1-4.5, 5.1-5.3, Prop. 5.4, Prop. 6.1 | `[T]` |
| Patch (i) Type I with R = ceil(C_1(A) log L) (Theorem 2.5) | `[T*]` |
| "R_fix = ceil(10 log L)" for the blueprint's A <= 6.03 | `[T*]`; for all A: `[X]` |
| Patch (ii) Rankin-Mertens in E1 (Theorem 3.2) | `[T*]` |
| Patch (iii) low_term factor 2; E_bad = 20.7182 and gap recursion | `[T]` algebra, `[T*]` insertion |
| Pointwise a_pt = 2.001 for x != 0 | `[X]` at any relevant N |
| Row-sum exponent a_abs = 1.001 (I3) | `[T]` inequality, `[T*]` insertion |
| C_tot = 7,365,322,096,325 as the value of the K = 20 program | `[T]` (arithmetic), theorem `[T*]` |
| C_tot = 3,143,391,625 with K = 14 (I1-I4) | `[T*]` |
| K <= 13 | `[X]` within this accounting |
| N_0 | `[N]` |

Not claimed: a compiled Lean patch; the equidistribution ladder of the list primes (S23-2 states
it with steps 0.005 k, whereas the source's argument needs steps below 1 - r - j); any
improvement of the growth rate gamma = 3 + 2 eps of the tower; a = 1.

Open levers, recorded but not used: (a) a hybrid of Lemmas 4.1 and 4.2 (signed bound on the
factors untouched by the coincidences) would reduce the Item 3 constraint to about
(nu + C_s + A_op)/alpha_1, i.e. C_0 of order 10^2 - it needs a new argument mixing operator-norm
and entrywise bounds; (b) a sieve-weighted dispersion in place of Lemma 5.1; (c) orthogonality
between Type II boxes. None is asserted.
