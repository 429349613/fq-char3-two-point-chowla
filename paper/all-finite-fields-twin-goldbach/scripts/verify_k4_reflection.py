"""Finite checks for the overlapping-pair and disjoint-row reflection proof.

Run with Python 3.10+ without -O. Uses only integers and fractions. These
checks concern finite identities and parameter ranges, not asymptotic bounds.
Polynomials are coefficient tuples, constant term first, over F_3.
"""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import product


Q = 3
ONE = (1,)


def trim(p):
    while p and not p[-1]:
        p = p[:-1]
    return p


def add(p, r, sign=1):
    n = max(len(p), len(r))
    return trim(tuple((x + sign * y) % Q for x, y in
                      zip(p + (0,) * (n - len(p)), r + (0,) * (n - len(r)))))


def mul(p, r):
    out = [0] * (len(p) + len(r))
    for i, x in enumerate(p):
        for j, y in enumerate(r):
            out[i+j] = (out[i+j] + x*y) % Q
    return trim(tuple(out))


def divide(p, r):
    a = list(p)
    inv = pow(r[-1], -1, Q)
    quotient = [0] * max(0, len(p)-len(r)+1)
    for i in reversed(range(len(quotient))):
        factor = a[i+len(r)-1] * inv % Q
        quotient[i] = factor
        for j, x in enumerate(r):
            a[i+j] = (a[i+j] - factor*x) % Q
    return trim(tuple(quotient)), trim(tuple(a))


@cache
def gcd(p, r):
    while r:
        p, r = r, divide(p, r)[1]
    return tuple(x * pow(p[-1], -1, Q) % Q for x in p)


@cache
def monics(n):
    return tuple(x + ONE for x in product(range(Q), repeat=n))


@cache
def units(m):
    return tuple(trim(x) for x in product(range(Q), repeat=len(m)-1)
                 if gcd(trim(x), m) == ONE)


def digits(p, r, h):
    """Coefficients of T^(-h),...,T^(-1) in p/r."""
    a = divide((0,) * h + p, r)[0]
    return (a + (0,) * h)[:h]


@cache
def ramanujan(m, x):
    """Direct sum of cubic roots of unity, counted in the integral basis."""
    if m == ONE:
        return 1
    v = digits(x, m, len(m)-1)[::-1]
    counts = [0] * Q
    for w in units(m):
        counts[sum(a*b for a, b in zip(w, v)) % Q] += 1
    assert counts[1] == counts[2]
    return counts[0] - counts[1]


def disjoint_checks(counts):
    # Distinct primes of degrees 1, 2 and 3. Include an actual four-row
    # profile of degree 2: T(T+1) together with the three quadratics.
    primes = ((0, 1), (1, 1), (2, 1), (1, 0, 1), (2, 1, 1),
              (2, 2, 1), (1, 2, 0, 1), (2, 2, 0, 1))
    profiles = ((), (0,), (0, 1, 2), (0, 1, 3, 4, 5), (3, 6))
    for indices in profiles:
        D = ONE
        Bcoef = [1] + [0]*5
        mucoef = [1] + [0]*5
        for idx in indices:
            p = primes[idx]
            D = mul(D, p)
            d = len(p)-1
            for k in range(d, 6):
                Bcoef[k] += Bcoef[k-d]
            for k in reversed(range(d, 6)):
                mucoef[k] -= mucoef[k-d]
        # Use all products of the remaining primes up to degree five.
        xs = {ONE}
        for idx, p in enumerate(primes):
            if idx in indices:
                continue
            for x in tuple(xs):
                while len(x)+len(p)-2 <= 5:
                    x = mul(x, p)
                    xs.add(x)
        allowed = [[m for m in monics(r) if gcd(m, D) == ONE] for r in range(6)]
        for x in xs:
            assert gcd(x, D) == ONE
            # Direct enumeration of divisors versus primitive characters.
            divs = [sum(not divide(x, f)[1] for f in monics(r)) for r in range(6)]
            delta = [now - prev for now, prev in zip(divs, [0] + divs)]
            restricted = [Fraction(sum(ramanujan(m, x) for m in allowed[r]), Q**r)
                          for r in range(6)]
            for r in range(6):
                assert restricted[r] == sum(Fraction(Bcoef[i], Q**i)*delta[r-i]
                                            for i in range(r+1))
                assert delta[r] == sum(Fraction(mucoef[i], Q**i)*restricted[r-i]
                                       for i in range(r+1))
                counts["two inverse coefficient identities"] += 1
            for B in range(1, 4):
                L = len(x)-B
                if not 1 <= L <= B:
                    continue
                # deg x = L+B-1. Reconstruct from the fully reflected side,
                # including negative lower indices and the ell-h = 0 term.
                rhs = Fraction()
                for i in range(1, B+1):
                    for ell in range(max(0, L-i), L+i):
                        for h in range(ell+1):
                            rhs += Fraction(Bcoef[i]*mucoef[h], Q**(i+h))*restricted[ell-h]
                assert sum(restricted[L:B+1]) == rhs, (D, x, L, B)
                counts["disjoint telescoping intervals"] += 1


def linear_rank(rows):
    basis = {}
    for row in rows:
        v = list(row)
        for i in range(len(v)):
            if not v[i]:
                continue
            if i not in basis:
                basis[i] = [x * pow(v[i], -1, Q) % Q for x in v]
                break
            v = [(x-v[i]*y) % Q for x, y in zip(v, basis[i])]
    return len(basis)


def thin_rank_checks(counts):
    for H in range(1, 5):
        for b in range(H):
            for B1, B2 in product(monics(b), repeat=2):
                G = gcd(B1, B2)
                X, Y = divide(B2, G)[0], divide(B1, G)[0]
                length = H+b-(len(G)-1)
                rows = [((0,)*i + p + (0,)*H)[:length] for p in (X, Y) for i in range(H)]
                assert linear_rank(rows) == length
                counts["thin pair full ranks"] += 1
                if H > 3:
                    continue
                v = list(product(range(Q), repeat=H))
                sizes = Counter(len(add(mul(t, X), mul(u, Y), -1)) for t, u in product(v, repeat=2))
                assert sizes[0] == Q**(2*H-length)
                for J in range(length+2):
                    nonzero = sum(n for s, n in sizes.items() if 0 < s <= length-J)
                    assert nonzero == sizes[0]*(Q**max(0, length-J)-1)
                    counts["thin pair nonzero shift counts"] += 1


@cache
def inverse(p, m):
    return next(u for u in units(m) if divide(mul(p, u), m)[1] == ONE)


def thin_hit_checks(counts):
    # After removing V, pi does not divide V. Check the rational shift
    # theta/pi directly, including a constant C, tiny moduli and J>H.
    for a in range(1, 4):
        for H in range(1, a+1):
            for pi in ((0, 1), (1, 1), (1, 0, 1), (1, 2, 0, 1)):
                d = len(pi)-1
                if not a-H < d <= a:
                    continue
                for v in range(a-d+1):
                    h = H-v
                    for C in monics(a-d-v):
                        A = mul(C, pi)
                        for m in ((0, 1), (1, 1), (0, 0, 1), (1, 0, 1)):
                            if gcd(A, m) != ONE:
                                continue
                            for w in units(m):
                                wprime = divide(mul(w, inverse(pi, m)), m)[1]
                                y = divide(mul(w, inverse(A, m)), m)[1]
                                assert wprime
                                phase = digits(y, m, h)
                                for z in product(range(Q), repeat=3):
                                    theta = trim((0,)*(a-H) + z)
                                    beta = digits(theta, A, h)
                                    coeff = tuple((x+y) % Q for x, y in zip(phase, beta))
                                    counts["rational shift phase tests"] += 1
                                    # The top digit twist can cancel only T^(-h).
                                    if any(coeff[1:]):
                                        continue
                                    num = add(wprime, mul(m, divide(theta, pi)[0]), -1)
                                    assert num and not divide(num, C)[1]
                                    counts["rational shift hits"] += 1


def tau(k, a, H, r, J):
    return min(2*k*H, k*(a+H)-r, max(0, r-(k-1)*(a-H)+J))


def exponent_checks(counts, k):
    prefixes = set()
    for a in range(1, 8):
        for H in range(1, a+1):
            for r in range(1, k*(a+H)+3):
                for J in range(2*k*H+2):
                    t = tau(k, a, H, r, J)
                    if t <= J:
                        assert min(J, 2*k*H, k*(a+H)-r) >= t
                        counts["weak or terminal parameters"] += 1
                    else:
                        B = k*(a+H)-t
                        assert 1 <= (k-1)*(a-H)+t-J <= r <= B
                        if a <= 4:
                            prefixes.update((a, H, t, j) for j in range(J, t))
                    for d in range(1, a+1):
                        if a-d >= H:
                            assert tau(k, a-d, H, r, J) + k*d >= t
                            counts["thick unrestricted shifts"] += 1
                        else:
                            assert (k-1)*(a+H) + d + J >= t
                            assert k*(a+H)-r >= t
                            counts["thin squared sums"] += 1
                        if d < H:
                            assert tau(k, a-d, H-d, r, J) + 2*k*d >= t
                            counts["numerator divisible shifts"] += 1
    for a, H, t, j in prefixes:
        B = k*(a+H)-t
        L = (k-1)*(a-H)+t-j
        assert 1 <= L <= B
        for i in range(1, B+1):
            for ell in range(max(0, L-i), L+i):
                for h in range(ell+1):
                    s = ell-h
                    if s == 0:
                        assert j >= t-i-h
                        counts["reflected zero moduli"] += 1
                        continue
                    for shift in (j, j+1):
                        new = tau(k, a, H, s, shift)
                        assert new >= t-i-h
                        counts["reflected exponents"] += 1
                        if s > k*(a+H):
                            assert new < 0
                            continue
                        # D plays the role of kappa*n. Test all positive
                        # integral cutoffs <= i, including the equality tie.
                        for D in range(1, i+1):
                            if 2*(t-new) <= D:
                                assert 2*(t-i-h-new) <= -D
                                counts["absorbed branches"] += 1
                            else:
                                assert 2*new//D < 2*t//D
                                counts["lower levels"] += 1


def main():
    if not __debug__:
        raise SystemExit("Run without -O so all assertions are active.")
    finite = Counter()
    disjoint_checks(finite)
    thin_rank_checks(finite)
    thin_hit_checks(finite)
    print("F_3[T], coefficients through degree 5, telescoping B<=3, thin H<=4, hits a<=3:")
    for name, n in sorted(finite.items()):
        print(f"  {name}: {n}")
    for k in (2, 3):
        counts = Counter()
        exponent_checks(counts, k)
        print(f"K_{2*k}, exponents 1<=H<=a<=7, R<=k(a+H)+2, J<=2kH+1, recursion a<=4:")
        for name, n in sorted(counts.items()):
            print(f"  {name}: {n}")
    print("PASS: finite identities and exponent tests only.")


if __name__ == "__main__":
    main()
