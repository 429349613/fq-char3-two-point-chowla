"""S276. Independent red-team certificates and exact F_3[T] experiments.

Run from the research root: py -3.14 -I -B theory/scouts/verify_s276_four_five_and_signed_cofactor_f3.py
No imported research code or input data. Arithmetic uses integers or Fraction.
"""
import ast
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from hashlib import sha256
from itertools import combinations, product
from math import comb, gcd
from pathlib import Path
from time import perf_counter_ns

COUNT = 0
LAST = 0
S = 10**36
STEP = 8
ORDER = 25


def require(ok, *witness):
    global COUNT
    if not ok:
        raise AssertionError(witness)
    COUNT += 1


def block(name):
    global LAST
    print("PASS", name, "checks", COUNT-LAST, "cumulative", COUNT, flush=True)
    LAST = COUNT


def ceildiv(x, y):
    return -((-x)//y)


def fmt(x, d=12):
    q, r = divmod(abs(x), 10**d)
    return ("-" if x < 0 else "")+f"{q}.{r:0{d}d}"


def include(label, bounds, d=12):
    l, h = bounds
    require(l <= h, label)
    print(f"  {label} in [{fmt(l*10**d//1, d)}, {fmt(ceildiv(h*10**d, 1), d)}]")


def audit_code():
    tree = ast.parse(Path(__file__).read_text(encoding="utf-8-sig"))
    for item in ast.walk(tree):
        if isinstance(item, ast.Constant):
            require(type(item.value) in (int, str, type(None), bool), item.lineno)
        if isinstance(item, (ast.BinOp, ast.AugAssign)):
            require(not isinstance(item.op, ast.Div), item.lineno)
        if isinstance(item, ast.Call) and isinstance(item.func, ast.Name):
            require(item.func.id not in {"eval", "exec", "float", "complex"})
        if isinstance(item, ast.BinOp) and isinstance(item.op, ast.Pow):
            require(not isinstance(item.right, ast.UnaryOp))
    require(__debug__)
    block("source syntax")


def mul_scaled(a, b):
    x, y = a
    z, t = b
    w = x*z, x*t, y*z, y*t
    return min(w)//S, ceildiv(max(w), S)


def plus_scaled(a, b):
    return a[0]+b[0], a[1]+b[1]


def scale(a, h):
    require(h >= 0)
    n, d = h.numerator, h.denominator
    return a[0]*n//d, ceildiv(a[1]*n, d)


def toq(a):
    return Q(a[0], S), Q(a[1], S)


def negate(a):
    return -a[1], -a[0]


def total(pairs):
    l = h = 0
    for x, y in pairs:
        l += x
        h += y
    return l, h


ZERO = 0, 0
ONE = S, S


@cache
def jet(j, u):
    """Taylor coefficients of g_j=b_j/u on the right of the knot, scaled outwards."""
    require(j >= 1 and u >= j)
    u = Q(u)
    if j == 1:
        value = scale(ONE, Q(1, u))
    elif u == j:
        value = ZERO
    else:
        k = ceildiv(u*STEP, 1)-1
        start = Q(k, STEP)
        left = jet(j, start)
        h = u-start
        value = left[-1]
        for co in reversed(left[:-1]):
            value = plus_scaled(co, scale(value, h))
        error = ceildiv(h**(ORDER+1)*S, 1-h)
        value = max(0, value[0]-error), min(S, value[1]+error)
    prev = jet(j-1, u-1) if j > 1 else [ZERO]*ORDER
    coeff = [value]
    for m in range(1, ORDER+1):
        a = plus_scaled(prev[m-1], negate(scale(coeff[-1], m)))
        coeff.append(scale(a, Q(1, m*u)))
    for lo, hi in coeff:
        require(-S <= lo <= hi <= S, j, u, lo, hi)
    return tuple(coeff)


def gj(j, u):
    return ZERO if u < j else jet(j, Q(u))[0]


def bj(j, u):
    return toq(scale(gj(j, u), Q(u)))


def part(u, first):
    return toq(total(gj(j, u) for j in range(first, u//1+1, 2)))


def integral(i, j, u, right):
    """Integral of g_i(v)g_j(u-v) from i to right, splitting at the exact endpoint."""
    u, right = Q(u), min(Q(right), Q(u)-j)
    lo = hi = 0
    x = Q(i)
    while x < right:
        h = min(Q(1, STEP), right-x)
        a, b = jet(i, x), jet(j, u-x)
        b = [negate(t) if k & 1 else t for k, t in enumerate(b)]
        sums = ZERO
        for m in range(ORDER, -1, -1):
            co = total(mul_scaled(a[k], b[m-k]) for k in range(m+1))
            sums = plus_scaled(scale(sums, h), scale(co, Q(1, m+1)))
        value = scale(sums, h)
        tail = ceildiv(S*h**(ORDER+2), 1-h)
        lo += value[0]-tail
        hi += value[1]+tail
        x += h
    require(0 <= hi and lo <= hi)
    return toq((max(0, lo), hi))


def lin_sum(*terms):
    l = h = Q(0)
    for c, (a, b) in terms:
        l += c*(a if c >= 0 else b)
        h += c*(b if c >= 0 else a)
    return l, h


@cache
def cost(u, edges=True):
    base = lin_sum(*[(c, bj(j, u)) for c, j in ((2, 4), (4, 5), (10, 6))])
    if not edges:
        return base
    return lin_sum((1, base), *[(Q(2*u, 3)*(1 if j == 3 else -1),
                                 integral(2, j-2, u, Q(2*u, 5))) for j in range(3, 7)])


def logq(x):
    """Enclose log x for 1 <= x <= 3 without transcendental library calls."""
    require(1 <= x <= 3)
    z = Q(x-1, x+1)
    power, lo = z, Q(0)
    for j in range(48):
        lo += Q(2*power, 2*j+1)
        power *= z*z
    return lo, lo+Q(2*power, 97*(1-z*z))


def red_sieve():
    for j in range(1, 20):
        for i in range(j*STEP, 19*STEP+1):
            jet(j, Q(i, STEP))
    for j in range(17):
        g = bj(2, 2+Q(j, 8))
        l = logq(1+Q(j, 8))
        require(g[0] <= l[1] and l[0] <= g[1])
    a, theta, tau = Q(2000, 12667), Q(8333, 50000), Q(2999, 6000)
    require(19*a < 3 and 6*theta < 1 and 2*tau < 1)
    for w in (17, 19):
        s, v = w*theta, w*tau
        c0 = cost(Q(1, a), w == 17)
        pad = Q((Q(1, 5)-a)**4, 108*a**5) if w == 17 else Q(0)
        c = c0[0]+pad, c0[1]+pad
        d, e = part(s, 2), part(v, 1)
        l = w*((1+c[1])*d[0]-2*c[1]*e[1]), w*((1+c[0])*d[1]-2*c[0]*e[0])
        odd = lin_sum((Q(2*w, tau), part(w, 5)))
        even = lin_sum((Q(2*w, tau), part(w, 6)))
        aa = lin_sum((w, integral(2, 3, w, Q(w, 3))))
        bb = lin_sum(*[(2*w, integral(2, j, v, Q(w, 3))) for j in range(1, v//1+1, 2)])
        end_odd = lin_sum((1, l), (-1, odd), (Q(1, 3*tau), aa), (-Q(1, 6), bb))
        end_even = lin_sum((1, l), (-1, even))
        for name, interval in (("C budget", c), ("L1", l), ("odd debit", odd),
                               ("even debit", even), ("A", aa), ("B", bb),
                               ("odd lower expression", end_odd), ("even lower expression", end_even)):
            include(f"w={w} {name}", interval, 14)
        if w == 17:
            require(end_odd[0] > Q(1686, 100000) and end_even[0] > Q(18133, 10000))
        else:
            require(odd[0] > Q(3692674277, 10**9) and odd[1] < Q(3692674284, 10**9))
            require(end_odd[0] > Q(15778, 100000) and end_even[0] > Q(23899, 10000))
    block("S272 independent power-series integration")



def half_degree_countermodel():
    """Positive density after compensating every subset with total length below 5."""
    # All mesh coordinates are multiples of 1/N. The interval for a density uses 1/U.
    N, U, step = 3000, 10**12, 10
    lo = [[0]*(10*N+1), [0]*N+[U]*(9*N+1)]
    hi = [x[:] for x in lo]
    for m in (2, 3, 4):
        a = [0]*(10*N+1)
        b = a.copy()
        for i in range(m*N+1, 10*N+1):
            k = i-N
            a[i] = a[i-1]+lo[-1][k-1]//k
            b[i] = b[i-1]+ceildiv(hi[-1][k], k-1)
            require(a[i] <= b[i], m, i)
        lo.append(a)
        hi.append(b)
    for i in (5, 6, 7, 8, 9, 10):
        for m in (2, 3, 4):
            a, b = bj(m, i)
            require(lo[m][i*N] <= U*a <= U*b <= hi[m][i*N])
    bl, bh = [0]*5, [0]*5
    for m in (3, 4):
        low = high = 0
        for i in range(5*N, (11-m)*N):
            j = 10*N-i
            low += 10*N*lo[m-1][j-1]//((i+1)*j)
            high += ceildiv(10*N*hi[m-1][j], i*(j-1))
        bl[m] = lo[m][-1]-high
        bh[m] = hi[m][-1]-low
        require(0 < bl[m] < bh[m] < U)
        print("  balanced", m, bl[m], bh[m], "/", U)
    require(hi[2][7*N] < 2*U)
    require(hi[3][8*N]+hi[2][6*N] < 3*U)
    require(92*hi[2][6*N]+98*hi[3][9*N] < 300*U)

    def least_product(m, r, c):
        if r <= m*N:
            return N**m
        if c <= N or r > m*c:
            return 0
        k = min((r-m*N)//(c-N), m-1)
        return c**k*N**(m-k-1)*(r-k*c-(m-k-1)*N)

    def volume(m, l, h, c0, c1, upper):
        z = 0
        for k in range(m+1):
            right = upper == (k % 2 == 0)
            t = (h if right else l)-m*N-k*((c0 if right else c1)-N)
            z += (-1)**k*comb(m, k)*max(0, t)**(m-1)
        return max(0, z)

    vl = vh = wl = wh = 0
    require(N % 3 == 0 and (N//3) % step == 0)
    for i in range(2*N, 10*N//3):
        j = 10*N-i
        c, d = min(i, 5*N-i-1), min(i+1, 5*N-i)
        lower = volume(4, j-1, j, c, d, False)
        upper = volume(4, j-1, j, c, d, True)
        require(lower <= upper)
        p = least_product(4, j-1, d)
        if p:
            vl += U*10*N*lower*4**4//(24*(i+1)*6*j**4)
            vh += ceildiv(U*10*N*upper, 24*i*6*p)
    for i in range(10*N//3, 5*N):
        j = 10*N-i
        wl += 10*N*lo[4][(j-1)*N//max(N, 5*N-i)]//((i+1)*j)
        wh += ceildiv(10*N*hi[4][ceildiv(j*N, max(N, 5*N-i-1))], i*(j-1))
    require(0 < vl < vh and 0 < wl < wh)
    print("  five factors V0, V4", vl, vh, wl, wh, "/", U)
    # Leave slack for moving the lower cut from 1 to 1+10^(-6).
    pad = U//100000
    for delta in (0, pad):
        a = Q(U//2+3*(vl-delta), 1)+Q(wl-delta, 2)
        b = Q(U//2+3*(vh+delta), 1)+Q(wh+delta, 2)
        require(90*(bh[3]+delta) < 100*a <= 100*b < 92*(bl[3]-delta))
        c = U//2-2*(vh+delta)-wh-delta
        d = U//2-2*(vl-delta)-wl+delta
        require(96*(bh[4]+delta) < 100*c <= 100*d < 98*(bl[4]-delta))

    worst = U
    arg = 0
    for t in range(5*N, 9*N, step):
        u = t+step
        # Enclose the signed three-factor integral in the direction needed.
        jmax = -lo[3][t]
        for i in range(N, u-5*N, step):
            jmax += ceildiv(step*u*hi[2][u-i], i*(t-i-step))
        for i in range(5*N, t-2*N, step):
            jmax -= step*t*lo[2][t-i-step]//((i+step)*(u-i))
        star = hi[4][ceildiv(u*N, max(N, t-5*N))]
        for i in range(max(10*N//3, t-5*N), min(5*N, u-3*N), step):
            mass = hi[3][ceildiv((u-i)*N, max(N, 5*N-i-step))]
            star += ceildiv(step*u*mass, i*(t-i-step))
        short = 0
        for i in range(t//4, min(u-5*N, ceildiv(15*N-t, 2)), step):
            r, R = t-i-step, u-i
            c, d = min(i, 5*N-i-step), min(i+step, 5*N-i)
            p = least_product(3, r, d)
            if p:
                high = volume(3, r, R, c, d, True)
                short += ceildiv(U*step*u*high, 12*i*p)
        v = lo[2][N+min(t-N, 5*N)*N//max(N, u-5*N)]
        lower = 9*v//10-max(0, ceildiv(jmax*98, 100))-3*short-ceildiv(star, 2)
        require(lower > -993*U//1000, t, lower)
        if lower < worst:
            worst, arg = lower, t
    require(worst-7*pad > -U)
    print("  worst two-factor increment >=", worst, "/", U, "t-cell", arg, "/", N)
    block("continuous positive compensations, no prime atom")


def subset_cert():
    """Test the Boolean inversion, including all short subsets, on a discrete mesh."""
    table = {(3, 3): (2, -3), (4, 3): (0, 3), (5, 0): (-6, 15), (5, 4): (2, -9)}
    cases = Counter()

    def shapes(n, length, minimum):
        if length == 1:
            if minimum <= n:
                yield (n,)
        else:
            for first in range(minimum, n//length+1):
                for rest in shapes(n-first, length-1, first):
                    yield (first,)+rest

    for j in (3, 4, 5):
        for a in shapes(101, j, 11):
            if 2*a[-1] >= 101:
                continue
            count = sum(2*(x+y) > 101 for x, y in combinations(a, 2))
            if (j, count) not in table:
                continue
            cases[j, count] += 1
            short = [s for s in range(1 << j)
                     if 2*sum(x for i, x in enumerate(a) if s >> i & 1) < 101]
            coef = {t: -sum((-1)**((s ^ t).bit_count()) for s in short if s & t == t)
                    for t in short}
            for u in short:
                require(sum(w for t, w in coef.items() if t & u == u) == -1, a, u)
            pair = coef[0], int(j % 2 == 0)+sum(w for t, w in coef.items() if t.bit_count() % 2)
            require(pair == table[j, count], a, pair)
    require(set(cases) == set(table))
    print("  seed shapes", sorted(cases.items()))
    # An explicit test of the other model in PARALLEL_FRONT2.
    require(17*(Q(49, 100)-Q(3, 16)) > 5)
    require(bj(3, 5)[1] < Q(41, 100) and bj(2, 5)[0] > Q(138, 100))
    require(bj(4, 17)[1] < Q(1017, 500))
    gap = 34*(part(5, 1)[1]-part(5, 2)[0])
    require(gap < Q(51, 250) < Q(250, 1017))
    block("degree shapes and three-mark diagnostic")



def red_marked():
    # Reproduce the published VI+ test exactly, with independent integral bounds.
    # Logarithms are first rounded outwards to avoid giant denominators in the moments.
    def logs(x):
        a, b = logq(x)
        return Q(a*S//1, S), Q(ceildiv(b*S, 1), S)

    intervals = [logs(Q(i+1, i)) for i in range(1, 79)]

    @cache
    def graph(h):
        rows = []
        for i in range(1, 79):
            j, k = max(1, 80-i), min(78, h-i-2)
            rows.append(tuple(sum((intervals[z-1][b] for z in range(j, k+1)), Q(0)) for b in (0, 1)))
        m = tuple(sum((intervals[i][b]*rows[i][b] for i in range(78)), Q(0))*Q(1, 2) for b in (0, 1))
        j = sum((intervals[i][1]*rows[i][1]**2 for i in range(78)), Q(0))
        return m[0], m[1], j

    def saving(l, h, triple):
        if h <= l:
            return Q(0)
        a, b = logs(Q(h, l))
        low, high, overlap = graph((80*h)//l)
        c = 1-2*b
        corrections = [Q(0)]
        for k in range(1, 9):
            corrections.append(Q(c*(low if c >= 0 else high), k)
                               -Q(high*high+overlap, k*(2*k-1)))
        g = a-b*b*(1-(h-l if triple else 0))+max(corrections)
        return max(Q(0), g)

    for j in range(2, 19):
        require((j-1)*(j-2) <= j*(j-1)-2*(j-1))
        for k in range(1, 9):
            for r in range(k, 2*k+7):
                require((r-2*k)*(r-2*k+1) >= 0)
    upper = cost(6)[1]+Q((Q(1, 5)-Q(1, 6))**4, 108*Q(1, 6)**5)
    debit = Q(0)
    for i in range(1, 101):
        u = 6-Q(i, 100)
        left, right = Q(1, u+Q(1, 100)), Q(1, u)
        l = Q(7*right-1, 2)
        x = min(Q(1, 6), Q(87*l, 50))
        y = min(left, Q(41*l, 25))
        g = max(saving(l, x, True), saving(l, y, False))
        diff = cost(u+Q(1, 100))[0]-cost(u)[1]
        require(0 <= g <= 1 and left < right)
        debit += g*max(0, diff)
    result = upper-debit
    print("  VI+ published windows, saving >=", fmt(debit*10**12//1),
          "bias <=", fmt(ceildiv(result*10**12, 1)))
    require(result < Q(124329750, 10**9) < Q(1, 8))
    block("S272 fixed VI+ test")


# Coefficients in base 3, least significant first. No computer algebra library.
def degree(a):
    k = -1
    while a:
        a //= 3
        k += 1
    return k


def monic(n):
    return range(3**n, 2*3**n)


def add(a, b, mul=1):
    s, t = 0, 1
    while a and b:
        s += ((a+mul*b) % 3)*t
        a, b, t = a//3, b//3, 3*t
    if not b or mul == 1:
        return s+(a+b)*t
    while b:
        s += (b*mul % 3)*t
        b, t = b//3, 3*t
    return s


def neg(a):
    return add(0, a, -1)


def times(a, b):
    if a < b:
        a, b = b, a
    c = 0
    while b:
        if b % 3:
            c = add(c, a, b % 3)
        b //= 3
        a *= 3
    return c


def division(a, b):
    assert b
    q = 0
    t = 3**degree(b)
    u = b//t
    k = 3**max(0, degree(a)-degree(b))
    while k:
        c = (a//(k*t))*u % 3
        if c:
            a = add(a, b*k, -c)
            q += c*k
        k //= 3
    return q, a


def rem(a, b):
    return division(a, b)[1]


def quotient(a, b):
    q, r = division(a, b)
    require(r == 0, a, b)
    return q


def deriv(a):
    a //= 3
    x, k, t = 0, 1, 1
    while a:
        x += (a*k % 3)*t
        a, k, t = a//3, k+1, 3*t
    return x


def bracket(a, p):
    return rem(a, p)//3**(degree(p)-1) if p != 1 else 0


def inv(a, m):
    a = rem(a, m)
    b, u, v = m, 1, 0
    while b:
        q, r = division(a, b)
        a, b, u, v = b, r, v, add(u, times(q, v), -1)
    assert a in (1, 2)
    return rem(times(u, a), m)


def energy(z):
    x, y, w = z
    return (x-w)**2-(x-w)*(y-w)+(y-w)**2


def coeffs(z):
    return z[0]-z[2], z[1]-z[2]


def cyclo(a, b):
    x, y = a
    z, t = b
    return x*z-y*t, x*t+y*z-y*t


class Field:
    def __init__(self, p):
        self.p = p
        q = self.q = 3**degree(p)
        self.a = [[add(i, j) for j in range(q)] for i in range(q)]
        self.m = [[rem(times(i, j), p) for j in range(q)] for i in range(q)]
        self.recip = [0]+[inv(i, p) for i in range(1, q)]
        self.neg = [neg(i) for i in range(q)]
        self.trace = [bracket(times(deriv(p), i), p) for i in range(q)]
        for i in range(1, q):
            require(self.m[i][self.recip[i]] == 1 and self.a[i][self.neg[i]] == 0)


def local_vi():
    k = Field(10)  # T^2+1
    q, a, m, tr, inv0, minus = k.q, k.a, k.m, k.trace, k.recip, k.neg
    field, units = range(q), range(1, q)
    cube = [m[i][m[i][i]] for i in field]
    # Take an affine plane in the four polynomial coefficients of c,d.
    planes = [[(c, d) for c, d in product(field, repeat=2) if
               (d//3+c % 3) % 3 == index and (d % 3-c//3) % 3 == 0] for index in range(3)]
    planes += [[(c, c) for c in field], list(product(range(3), repeat=2))]
    moduli = tuple(monic(1))
    for e in planes:
        # Exact nontrivial coefficients on every exterior modulus, over Z[omega].
        @cache
        def square(x, y):
            hist = [0, 0, 0]
            for label in moduli:
                for c, d in e:
                    if c or d:
                        term = m[inv0[label]][a[m[x][cube[c]]][m[y][cube[d]]]]
                        hist[(tr[term]+c+2*d+label//3+(label % 3)**2) % 3] += 1
            return energy(hist)

        # Independently histogram the jets (R,S) with det(R,S) nonzero.
        rows = []
        for x, y, z, w in product(field, repeat=4):
            det = a[m[x][w]][minus[m[y][z]]]
            if det:
                t = inv0[m[det][det]]
                rows.append((x, y, z, w, square(m[x][t], m[y][t])))
        require(len(rows) == (q*q-1)*q*(q-1))
        for xi, zeta in product(field, repeat=2):
            if not (xi or zeta):
                continue
            r, s = zeta, minus[xi]
            v, w = (inv0[xi], 0) if xi else (0, inv0[zeta])
            require(a[m[r][w]][minus[m[s][v]]] == 1)
            alpha = a[m[xi][r]][m[zeta][s]]
            require(alpha == 0)
            direction = [(c, d) for c, d in e if (c or d)]
            values = [a[m[r][cube[c]]][m[s][cube[d]]] for c, d in direction]
            mult = Counter(values)
            largest = max(mult.values(), default=0)
            require(sum(square(m[r][t], m[s][t]) for t in units)
                    <= q*q*len(moduli)*(largest+1)**2)
            for alpha in field:
                ax, ay = (m[alpha][inv0[r]], 0) if r else (0, m[alpha][inv0[s]])
                lhs, rhs = [0]*3, [0]*3
                for x, y, z, w, value in rows:
                    lhs[(tr[m[ax][x]]+tr[m[ay][y]]+tr[m[xi][z]]+tr[m[zeta][w]]) % 3] += value
                for j in units:
                    hist = [0]*3
                    for t in units:
                        t0 = m[alpha][inv0[m[j][m[t][t]]]]
                        hist[(tr[t0]+tr[t]) % 3] += 1
                    require(energy(hist) <= 9*q if alpha else coeffs(hist) == (-1, 0))
                    for h in range(3):
                        rhs[h] += q*square(m[j][r], m[j][s])*hist[h]
                require(coeffs(lhs) == coeffs(rhs), xi, zeta, alpha)
    block("VI+ value/derivative transform and nonzero-modulus bound over F9")



FACTOR = {1: ()}
PRIMES = {0: ()}


def prime_tables(n):
    for d in range(max(PRIMES)+1, n+1):
        for i in range(1, d//2+1):
            for p in PRIMES[i]:
                for q in monic(d-i):
                    if FACTOR[q][0] >= p:
                        a = times(p, q)
                        require(a not in FACTOR and a in monic(d))
                        FACTOR[a] = (p,)+FACTOR[q]
        primes = []
        for f in monic(d):
            if f not in FACTOR:
                FACTOR[f] = (f,)
                primes.append(f)
        PRIMES[d] = tuple(primes)
        require(sum(i*len(PRIMES[i]) for i in range(1, d+1) if d % i == 0) == 3**d)
    block("unique factorization tables")


def mu(f):
    a = FACTOR[f]
    return (-1)**len(a) if len(set(a)) == len(a) else 0


def liou(f):
    return (-1)**len(FACTOR[f])


def lam(f):
    a = FACTOR[f]
    return degree(a[0]) if a and a[-1] == a[0] else 0


@cache
def divs(f):
    a = FACTOR[f]
    if not a:
        return (1,)
    p = a[0]
    z = divs(quotient(f, p))
    return tuple(sorted(set(z).union(times(p, u) for u in z)))


def psi(t, f):
    return sum(mu(b) for b in divs(f) if degree(b) <= t)


def projection(t, k, f):
    return psi(t, f)*(degree(f)-sum(lam(b) for b in divs(f) if degree(b) <= k))


def coprime(f, g):
    while g:
        f, g = g, rem(f, g)
    return f in (1, 2)


def affine(f, h, sign):
    return add(h, f, sign)


def convolution_checks():
    exceptions = 0
    for n in range(1, 8):
        for f in monic(n):
            ds = divs(f)
            pairs = [(d, quotient(f, d)) for d in ds]
            require(sum(lam(a) for a in ds) == n)
            require(sum(mu(a) for a in ds) == 0)
            require(sum(lam(a)*mu(b) for a, b in pairs) == -n*mu(f))
            for t in range(n):
                wl = -sum(degree(a)*mu(a) for a in ds if degree(a) <= t)
                jt = sum((n-degree(a))*mu(b) for a, b in pairs if degree(a) < n-t)
                require(wl-jt == lam(f))
                for c in ds[:-1]:
                    aa = sum(mu(b) for a, b in pairs if degree(a) < n-t and rem(a, c) == 0)
                    require(aa == -psi(t, quotient(f, c)), f, c, t)
                v1 = sum(mu(a)*degree(b) for a, b in pairs if degree(a) <= t)
                v2 = lam(f) if n <= t else 0
                v3 = v4 = 0
                for d, r in pairs:
                    for b in divs(r):
                        if degree(d) <= t and degree(b) <= t:
                            v3 += mu(d)*lam(b)
                        if degree(d) > t and degree(b) > t:
                            v4 += mu(d)*lam(b)
                require(v1+v2-v3+v4 == lam(f), f, t)
                for k in range(t, n):
                    m = projection(t, k, f)
                    exact = psi(t, f)*sum(lam(b) for b in ds if degree(b) > k)
                    require(m == exact)
                    tail = sum(degree(p)*psi(t, r) for p, r in pairs
                               if degree(p) > k and degree(r) > t and FACTOR[p] == (p,))
                    exc = [p for p in ds if lam(p) and degree(p) > k and len(FACTOR[p]) > 1]
                    require(m-lam(f)-tail == psi(t, f)*sum(lam(p) for p in exc)
                            - (lam(f) if len(FACTOR[f]) > 1 else 0))
                    if exc:
                        exceptions += 1
                        require(any(3*degree(b) > k and rem(f, times(b, b)) == 0 for b in ds))
    require(exceptions > 0)
    print("  exact powers handled", exceptions)
    block("full-multiplicity cofactor, projection, Vaughan")


def inv_energy():
    cases = pairs = 0
    output = []
    for u in range(2, 6):
        high = Q(0)
        for p in PRIMES[u][:8]:
            q = 3**u
            for a0 in range(1, 3*u//5+1):
                vals = {x: inv(x, p) for x in monic(a0)}
                hits = Counter()
                witnesses = {}
                for x, y in product(vals, repeat=2):
                    z = add(vals[x], vals[y])
                    require(z != 0)
                    hits[z] += 1
                    if z not in witnesses:
                        for i in range(1, 3**((u+a0)//2+1)):
                            j = rem(times(z, i), p)
                            if j and degree(j) <= (u-a0)//2:
                                witnesses[z] = i, j
                                break
                    require(z in witnesses)
                    i, j = witnesses[z]
                    top = add(times(i, add(x, y)), times(j, times(x, y)), -1)
                    r = quotient(top, p)
                    require(not r or 2*degree(r) <= 3*a0-u)
                    lhs = times(add(times(j, x), i, -1), add(times(j, y), i, -1))
                    rhs = add(times(i, i), times(j, times(p, r)), -1)
                    require(lhs == rhs != 0)
                    pairs += 1
                en = sum(c*c for c in hits.values())
                high = max(high, Q(en, 3**(2*a0+max(0, (3*a0-u)//2))))
                require(en <= 3**(2*a0)*max(hits.values()))
                if u <= 3:
                    # Additive fourth moment, all frequencies, exactly.
                    s = 0
                    for f in range(q):
                        histogram = [0]*3
                        for w in vals.values():
                            histogram[bracket(times(f, w), p)] += 1
                        s += energy(histogram)**2
                    require(s == q*en)
                cases += 1
        output.append(str(high))
    print("  reciprocal cases, pairs", cases, pairs, "max ratios", output)
    require(Q(1, 50)+Q(1, 2000)+Q(1, 500)+Q(1, 1000)-Q(1, 40) == -Q(3, 2000))
    require(Q(1, 1000) > Q(1, 2000))
    block("rational reconstruction and additive energy")


def short_poisson():
    all_rows = frequencies = 0
    outputs = []
    for n, u, v in ((4, 2, 2), (5, 2, 3), (5, 3, 3), (6, 3, 3), (7, 3, 4),
                     (7, 4, 4), (8, 4, 4), (8, 4, 5), (9, 4, 5)):
        for sign in (1, -1):
            h = 3 if sign == 1 else 2*3**n+3
            for d, e in ((1, 1), (4, 1), (1, 5), (4, 5), (times(4, 4), 1)):
                if degree(d) >= u or degree(e) >= v:
                    continue
                if not coprime(times(d, e), h):
                    for f in monic(n-u):
                        if rem(f, d) == 0 and coprime(f, h):
                            require(rem(affine(times(PRIMES[u][0], f), h, sign), e) != 0
                                    or not coprime(PRIMES[u][0], h))
                    continue
                direct = poisson = 0
                qset = set(PRIMES[v])
                for p in PRIMES[u][:5]:
                    if not coprime(p, h):
                        continue
                    count = 0
                    for r in monic(n-u):
                        if rem(r, d) or not coprime(r, h):
                            continue
                        g = affine(times(p, r), h, sign)
                        require(g in monic(n))
                        for q in set(FACTOR[g]) & qset:
                            s = quotient(g, q)
                            if rem(s, e):
                                continue
                            require(coprime(s, h) and coprime(r, s))
                            count += 1
                            if u+v > n:
                                p0 = rem(times(h, inv(r, s)), s)
                                if sign == 1:
                                    p0 = neg(p0)
                                q0 = quotient(affine(times(r, p0), h, sign), s)
                                z = quotient(add(p, p0, -1), s)
                                require(z in monic(u+v-n) and affine(times(r, z), q0, sign) == q)
                    direct += count
                    m = times(p, d)
                    c = pc = 0
                    for b in divs(h if sign == 1 else neg(h)):
                        if not mu(b):
                            continue
                        z = n-v-degree(e)-degree(b)
                        if z < 0:
                            continue
                        length = max(0, degree(m)-z)
                        for q in PRIMES[v]:
                            if q == p or not coprime(q, h):
                                continue
                            mult = times(times(q, e), b)
                            residue = rem(times(h, inv(mult, m)), m)
                            naive = sum(rem(f, m) == residue for f in monic(z))
                            hist = [0, 0, 0]
                            cp = rem(times(h, inv(times(mult, d), p)), p)
                            cd = rem(times(h, inv(times(mult, p), d)), d) if d != 1 else 0
                            for w in range(3**length):
                                a = bracket(times(w, add(residue, 3**z, -1)), m)
                                hist[a] += 1
                                x = bracket(times(w, cp), p)
                                y = bracket(times(w, cd), d)
                                require(a == (x+y-bracket(times(w, 3**z), m)) % 3)
                                frequencies += 1
                            num, imag = coeffs(hist)
                            require(imag == 0 and num*3**z == naive*3**degree(m))
                            c += mu(b)*naive
                            pc += mu(b)*num*3**z
                            all_rows += 1
                    require(c == count and pc == count*3**degree(m), n, p, c, count, d, e)
                    poisson += c
                require(direct == poisson)
                outputs.append(direct)
    digest = sha256(str(outputs).encode("ascii")).hexdigest()
    print("  direct triples", sum(outputs), "Poisson rows", all_rows, "frequencies", frequencies)
    require(digest == "88515451df4c4da519cfbe6802e4a30b8bf052e200e052e2b7a3204c1722ca8f")
    print("  count vector sha256", digest)
    block("prime-pair CRT, monic Poisson and exact free coordinate")



def rank3(mat):
    a = [list(row) for row in mat]
    s = 0
    for j in range(len(a[0])):
        b = next((i for i in range(s, len(a)) if a[i][j] % 3), None)
        if b is None:
            continue
        a[b], a[s] = a[s], a[b]
        u = a[s][j] % 3
        for i in range(s+1, len(a)):
            t = (u*a[i][j]) % 3
            if t:
                for k in range(j, len(a[0])):
                    a[i][k] = (a[i][k]-t*a[s][k]) % 3
        s += 1
    return s


def hankel_prefixes():
    stats = []
    for n in range(1, 11):
        side = (n+1)//2
        seen = Counter()
        joint = Counter()
        for word in product(range(3), repeat=n):
            a = [word[i:i+n+1-side] for i in range(side)]
            r = rank3(a)
            seen[r] += 1
            joint[word, r] = 1
        for r in range(n//2+1):
            require(sum(count for j, count in seen.items() if j <= r) == 3**(2*r))
        # Independent enumeration of reduced proper fractions and the shortest tails.
        other = Counter()
        for e in range(side+1):
            for m in monic(e):
                for f in range(3**e):
                    if not coprime(f, m):
                        continue
                    z = division(f*3**n, m)[0]
                    a = tuple((z//3**i) % 3 for i in range(n-1, -1, -1))
                    for length in range(side-e+1):
                        for tail in product(range(3), repeat=length):
                            if tail and tail[0] == 0:
                                continue
                            word = a[:n-length]+tuple((x+y) % 3 for x, y in zip(a[n-length:], tail))
                            other[word, e+length] += 1
        require(set(joint) == set(other), n)
        for (_, r), c in other.items():
            require(c == (4 if n % 2 and r == side else 1), n, r, c)
        stats.append((n, seen[side]))
    for e in range(81):
        for j in range(81-e):
            require(9*e+8*j <= 9*(e+j))
    require(Q(1, 12)-Q(9, 120) == Q(1, 120))
    print("  top Hankel rank counts", stats)
    block("Hankel prefixes, reduced fractions and terminal pulses")


def phi_shift(hist, a):
    x, y = hist
    return ((x, y), (-y, x-y), (y-x, -x))[a % 3]


def short_lift():
    p, q = 10, 14
    b = times(p, q)
    b2 = times(b, b)
    d = degree(b)
    kp, kq = Field(p), Field(q)
    fields = kp, kq
    prime2 = (p, q)
    size = kp.q
    code = range(3**(2*d))

    def jet_at(f):
        t = deriv(f)
        return rem(f, p), rem(t, p), rem(f, q), rem(t, q)

    jets = [jet_at(f) for f in code]
    back = {z: i for i, z in enumerate(jets)}
    require(len(back) == 3**(2*d))
    bp = deriv(b)
    bpp = deriv(bp)
    c_data = []
    for k, mod in zip(fields, prime2):
        plus, mul = k.a, k.m
        root = mul[rem(bpp, mod)][k.recip[rem(bp, mod)]]
        c_data.append([(j, mul[root][j]) for j in range(1, size)])

    def kernel(k, mod, w, sign):
        hist = [0, 0, 0]
        for v in range(1, size):
            u = k.m[k.recip[w]][k.recip[k.m[v][v]]]
            hist[sign*bracket(k.a[v][u], mod) % 3] += 1
        return coeffs(hist)

    labels = []
    # For fixed C, tabulate H -> C H^2 in local value and derivative coordinates.
    for layer, (k, mod) in enumerate(zip(fields, prime2)):
        data = {}
        plus, mul = k.a, k.m
        for c, dc in c_data[layer]:
            table = {}
            for h, dh in product(range(1, size), range(size)):
                t = mul[h][h]
                der = plus[mul[dc][t]][k.neg[mul[c][mul[h][dh]]]]
                table[h, dh] = (mul[c][t], der)
            data[c] = (table, kernel(k, mod, c, 1-2*layer))
        labels.append(data)

    for v, h1 in ((5, 7), (7, 8)):
        top = (d+v-1+h1)//3-d
        moments = [[0, 0] for _ in range(3**top)]
        raw = [0]*(3**top)
        units = [(h, (i, j), (l, m)) for h, (i, j, l, m) in enumerate(jets[:3**h1]) if i and l]
        for first, second in product(*c_data):
            c = back[first+second]
            require(deriv(deriv(times(b, c))) == 0)
            f1, w1 = labels[0][first[0]]
            f2, w2 = labels[1][second[0]]
            weight = cyclo(w1, w2)
            for h, u, w in units:
                t = back[f1[u]+f2[w]]
                if t >= 3**v:
                    continue
                vh = times(t, h)
                tail = division(vh, b2)[0]
                # [T^-1] T^(-3i) V H / B^2 reads degree 3i-1 of its polynomial part.
                val = sum((tail//3**(3*i-1) % 3)*3**(i-1) for i in range(1, top+1))
                direct = deriv(deriv(times(vh, b))) == 0
                require((val == 0) == direct)
                if h < 200 and t < 250:
                    require(rem(times(c, times(h, h)), b2) == t)
                raw[val] += 1
                moments[val][0] += weight[0]
                moments[val][1] += weight[1]
        spectrum = []
        for freq in product(range(3), repeat=top):
            r = [0, 0]
            for j, z in enumerate(moments):
                phase = sum(t*(j//3**i % 3) for i, t in enumerate(freq))
                a, u = phi_shift(z, phase)
                r[0] += a
                r[1] += u
            spectrum.append(tuple(r))
        require(tuple(map(sum, zip(*spectrum))) == tuple(3**top*t for t in moments[0]))
        require(any(i != (0, 0) for i in spectrum[1:]))
        require(raw[0] and sum(raw) > raw[0])
        print("  V,H,top", v, h1, top, "untested / satisfying", sum(raw), raw[0])
        print("  product of two unnormalized Kl, frequency sums", spectrum)
        print("  normalized signed mean (1,omega)", [str(Q(x, raw[0]*size)) for x in moments[0]])
    block("unit lift, top-coefficient Fourier, signed samples")


def two_roots():
    # Compare completion to the derivative formula and the exact orthogonality in C.
    b = times(10, 14)
    bp, bpp = deriv(b), deriv(deriv(b))
    for p in (10, 14):
        k = Field(p)
        q = k.q
        p2 = times(p, p)
        pp = deriv(p)
        m, a, tr, minus = k.m, k.a, k.trace, k.neg
        ip = k.recip[rem(pp, p)]
        ib = k.recip[rem(bp, p)]
        ib3 = m[m[ib][ib]][ib]
        labels = {}
        for c in range(3**(2*degree(p))):
            t = rem(c, p)
            if t and rem(add(times(deriv(c), bp), times(bpp, c), -1), p) == 0:
                require(t not in labels)
                labels[t] = c
        require(len(labels) == q-1)
        for b0 in range(1, q):
            for y in range(q):
                freq = [0]*3
                for h in range(q*q):
                    freq[bracket(add(times(b0, times(h, h)), times(y, h)), p2)] += 1
                # Compare a full p^2 Gauss sum to its stationary value.
                phase = bracket(neg(times(times(y, y), inv(b0, p2))), p2)
                require(coeffs(freq) == phi_shift((q, 0), phase))
        for t in range(q*q):
            val = rem(t, p)
            if not val:
                continue
            inv2 = k.recip[m[val][val]]
            for y in range(1, q):
                z = rem(deriv(deriv(times(b, times(y, t)))), p)
                other = rem(times(quotient(b, p), quotient(b, p)), p2)
                gauss = {}
                for cv, c in labels.items():
                    num = neg(times(y, y))
                    denom = times(times(c, t), other)
                    e = bracket(times(num, inv(denom, p2)), p2)
                    test = minus[m[m[m[y][z]][m[k.recip[cv]][inv2]]][ib3]]
                    require(e == tr[test])
                    gauss[cv] = e
                for sign in (-1, 1):
                    for unit in range(1, q):
                        left, right = [0, 0, 0], [1, 0, 0]
                        for cv in range(1, q):
                            for w in range(1, q):
                                x = m[unit][k.recip[m[cv][m[w][w]]]]
                                left[(gauss[cv]+sign*tr[m[ip][a[x][w]]]) % 3] += 1
                        for s0 in range(1, q):
                            if m[m[m[s0][s0]][z]][m[y][ib3]] == m[ip][unit if sign == 1 else minus[unit]]:
                                right[(sign*tr[m[m[s0][val]][ip]]) % 3] += q
                        require(coeffs(left) == coeffs(right), sign, unit, t, y)
    block("Gauss at a prime square and the two-root formula")



def residue_classes(n, m):
    """One monic multiple for each possible block of coefficients above deg m - 1."""
    d = degree(m)
    box = 3**d
    rows = [neg(rem(3**n, m))]
    for j in range(n-1, d-1, -1):
        step = rem(3**j, m)
        if len(rows) < box:
            rows = [v for i in rows for v in (i, add(i, step, -1), add(i, step))]
        else:
            choices = [(i, add(i, step, -1), add(i, step)) for i in range(box)]
            rows = [v for i in rows for v in choices[i]]
    require(len(rows) == 3**(n-d))
    for i in (0, len(rows)//2, len(rows)-1):
        require(rem(3**n+box*i+rows[i], m) == 0)
    return rows


def whole_layer(n):
    # Degree sum (low 4 bits) and total multiplicity of the primes of degree <= n/2.
    require(n <= 15)
    size = 3**n
    info = bytearray(size)
    masks = bytearray(size)
    short = bytearray(size)
    for d in range(1, n//2+1):
        for p in PRIMES[d]:
            m = 1
            for j in range(1, n//d+1):
                m = times(m, p)
                width = 3**(d*j)
                rows = residue_classes(n, m)
                flag = int(j >= 2) | (2 if 6*d <= n else 0)
                a = 0
                if j == 1 and d <= 2:
                    for r in rows:
                        short[a+r] += 1 if d == 1 else 4
                        info[a+r] += 16+d
                        masks[a+r] |= flag
                        a += width
                elif flag:
                    for r in rows:
                        info[a+r] += 16+d
                        masks[a+r] |= flag
                        a += width
                else:
                    for r in rows:
                        info[a+r] += 16+d
                        a += width
                del rows
    require(sum(1 for a in masks if not (a & 1)) == 2*size//3)
    omega = bytes(j//16+int(j % 16 < n) for j in range(256))
    signs = (1, -1)
    out = {i: [[0, 0, 0, 0] for _ in range(2)] for i in range(1, 6)}
    small = 3**(n//2)
    invlow = [neg(j) for j in range(small)]
    invhigh = [neg(j)*small for j in range(size//small)]
    if n <= 9:
        for i, a in enumerate(info):
            b = i+size
            require(omega[a] == len(FACTOR[b]) and mu(b) == (0 if masks[i] & 1 else signs[omega[a] % 2]))
            require((masks[i] < 2) == (6*degree(FACTOR[b][0]) > n))
            require(liou(b) == signs[omega[a] & 1])
            require(short[i] == sum(1 if degree(p) == 1 else 4 for p in set(FACTOR[b]) if degree(p) <= 2))
            require(psi(2, b) == 1-short[i] % 4-short[i]//4+comb(short[i] % 4, 2))
    if n == 15:
        # Both large primes have degree 8, so their complementary factors have degree 7.
        def psi2(z):
            linear = z % 4
            return 1-linear-z//4+comb(linear, 2)
        central = [[0]*5 for _ in range(2)]
        for i, code_i in enumerate(info):
            if code_i % 16 != 7:
                continue
            shift = i+1 if i % 3 < 2 else i-2
            refl = invhigh[i//small]+invlow[i % small]
            for typ, j in enumerate((shift, refl)):
                if info[j] % 16 != 7 or typ and i % 3 == 0:
                    continue
                c = psi2(short[i])*psi2(short[j])
                data = central[typ]
                data[0] += 1
                data[1] += c
                data[2] += abs(c)
                if not (masks[i] & 1 or masks[j] & 1):
                    data[3] += 1
                    data[4] += c
        for data in central:
            require(abs(data[1]) <= data[2] and data[3] <= data[0])
        require(central == [[218064, -7533, 46167, 91695, -4683],
                            [144092, -15694, 36578, 77818, -4818]])
        print("  n=15,u=v=8,T=2 both, signed, absolute, sf, sf-signed", central)
    signed = nonsquare = 0
    for i, a in enumerate(info):
        if not (masks[i] & 1):
            signed += signs[omega[a] & 1]
        else:
            nonsquare += 1
        if masks[i]:
            continue
        j = omega[a]
        data = out[j]
        other = i+1 if i % 3 < 2 else i-2
        ref = invhigh[i//small]+invlow[i % small]
        for z, target in ((other, data[0]), (ref, data[1])):
            target[0] += 1
            sign = signs[omega[info[z]] & 1]
            target[1] += 0 if masks[z] & 1 else sign
            target[2] += sign
            target[3] += int(not (masks[z] & 1))
    require(signed == 0 and nonsquare*3 == size)
    nprimes = sum(mu_mob*3**(n//j) for j, mu_mob in
                  ((j, int_mobius(j)) for j in range(1, n+1)) if n % j == 0)//n
    for b in range(2):
        require(out[1][b][0] == nprimes)
        for j in out:
            total_n, mob, liouville, sf = out[j][b]
            require(abs(mob) <= sf <= total_n and (sf-mob) % 2 == 0)
            require(abs(liouville-mob) <= total_n-sf and (total_n-liouville) % 2 == 0)
        print("  full layer n,sign", n, 1-2*b, "count,mu,lambda,squarefree",
              [out[j][b] for j in (1, 4, 5)])
        print("  nets mu,lambda", [2*out[4][b][j]+4*out[5][b][j] for j in (1, 2)])
    if n == 15:
        require(out[1] == [[956576, 129, 196, 522885], [956576, -856, -968, 627400]])
        require(out[4] == [[37216, -122, -384, 20404], [37216, -16, -300, 24504]])
        require(out[5] == [[56, -1, 2, 29], [56, -2, 4, 38]])
    block("entire monic layer, fourth and fifth prime-factor shells n="+str(n))


def int_mobius(n):
    i, s = 2, 1
    while i*i <= n:
        if n % i == 0:
            n //= i
            s = -s
            if n % i == 0:
                return 0
        i += 1
    return s if n == 1 else -s



def incidence_certificate():
    """One graph of weights per source interval, certified by a pointwise inequality.

    The edge construction can be replaced: only the checked box and the resulting
    first and second moments enter the proof. No search over sieve cutoffs.
    """
    unit = 10**12
    slots = 144
    parts = 240
    tri = 40

    @cache
    def log_bounds(q):
        first, last = logq(q)
        return first*unit//1, ceildiv(last*unit, 1)

    lower = [0]+[log_bounds(Q(i+1, i))[0] for i in range(1, slots)]
    upper = [0]+[log_bounds(Q(i+1, i))[1] for i in range(1, slots)]

    def triangle(l, h):
        dx = Q(h-l, tri)
        logs = [log_bounds(Q(l+(j+1)*dx, l+j*dx))[0] for j in range(tri)]
        a = (Q(1, 2)-3*l)
        b = [max(0, min(h-l, a-(i+2)*dx)) for i in range(2*tri)]
        return Q(sum(logs[i]*logs[j]*b[i+j] for i in range(tri)
                     for j in range(tri)), unit**2)

    def graph(l, h, a, b):
        if a <= 0:
            return Q(0)
        k = ceildiv(1, a)
        require(k >= 1)
        edges = [(i, j) for i in range(1, slots)
                 for j in range(max(i, slots-i), min(slots, (slots*h)//l-i-1))]
        if not edges:
            return Q(0)
        # Construct a witness using three passes of coordinate minimization on
        # integer approximants. Verify the actual objective separately below.
        degree_sum = [0]*slots
        weights = [0]*len(edges)
        top = unit//k
        target = (unit**3*a*(2*k-1))//(k*b)
        mass = 0
        for order in (range(len(edges)), reversed(range(len(edges))), range(len(edges))):
            for idx in order:
                i, j = edges[idx]
                u, v = upper[i], upper[j]
                grad = target-mass-2*unit*(degree_sum[i]+degree_sum[j])
                slope = (1+(i != j))*u*v+2*unit*(u+v)
                step = min(top-weights[idx], max(-weights[idx], (grad+slope//2)//slope))
                degree_sum[i] += v*step
                mass += u*v*step
                if i != j:
                    degree_sum[j] += u*step
                    mass += u*v*step
                weights[idx] += step
        rows = [0]*slots
        minmass = 0
        for (i, j), w in zip(edges, weights):
            require(0 <= w*k <= unit and i+j >= slots and (i+j+2)*l <= h*slots)
            rows[i] += w*upper[j]
            if i != j:
                rows[j] += w*upper[i]
            minmass += (1+(i != j))*w*lower[i]*lower[j]
        require(rows == degree_sum and mass == sum(d*r for d, r in zip(upper, rows)))
        small = Q(minmass, 2*unit**3)
        large = Q(mass, 2*unit**3)
        shared = Q(sum(d*r*r for d, r in zip(upper, rows)), unit**5)
        return max(0, a*small-b*Q(k, 2*k-1)*(large**2+shared))

    saved = [Q(0)]*3
    pad = Q((Q(1, 5)-Q(1, 6))**4, 108*Q(1, 6)**5)
    budget = cost(6)[1]+pad
    for i in range(1, parts+1):
        u = 6-Q(i, parts)
        left, right = Q(1, u+Q(1, parts)), Q(1, u)
        l = Q(7*right-1, 2)
        h = min(left, Q(5*l, 3))
        if h <= l:
            continue
        lo, hi = (Q(z, unit) for z in log_bounds(Q(h, l)))
        tau = triangle(l, h)
        v = max(l, min(h, Q(1, 4)-Q(h, 2)))
        z = max(l, min(h, Q(1, 2)-2*h))
        a = 1-2*hi+2*Q(v-l, 1-l)*Q(log_bounds(Q(v, l))[0], unit)
        b = 1-Q(z-l, 1-l)
        require(0 < l < h <= left < right <= Q(1, 5) and b > 0)
        edge = graph(l, h, a, b)
        prime = lo-hi*hi
        require(0 <= prime <= prime+tau+edge <= 1)
        change = max(0, cost(u+Q(1, parts))[0]-cost(u)[1])
        for idx, value in enumerate((prime, tau, edge)):
            saved[idx] += Q(10**18*value//1, 10**18)*change
    result = budget-sum(saved)
    print("  incidence prime, triple, edge savings >=", [fmt(s*10**12//1) for s in saved])
    print("  signed bias <=", fmt(ceildiv(result*10**12, 1)))
    require(result <= Q(123567747741, 10**12) < Q(123568, 10**6))
    block("weighted composite incidence certificate")


CYCLE = ((0, 0), (1, 0), (1, 1), (2, 1), (2, 2), (0, 2))


def root_half_norm(field, entries):
    """Product of 32 conjugates, evaluating square roots in a quadratic extension."""
    k = field
    a, m = k.a, k.m
    roots = {m[x][x]: (x, 0) for x in range(k.q)}
    ns = next(x for x in range(1, k.q) if x not in roots)
    for x in range(1, k.q):
        roots[m[ns][m[x][x]]] = (0, x)
    a0, b0 = roots[entries[0]]
    terms = [(a0, b0)]
    for e in entries[1:]:
        c, d = roots[e]
        terms = [(a[x][u], a[y][v]) for x, y in terms
                 for u, v in ((c, d), (k.neg[c], k.neg[d]))]
    x, y = 1, 0
    for u, v in terms:
        x, y = a[m[x][u]][m[ns][m[y][v]]], a[m[x][v]][m[y][u]]
    require(y == 0)
    return x


def interpolate(k, vals):
    """Interpolate over the entire field by summing point indicators."""
    a, m, minus, q = k.a, k.m, k.neg, k.q
    coefficients = [0]*q
    for t, z in enumerate(vals):
        v = [z]
        for _ in range(q-1):
            v = [a[x][m[minus[t]][y]] for x, y in zip([0]+v, v+[0])]
        for i, x in enumerate(v):
            coefficients[i] = a[coefficients[i]][minus[x]]
        coefficients[0] = a[coefficients[0]][z]
    for t, z in enumerate(vals):
        y = 0
        for x in reversed(coefficients):
            y = a[m[y][t]][x]
        require(y == z)
    return coefficients


def sep_gcd(k, f):
    def clean(z):
        while z and not z[-1]:
            z.pop()
        return z

    g = clean([k.m[i % 3][x] for i, x in enumerate(f) if i])
    f = f[:]
    while g:
        while len(f) >= len(g):
            c = k.m[f[-1]][k.recip[g[-1]]]
            for i in range(1, len(g)+1):
                f[-i] = k.a[f[-i]][k.neg[k.m[c][g[-i]]]]
            clean(f)
        f, g = g, f
    return len(f)-1


def corner_polynomial(k, u, v):
    a, m = k.a, k.m
    vals = [root_half_norm(k, [a[u[i]][m[s][v[j]]] for i, j in CYCLE]) for s in range(k.q)]
    pol = interpolate(k, vals)
    require(not any(pol[:4]+pol[13:]))
    return pol[4:13], vals


def composite_kloosterman():
    # Composite Kloosterman sums, including zero parameters and nonunits.
    totals = 0
    for modulus in (3, 9, 27, 81, times(10, 10), times(times(3, 4), 5),
                    times(9, 4), times(9, times(4, 4)), times(3, 10)):
        mass = 3**degree(modulus)
        primes = set(FACTOR[modulus])
        units = [(x, inv(x, modulus)) for x in range(mass) if coprime(x, modulus)]
        phases = [[bracket(times(c, x), modulus) for x in range(mass)] for c in range(mass)]
        for c in range(mass):
            g = max(degree(d) for d in divs(modulus) if rem(c, d) == 0)
            for lin in range(mass):
                den = [0]*3
                for x, ix in units:
                    den[(phases[c][ix]+phases[lin][x]) % 3] += 1
                require(energy(den) <= 4**len(primes)*mass*3**g)
                require(den[1] == den[2])
                for d in divs(modulus):
                    if rem(modulus, times(d, d)) == rem(c, d) == 0 and rem(lin, d):
                        require(energy(den) == 0)
                totals += 1
    for m, n in ((3, 4), (9, 4), (9, 16), (27, 5), (10, 14),
                 (10, times(4, 4)), (9, 10), (times(3, 4), 5)):
        require(coprime(m, n))
        u, v = inv(m, n), inv(n, m)
        for x in range(3**(degree(m)+degree(n))):
            require((bracket(times(x, u), n)+bracket(times(x, v), m)) % 3 ==
                    bracket(x, times(m, n)))
    # Strong form of the gcd estimate for (8.6), including nontrivial common divisors.
    for a, b in product(monic(2), repeat=2):
        g = max(set(divs(a)) & set(divs(b)))
        u, v = quotient(a, g), quotient(b, g)
        for x, y in product(range(1, 9), repeat=2):
            d = add(times(x, v), times(y, u), -1)
            if not d:
                continue

            def gd(f, z):
                return max(degree(w) for w in divs(f) if rem(z, w) == 0)

            for outer in (3, 4, 9, 14):
                den = times(times(outer, a), b)
                num = times(g, d)
                require(gd(den, num) <= degree(g)+gd(g, d)+gd(outer, d)+gd(u, x)+gd(v, y))
    print("  full Kloosterman coefficient pairs", totals)
    block("reciprocity and primitive or imprimitive prime powers")


def corners():
    k = Field(34)  # F_27, T^3+2T+1
    field, units = range(k.q), range(1, k.q)
    a, m = k.a, k.m
    u, v = (1, 2, 3), (1, 4, 9)
    ratios = {m[u[i]][k.recip[v[j]]] for i, j in CYCLE}
    require(len(ratios) == 6)
    f, values = corner_polynomial(k, u, v)
    require(f == [14, 9, 2, 17, 7, 11, 6, 7, 6] and sep_gcd(k, f) == 0)
    good = [s for s in field if values[s] and all(a[u[i]][m[s][v[j]]] for i, j in CYCLE)]
    require(len(good) >= 2)

    def trace_table():
        code = []
        for c in field:
            bins = [0]*3
            for y in units:
                bins[k.trace[a[y][m[c][k.recip[y]]]]] += 1
            require(bins[1] == bins[2] and energy(bins) <= 4*k.q)
            code.append(bins[0]-bins[2])
        return code

    kl = trace_table()

    def value(x, y):
        result = 1
        for i, j in CYCLE:
            result *= kl[a[m[x][u[i]]][m[y][v[j]]]]
        return result

    s0, s1 = good[:2]
    v0 = sum(value(x, y) for x, y in product(units, repeat=2))
    v1 = sum(value(a[x][y], a[m[s0][x]][m[s1][y]]) for x, y in product(units, repeat=2))
    all_values = sum(value(x, y) for x, y in product(field, repeat=2))
    all_new = sum(value(a[x][y], a[m[s0][x]][m[s1][y]]) for x, y in product(field, repeat=2))
    require(all_values == all_new and v0 != v1)
    print("  half-norm polynomial (ascending)", f, "new axes", s0, s1)
    print("  F27 exact six-corner means (old/new)", Q(v0, k.q**3*(k.q-1)**2),
          Q(v1, k.q**3*(k.q-1)**2))
    # Algebraic four-corner obstruction: compare square sums in two directions.
    rect = 0
    k = Field(10)
    for z1, z2, z3 in product(range(1, k.q), repeat=3):
        z4 = k.a[k.a[z2][z3]][k.neg[z1]]
        if len({z1, z2, z3, z4, 0}) < 5:
            continue
        require(root_half_norm(k, (z1, z2, z3, z4)) != 0)
        rect += 1
    require(rect > 0)
    # Exact rank count from the incidence vectors for all partitions without singleton edges.
    def partitions(n):
        if not n:
            yield ()
            return
        for p in partitions(n-1):
            for j in range(max(p, default=-1)+2):
                yield p+(j,)

    for word in partitions(6):
        if any(v == 1 for v in Counter(word).values()):
            continue
        cols = [tuple(int(i == j)-int(i == t+3) for i in range(6)) for j, t in CYCLE]
        differences = [[a-b for a, b in zip(cols[r], cols[s])]
                       for r, s in combinations(range(6), 2) if word[r] == word[s]]
        require(any(x[i]*y[j] != x[j]*y[i] for x, y in combinations(differences, 2)
                    for i, j in combinations(range(6), 2)))
    block("four corners, six-cycle discriminant, axis change and singleton test")


def cubic_scaling():
    # Fibres in (9.7), counted once by enumeration and once by linear systems.
    for mod, da, dl in ((10, 1, 1), (10, 2, 2), (times(3, 4), 1, 2),
                        (times(3, 10), 2, 2), (times(3, 10), 2, 3), (times(3, 10), 3, 1)):
        c = degree(mod)
        q = 3**c
        units = [x for x in range(1, q) if coprime(x, mod)]
        mul = [[rem(times(x, y), mod) for y in range(q)] for x in range(q)]
        cubes = [mul[x][mul[x][x]] for x in range(q)]
        inverses = {x: inv(x, mod) for x in units}
        seen = Counter()
        for a, b, l in product(monic(da), monic(da), range(1, 3**dl)):
            a, b = rem(a, mod), rem(b, mod)
            if a not in inverses or b not in inverses or l not in inverses:
                continue
            r, s = mul[b][inverses[a]], mul[l][inverses[cubes[a]]]
            seen[r, s] += 1
            den = mul[inverses[a]][inverses[b]]
            t = mul[den][mul[den][l]]
            require(mul[t][b] == mul[s][inverses[r]])
            require(mul[t][a] == mul[s][inverses[mul[r][r]]])

        def vector(x):
            return [x//3**i % 3 for i in range(c)]

        extra = 0
        for r, s in product(units, repeat=2):
            parts = []
            for j in range(da):
                x = 3**j
                parts.append(vector(mul[r][x])+vector(mul[s][cubes[x]]))
                parts.append(vector(x)+vector(0))
            for j in range(dl):
                parts.append(vector(0)+vector(3**j))
            rank = rank3(parts)
            require(seen[r, s] <= 3**(2*da+dl-rank))
            null = 0
            for x, y in product(range(3**(c-da)), range(3**(c-dl))):
                valid = all((bracket(mul[x][mul[r][3**j]], mod)
                             +bracket(mul[y][mul[s][cubes[3**j]]], mod)) % 3 == 0
                            for j in range(da))
                null += valid
            require(null == 3**(2*c-rank))
            extra += null-1
        if da == c:
            require(extra == 0)
        print("  affine box c,a,ell,unit pairs,extra left kernel", c, da, dl, len(units)**2, extra)
    block("simultaneous scalings over fields and products")



# Each affine form is (u,v,a,r,constant) with the normalization H=1.
def lin(*pairs):
    return tuple(sum(c*v[j] for c, v in pairs) for j in range(5))


def feasible(rows):
    """Exact Fourier-Motzkin. A row represents f >= 0 or f > 0."""
    for _ in range(5):
        compact = {}
        for v, strict in rows:
            g = gcd(*v)
            if not any(v[:-1]):
                if v[-1] < 0 or (not v[-1] and strict):
                    return False
                continue
            t = tuple(x//g for x in v)
            compact[t] = max(strict, compact.get(t, False))
        if not compact:
            return True
        j = min(range(len(next(iter(compact)))-1),
                key=lambda k: sum(v[k] > 0 for v in compact)*sum(v[k] < 0 for v in compact))
        plus = [(v, s) for v, s in compact.items() if v[j] > 0]
        minus = [(v, s) for v, s in compact.items() if v[j] < 0]
        rows = [(v[:j]+v[j+1:], s) for v, s in compact.items() if v[j] == 0]
        for f, s in plus:
            for h, t in minus:
                z = tuple(f[j]*b-h[j]*a for a, b in zip(f, h))
                rows.append((z[:j]+z[j+1:], s or t))
    raise AssertionError("bad dimension")


def regions():
    u, v, a, r, h = [tuple(int(i == j) for i in range(5)) for j in range(5)]
    b, ell = lin((1, u), (-1, a)), lin((1, u), (1, a), (-1, v))
    s2 = lin((1, a), (1, u), (-1, v), (-3, h))
    s = lin((2, v), (-1, u), (-1, a), (-4, h))
    common = [(x, False) for x in (
        lin((1, v), (-1, u)), lin((1, u), (1, h), (-1, v)),
        lin((4, a), (-2, u), (1, v)), lin((1, u), (-2, a)),
        r, lin((1, b), (-1, r)), ell,
        lin((-1, s2)), lin((-1, s)))]
    common.append((lin((2, u), (-1, v), (-4, h)), True))
    four = [lin((2, h)), lin((2, ell), (-1, b)), lin((2, b), (-4, h))]
    six0 = [lin((2, h)), lin((2, a), (1, ell), (-2, b)),
            lin((3, a), (-3, h)), lin((6, ell))]
    targets = (lin((1, v), (-7, h)), lin((2, v), (-13, h)),
               lin((2, u), (5, v), (-45, h)), lin((3, v), (-19, h)))
    require(feasible(common))
    require(not feasible(common+[(lin((4, v), (-3, u), (-8, h)), True)]))
    for i, target in enumerate(targets):
        base = common+[(target, True)]
        if i >= 2:
            base += [(lin((-2, s2), (-3, r)), False)]
        if i == 0:
            require(not feasible(base))
        else:
            for twice in four:
                test = base+[(lin((-4, s), (-1, twice)), False)]
                if i == 1:
                    require(not feasible(test))
                if i >= 2:
                    for g in six0:
                        require(not feasible(test+[(lin((-3, s), (-1, g)), False)]))
                    require(not feasible(test+[(lin((-3*(2 if i == 2 else 1), s),
                                                     (-1, b), (1, r)), False)]))
        # Verify the equality hole on each successive symmetric line.
        x = (Q(7), Q(13, 2), Q(45, 7), Q(19, 3))[i]
        y = x-3
        r0 = x-7
        gain4 = min(1, 3-Q(y, 2), y-2)*Q(1, 2)
        gain6 = Q(min(2, Q(y, 2) if i == 2 else y, 9-2*y), 3)
        require(sum(p*q for p, q in zip(target, (x, x, 3, 0, 1))) == 0)
        need = (0, gain4, gain6, gain6)[i]
        require(r0+need == 0 and (i <= 1 or r0+gain4 < 0))
        # The smaller exponent thresholds are no longer binding in later stages.
        for previous in targets[:i]:
            require(sum(p*q for p, q in zip(previous, (x, x, 3, 0, 1))) < 0)
    # A strip where two distinct primes each exceed K but only one exceeds half.
    for n in range(20, 221):
        for t in range(1, n//8):
            cap = n//2-2*t
            possible = [j for j in range(cap+1, n+1) if n-j > cap]
            require(possible[-1] == n-cap-1 and n//2+1 in possible)
    block("exact polyhedral coverage, holes and unique-prime strip")


def pointwise_marker():
    # Integer clearing of the degree-weighted pointwise inequality.
    from itertools import combinations_with_replacement
    n, lo, top, v, z = 60, 6, 11, 9, 8
    require(2*v+top < n//2 and z+2*top == n//2)
    examples = 0
    for j in range(9):
        for a in combinations_with_replacement(range(lo+1, top), j):
            if sum(a) > n:
                continue
            t3 = sum(sum(t) for t in combinations(a, 3) if 2*sum(t) < n)
            t2 = sum(sum(t) for t in combinations(a, 2) if max(t) <= v)
            t1 = sum(x for x in a if x <= z)
            for k in (1, 2, 3, 5, 11):
                for e in range(1 if sum(a)+lo >= n else 8):
                    for b in range(1 if sum(a)+lo >= n else 8-e):
                        # e full weights, b half weights. For nonempty graphs,
                        # sum(a)+lo<n is the only capacity property used here.
                        t = 2*e+b
                        scale0 = n*(n-lo)*4*k*(2*k-1)
                        cost0 = (1-j)**2*scale0-2*t3*(scale0//n)
                        cost0 += (2*j-1)*t*(scale0//(2*k))
                        cost0 -= t*t2*(scale0//(k*(n-lo)))
                        cost0 += (t*t-4*e-b)*(n-lo-t1)*n
                        require(abs(2*k*(1-j)-t)*(scale0//(2*k)) <= cost0)
                        examples += 1
    # Two rows representing first and second factorial moments of the same target count.
    for shape in ((503, 570, 900, 1027), (503, 570, 600, 650, 677)):
        x, y = shape[:2]
        require(sum(shape) == 3000)
        for a, b in product(range(261, 285), repeat=2):
            require(7*x-3000 < 2*a < 2*x and a+b > x)
            require(7*y-3000 < 2*(a+b) < 2*y)
    require(7*Q(17, 100)-1 == Q(19, 100))  # Equality leaves no open interval.
    for x, y in ((Q(17, 100), Q(39, 200)), (Q(501, 3000), Q(565, 3000))):
        require(x < y < Q(1, 5) and y > 7*x-1)
    print("  pointwise examples", examples)
    block("weighted incidence and cross-row observations")



def support_tests():
    # Directly invert a down-set on the eligible subset sums.
    strata = ((501, 570, 900, 1029), (503, 570, 600, 650, 677),
              (515, 590, 800, 1095), (545, 549, 610, 614, 682),
              (512, 592, 611, 631, 654), (601, 699, 760, 940))
    small = [16, 29, 38, 44, 51, 56, 67, 93, 118, 147, 207, 249, 322, 462]
    size = 1 << len(small)
    masses = [sum(x for j, x in enumerate(small) if s >> j & 1) for s in range(size)]
    max_err = 0
    sample = [0, 0, 0]
    for shape in strata:
        require(sum(shape) == 3000)
        selected = [any(7*x-3000 < 2*y < 2*x and 500 < x < 600 for x in shape) for y in masses]
        values = [0]*size
        # A greatest element exists iff the union of all members is a member.
        unions = [0]*size
        for s in range(1, size):
            total, u = 0, 0
            sub = (s-1) & s
            while sub:
                if selected[sub]:
                    total += values[sub]
                    u |= sub
                sub = (sub-1) & s
            if selected[s]:
                values[s] = 1-total
                total += values[s]
                u = s
            unions[s] = u
            if masses[s] >= 3000:
                continue
            if not u:
                require(total == 0)
                sample[0] += 1
            elif selected[u]:
                require(total == 1)
                sample[1] += 1
            else:
                require(not selected[s] and (s & u) == u)
                sample[2] += 1
            max_err = max(max_err, abs(1-total))
        require(all((s & t) == t for s, t in enumerate(unions)))
    print("  target-subset cases empty/greatest/overlap", sample, "max absolute residual", max_err)
    block("divisor-poset projection")


def reference_edge():
    # A defect polynomial may have a higher slot outside the short V-box.
    p, q = 34, 35
    require(p in PRIMES[3] and q in PRIMES[3])
    b = times(p, q)
    b2 = times(b, b)
    b3 = times(b2, b)
    c, h = deriv(b), 3**7+1
    require(coprime(c, b) and coprime(h, b))
    require(deriv(deriv(times(c, b))) == 0)
    z = rem(times(c, times(h, h)), b2)
    defect = quotient(neg(deriv(deriv(times(b, times(z, h))))), b3)
    require((b, c, h, z, defect) == (821, 33, 2188, 149235, 54))
    require(degree(z) >= 7 and defect == times(times(6, 6), 6))
    print("  defect witness B,C,H,V0,defect cube", b, c, h, z, defect)
    block("short-box guard for the S277 defect")


def direct_pair_projections():
    # Only check finite algebra/normalization here, with no asymptotic tolerances.
    for n in (6, 7, 8):
        t, cap = 1, n//2-1
        weights = {}
        co = {}
        for f in monic(n):
            weights[f] = projection(t, cap, f)
            d = {}
            for p in set(FACTOR[f]):
                if degree(p) > cap:
                    r = quotient(f, p)
                    if degree(r) > t:
                        d[degree(p)] = d.get(degree(p), 0)+degree(p)*psi(t, r)
            co[f] = d
        for sign in (1, -1):
            for offs in (1, 3, 12, 27):
                h = offs if sign == 1 else 2*3**n+offs
                actual = mm = aa = bb = uu = cr = 0
                table = Counter()
                for f in monic(n):
                    g = affine(f, h, sign)
                    x, y, f0, g0 = weights[f], weights[g], lam(f), lam(g)
                    actual += f0*g0
                    aa += x*g0
                    bb += y*f0
                    mm += x*y
                    uu += (x-f0)*(y-g0)
                    if not coprime(f, h):
                        continue
                    for u, z in co[f].items():
                        for v, w in co[g].items():
                            table[u, v] += z*w
                    if mu(f) and mu(g):
                        require((x-f0)*(y-g0) == sum(co[f].values())*sum(co[g].values()))
                    cr += sum(co[f].values())*sum(co[g].values())
                require(actual == aa+bb-mm+uu and cr == sum(table.values()))
                require(all(cap < u < n-t and cap < v < n-t for u, v in table))
    block("double projection, powers and both leading-coefficient conventions")



def main():
    start = perf_counter_ns()
    audit_code()
    red_sieve()
    red_marked()
    local_vi()
    pointwise_marker()
    incidence_certificate()
    half_degree_countermodel()
    subset_cert()
    support_tests()
    prime_tables(9)
    convolution_checks()
    direct_pair_projections()
    inv_energy()
    short_poisson()
    composite_kloosterman()
    corners()
    cubic_scaling()
    regions()
    hankel_prefixes()
    short_lift()
    two_roots()
    reference_edge()
    whole_layer(9)
    whole_layer(15)
    print("script sha256", sha256(Path(__file__).read_bytes()).hexdigest())
    print("TOTAL", COUNT, "checks; 0 failed")
    print("elapsed seconds", fmt(perf_counter_ns()-start, 9))


if __name__ == "__main__":
    main()
