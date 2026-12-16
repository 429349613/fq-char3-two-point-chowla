"""S272. Offline arithmetic certificates and finite F_3[T] stress tests.

Run with py -3.14 -I -B. All divisions in this file are explicit Fraction
constructions or integer floor divisions. No random sampling is used.
"""
import ast
from array import array
from bisect import bisect_right
from fractions import Fraction as Q
from functools import lru_cache
from hashlib import sha256
from itertools import combinations, combinations_with_replacement, product
from math import comb, gcd, isqrt
from pathlib import Path
from time import perf_counter_ns

CHECKS = 0
LAST = 0
START = 0
GRID = 6000
SCALE = 10**15
SOURCES = (6 * GRID, 19 * GRID // 3 + 1, 20 * GRID // 3 + 1)


def check(ok, *why):
    global CHECKS
    if not ok:
        raise AssertionError(why)
    CHECKS += 1


def section(label):
    global LAST
    print(f"PASS {label}  items={CHECKS-LAST:,}  cumulative={CHECKS:,}", flush=True)
    LAST = CHECKS


def up(x, y=1):
    return -((-x) // y)


def floorq(x):
    return x // 1


def decimals(x, places=9):
    sign = "-" if x < 0 else ""
    a, b = divmod(abs(x), 10**places)
    return f"{sign}{a}.{b:0{places}d}"


def report(name, interval, places=9):
    a, b = interval
    check(a <= b, name)
    r = 10**places
    s = decimals(floorq(a*r), places)
    t = decimals(up(b*r), places)
    print(f"  {name} in [{s}, {t}]")


def code_check(raw):
    tree = ast.parse(raw)
    for nd in ast.walk(tree):
        if isinstance(nd, ast.Constant):
            check(type(nd.value) in (int, str, type(None), bool, type(Ellipsis)),
                  nd.lineno, nd.value)
        if isinstance(nd, (ast.BinOp, ast.AugAssign)):
            check(not isinstance(nd.op, ast.Div), nd.lineno)
        if isinstance(nd, ast.Call) and isinstance(nd.func, ast.Name):
            check(nd.func.id not in ("float", "complex", "eval", "exec"), nd.lineno)
    check(__debug__, "run without -O")
    section("exact-arithmetic source audit")


def log_bounds(x, n=48):
    check(1 <= x <= 3)
    t = Q(x-1, x+1)
    h = t
    lo = Q(0)
    for j in range(n):
        lo += Q(2, 2*j+1)*h
        h *= t*t
    return lo, lo+Q(2*h, (2*n+1)*(1-t*t))


def exp_gamma():
    # 1/(2m+2) < H_m-log m-gamma < 1/(2m).
    m = 4096
    s = 10**23
    h = sum(s//j for j in range(1, m+1))
    l, r = log_bounds(2)
    a = Q(h, s)-12*r-Q(1, 2*m)
    b = Q(h+m, s)-12*l-Q(1, 2*m+2)
    a, b = Q(floorq(a*s), s), Q(up(b*s), s)
    check(0 < a < b < 1)
    x = y = lo = hi = Q(1)
    for j in range(1, 26):
        x *= Q(a, j)
        y *= Q(b, j)
        lo += x
        hi += y
    hi += 2*y*Q(b, 26)
    lo, hi = Q(floorq(lo*s), s), Q(up(hi*s), s)
    check(Q(17810724, 10**7) < lo <= hi < Q(17810725, 10**7))
    report("exp(gamma)", (lo, hi))
    return lo, hi


class Buchstab:
    """b_j(u)=B_j(1/u). Scale both endpoints outwards at every operation."""
    def __init__(self, end, n=GRID, scale=SCALE):
        self.n, self.s, self.end = n, scale, end
        cap = end*n
        self.lo = [array("q", [0])*(cap+1)]
        self.hi = [array("q", [0])*(cap+1)]
        one = array("q", [0])*n + array("q", [scale])*(cap+1-n)
        self.lo.append(one)
        self.hi.append(one)
        # Cubic Hermite integration on one cell. |g^(4)| <= 120.
        err = up(scale, 6*n**5)
        for j in range(2, end+1):
            l0, h0 = self.lo[j-2], self.hi[j-2]
            l1, h1 = self.lo[j-1], self.hi[j-1]
            low, high = array("q", [0])*(cap+1), array("q", [0])*(cap+1)
            ii = (j-1)*n
            ll = hh = 0
            gl = -up(h1[ii], 12*ii*ii)
            gh = -(l1[ii]//(12*ii*ii))
            if j > 2:
                gl += l0[ii-n]//(12*ii*(ii-n))
                gh += up(h0[ii-n], 12*ii*(ii-n))
            for i in range(ii, cap-n):
                k = i+1
                yl = -up(h1[k], 12*k*k)
                yh = -(l1[k]//(12*k*k))
                if j > 2:
                    yl += l0[k-n]//(12*k*(k-n))
                    yh += up(h0[k-n], 12*k*(k-n))
                dl = l1[i]//(2*i)+l1[k]//(2*k)+gl-yh-err
                dh = up(h1[i], 2*i)+up(h1[k], 2*k)+gh-yl+err
                # Also check the independent monotone-factor rectangle bounds.
                lo_rect, hi_rect = l1[i]//k, up(h1[k], i)
                ll += max(lo_rect, dl)
                hh += min(hi_rect, dh)
                check(0 <= max(lo_rect, dl) <= min(hi_rect, dh) and ll <= hh,
                      j, k, dl, dh)
                low[k+n], high[k+n] = ll, hh
                gl, gh = yl, yh
            self.lo.append(low)
            self.hi.append(high)
        self.eg = exp_gamma()
        check(max(self.hi[-1]) < 2**63)
        for i in range(1, 9):
            u = 2+Q(i, 8)
            a, b = self.value(2, u)
            c, d = log_bounds(u-1)
            check(a <= c <= d <= b, u)
        section("Hermite and independent rectangle checks")

    def value(self, j, u):
        check(u <= self.end and u >= 0, u)
        if u < j:
            return Q(0), Q(0)
        if j == 1:
            return Q(1), Q(1)
        x = u*self.n
        k = floorq(x)
        t = x-k
        if t == 0:
            return Q(self.lo[j][k], self.s), Q(self.hi[j][k], self.s)
        # Linear interpolation error <= 1/(4 n^2).
        h = Q(1, 4*self.n**2)
        a = (1-t)*self.lo[j][k]+t*self.lo[j][k+1]
        b = (1-t)*self.hi[j][k]+t*self.hi[j][k+1]
        return max(Q(0), Q(a, self.s)-h), Q(b, self.s)+h

    def tail(self, u, first=1):
        pairs = [self.value(j, u) for j in range(first, floorq(u)+1, 2)]
        return tuple(sum((p[k] for p in pairs), Q(0)) for k in (0, 1))

    def norm(self, u, which):
        check(which in ("F", "f") and u > 0)
        a, b = ((Q(1), Q(1)) if which == "F" and u < 1
                else self.tail(u, 1 if which == "F" else 2))
        return Q(a, u), Q(b, u)

    def sieve(self, u, which):
        a, b = self.norm(u, which)
        return 2*self.eg[0]*a, 2*self.eg[1]*b

    def marks(self, idx, j, limit=Q(2, 5)):
        # u=int(idx)/N. Two selected factors, then j-2 unselected.
        n, s = self.n, self.s
        lo = hi = 0
        for k in range(2*n, up(limit*idx)):
            k2 = k+1
            a = idx*self.lo[2][k]*self.lo[j-2][idx-k2]
            b = idx*self.hi[2][k2]*self.hi[j-2][idx-k]
            if k2 <= limit*idx:
                lo += a//(k2*(idx-k2)*s)
            hi += up(b, k*(idx-k)*s)
            check(2*k2 <= idx and 0 <= lo <= hi)
        return Q(lo, s), Q(hi, s)



def threshold(tab, upper_b):
    """Bracket the unique f/F crossing; the endpoint comparisons are strict."""
    bl, bh = upper_b
    a, b = Q(2), Q(5)
    for _ in range(28):
        m = Q(a+b, 2)
        fl, fh = tab.norm(m, "f")
        ul, uh = tab.norm(m, "F")
        if fh < bl*ul:
            a = m
        elif fl > bh*uh:
            b = m
        else:
            break
    check(tab.norm(a, "f")[1] < bl*tab.norm(a, "F")[0])
    check(tab.norm(b, "f")[0] > bh*tab.norm(b, "F")[1])
    check(b-a < Q(1, 100000))
    report("root f(s)=B F(s)", (a, b))
    return a, b


def source_cost(tab, idx):
    u = Q(idx, tab.n)
    a = Q(1, u)
    print(f"source a={a}")
    odd = tab.tail(u, 3)
    report("unmodified odd composites", odd)
    threshold(tab, odd)
    v = {j: tab.value(j, u) for j in (4, 5, 6)}
    m = {j: tab.marks(idx, j) for j in (3, 4, 5, 6)}
    base = tuple(2*v[4][k]+4*v[5][k]+10*v[6][k] for k in (0, 1))
    report("all short divisors, before pair correction", base)
    loss = Q(u**5, 108)*(Q(1, 5)-a)**4
    lower = base[0]+Q(2, 3)*(m[3][0]-sum(m[j][1] for j in (4, 5, 6)))
    upper = base[1]+Q(2, 3)*(m[3][1]-sum(m[j][0] for j in (4, 5, 6)))+loss
    report("absolute composite cost after correction", (lower, upper))
    report("seven-edge allowance", (loss, loss))
    check(0 < lower < upper < base[0] < odd[0] < 1)
    return upper


def old_lp(tab):
    # Endpoint a=1/6. Match the dual inequality by an explicit signed density.
    n, s = tab.n, tab.s
    lo, hi = tab.lo, tab.hi
    a0 = a1 = b0 = b1 = d0 = d1 = 0
    rows = []
    for i in range(4*n, 5*n):
        al = max(0, lo[2][i-n]-hi[2][3*n])
        ah = hi[2][i+1-n]-lo[2][3*n]
        bl, bh = lo[2][i]-ah, hi[2][i+1]-al
        dl, dh = lo[3][i]+lo[4][i], hi[3][i+1]+hi[4][i+1]
        check(0 <= al <= ah and 0 < bl <= bh and 0 < dl <= dh)
        rows.append((al, ah, bl, bh, dl, dh))
        z = i*(6*n-i)
        zz = (i+1)*(6*n-i-1)
        a0 += 6*n*al//z
        a1 += up(6*n*ah, zz)
        b0 += 6*n*bl//z
        b1 += up(6*n*bh, zz)
        d0 += 6*n*dl//z
        d1 += up(6*n*dh, zz)
    x, y = lo[2][3*n]-hi[4][6*n], hi[2][3*n]-lo[4][6*n]
    rl = Q(x+d0-a1, b1)
    rh = Q(y+d1-a0, b0)
    check(0 < rl <= rh < 1)
    vl = min(Q(a+c*rl-e, s) for a, _, c, _, _, e in rows)
    vh = max(Q(a+c*rh-e, s) for _, a, _, c, e, _ in rows)
    check(-1 < vl <= vh < 1)
    cl = Q(x+a0+d0-2*hi[5][6*n], 2*s)
    ch = Q(y+a1+d1-2*lo[5][6*n], 2*s)
    report("old LP r", (rl, rh))
    report("old LP semiprime coefficient", (vl, vh))
    report("old LP optimum", (cl, ch))
    check(Q(546, 1000) < cl <= ch < Q(547, 1000))
    section("one-sided LP certificate")


def pair_sieve(tab, w, tau, cut):
    """Long products are not sieved individually. Integrate the marked pair."""
    n, s = tab.n, tab.s
    end = up(w*n*cut)
    cap = floorq(w*tau*n)
    check(cap == w*tau*n and end*2 < w*n and cap-end >= 2*n)
    al = ah = ul = uh = 0
    for i in range(2*n, end):
        il = w*n-i-1
        ih = w*n-i
        kl = cap-i-1
        kh = cap-i
        xl, xh = tab.lo[2][i], tab.hi[2][i+1]
        yl, yh = tab.lo[3][il], tab.hi[3][ih]
        ol = sum(tab.lo[j][kl] for j in range(1, kl//n+1, 2))
        oh = sum(tab.hi[j][kh] for j in range(1, kh//n+1, 2))
        check(0 <= xl <= xh and 0 < yl <= yh and s <= ol <= oh)
        if i+1 <= w*n*cut:
            al += w*n*xl*yl//((i+1)*ih*s)
            ul += 2*w*n*xl*ol//((i+1)*kh*s)
        ah += up(w*n*xh*yh, i*il*s)
        uh += up(2*w*n*xh*oh, i*kl*s)
    return (Q(al, s), Q(ah, s)), (Q(ul, s), Q(uh, s))


def transfer(tab, c, w, theta, tau, cut=Q(1, 3)):
    s, v = w*theta, w*tau
    print(f"target beta=1/{w}, theta={theta}, tau={tau}, s={s}, v={v}")
    check(2 < s < v and theta < Q(1, 6) and tau < Q(1, 2))
    f, F = tab.norm(s, "f"), tab.norm(s, "F")
    fu, Fu = tab.norm(v, "f"), tab.norm(v, "F")
    report("f(s)", tab.sieve(s, "f"))
    report("F(s)", tab.sieve(s, "F"))
    report("unsigned f(v)", tab.sieve(v, "f"))
    report("unsigned F(v)", tab.sieve(v, "F"))
    t1 = tuple(w*((1+c)*f[k]-2*c*Fu[1-k]) for k in (0, 1))
    t2 = tuple(w*(2*fu[k]-(1+c)*F[1-k]) for k in (0, 1))
    report("lower transfer expression", t1)
    report("upper transfer expression", t2)
    base = max(t1[0], t2[0])
    odd = tuple(Q(2*r, tau) for r in tab.tail(w, 5))
    even = tuple(Q(2*r, tau) for r in tab.tail(w, 6))
    report("unmarked odd tail", odd)
    report("unmarked even tail", even)
    mass, charge = pair_sieve(tab, w, tau, cut)
    report("five-factor pair moment", mass)
    report("forward charge", charge)
    gain = Q(Q(2*mass[0], tau)-charge[1], 6)
    check(gain > 0)
    odd_lb, even_lb = base-odd[1]+gain, base-even[1]
    print("  certified lower endpoints (/10^8)",
          *(floorq(x*10**8) for x in (base, gain, odd_lb, even_lb)))
    return odd_lb, even_lb


def sieve_constants():
    tb = Buchstab(27)
    old_lp(tb)
    half_level_proxy(tb)
    e, c, classic = (source_cost(tb, i) for i in SOURCES)
    check(e < Q(149850384, 10**9) and c < Q(204191539, 10**9)
          and classic < Q(263129658, 10**9))
    # Check both the original proposed f>BF and the stronger valid transfers.
    w = 23
    theta, tau = Q(769, 5000), Q(2999, 6000)
    old = tb.tail(Q(SOURCES[2], GRID), 3)[1]
    s, v = theta*w, tau*w
    check(tb.norm(s, "f")[0] > old*tb.norm(s, "F")[1])
    check(2*tb.norm(v, "f")[0] > (1+old)*tb.norm(s, "F")[1])
    # Direct strict roughness bound and the distinct post-sieve cap.
    check(2*((w-2)//2)+1 == 21)
    check(Q(2, 13) > theta)
    base = w*(2*tb.norm(v, "f")[0]-(1+old)*tb.norm(s, "F")[1])
    print("  basic unmarked delta (/10^8)", floorq(base*10**8))
    # Baseline fallback: the original four branches alone (dense support).
    fb = 27
    u = tau*fb
    t = theta*fb
    b0 = fb*(2*tb.norm(u, "f")[0]-(1+old)*tb.norm(t, "F")[1])
    for j in (7, 8):
        delta = b0-Q(2*tb.tail(fb, j)[1], tau)
        print(f"  four-branch tail j>={j} delta (/10^8)", floorq(delta*10**8))
        check(delta > 0)
    # New branches V and VI. One application uses the corrected cost,
    # the second discards the entire correction for a robustness test.
    theta = Q(16666, 100000)
    a = Q(GRID, SOURCES[1])
    check(Q(1, 7) < a < Q(3, 19))
    d, h = transfer(tb, c, 17, theta, tau)
    check(d > Q(1613105, 10**8) and h > Q(181292824, 10**8))
    plain = sum(k*tb.value(j, Q(1, a))[1] for j, k in ((4, 2), (5, 4), (6, 10)))
    dd, hh = transfer(tb, plain, 19, theta, tau)
    check(dd > Q(15742964, 10**8) and hh > Q(238994659, 10**8))
    # Wall for the unsigned marker + reverse subtraction approach to 1+2.
    check(tb.norm(6, "f")[0] > Q(7, 25))
    check(tb.norm(Q(17, 6), "f")[1] < Q(43, 200) and c > Q(1, 5))
    check(tb.value(2, 17)[1] < Q(2773, 1000))
    check(tb.value(2, 12)[1] < Q(12, 5))
    section("signed transfers and tail certificates")



# Closed polytopes. Strict margins and the diagonal are handled separately.
def vertices(ineq):
    result = set()
    for (a, b, r), (c, d, t) in combinations(ineq, 2):
        det = a*d-b*c
        if not det:
            continue
        x, y = Q(r*d-b*t, det), Q(a*t-r*c, det)
        if all(u*x+v*y <= w for u, v, w in ineq):
            result.add((x, y))
    return result


def partitions(total, least=1, left=None):
    if not total:
        yield ()
        return
    if left == 0:
        return
    if left == 1:
        if total >= least:
            yield (total,)
        return
    for j in range(least, total+1):
        for rest in partitions(total-j, j, None if left is None else left-1):
            yield (j,)+rest


def rosser(ds, level, upper):
    degree = 0
    for i, x in enumerate(ds, 1):
        if i % 2 == int(upper) and degree+3*x >= level:
            return False
        degree += x
    return True


def split(ds, first, second):
    a, b = [], []
    for x in ds:
        if first >= x:
            a.append(x)
            first -= x
        elif second >= x:
            b.append(x)
            second -= x
        else:
            raise AssertionError((ds, a, b, x))
    return sum(a), sum(b)


def geometry():
    order = [(-1, 0, 0), (0, -1, 0), (-1, 1, 0)]
    rows = [
        ([(6, 1, 1), (11, 2, 2)], [(1, 6), (1, 7)]),
        ([(14, -1, 2)], [(1, 7), (2, 13)]),
        ([(40, 0, 1), (11, -1, 2)], [(1, 40), (1, 40)]),
        ([(7, 1, 1), (11, -1, 2)], [(1, 7), (1, 8)]),
        ([(4, 1, 1), (7, 1, 1)], [(1, 7), (1, 8)])]
    for name, (row, points) in zip(("I", "II", "III", "IV", "V"), rows):
        a, b = (Q(*i) for i in points)
        got = vertices(order+row)
        check(got == {(0, 0), (a, 0), (b, b)}, name, got)
    vi = order+[(7, -2, 1), (5, 1, 1)]
    check(vertices(vi) == {(0, 0), (Q(1, 7), 0),
                           (Q(3, 17), Q(2, 17)), (Q(1, 6), Q(1, 6))})
    check(vertices(order+[(7, -2, 1)]) == {(0, 0), (Q(1, 7), 0), (Q(1, 5), Q(1, 5))})
    check(vertices(order[:2]+[(7, 1, 1)]) ==
          {(0, 0), (0, 1), (Q(1, 7), 0)})
    check(vertices(order[:2]+[(7, 1, 1), (1, -1, 0)]) ==
          {(0, 0), (0, 1), (Q(1, 8), Q(1, 8))})
    check(Q(3, 8)-Q(1, 6) == Q(5, 24) and Q(1, 2)-Q(1, 6) == Q(1, 3))
    # Affine pieces agree on both endpoints. No convex hull is taken.
    for y in (Q(0), Q(1, 40), Q(1, 19), Q(1, 10), Q(2, 17),
              Q(1, 8), Q(1, 7), Q(2, 13), Q(1, 6)):
        prior = max((1-y)*Q(1, 6), (2+y)*Q(1, 14))
        new = max(prior, min((1+2*y)*Q(1, 7), (1-y)*Q(1, 5)))
        check(prior == ((1-y)*Q(1, 6) if y <= Q(1, 10) else (2+y)*Q(1, 14)))
        check(new == ((1-y)*Q(1, 6) if y <= Q(1, 19) else
                      (1+2*y)*Q(1, 7) if y <= Q(2, 17) else (1-y)*Q(1, 5)))
    # Expanded dual boxes and the two new exponent tests.
    for n in (83, 114, 150):
        for x in range(1, n//4+1):
            for u in range(x+1):
                for z in range(n//5+1):
                    a = n-x-u
                    t = a+6*x+6*z  # three times the leading t
                    d = t-2*a     # three times the leading Delta
                    check((d < 3*x and 2*d < t-12*x) ==
                          (4*x+u+6*z < n and 7*x+u+2*z < n))
                    check((d < 3*u and 2*d < t-6*x) ==
                          (7*x-2*u+6*z < n and 5*x+u+2*z < n))
                    check((4*d < t) or (d >= 3*u or 2*d >= t-6*x))
    for j in range(1, 26):
        for t in range(0, 60):
            for b in range(21):
                lhs = -4*j+max(0, 4*j-t+3*b)+max(0, 4*j-t-3*b)
                check(lhs == max(-4*j, -t+3*b, 4*j-2*t))
    # Dense supports. This checks all small sorted degree lists, including ties.
    count = 0
    for level in range(4, 26):
        for m in range(level):
            for parts in partitions(m):
                ds = parts[::-1]
                if ds and ds[0]*2 >= level:
                    continue
                for upper in (False, True):
                    if not rosser(ds, level, upper):
                        continue
                    count += 1
                    prefix = 0
                    for x in ds:
                        check(prefix+2*x < level)
                        prefix += x
                    for first in range(level+1):
                        u, z = split(ds, first, level-first)
                        check(u <= first and z <= level-first and u+z == m)
    # Check the two Bernoulli-polynomial sieve inequalities themselves.
    for m in range(0, 17):
        for hit in partitions(m):
            ds = hit[::-1]
            for level in (17, 21, 26):
                if ds and ds[0]*2 >= level:
                    continue
                for upper in (False, True):
                    value = 0
                    # Multiplicities in the degree list are distinct prime labels.
                    for sizes in product(*(range(ds.count(j)+1) for j in sorted(set(ds), reverse=True))):
                        ys, mult = [], 1
                        for j, c in zip(sorted(set(ds), reverse=True), sizes):
                            ys.extend([j]*c)
                            mult *= comb(ds.count(j), c)
                        if rosser(ys, level, upper):
                            value += (-1)**len(ys)*mult
                    check(value >= int(not ds) if upper else value <= int(not ds),
                          hit, level, upper, value)
    print("  Rosser supports", count)
    section("polytopes, short boxes and Rosser tests")


def degree_profiles():
    # Complement involution including exact ties. Test even the seven-edge loss.
    worst = [0]*7
    for n in range(5, 86):
        for j in range(1, 7):
            for xs in partitions(n, 1+n//7, j):
                if len(xs) != j:
                    continue
                marks = sum(5*(a+b) < 2*n for a, b in combinations(xs, 2))
                worst[j] = max(worst[j], marks)
                half2 = 0
                for i in range(1, j+1):
                    for subset in combinations(xs, i):
                        x = 2*sum(subset)
                        half2 += 2*(x < n)+(x == n)
                check(half2 == 2**j-2, xs)
                value6 = (6 if j % 2 else 2)-half2+4*marks
                predicted = (0, 6, 0, 0, -12, -24, -60)[j]+4*marks
                check(value6 == predicted and marks <= (0, 0, 0, 1, 3, 7, 15)[j])
                if j == 5 and marks == 7:
                    check(5*(xs[1]+xs[4]) < 2*n and 5*(xs[2]+xs[3]) >= 2*n)
                    check(value6 == 4 and 5*xs[1] < n)
        for xs in partitions(n, 1+n//19, 5):
            if len(xs) == 5:
                edges = sum(3*(x+y) <= n for x, y in combinations(xs, 2))
                check(edges <= 6 and 3*(xs[1]+xs[4]) > n)
    check(worst[5] == 7)
    print("  source pair maxima by j", worst[1:])
    section("degree profiles, complement ties and fractional charges")



# Base-three encoding. Coefficient of T^i is the i-th least significant trit.
POW = tuple(3**i for i in range(100))


def deg(a):
    return bisect_right(POW, a)-1


def layer(n):
    return range(POW[n], 2*POW[n])


def plus(a, b):
    ans, w = 0, 1
    while a and b:
        ans += ((a+b) % 3)*w
        a, b, w = a//3, b//3, 3*w
    return ans+(a+b)*w


def neg(a):
    return plus(a, a)


def minus(a, b):
    return plus(a, neg(b))


def mul(a, b):
    if a < b:
        a, b = b, a
    ans = 0
    while b:
        now = b % 3
        if now:
            ans = plus(ans, a if now == 1 else neg(a))
        a, b = 3*a, b//3
    return ans


def qr(a, b):
    assert b
    j = deg(b)
    c = b//POW[j]
    q = 0
    while a and (k := deg(a)) >= j:
        x = (a//POW[k])*c % 3
        q += x*POW[k-j]
        a = minus(a, (b if x == 1 else neg(b))*POW[k-j])
    return q, a


def mod(a, b):
    return qr(a, b)[1]


def exact(a, b):
    q, r = qr(a, b)
    check(r == 0)
    return q


def pgcd(a, b):
    while b:
        a, b = b, mod(a, b)
    return a if not a or a//POW[deg(a)] == 1 else neg(a)


@lru_cache(maxsize=65536)
def inv(a, b):
    if b == 1:
        return 0
    r, s, x, y = b, mod(a, b), 0, 1
    while s:
        q, rem = qr(r, s)
        r, s, x, y = s, rem, y, minus(x, mul(q, y))
    check(r in (1, 2))
    return mod(mul(x, r), b)


def deriv(a):
    ans = 0
    for i in range(1, deg(a)+1):
        ans += (i*(a//POW[i]) % 3)*POW[i-1]
    return ans


def cube(a):
    return sum((a//POW[j] % 3)*POW[3*j] for j in range(deg(a)+1))


def wr(a, b):
    return minus(mul(a, deriv(b)), mul(deriv(a), b))


def trace_pair(a, p):
    return mod(a, p)//POW[deg(p)-1]


def is_prime_test(f):
    n, x = deg(f), 3
    for j in range(1, n+1):
        x = mod(cube(x), f)
        if j <= n//2 and pgcd(f, minus(x, 3)) != 1:
            return False
    return x == mod(3, f)


FACT = {1: ()}
DIVS = {1: (1,)}
MU = {1: 1}
LIOU = {1: 1}
PRIMES = {}


def build_tables():
    for n in range(1, 9):
        ps = []
        for f in layer(n):
            fac = None
            for k in range(1, 1+n//2):
                for p in PRIMES[k]:
                    q, r = qr(f, p)
                    if not r:
                        fac = (p,)+FACT[q]
                        break
                if fac:
                    break
            if not fac:
                ps.append(f)
                fac = (f,)
            FACT[f] = fac
            check(is_prime_test(f) == (len(fac) == 1), f)
            LIOU[f] = (-1)**len(fac)
            MU[f] = LIOU[f] if len(set(fac)) == len(fac) else 0
            divs = {1}
            for p in fac:
                divs |= {mul(x, p) for x in divs}
            DIVS[f] = tuple(sorted(divs))
            check(max(divs) == f)
            check(sum(MU[d] for d in divs) == 0)
            check(sum(MU[exact(f, mul(d, d))] for d in divs if not mod(f, mul(d, d)))
                  == LIOU[f])
            check(bool(MU[f]) == (pgcd(f, deriv(f)) == 1))
        PRIMES[n] = tuple(ps)
        check(sum(k*len(PRIMES[k]) for k in range(1, n+1) if not n % k) == POW[n])
    section("F3 factorization, irreducibility, square tails")


def proxy(n):
    ps = PRIMES[n]
    triples = []
    marked, unmarked = [], []
    wsum = 0
    for f in layer(n):
        xs = [deg(p) for p in FACT[f]]
        if not MU[f] or min(xs)*6 <= n:
            continue
        check(len(xs) <= 3)
        w = sum(3*d <= n for d in xs)
        if len(xs) == 3:
            triples.append(f)
            wsum += w
        if len(xs) == 2:
            check(w in (0, 1))
            (marked if w else unmarked).append(f)
    bias = Q(len(triples), len(ps))
    vec = {p: bias for p in ps}
    vec.update(dict.fromkeys(triples, Q(-1)))
    vec.update(dict.fromkeys(marked, Q(wsum, len(marked))))
    vec.update(dict.fromkeys(unmarked, Q(-wsum, len(unmarked))))
    check(all(abs(x) <= 1 for x in vec.values()))
    check(sum(vec.values()) == sum(MU[f]*s for f, s in vec.items()) == 0)
    for k in range(n//3+1):
        for d in layer(k):
            total = Q(0)
            for x in layer(n-k):
                f = mul(d, x)
                val = vec.get(f, 0)
                if 0 < 6*k <= n or not MU[d]:
                    check(val == 0, n, d, x)
                total += val
            check(total == 0, n, d)
    check(bias == {6: Q(1, 116), 7: Q(1, 13), 8: Q(23, 135)}[n])
    print(f"  n={n} proxy maximum={bias}, triple markers={wsum},"
          f" semiprime cells={len(marked)},{len(unmarked)}")
    section("exact finite signed proxy")


def affine(f, lam, h):
    return plus(f if lam == 1 else neg(f), h)


def tag(d, H):
    return int(d != 1 and deg(FACT[d][0]) > H)


def shell_identities(n):
    for f in layer(n):
        ps = FACT[f]
        k = deg(ps[0])
        active = {p for p in ps if deg(p) == k}
        m = len(active)
        repeat = sum(ps.count(p) > 1 for p in active)
        coefs = []
        for p in active:
            x = exact(f, p)
            mx = len({q for q in FACT[x] if deg(q) == k})
            check(LIOU[f] == -LIOU[x])
            coefs.append(Q(1, 1+mx))
            # No small prime can be part of a rough marker.
            for h in range(k, n//2+1):
                check([d for d in DIVS[f] if tag(d, h)] ==
                      [d for d in DIVS[x] if tag(d, h)])
        check(sum(coefs) == 1-Q(repeat, m*(m+1)))
        if MU[f]:
            j = len(ps)
            w = sum(2*(2*deg(d) < n)+(2*deg(d) == n)
                    for d in DIVS[f] if d != 1)
            check(w == 2**j-2)
    section(f"n={n} repeated minima and removable marks")


def affine_tests(n, lam, h):
    # S, C, prime J and odd-composite T are accumulated separately.
    # Dictionary keys include the exact minimum degree; suffixes give all cutoffs.
    terms = {}
    shared = {}
    mask_diff = 0
    prime_data = [0, 0, 0, 0, 0, 0]
    seen = set()
    for f in layer(n):
        g = affine(f, lam, h)
        check(g in layer(n) and affine(minus(g, h), lam, 0) == f)
        seen.add(g)
        fac = FACT[f]
        sf = MU[f] != 0
        val = len(fac)
        mind = deg(fac[0])
        if val == 1:
            prime_data[0] += 1
            prime_data[1] += MU[g]
            prime_data[2] += LIOU[g]
            prime_data[3] += MU[g]**2
            prime_data[4] += int(len(FACT[g]) == 1)
            prime_data[5] += int(len(FACT[g]) == 3)
        for m in DIVS[g]:
            y = deg(m)
            z = exact(g, m)
            check(LIOU[g] == LIOU[m]*LIOU[z])
            mask = sum(MU[b] for b in DIVS[m] if b in DIVS[z])
            check(mask == int(pgcd(m, z) == 1))
            check(MU[g] == MU[m]*MU[z]*mask)
            strip = sum(MU[exact(z, j)] for j in DIVS[z] if set(FACT[j]) <= set(FACT[m]))
            check(MU[g] == MU[m]*strip)
            mask_diff += int(MU[g] != MU[m]*MU[z])
            if sf:
                row = terms.setdefault((m, mind), [0]*12)
                for i, a in enumerate((MU[g], MU[z], LIOU[g])):
                    b = 4*i
                    row[b] += a
                    row[b+1] += MU[f]*a
                    if val == 1:
                        row[b+2] += a
                    elif val % 2:
                        row[b+3] += a
            for p in set(fac):
                k = deg(p)
                if p in FACT[m]:
                    check(not mod(h, p))
                    shared[p, m] = 1+shared.get((p, m), 0)
                    continue
                if k+y > n:
                    continue
                x = exact(f, p)
                # First parameterize F, then X. The second intercept moves with P.
                f0 = mod(mul(neg(h), lam % 3), m)
                l = mul(p, lam % 3)
                a = mod(mul(neg(h), inv(l, m)), m)
                x0 = exact(minus(x, a), m)
                b = exact(affine(mul(p, a), lam, h), m)
                check(x0 in layer(n-k-y) and x == plus(a, mul(m, x0)))
                check(z == plus(b, mul(l, x0)))
                check(f == plus(f0, mul(m, exact(minus(f, f0), m))))
                check(minus(mul(m, b), mul(l, a)) == h)
                if k <= y and pgcd(h, m) == 1:
                    rec = mod(mul(mul(neg(h), lam % 3), inv(x, m)), m)
                    check(p == (rec if k < y else plus(rec, m)))
    check(len(seen) == POW[n] and mask_diff > 0)
    both = 0
    for y in range(n+1):
        for m in layer(y):
            accum = [0]*12
            for k in range(n, 0, -1):
                row = terms.get((m, k))
                if row:
                    for i in range(12):
                        accum[i] += row[i]
                for b in (0, 4, 8):
                    check(accum[b]-accum[b+1] == 2*(accum[b+2]+accum[b+3]),
                          n, lam, h, m, k, b)
            for p in set(FACT[m]):
                expected = 0 if mod(h, p) else POW[n-y]
                check(shared.get((p, m), 0) == expected)
                both += expected
    for k in range(1, n+1):
        for y in range(k, n+1):
            actual = sum(v for (p, m), v in shared.items() if deg(p) == k and deg(m) == y)
            exact_count = sum(not mod(h, p) for p in PRIMES[k])*POW[n-k]
            check(actual == exact_count and k*actual <= n*POW[n-k])
    print(f"  n={n} lam={lam} h(code)={h} shared={both}, mask failures prevented={mask_diff},"
          f" [pi,mu,lambda,sf,primes,triples]={prime_data}")
    section("all M and cutoffs, quotient CRT, exceptional rows")


def fixed_obstruction(n):
    # Every column belongs to at most one row. Use that row's sign to saturate it.
    for k, y in ((1, 1), (1, 2), (2, 2), (2, 3)):
        for m in PRIMES[y]:
            col = {}
            for p in PRIMES[k]:
                if m == p:
                    continue
                for x in layer(n-k):
                    g = plus(mul(p, x), 1)
                    if not mod(g, m):
                        check(x not in col)
                        col[x] = (p, LIOU[g])
            check(sum(sign*LIOU[plus(mul(p, x), 1)] for x, (p, sign) in col.items())
                  == len(col) == (len(PRIMES[k])-int(k == y))*POW[n-k-y])
    section(f"n={n} fixed-modulus obstruction")


def finite_layers():
    build_tables()
    for n in (6, 7, 8):
        proxy(n)
        shell_identities(n)
        affine_tests(n, 1, 1)
        affine_tests(n, -1, 2*POW[n]+1)
        fixed_obstruction(n)



def short_boxes():
    # Test the shear before Cauchy, including a box with the shorter scalar zero.
    for gap, size in ((0, 1), (1, 2), (2, 2)):
        for l, k in product(range(1, 12), repeat=2):
            z = wr(l, k)
            if not z:
                continue
            for m in range(POW[1+gap]):
                kk = plus(k, mul(cube(m), l))
                check(wr(l, kk) == z)
                for c, d in product(range(POW[size]), range(POW[max(0, size-gap)])):
                    cc = minus(c, mul(m, d))
                    v = plus(mul(cube(c), l), mul(cube(d), k))
                    check(cc < POW[size] and
                          plus(mul(cube(cc), l), mul(cube(d), kk)) == v)
                    check(not deriv(deriv(mul(v, z))))
    # Verify collisions in branch VI by collecting the actual pairs of residues.
    nontrivial = 0
    for x, left, right, u in ((2, 1, 0, 1), (3, 1, 1, 2), (4, 2, 1, 3),
                             (4, 2, 0, 4)):
        for p in PRIMES[x]:
            labels = {}
            for c, d in product(range(POW[left]), range(POW[right])):
                if not (c or d):
                    continue
                residues = set()
                for m in layer(u):
                    if m == p:
                        continue
                    r = inv(m, p)
                    key = mod(mul(cube(c), r), p), mod(mul(cube(d), r), p)
                    check(key not in residues and key != (0, 0))
                    residues.add(key)
                    for cc, dd, mm in labels.get(key, ()):
                        check(mul(c, dd) == mul(d, cc))
                        check(mm != m)
                        nontrivial += 1
                    labels.setdefault(key, []).append((c, d, m))
    check(nontrivial > 0)
    print("  parallel collisions explicitly retained", nontrivial)
    section("Z-only Cauchy shear and label separation")


# A closed finite model of the zero-kernel question. Use two bit planes for F3.
def radd(a, b):
    a1, a2 = a
    b1, b2 = b
    return ((a1 & ~(b1 | b2)) | (b1 & ~(a1 | a2)) | (a2 & b2),
            (a2 & ~(b1 | b2)) | (b2 & ~(a1 | a2)) | (a1 & b1))


def row_basis(rows):
    pivots = {}
    for a, b in rows:
        while a | b:
            i = (a | b).bit_length()-1
            if b >> i:
                a, b = b, a
            if i not in pivots:
                pivots[i] = a, b
                break
            u, v = pivots[i]
            a, b = radd((a, b), (v, u))
    return pivots


def span(rows):
    v = [(0, 0)]
    for x in rows:
        v += [radd(y, z) for y in v for z in (x, x[::-1])]
    return v


def to_bits(xs):
    a, b = 0, 0
    for i, x in enumerate(xs):
        if x == 1:
            a |= 1 << i
        if x == 2:
            b |= 1 << i
    return a, b


def reversed_trits(a, length):
    left, right = 0, 0
    for _ in range(length):
        x = a % 3
        left = (left << 1) | (x == 1)
        right = (right << 1) | (x == 2)
        a //= 3
    return left, right


def dual(uu, bb, ell, t, d):
    # Z-coordinate basis 1,...,T^(d-1), B,TB,...,T^(t-d)B.
    # Rows read the coefficients with indices 3i+1 of UZ (axis T).
    high = t+1-d
    s1, s2 = reversed_trits(uu, ell)
    v1, v2 = reversed_trits(mul(uu, bb), ell+d)
    mask0, mask1 = (1 << d)-1, (1 << high)-1
    rows = []
    for k in range(1, ell+t, 3):
        l, r = ell+t-k, ell+d+t-k
        a = ((s1 << (t+1)) >> l) & mask0
        b = ((s2 << (t+1)) >> l) & mask0
        c = ((v1 << (t+1)) >> r) & mask1
        e = ((v2 << (t+1)) >> r) & mask1
        rows.append((a | (c << d), b | (e << d)))
    piv = row_basis(rows)
    low = [v for i, v in piv.items() if i < d]
    defect = high-len(piv)+len(low)
    m = t+1-len(piv)
    return low, defect, m


def en_mul(a, b):
    x, y = a
    z, t = b
    return (x*z-y*t, x*t+y*z-y*t)


def en_conj(a):
    return (a[0]-a[1], -a[1])


def en_norm(a):
    return a[0]**2-a[0]*a[1]+a[1]**2


def phase_sum(values):
    counts = [0, 0, 0]
    for k in values:
        counts[k % 3] += 1
    return counts[0]-counts[2], counts[1]-counts[2]


def local_tables(p):
    x, q = deg(p), POW[deg(p)]
    field = [[mod(mul(a, b), p) for b in range(q)] for a in range(q)]
    sq = [field[a][a] for a in range(q)]
    invsq = [inv(sq[a], p) for a in range(1, q)]
    val = lambda z: z//POW[x-1]
    kl = [phase_sum(val(field[a][v])+val(i) for i, v in enumerate(invsq, 1))
          for a in range(q)]
    for a in range(1, q):
        check(en_norm(kl[a]) <= 9*q)
        check(kl[neg(a)] == en_conj(kl[a]))
    check(sum(u for u, _ in kl[1:]) == 1 and sum(v for _, v in kl[1:]) == 0)
    check(sum(en_norm(v) for v in kl) == q*(q-2))  # z and -z have the same inverse square
    pairing = [to_bits(trace_pair(b*POW[j], p) for j in range(2*x))
               for b in range(q)]
    return field, sq, kl, pairing


def collision(p, q):
    x = deg(p)
    assert x == deg(q)
    t = 11*x//3
    ell, d, size = 2*t-5*x+3, 2*x, POW[x]
    b = mul(p, q)
    ptab, p2, kp, pp = local_tables(p)
    qtab, q2, kq, pq = local_tables(q)
    lookup = {radd(pp[i], pq[j]): (i, j) for i in range(size) for j in range(size)}
    check(len(lookup) == size**2)
    counts = [[0]*size for _ in range(size)]
    good = exc = loses = denom_h = 0
    rank_hist = {}
    # U and -U have the same annihilator. Take both signs explicitly in Y.
    for uu in range(1, POW[ell]):
        if uu >= neg(uu):
            continue
        a, c = mod(uu, p), mod(uu, q)
        if not a or not c:
            exc += 2
            continue
        low, defect, m = dual(uu, b, ell, t, d)
        check(defect >= 0 and len(low) == d-m+defect)
        if defect:
            loses += 2
            continue
        good += 2
        rank_hist[m] = rank_hist.get(m, 0)+2
        ann = [lookup[key] for key in span(low)]
        check(len(ann) == POW[d-m])
        for i, j in ann:
            if i and j:
                z1, z2 = ptab[a][p2[i]], qtab[c][q2[j]]
                check(z1 and z2)
                counts[z1][z2] += POW[m]
                counts[neg(z1)][neg(z2)] += POW[m]
                denom_h += 2
        # Independent, uncompressed Z-loop for the first few U.
        if (x == 2 and good <= 16) or (x == 3 and good == 2):
            image = []
            for z in range(POW[t+1]):
                if not deriv(deriv(3*mul(uu, z))):
                    image.append((mod(z, p), mod(z, q)))
            check(len(set(image)) == len(image) == POW[m])
            for i, j in ann:
                check(all((ptab[i][r]//POW[x-1]+qtab[j][s]//POW[x-1]) % 3 == 0
                          for r, s in image))
    check(good+exc+loses == POW[ell]-1)
    mass = sum(map(sum, counts))
    second = sum(v*v for row in counts for v in row)
    supp = sum(v > 0 for row in counts for v in row)
    check(mass and second*(size-1)**2 >= mass**2)
    delta = Q((size-1)**2*second, mass**2)-1
    # All unit choices of the two local label constants, using Z[omega].
    rows = []
    ix = range(1, size)
    for a in ix:
        row = []
        for j in ix:
            u = v = 0
            for i in ix:
                r, s = kp[ptab[a][i]]
                u += counts[i][j]*r
                v += counts[i][j]*s
            row.append((u, v))
        rows.append(row)
    max_sq = avg_sq = val11 = 0
    sx = sy = 0
    for a in ix:
        for c in ix:
            u = v = 0
            for j in ix:
                r, s = en_mul(rows[a-1][j-1], en_conj(kq[qtab[c][j]]))
                u, v = u+r, v+s
            check(v == 0)
            sx, sy = sx+u, sy+v
            sq = en_norm((u, v))
            if a == c == 1:
                val11 = Q(u, size*mass)
            avg_sq += sq
            max_sq = max(max_sq, sq)
    check(sx == mass and sy == 0)
    maximum = Q(max_sq, (size*mass)**2)
    average = Q(avg_sq, ((size-1)*size*mass)**2)
    check(average <= maximum <= 81)
    print(f"  x={x} P={p} Q={q} t={t} ell={ell} good={good} nonunit={exc}"
          f" noninjective={loses} by_dim={sorted(rank_hist.items())}")
    print(f"    unit support={supp}/{(size-1)**2}, (U,b)={denom_h},"
          f" relative collision excess={delta}")
    print(f"    signed(1,1)={val11}, mean_square={average}, worst_square={maximum}")
    return delta


def kernel_checks():
    for p, q in combinations(PRIMES[2], 2):
        val = collision(p, q)
        if (p, q) == (10, 14):
            check(val == Q(164, 1849))
    val = collision(34, 35)
    check(val == Q(1342717, 67092481))
    collision(PRIMES[4][0], PRIMES[4][1])
    section("actual dual frequencies and exact inverse-square phases")



def cube_root_part(a):
    b = pgcd(pgcd(a, deriv(a)), deriv(deriv(a)))
    g = sum((b//POW[j] % 3)*POW[j//3] for j in range(0, deg(b)+1, 3))
    check(cube(g) == b)
    return g, exact(a, b)


def poly_space(a, length):
    """All H in the degree box satisfying (a H)''=0 by incremental kernels."""
    basis = [POW[i] for i in range(max(0, length))]
    for k in range(2, deg(a)+length, 3):
        row = [mul(a, b)//POW[k] % 3 for b in basis]
        if not any(row):
            continue
        pivot = next(i for i, r in enumerate(row) if r)
        w = mul(basis[pivot], row[pivot])
        basis = [minus(b, mul(w, row[i])) for i, b in enumerate(basis) if i != pivot]
    space = [0]
    for b in basis:
        space += [plus(c, d) for c in space for d in (b, neg(b))]
    return space


def lift_dual_test():
    # Independent construction using H, with no row-space restriction on Z.
    p, q, t, ell, axis = 10, 14, 7, 7, 3
    bb = mul(p, q)
    b2 = mul(bb, bb)
    d = deg(bb)
    bp = deriv(bb)
    lookup = {}
    for w in range(POW[d]):
        key = to_bits(trace_pair(w*POW[j], bb) for j in range(d))
        lookup[key] = w
    check(len(lookup) == POW[d])
    fibres = {}
    all_h = 0
    for u in range(1, POW[ell]):
        if pgcd(u, bb) != 1:
            continue
        g, v = cube_root_part(mul(axis, u))
        low, defect, m = dual(u, bb, ell, t, d)
        expected = {lookup[k] for k in span(low)}
        got = set()
        # Degree <= 2d-t+deg(V)-3, hence strict length 2d-t+deg(V)-2.
        for h in poly_space(mul(bb, v), 2*d-t+deg(v)-2):
            b = mod(mul(h, inv(mul(bp, v), bb)), bb)
            check(b not in got)
            got.add(b)
            if pgcd(b, bb) != 1:
                continue
            all_h += 1
            z = mul(mul(v, bb), h)
            check(not deriv(deriv(z)))
            e3 = deriv(z)
            lhs = mod(mul(u, mul(b, b)), bb)
            rhs = mod(mul(cube(mul(g, h)), inv(mul(mul(e3, axis), bp), bb)), bb)
            check(lhs == rhs, u, h, b)
            # The incidence mod B forces one and only one lift to B^2.
            lift = mod(mul(mul(cube(g), mul(h, h)), inv(v, b2)), b2)
            check(mod(lift, bb) == mod(mul(mul(axis, mul(bp, bp)), lhs), bb))
            if lhs not in fibres:
                fibres[lhs] = lift
            check(lift == fibres[lhs])
        check(got == expected and len(got) == POW[d-m+defect], u)
    check(len(fibres) == 64)
    print("  dual H unit incidences", all_h, "unique B^2 lifts", len(fibres))
    section("cube stripping and the forced second digit")



@lru_cache(maxsize=None)
def log_ratio(v):
    check(v >= 1)
    a = b = 0
    while v > 2:
        v *= Q(1, 2)
        l, r = log_bounds(2, 24)
        a += l
        b += r
    l, r = log_bounds(v, 24)
    return Q(floorq((a+l)*10**12), 10**12), Q(up((b+r)*10**12), 10**12)


@lru_cache(maxsize=None)
def pairs_below(m, stop):
    # The bins are open. Both orientations are included, also within a bin.
    small = {i: log_ratio(Q(i+1, i)) for i in range(1, m-1)}
    a = b = jval = Q(0)
    for i, (l, h) in small.items():
        near = range(max(1, m-i), min(m-1, stop-1-i))
        v = sum((small[k][0] for k in near), Q(0))
        w = sum((small[k][1] for k in near), Q(0))
        check(all(m <= i+k and i+k+2 <= stop for k in near))
        a += l*v
        b += h*w
        jval += h*w*w
    return Q(a, 2), Q(b, 2), jval


def strip_saving(x, left, m, mode, third=True):
    l = Q(7*x-1, 2)
    h = min(Q(1, 6), Q(87, 50)*l) if third else min(left, Q(41, 25)*l)
    if mode == "VI":
        h = min(h, 1-5*x)
    elif mode == "VII":
        h = min(h, 1-Q(19, 4)*x)
    if h <= l:
        return Q(0)
    check(0 < l < h <= left and 2*h < Q(1, 2) and (not third or 3*h <= Q(1, 2)))
    check(7*x-2*l == 1 and (mode != "VI" or 5*x+h <= 1))
    check(mode != "VII" or 19*x+4*h <= 4)
    low, hi = log_ratio(Q(h, l))
    main = low-hi*hi*(1-(h-l) if third else 1)
    a, b, jval = pairs_below(m, floorq(Q(m*h, l)))
    extra = max([Q(0)]+[Q((1-2*hi)*a, k)-Q(b*b+jval, k*(2*k-1))
                        for k in range(1, 9)])
    check(0 <= main <= main+extra < 1)
    return main+extra


def unpadded_cost(tb, idx):
    u = Q(idx, tb.n)
    check(5 <= u <= 6)
    m3, m4, m5 = (tb.marks(idx, j) for j in (3, 4, 5))
    ret = tuple(2*tb.value(4, u)[k]+4*tb.value(5, u)[k]
                +Q(2, 3)*(m3[k]-m4[1-k]-m5[1-k]) for k in (0, 1))
    check(ret[0] <= ret[1])
    return ret


def marked_strips():
    # Every inequality below is pointwise. No independence assumption for signs.
    for n in range(13):
        for z in range(100):
            for k in range(1, 9):
                lhs = abs(1-n-Q(z, k))
                rhs = ((1-n)**2 - ((n-1)*(n-2) if n >= 3 else 0)
                       + Q((2*n-1)*z, k)+Q(z*(z-1), k*(2*k-1)))
                check(lhs <= rhs, n, z, k)
    tb = Buchstab(6)
    count, bins = 100, 80
    mem = {}
    for mode, div in (("VI", 3), ("VII", 2), ("VI+", 1)):
        # Endpoints u_i = 6-i/(div*count), x_i=1/u_i.
        check(tb.n % (div*count) == 0)
        flow = []
        for i in range(1, count+1):
            x, left = Q(div*count, 6*div*count-i), Q(div*count, 6*div*count-i+1)
            best = strip_saving(x, left, bins, mode)
            if mode == "VI+":
                best = max(best, strip_saving(x, left, bins, mode, False))
            flow.append(best)
        check(flow[-1] == 0)
        if mode != "VI+":
            # A later window works earlier because the cap is then always 1/6.
            flow = [max(flow[i:]) for i in range(count)]
        gain = Q(0)
        for i, save in enumerate(flow):
            idx = 6*tb.n-(tb.n*i)//(div*count)
            if idx not in mem:
                mem[idx] = unpadded_cost(tb, idx)
            lo, hi = mem[idx]
            if i == 0:
                start = hi+Q(1, 11250)
                gain += save*lo
            else:
                gain += (save-flow[i-1])*(hi if save <= flow[i-1] else lo)
        answer = start-gain
        print("  shell modes", mode, "gain lower (/10^9)",
              floorq(gain*10**9), "bias upper (/10^9)", up(answer*10**9))
        expected = {"VI": 139286347, "VII": 133671215, "VI+": 124329750}
        check(up(answer*10**9) == expected[mode] and (mode != "VI+" or 8*answer < 1))
    section("marked prime rows beyond the unmarked boundary")


def branch_seven():
    # Direct four-coordinate transform versus the v=1/(s*t^2) identity.
    # At Q=9 the test is exactly at the coefficient-count boundary.
    p = 10
    q = POW[deg(p)]
    field, sq, _, _ = local_tables(p)
    invs = [0]+[inv(i, p) for i in range(1, q)]
    val = lambda a: a//3
    dot = lambda a, b, c, d: plus(field[a][c], field[b][d])
    labs = []
    for m in layer(2):
        if p == m:
            continue
        v = inv(m, p)
        for c, d in product(range(3), repeat=2):
            if c or d:
                phase = (m+c+2*d+m*c+2*m*d) % 3
                labs.append((field[c][v], field[d][v], phase))

    def energy(a, b):
        return en_norm(phase_sum(j+val(dot(c, d, a, b)) for c, d, j in labs))

    # All 9^4 points, including the singular locus with value zero.
    vals = {}
    for x, y, z, w in product(range(q), repeat=4):
        det = minus(field[x][w], field[z][y])
        r = invs[sq[det]]
        vals[x, y, z, w] = (energy(field[x][r], field[y][r]) if det else 0, 0)
    roots = ((1, 0), (0, 1), (-1, -1))
    for j in range(4):
        nxt = {}
        for key in product(range(q), repeat=4):
            a = b = 0
            for x in range(q):
                z = key[:j]+(x,)+key[j+1:]
                aa, bb = en_mul(vals[z], roots[val(field[key[j]][x])])
                a, b = a+aa, b+bb
            nxt[key] = (a, b)
        vals = nxt
    for b1, b2 in product(range(q), repeat=2):
        if not (b1 or b2):
            continue
        r1, r2 = b2, neg(b1)
        s1, s2 = (invs[b1], 0) if b1 else (0, invs[b2])
        check(minus(field[r1][s2], field[r2][s1]) == 1 and dot(b1, b2, r1, r2) == 0)
        support = {}
        for c, d, j in labs:
            support.setdefault(dot(c, d, r1, r2), []).append(j)
        zeros = len(support.get(0, []))
        check(zeros <= 3*8)
        check(sum(len(v)**2 for k, v in support.items() if k) <= 8*8**2)
        weights = [energy(field[v][r1], field[v][r2]) for v in range(q)]
        check(sum(weights) == q*sum(en_norm(phase_sum(z)) for z in support.values()))
        for a1, a2 in product(range(q), repeat=2):
            aa = dot(a1, a2, r1, r2)
            bb = dot(b1, b2, s1, s2)
            check(bb != 0)
            x = y = 0
            for v in range(1, q):
                r, s = phase_sum(val(field[aa][invs[field[v][sq[t]]]])+
                                 val(field[bb][t]) for t in range(1, q))
                check((r, s) == (-1, 0) if not aa else en_norm((r, s)) <= 9*q)
                x += weights[v]*r
                y += weights[v]*s
            check(vals[a1, a2, b1, b2] == (x*q, y*q))
    for x in range(1, 21):
        for u in range(x+1):
            for z in range(9):
                for n in (61, 97, 120):
                    d = 7*x+u+6*z-n
                    t = n+5*x-u+6*z
                    check(3*d+3*x-t == 19*x+4*u+12*z-4*n)
                    if d >= 0 and d < 3*u and 3*d+3*x < t:
                        check(4*d < t and 15*x+2*d < 2*t)
    section("branch VII finite transform and Parseval")



def amplified_labels():
    # Specific nonzero additive functionals on several affine coefficient boxes.
    # The Fourier sum has absolute value 0 or |E| before deleting the origin.
    for p in (10, 34):
        q = POW[deg(p)]
        for xi, eta in ((1, 1), (1, 3), (3, 1), (3, 0), (0, 1)):
            vec = [(c, d, mod(minus(mul(eta, cube(c)), mul(xi, cube(d))), p))
                   for c in range(3) for d in range(3)]
            kernel = sum(t == 0 for _, _, t in vec)
            for i, j, b in product(range(3), repeat=3):
                box = [(c, d, t) for c, d, t in vec if (i*c+j*d-b) % 3 == 0]
                if not box:
                    continue
                g = []
                for w in range(q):
                    v = phase_sum(c+2*d+trace_pair(mul(w, z), p) for c, d, z in box)
                    check(en_norm(v) in (0, len(box)**2))
                    g.append(v)
                check(sum(isqrt(en_norm(v)) for v in g) <= q*kernel)
                if b == 0:
                    g = [(r-1, s) for r, s in g]
                for u in range(1, deg(p)+1):
                    mods = [m for m in layer(u) if m != p]
                    total = 0
                    for w in range(1, q):
                        xs = [mod(mul(w, inv(m, p)), p) for m in mods]
                        check(len(set(xs)) == len(xs))
                        f = [en_mul(g[z], ((1, 0), (0, 1), (-1, -1))[m % 3])
                             for z, m in zip(xs, mods)]
                        norm = en_norm((sum(v for v, _ in f), sum(t for _, t in f)))
                        check(norm <= q*q*(kernel+1)**2)
                        total += norm
                    check(total <= q*q*POW[u]*(kernel+1)**2)
    bad = 0
    for x, l1, l2, h1, h2 in ((4, 2, 1, 2, 1), (5, 3, 1, 2, 2)):
        for xi in range(1, POW[h1]):
            for eta in range(1, POW[h2]):
                if wr(xi, eta) == 0:
                    continue
                pols = [(c, d, minus(mul(eta, cube(c)), mul(xi, cube(d))))
                        for c in range(1, POW[l1]) for d in range(1, POW[l2])]
                check(all(t for _, _, t in pols))
                mass = 0
                for p in PRIMES[x]:
                    v = [(c, d) for c, d, t in pols if mod(t, p) == 0]
                    mass += (1+len(v))**2
                    if v:
                        bad += 1
                        c, d = v[0]
                        check(all(mul(c, b) == mul(a, d) for a, b in v))
                        g = pgcd(c, d)
                        e = min(l1-deg(c)+deg(g), l2-deg(d)+deg(g))
                        check(1+len(v) == POW[e])
                check(mass <= len(PRIMES[x])+9*l1*l2*POW[l1+l2])
    check(bad > 0)
    for n in (60, 101, 216):
        for x in range(1, n//5+1):
            for u in range(x+1):
                for z in range(n//6+1):
                    d = 7*x+u+6*z-n
                    t = n+5*x-u+6*z
                    if d < 0 or d >= 3*u:
                        continue
                    check(t > 9*x and t > 3*d)
                    check(21*x-6*u-2*t == -3*x-24*z+2*d-6*u < 0)
                    check(t-3*d == 4*(n-7*x+2*u-6*z)+12*(x-u)+12*z)
    print("  nonzero ratio-kernel cases", bad)
    section("VI+ affine transform, common multiplier and kernel average")


def half_level_proxy(tb):
    # Bound lost four-factor mass by the sum of the pairwise losses.
    n, s = tb.n, tb.s
    loss = 0
    for i in range(2*n, 3*n):
        if tb.hi[2][6*n-i] <= s:
            continue
        loss += up(6*n*tb.hi[2][i+1]*(tb.hi[2][6*n-i]-s), s*i*(6*n-i))
    vol = tb.value(4, 6)[0]
    floor_c = 2*(vol-Q(loss, s))
    b3bal = tb.value(3, 6)[0]-tb.marks(6*n, 3, Q(1, 2))[1]
    check(b3bal > Q(42, 100))
    check(tb.value(4, 6)[1] < Q(75, 1000))
    check(tb.value(3, 5)[1]+Q(75, 420)*tb.value(2, 5)[1] < 1)
    check(log_ratio(Q(8, 3))[1] < 1)
    check(floor_c > Q(147, 1000))
    check(tb.value(3, 5)[0]-tb.marks(5*n, 3, Q(1, 2))[1] > Q(31, 100))
    check(Q(2977269, 10**8) < 2*tb.value(4, 5)[0]
          <= 2*tb.value(4, 5)[1] < Q(297727, 10**7))
    print("  half-level scalar proxy lower (/10^9)", floorq(floor_c*10**9))
    section("half-level scalar obstruction")



def reflection_tests():
    for n in (6, 7, 8):
        sums = {}
        for f in layer(n):
            lam = deg(FACT[f][0]) if len(set(FACT[f])) == 1 else 0
            cofac = {e: exact(f, e) for e in DIVS[f]}
            for t in range(n+1):
                w = -sum(MU[d]*deg(d) for d in DIVS[f] if deg(d) <= t)
                j = sum((n-deg(e))*MU[g] for e, g in cofac.items() if deg(e) < n-t)
                check(w-j == lam)
                if t == n//2:
                    sums[f] = w, j, lam
        for sign, h in ((1, 1), (-1, 2*POW[n]+1)):
            w, j, lam = map(sum, zip(*(sums[affine(p, sign, h)] for p in PRIMES[n])))
            check(w-j == lam)
            print(f"  reflection n={n} sign={sign} W={w} J={j} Lambda={lam}")
    section("exact prime-power reflection including multiple roots")


def main():
    global START
    START = perf_counter_ns()
    source = Path(__file__).read_bytes()
    digest = sha256(source).hexdigest()
    print("S272 offline exact verification")
    print("script sha256 =", digest, flush=True)
    code_check(source.decode("utf-8-sig"))
    sieve_constants()
    marked_strips()
    geometry()
    degree_profiles()
    finite_layers()
    reflection_tests()
    short_boxes()
    branch_seven()
    amplified_labels()
    kernel_checks()
    lift_dual_test()
    check(sha256(Path(__file__).read_bytes()).hexdigest() == digest)
    section("unchanged verifier")
    print(f"PASS total={CHECKS:,} failures=0")
    print("elapsed_seconds =", decimals(perf_counter_ns()-START))


if __name__ == "__main__":
    main()
