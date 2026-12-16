"""Exact finite checks for S278. Run with py -3.14 -I -B verify_s278_cartier_and_kh_f3.py.

The default run executes every suite. Optional positional suite names are
algebra, slice, kernel, spectrum, determinant. No files are created.
Polynomial codes are base three, low coefficient first.
"""
import ast
import hashlib
import sys
from array import array
from bisect import bisect_right
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product


def check(test, *info):
    if not test:
        raise AssertionError(info)


def source_audit():
    with open(__file__, "rb") as stream:
        source = stream.read()
    tree = ast.parse(source)
    allowed = {"ast", "hashlib", "sys", "array", "bisect",
               "fractions", "functools", "itertools"}
    forbidden = {"float", "complex", "Decimal", "eval", "exec", "compile",
                 "__import__", "truediv", "sqrt", "log", "exp", "pow",
                 "from_float", "fromhex", "time", "random", "fmod"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant):
            check(type(node.value) in (int, str, bytes, bool, type(None)),
                  "non-integral literal", node.lineno)
        if isinstance(node, ast.Import):
            check(all(n.name in allowed for n in node.names), "import")
        if isinstance(node, ast.ImportFrom):
            check(node.module in allowed, "from", node.module)
        if isinstance(node, ast.Name):
            check(node.id not in forbidden, "name", node.id)
        if isinstance(node, ast.Attribute):
            check(node.attr not in forbidden, "attribute", node.attr)
        check(not isinstance(node, ast.Div), "true division")
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Pow):
            check(isinstance(node.right, ast.Constant) and
                  type(node.right.value) is int and node.right.value >= 0,
                  "use integral positive powers only", node.lineno)
    check(sys.version_info[:2] == (3, 14), "use Python 3.14")
    print("AST_OK integral syntax, no true division, allowed stdlib only")
    print("SOURCE_SHA256", hashlib.sha256(source).hexdigest())


source_audit()
MAX = 12
Q = [1]
for _ in range(48):
    Q.append(Q[-1] * 3)


def monics(n):
    return range(Q[n], 2 * Q[n])


def degree(x):
    return bisect_right(Q, x) - 1


def lc(x):
    return x // Q[degree(x)] if x else 0


def sign(n):
    return 1 - 2 * (n & 1)


def chi(x):
    return (0, 1, -1)[x % 3]


# Byte digits permit carry-free convolution in the degree ranges below.
# Input degrees in the product tests are below 32, so no digit reaches 256.
W = Q[6]
PACK = [0] * W
for _i in range(1, W):
    PACK[_i] = (PACK[_i // 3] << 8) + _i % 3
TRI = {x.to_bytes(6, "little"): i for i, x in enumerate(PACK)}
REDUCE = bytes(i % 3 for i in range(256))


def pack(x):
    if x < W:
        return PACK[x]
    a, b = divmod(x, W)
    if a < W:
        return (PACK[a] << 48) + PACK[b]
    return (pack(a) << 48) + PACK[b]


def decode(x):
    if x < 1 << 48:
        return TRI[x.to_bytes(6, "little").translate(REDUCE)]
    if x < 1 << 96:
        s = x.to_bytes(12, "little").translate(REDUCE)
        return TRI[s[:6]] + W * TRI[s[6:]]
    return decode(x & ((1 << 48) - 1)) + W * decode(x >> 48)


def add(x, y):
    return decode(pack(x) + pack(y))


def sub(x, y):
    return decode(pack(x) + 2 * pack(y))


def neg(x):
    return decode(2 * pack(x))


def mul(x, y):
    return decode(pack(x) * pack(y))


def scale(x, s):
    return x if s % 3 == 1 else neg(x) if s % 3 else 0


def poly_div(x, y):
    check(y != 0, "zero divisor")
    d, a = degree(y), lc(y)
    c = 0
    while x and degree(x) >= d:
        k = degree(x) - d
        b = a * lc(x) % 3
        c += b * Q[k]
        x = sub(x, scale(y, b) * Q[k])
    return c, x


def quotient(x, y):
    u, r = poly_div(x, y)
    check(r == 0, "inexact", x, y)
    return u


def rem(x, y):
    return poly_div(x, y)[1]


@lru_cache(maxsize=32768)
def gcd(x, y):
    while y:
        x, y = y, rem(x, y)
    return scale(x, lc(x))


def bezout(x, y):
    a, b, c, d = 1, 0, 0, 1
    while y:
        u, r = poly_div(x, y)
        x, y = y, r
        a, b = b, sub(a, mul(u, b))
        c, d = d, sub(c, mul(u, d))
    return scale(a, lc(x)), scale(c, lc(x))


@lru_cache(maxsize=65536)
def jac(x, y):
    check(y != 0, "Jacobi denominator")
    # Normalize only the denominator. A constant denominator gives 1.
    y = scale(y, lc(y))
    val = 1
    while y != 1:
        x = rem(x, y)
        if not x:
            return 0
        dx, dy = degree(x), degree(y)
        if (dx + (lc(x) == 2)) * dy & 1:
            val = -val
        x, y = y, scale(x, lc(x))
    return val


def reciprocity(x, y):
    dx, dy = degree(x), degree(y)
    return sign(dx * dy + (lc(x) == 2) * dy + (lc(y) == 2) * dx)


@lru_cache(maxsize=8192)
def cube(x):
    if x == 0:
        return 0
    return 27 * cube(x // 3) + x % 3


def join(x, y, z):
    return cube(x) + 3 * cube(y) + 9 * cube(z)


def split(f):
    xyz = [0, 0, 0]
    place = 1
    while f:
        for i in range(3):
            f, a = divmod(f, 3)
            xyz[i] += place * a
        place *= 3
    return tuple(xyz)


def fder(x):
    r = 0
    for j in range(1, degree(x) + 1):
        r += ((x // Q[j]) * j % 3) * Q[j - 1]
    return r


SIZE = 2 * Q[MAX]
MU = array("b", [0]) * SIZE
LI = array("b", [0]) * SIZE
OM = bytearray(SIZE)
FIRST = array("I", [0]) * SIZE
REST = array("I", [0]) * SIZE
PRIMES = [[] for _ in range(MAX + 1)]
MU[1] = LI[1] = 1


def sieve():
    # Mark multiples in increasing prime order. The first cofactor
    # distinguishes repeated primes without using discriminants.
    for n in range(1, MAX + 1):
        for j in range(1, n // 2 + 1):
            factors = [pack(b) for b in monics(n - j)]
            for p in PRIMES[j]:
                pp = pack(p)
                for b, bb in enumerate(factors, Q[n - j]):
                    f = decode(pp * bb)
                    if not FIRST[f]:
                        FIRST[f] = p
                        REST[f] = b
                        OM[f] = OM[b] + 1
                        LI[f] = -LI[b]
                        if FIRST[b] != p:
                            MU[f] = -MU[b]
        for f in monics(n):
            if not FIRST[f]:
                FIRST[f], REST[f] = f, 1
                MU[f] = LI[f] = -1
                OM[f] = 1
                PRIMES[n].append(f)
        check(sum(d * len(PRIMES[d]) for d in range(1, n + 1) if n % d == 0)
              == Q[n], "prime identity", n)
        check(sum(MU[f] for f in monics(n)) == (-3 if n == 1 else 0), n)
        check(sum(abs(MU[f]) for f in monics(n)) ==
              Q[n] - (Q[n - 1] if n > 1 else 0), n)
        check(sum(LI[f] for f in monics(n)) ==
              Q[n // 2] * (1 if n % 2 == 0 else -3), n)
    print("SIEVE", [len(v) for v in PRIMES], "monics", sum(Q[1:MAX + 1]))


def factors_of(f):
    while f != 1:
        p = FIRST[f]
        check(p > 1, "missing sieve data", f)
        yield p
        f = REST[f]


def divisors(f):
    result = [1]
    while f != 1:
        p = FIRST[f]
        start = len(result)
        while FIRST[f] == p:
            result.extend([mul(x, p) for x in result[-start:]])
            f = REST[f]
    return result


def target(f, s, h):
    return add(f, h) if s == 1 else sub(h, f)


def targets(n):
    return [("one", 1, 1), ("top", 1, Q[n - 1]),
            ("gold", -1, 2 * Q[n] + Q[n - 1]),
            ("cube", -1, 2 * Q[n]), ("rep", 1, 13),
            ("mix", -1, 2 * Q[n] + Q[n - 2] + 2 * Q[n - 4] + 7)]


def dsign(n, d, leading):
    return sign(n * (n + 1) // 2 + n * d + n * (leading == 2))


def flat_mu(n, x, y):
    return dsign(n, 3 * degree(y), lc(y)) * jac(x, y) if y else 0


def second_mu(n, x, z):
    return (dsign(n, 1 + 3 * degree(z), 3 - lc(z)) * chi(x) *
            jac(x, z)) if z else 0


def cartier_algebra():
    for n in range(1, MAX + 1):
        counts = [0] * 10
        slots = [range(Q[(n + 2 - i) // 3]) for i in range(3)]
        slots[n % 3] = monics(n // 3)
        for y, z in product(slots[1], slots[2]):
            if not z:
                for x in slots[0]:
                    f = join(x, y, z)
                    val = flat_mu(n, x, y)
                    check(val == MU[f], "A1", f, val)
                    counts[0] += 1
                    if y:
                        d0 = max(0, degree(x))
                        old = sign(n * (n + 1) // 2 + (n - d0) * degree(y)
                                   + (lc(y) == 2) * (n - 3 * d0)) * jac(x, y)
                        counts[1] += (old != val)
                continue
            g = gcd(y, z)
            r, s = quotient(y, g), quotient(z, g)
            w = gcd(g, s)
            c, t = quotient(g, w), quotient(s, w)
            h = sub(3 * cube(s), cube(r))
            check(fder(h) == cube(s) and gcd(h, s) == 1, "separable", y, z)
            check(degree(h) > 0)
            const = dsign(n, 3 * degree(g) + degree(h), 3 - lc(h))
            r2 = mul(r, r)
            cr2 = mul(c, r2)
            ugs2 = 3 * mul(g, mul(s, s))
            for x in slots[0]:
                f = join(x, y, z)
                check(f in monics(n), "degree", x, y, z)
                e = sub(mul(x, t), cr2)
                a = jac(x, g)
                counts[2] += 1
                counts[3] += (g != 1)
                counts[4] += (w != 1)
                counts[5] += (e == 0)
                counts[6] += (not a)
                counts[7] += (not y)
                if not a or not e:
                    check(MU[f] == 0, "zero", f)
                    continue
                val = const * a * jac(e, h) * jac(t, h)
                check(val == MU[f], "A2 direct", f, val)
                u = sub(ugs2, mul(x, r))
                red = (const * a * reciprocity(e, h) * jac(c, e) *
                       jac(t, e) * jac(u, e) * jac(t, h))
                check(red == val, "A2 reduced", f, red)
                counts[8] += 1
                if g == 1 and y:
                    eps = (const * reciprocity(e, h) * reciprocity(z, e)
                           * reciprocity(z, h) * reciprocity(y, z))
                    check(eps * jac(z, y) * jac(u, e) == val,
                          "A2 coprime", f)
                    counts[9] += 1
        check(counts[0] + counts[2] == Q[n], "coverage", n)
        print("CARTIER", n, counts)
    check(MU[33] == -1 and flat_mu(3, 3, 2) == -1, "T^3+2T")


def joint_parity():
    for m in range(1, 5):
        n = 3 * m
        ysize = Q[m]
        left = []
        for z in range(ysize):
            mask = 0
            for i, x in enumerate(monics(m)):
                f = join(x, 0, z)
                check(second_mu(n, x, z) == MU[f], "A3 left", f)
                mask |= (MU[f] < 0) << i
            left.append(mask)
        check(left[0] == 0)
        empty, high = 0, 0
        for u in range(2 * ysize, 3 * ysize):
            for y in range(ysize):
                mask = 0
                for i, x in enumerate(monics(m)):
                    c = sub(u, x)
                    f = join(c, y, 0)
                    check(flat_mu(n, c, y) == MU[f], "A3 right", f)
                    mask |= (MU[f] < 0) << i
                if not y:
                    check(mask == 0)
                    continue
                for v in left[1:]:
                    val = (mask & v).bit_count()
                    empty += val == 0
                    high = max(high, val)
                if y == 1 and u == 2 * ysize:
                    simple = (mask & left[1]).bit_count()
        check((empty, high, simple) == [
            (6, 1, 0), (108, 6, 3), (5358, 18, 9),
            (138408, 27, 0)][m - 1], "A3 audit", n)
        print("JOINT", n, ysize * (ysize - 1) ** 2, empty, high, simple)


def hilbert_identity():
    count = zero = common = 0
    for u, v in product(range(27), range(1, 27)):
        if gcd(u, v) != 1:
            continue
        z, q = bezout(u, v)
        w = neg(q)
        check(sub(mul(u, z), mul(v, w)) == 1)
        for x, y in product(range(27), range(1, 27)):
            f = add(mul(u, x), mul(w, y))
            c = add(mul(v, x), mul(z, y))
            if not c:
                continue
            a = jac(f, c)
            b = (jac(u, v) * jac(x, y) * reciprocity(c, v) *
                 reciprocity(y, mul(c, v)) * reciprocity(2, c))
            check(a == b, "Hilbert", f, c, u, v, x, y)
            count += 1
            zero += not a
            common += gcd(c, v) != 1
    check((count, zero, common) == (338256, 103032, 80136))
    print("SL2_JACOBI", count, zero, common)


def rank_mod3(rows):
    basis = {}
    for row in rows:
        v = list(row)
        for i in range(len(v)):
            entry = v[i]
            if not entry:
                continue
            if i not in basis:
                basis[i] = [(a * entry) % 3 for a in v]
                break
            v = [(a - entry * b) % 3 for a, b in zip(v, basis[i])]
    return len(basis)


def digits(x, n):
    v = []
    for _ in range(n):
        x, r = divmod(x, 3)
        v.append(r)
    return v


def axis_dimensions():
    for n in range(1, MAX + 1):
        m = n // 3
        axes = [Q[i] for i in range(0, n, 3)]
        axes += [9 * Q[3 * i] for i in range(m)]
        axes += [13 * Q[3 * i] for i in range(m)]
        rows = [digits(v, n) for v in axes]
        rk = rank_mod3(rows)
        check(rk == n - (n % 3 == 2) == len(rows))
        for j, x in enumerate(axes):
            if j < len(axes) - 2 * m:
                check(fder(x) == 0)
            else:
                t = 3 if j < len(axes) - m else 5
                check(sub(neg(x), mul(t, fder(x))) == 0)
        print("DIRECT_SUM", n, len(axes) - 2 * m, m, m, rk, Q[rk])


def gram_masks(rows):
    # The plus and minus sets are bitmaps with one bit per byte.
    plus = bytes(int(i == 2) for i in range(256))
    minus = bytes(int(i == 0) for i in range(256))
    bits = [(int.from_bytes(v.translate(plus), "little"),
             int.from_bytes(v.translate(minus), "little")) for v in rows]
    size = len(bits)
    g = [[0] * size for _ in bits]
    for i, (p, m) in enumerate(bits):
        for j in range(i + 1):
            a, b = bits[j]
            g[i][j] = g[j][i] = (((p & a) | (m & b)).bit_count()
                                  - ((p & b) | (m & a)).bit_count())
    return g


def gram_direct(rows):
    return [[sum((a - 1) * (b - 1) for a, b in zip(x, y))
             for x in rows] for y in rows]


def sumsq(g):
    return sum(a * a for r in g for a in r)


def is_below(g, numerator, denominator):
    # Strict Sylvester criterion by symmetric fraction-free elimination.
    n = len(g)
    b = [[(numerator if i == j else 0) - denominator * g[i][j]
          for j in range(i + 1)] for i in range(n)]
    previous = 1
    for k in range(n):
        pivot = b[k][k]
        if pivot <= 0:
            return False
        for i in range(k + 1, n):
            row = b[i]
            c = row[k]
            for j in range(k + 1, i + 1):
                z = row[j] * pivot - c * b[j][k]
                row[j], r = divmod(z, previous)
                check(not r, "Bareiss", k, i, j)
        previous = pivot
    return True


def norm_milli(g, scale):
    # floor(1000 * ||K|| / sqrt(scale)), with a certified open upper end.
    lo, hi = 0, 1000
    while not is_below(g, hi * hi * scale, 1000000):
        lo, hi = hi, 2 * hi
    while hi - lo > 1:
        m = (lo + hi) // 2
        if is_below(g, m * m * scale, 1000000):
            hi = m
        else:
            lo = m
    return lo


def transversal():
    axis_dimensions()
    expected = {3: 16, 6: 424, 9: 19840, 12: 603448}
    for n in (3, 6, 9, 12):
        m = n // 3
        size = Q[m]
        traces = []
        frob = 0
        best = -1
        best_axis = -1
        zero = -1
        for w in range(size):
            # T^n + x^3 + T^2 y^3 + (T-1)^2 w^3.
            r = [cube(add(y, w)) * 9 for y in range(size)]
            rows = []
            for x in range(size):
                a = Q[n] + cube(add(x, w)) + 3 * cube(w)
                row = bytes(MU[a + v] + 1 for v in r)
                if not w:
                    check(all(row[v] - 1 == second_mu(n, Q[m] + x, v)
                              for v in range(size)), "W=0")
                rows.append(row)
            g = gram_masks(rows)
            if w == 0 or m <= 2:
                check(g == gram_direct(rows), "Gram", n, w)
            frob += sum(g[i][i] for i in range(size))
            traces.append(sumsq(g))
            if best < 0 or not is_below(g, (best + 1) ** 2 * size, 1000000):
                best = norm_milli(g, size)
                best_axis = w
            if w == 0:
                zero = best
        check(traces[0] == expected[n] and frob == 2 * Q[n - 1])
        if n >= 9:
            check((min(traces), max(traces), sum(traces)) ==
                  {9: (11526, 24855, 534476),
                   12: (340368, 642870, 43969344)}[n])
        print("AXIS", n, "S4[min,max,sum,zero]", min(traces), max(traces),
              sum(traces), traces[0], "F2", frob,
              "op_milli[max,axis,zero]", best, best_axis, zero)


def slice_rows(n):
    m, r = divmod(n, 3)
    if r == 0:
        return [join(x, y, 0) for x in monics(m) for y in range(Q[m])]
    if r == 1:
        return [join(x, y, 0) for x in range(Q[m + 1]) for y in monics(m)]
    # No flat monic of this degree. This is a separate affine control.
    return [join(x, y, Q[m]) for x in range(Q[m + 1])
            for y in range(Q[m + 1])]


def slice_data():
    replay = {
        (9, "one"): ([0, 243, 207, 126], (78, -6, 6)),
        (9, "gold"): ([0, 54, 99, 210], (81, -2, -3)),
        (12, "one"): ([388800, 11907, 8424, 810, 246, 1115], (472, -60, -32)),
        (12, "gold"): ([161352, 8748, 1665, 774, 1199, 687], (542, 28, 28))}
    for n in (7, 9, 10, 11, 12):
        gs = slice_rows(n)
        flat = n % 3 != 2
        dim = degree(len(gs))
        check(len(gs) == Q[dim] and all((not fder(fder(f))) == flat for f in gs))
        if not flat:
            check(all(split(g)[2] == Q[n // 3] for g in gs))
            print("FLAT_EMPTY", n, "control_B2", Q[n // 3])
        extra = {
            7: [("old7", -1, 2 * Q[7] + 1)],
            9: [("old9a", -1, 2 * Q[9] + 4),
                ("old9b", -1, 2 * Q[9] + Q[8] + Q[4] + 2)]}
        for name, offset, h in targets(n) + extra.get(n, []):
            cap = min(dim, 2 * n // 3 + 1)
            totals = [[0, 0, 0, 0] for _ in range(2 * Q[cap])]
            prime_source = [0, 0, 0]
            root = h if offset == -1 else neg(h)
            for g in gs:
                f = sub(g, h) if offset == 1 else sub(h, g)
                check(f in monics(n) and target(f, offset, h) == g)
                if flat:
                    check(split(f)[2] == split(root)[2])
                if OM[f] == 1:
                    prime_source[0] += 1
                    prime_source[1] += MU[g]
                    prime_source[2] += LI[g]
                if flat:
                    x, y, _ = split(g)
                    c = gcd(x, y)
                    check(MU[quotient(g, cube(c))] * LI[c] == LI[g])
                for d in divisors(f):
                    if degree(d) <= cap:
                        row = totals[d]
                        row[0] += 1
                        row[1] += MU[g]
                        row[2] += LI[g]
                        row[3] += MU[f] * MU[g]
            check(totals[1][0] == len(gs))
            squares = []
            result = []
            for j in range(1, cap + 1):
                ps = PRIMES[j]
                ss = sum(totals[p][1] ** 2 for p in ps)
                if j <= n // 2:
                    squares.append(ss)
                all_rows = [totals[d] for d in monics(j)]
                line = (j, len(ps), ss, Fraction(ss, len(ps) * Q[dim - j]),
                        max(abs(totals[p][1]) for p in ps),
                        sum(row[1] ** 2 for row in all_rows),
                        sum(abs(row[1]) for row in all_rows),
                        sum(abs(row[2]) for row in all_rows),
                        sum(abs(row[3]) for row in all_rows),
                        sum(row[0] != Q[dim - j] for row in all_rows))
                result.append(line)
                if j == 1 or (j == 4 and n == 9):
                    for p in ps:
                        direct = sum(MU[g] for g in gs if not rem(
                            sub(g, h) if offset == 1 else sub(h, g), p))
                        check(totals[p][1] == direct, "Type I", n, name, p)
            if (n, name) in replay:
                check((squares, tuple(prime_source)) == replay[n, name])
            print("SLICE" if flat else "CONTROL", n, name, len(gs), prime_source,
                  "j,p,S2,RMS2,max,allS2,L1mu,L1li,L1pair,bad",
                  " ".join(",".join(map(str, line)) for line in result))


def row_products(a, b):
    bpack = [pack(f) for f in monics(b)]
    return [array("I", (decode(aa * x) for x in bpack))
            for aa in (pack(t) for t in monics(a))]


def shifted_map(n, s, h):
    # Two disjoint chunks covering the n low trits. Leading 1 is fixed.
    h %= Q[n]
    lo = [target(i, s, h % W) for i in range(W)]
    hi = [W * target(i, s, h // W % W) for i in range(W)]
    return array("I", (Q[n] + hi[x // W] + lo[x % W] for x in range(Q[n])))


def gram_summary(g, a):
    diag = sum(g[i][i] ** 2 for i in range(len(g)))
    parts = [0] * a
    counts = [0] * a
    for i, row in enumerate(g):
        for j in range(i):
            d = degree(gcd(i + Q[a], j + Q[a]))
            counts[d] += 2
            parts[d] += 2 * row[j] ** 2
    check(sum(parts) + diag == sumsq(g))
    check(counts == [2 * Q[2 * a - i - 1] for i in range(a)])
    return diag, parts


def kh():
    check((MU[mul(3, 13) + 1], MU[add(mul(4, 13), 1)]) == (1, -1))
    check(MU[mul(4, add(mul(3, 13), 1))] == 0)
    known = {
        (9, "one"): ([242430, 64206, 11406], 8315259, 527118),
        (9, "gold"): ([144984, 35610, 12894], 5199779, 533182),
        (12, "one"): ([7508220, 7077972, 6220068], 6047793321, 23421918),
        (12, "gold"): ([4198368, 810860, 403360], 3795663316,
                       21266862)}
    for n, a in ((6, 2), (7, 2), (8, 2), (9, 2), (9, 3),
                 (10, 2), (10, 3), (11, 2), (11, 3), (12, 3), (12, 4)):
        b = n - a
        table = row_products(a, b)
        for name, s, h in targets(n):
            perm = shifted_map(n, s, h)
            for x in (0, 1, 5, 8, Q[n] - 1, Q[n] // 3):
                check(perm[x] == target(Q[n] + x, s, h), "shift", x)
            for label, values in (("mu", MU), ("li", LI)):
                rows = [bytes(1 + values[perm[x - Q[n]]] for x in row)
                        for row in table]
                g = gram_masks(rows)
                if n <= 8 or (a == 3 and n == 9):
                    check(g == gram_direct(rows))
                diag, parts = gram_summary(g, a)
                off = sum(parts)
                eta = Fraction(off, Q[2 * a + b])
                if a == 3 and (n, name) in known:
                    u, v, w = known[n, name]
                    check((parts, diag) == (u, v) if label == "mu" else off == w,
                          n, name, label, parts, diag)
                check(diag <= Q[2 * n - a] and off < Q[2 * n])
                bound = norm_milli(g, Q[b])
                proj = sum(values[aa] * sum((x - 1) * values[bb]
                           for x, bb in zip(row, monics(b)))
                           for row, aa in zip(rows, monics(a)))
                print("K", n, a, name, label, off, diag, parts, eta,
                      "norm_milli", bound, "projection", proj)


def fourier(real, other, inverse=False):
    # real + other*omega in Z[omega]. Both directions are unnormalised.
    size = len(real)
    width = 1
    while width < size:
        for start in range(0, size, 3 * width):
            for i in range(start, start + width):
                j = i + width
                k = j + width
                x, u = real[i], other[i]
                y, v = real[j], other[j]
                z, w = real[k], other[k]
                real[i], other[i] = x + y + z, u + v + w
                if not inverse:
                    j, k = k, j
                real[j], other[j] = x - v + w - z, u + y - v - z
                real[k], other[k] = x + v - y - w, u - y + z - w
        width *= 3
    check(width == size)


def bm(seq):
    # Linear complexity of the full finite sequence, over F_3.
    n = len(seq)
    c = [1] + [0] * n
    b = c[:]
    length, offset, old = 0, 1, 1
    for i in range(n):
        delta = seq[i]
        for j in range(1, length + 1):
            delta += c[j] * seq[i - j]
        delta %= 3
        if delta:
            f = c[:]
            for j in range(n + 1 - offset):
                c[j + offset] = (c[j + offset] - delta * old * b[j]) % 3
            if 2 * length <= i:
                length = i + 1 - length
                b, old, offset = f, delta, 0
        offset += 1
    return length


def hankel(seq, a, b):
    return rank_mod3([seq[i:i + b] for i in range(a)])


def off_gram(rows):
    # Return the integer Gram matrix with zero diagonal.
    mat = [[0] * len(rows) for _ in rows]
    for i in range(len(rows)):
        for j in range(i):
            mat[i][j] = mat[j][i] = sum(x * y for x, y in zip(rows[i], rows[j]))
    return mat


def rank_split(n, a, real, other, rank_list):
    size = Q[n]
    products = row_products(a, n - a)
    for name, s, h in [targets(n)[0], targets(n)[2]]:
        perm = shifted_map(n, s, h)
        address = [array("I", (perm[x - size] - size for x in r)) for r in products]
        direct = [[MU[size + x] for x in r] for r in address]
        gram = off_gram(direct)
        total = sumsq(gram)
        pure = []
        by_first = []
        reconstructed = array("i", [0]) * size
        for rank in range(a + 1):
            ar = [x if t == rank else 0 for x, t in zip(real, rank_list)]
            ai = [x if t == rank else 0 for x, t in zip(other, rank_list)]
            fourier(ar, ai, True)
            check(not any(ai), "not real", rank)
            for i, x in enumerate(ar):
                reconstructed[i] += x
            if not any(ar):
                pure.append(Fraction(0))
                by_first.append(Fraction(0))
                continue
            block = [[ar[x] for x in r] for r in address]
            pure.append(Fraction(sumsq(off_gram(block)), Q[4 * n]))
            contribution = 0
            for i, row in enumerate(block):
                for j, r in enumerate(direct):
                    if gram[i][j]:
                        contribution += gram[i][j] * sum(x * y for x, y in zip(row, r))
            by_first.append(Fraction(contribution, size))
        check(all(x == size * MU[size + i] for i, x in enumerate(reconstructed)))
        check(sum(by_first) == total, "polarisation")
        mixed = total - sum(pure)
        if n == 9 and a == 3:
            ref = {"one": (0, 3997786658, 7042319692, 3 * 12655530415412,
                           9 * 343818263140),
                   "gold": (0, 3 * 234867070, 7320051974, 9 * 2656027283302,
                            1074801655642)}
            check(tuple(v * Q[17] for v in pure + [mixed]) == ref[name],
                  "cross-check ranks", name, pure, mixed)
        print("RANK_Q", n, a, name, total, "pure", ",".join(map(str, pure)),
              "mixed", mixed, "first", ",".join(map(str, by_first)))


def spectrum():
    for n, a in ((6, 2), (7, 2), (8, 2), (9, 3), (10, 2), (11, 2), (12, 3)):
        size = Q[n]
        ranks = bytearray(size)
        lengths = bytearray(size)
        badmask = bytearray(size)
        rc, lc_count = [0] * (a + 1), [0] * (n + 1)
        for index in range(size):
            seq = digits(index, n)
            t = hankel(seq, a, n - a)
            l = bm(seq)
            check(t == min(a, n - a, l, n - l), "BM", n, index)
            ranks[index], lengths[index] = t, l
            rc[t] += 1
            lc_count[l] += 1
            # The bad-Pade test uses the n-1 digits visible to the Hankel map.
            badmask[index] = min(2 * a, n - 2 * a, l, n - l) < 2 * a
            if n <= 9 or index % 37 == 0:
                check((hankel(seq, 2 * a, n - 2 * a) < 2 * a) ==
                      bool(badmask[index]))
        check(ranks[Q[n - 1]] == 0 and lengths[Q[n - 1]] == n)
        check(sum(badmask) <= Q[4 * a])
        print("PADE", n, a, rc, lc_count, "bad", sum(badmask))
        for f, name in ((LI, "li"), (MU, "mu")):
            real = list(f[size:2 * size])
            other = [0] * size
            fourier(real, other)
            re, le = [0] * (a + 1), [0] * (n + 1)
            bad_energy = 0
            for i, (x, y) in enumerate(zip(real, other)):
                mass = x * x + y * y - x * y
                re[ranks[i]] += mass
                le[lengths[i]] += mass
                if badmask[i]:
                    bad_energy += mass
            check(sum(le) == sum(re) == size * sum(abs(f[x]) for x in monics(n)))
            if n == 9 and name == "mu":
                check(re == [0, 295326, 1930068, 256054932])
                check(le == [0, 54, 455706, 5571018, 58782186, 167715198,
                             23986530, 1474362, 295272, 0])
            print("ENERGY", n, a, name, re, le, "bad", bad_energy)
            all_shifts(n, f, name, real, other)
            if n in (9, 12) and name == "mu":
                rank_split(n, a, real, other, ranks)
            fourier(real, other, True)
            check(not any(other) and
                  all(x == size * f[i + size] for i, x in enumerate(real)))
    for a, b in [(1, 3), (2, 6), (3, 9)]:
        # Orthogonality for (T^-1,T^-1,T^-1,2T^-1) exact, no floats.
        surviving = sum((x - y) % 3 == (y - 2 * x) % 3 == 0
                        for x in monics(a) for y in monics(a))
        check(surviving * Q[2 * b] == Q[2 * (a + b) - 2])
    print("RATIO_COUNTEREXAMPLE_OK")


def marks(f):
    buckets = [[], [], []]
    for p in sorted(set(factors_of(f))):
        d = degree(p)
        if d <= 4:
            buckets[min(d - 1, 2)].append(p)
    return buckets


def extraction(g, f, bins, first=False):
    total = Fraction(0)
    for i, j in combinations(range(3), 2):
        if first and any(bins[t] for t in range(j) if t != i):
            continue
        for a, b in product(bins[i], bins[j]):
            r = quotient(g, mul(a, b))
            right = marks(r)
            extra = not first and bool(right[3 - i - j])
            den = (3 if extra else 1) * (1 + len(right[i])) * (1 + len(right[j]))
            total += Fraction(f[r], den)
    return total


def prime_power(x):
    if x == 1:
        return 0
    f = set(factors_of(x))
    return degree(FIRST[x]) if len(f) == 1 else 0


def vaughan_marks():
    for n in (8, 9):
        hit = bytearray(2 * Q[n])
        fail = [0, 0]
        earliest = [0, 0]
        coeff = []
        for f in monics(n):
            bins = marks(f)
            hit[f] = sum(bool(x) for x in bins) >= 2
            small = [p for v in bins for p in v]
            rep = any(not rem(quotient(f, p), p) for p in small)
            if hit[f]:
                for j, vf in enumerate((MU, LI)):
                    bad = extraction(f, vf, bins) != vf[f]
                    check(not bad or rep, "mark failure off squares", f)
                    early = extraction(f, vf, bins, True) != vf[f]
                    if early != bad:
                        check(bad and sorted(map(degree, factors_of(f))) == [1, 2, 3, 3]
                              and len(bins[2]) == 1, "repeat form")
                    fail[j] += bad
                    earliest[j] += early
            rough = int(degree(FIRST[f]) > 1)
            vals = [0, 0, 0]
            if rough:
                for d in divisors(f):
                    if not MU[d]:
                        continue
                    k = quotient(f, d)
                    short = sum(prime_power(l) for l in divisors(k) if degree(l) <= 2)
                    if degree(d) <= 2:
                        vals[0] += MU[d] * degree(k)
                        vals[1] += MU[d] * short
                    else:
                        vals[2] += MU[d] * (degree(k) - short)
            check(vals[0] - vals[1] + vals[2] == rough * prime_power(f),
                  "Vaughan", f)
            coeff.append(vals)
        sums = tuple(map(sum, zip(*coeff)))
        check((sums, sum(hit), fail) == {
            8: ((11664, 864, -4242), 2676, [699, 1329]),
            9: ((38880, 2592, -16608), 8126, [2093, 3598])}[n], n, sums, sum(hit), fail)
        check(earliest == ([699, 1329] if n == 8 else [2021, 3526]))
        print("VAUGHAN", n, sums, "marked", sum(hit), "repeat_cost", fail, earliest)
        if n == 9:
            for label, s, h in [targets(n)[0], targets(n)[2]]:
                for fn, vf in (("mu", MU), ("li", LI)):
                    total = [0, 0, 0]
                    literal = 0
                    for f, v in zip(monics(n), coeff):
                        g = target(f, s, h)
                        w = hit[g] * vf[g]
                        for j in range(3):
                            total[j] += w * v[j]
                        if degree(FIRST[f]) > 1:
                            literal += w * prime_power(f)
                    check(literal == total[0] - total[1] + total[2])
                    print("VAUGHAN_SIGNED", label, fn, total, literal)
        # Verify the half-degree divisor weight with exact half multiplicity.
        for f in monics(n):
            rough3 = 3 * degree(FIRST[f]) > n
            check(rough3 * (MU[f] ** 2 - MU[f]) == 2 * (OM[f] == 1))
            if not MU[f]:
                continue
            ds = divisors(f)
            twice = sum(2 if 2 * degree(d) < n else int(2 * degree(d) == n)
                        for d in ds if d != 1)
            check(twice == (1 << OM[f]) - 2)
            if 1 <= OM[f] <= 6:
                check(4 - 2 * MU[f] - twice == 6 * [0, 1, 0, 0, -2, -4, -10][OM[f]])


def reverse(x, n):
    r = 0
    for _ in range(n):
        x, t = divmod(x, 3)
        r = r * 3 + t
    return r


def major_projection(y, l):
    # Build by all rational prefixes plus free high-frequency coordinates.
    real = [0] * Q[y]
    for j in range(l + 1):
        for d in monics(j):
            for c in range(Q[j]):
                if gcd(c, d) != 1:
                    continue
                prefix = reverse(poly_div(c * Q[y - l], d)[0], y - l)
                for high in range(Q[l]):
                    i = prefix + high * Q[y - l]
                    check(real[i] == 0, "overlap of rational prefixes")
                    real[i] = 1
    count = sum(real)
    check(4 * count == Q[l] * (Q[2 * l + 1] + 1))
    other = [0] * len(real)
    fourier(real, other, True)
    check(not any(other))
    histogram = {}
    for t, a in enumerate(real):
        ds = [sum(rem(t, d) == 0 for d in monics(j)) for j in range(l + 1)]
        val = Q[l] * (degree(t) < y - l) * (
            Q[l] * ds[l] - 2 * sum(Q[j] * ds[j] for j in range(l)))
        check(val == a, "Ramanujan", t, y, l)
        histogram[a] = histogram.get(a, 0) + 1
    check(sum(real) == Q[y] and sum(x * x for x in real) == Q[y] * count)
    print("MAJOR", y, l, count, sorted(histogram.items()))
    return real


def ray_test():
    major_projection(6, 2)
    window = major_projection(3, 1)
    a, b, n = 34, 35, 4
    check(gcd(a, b) == 1)
    for h in (2, 3, 9, 2 * Q[4], 2 * Q[4] + 1):
        check(gcd(mul(a, b), h) == 1)
        s = -1 if degree(h) == n else 1
        e = n - degree(h)
        linked = []
        freq = [0] * Q[3]
        observed = {}
        for f in monics(n):
            x = mul(b, f)
            for g in monics(n):
                y = mul(a, g)
                t, r = poly_div(sub(x, y), h)
                raw = not r and t == sub(b, a)
                u, v = poly_div(scale(sub(f, h), s), a)
                w, z = poly_div(scale(sub(g, h), s), b)
                check(raw == (not v and not z and u == w))
                if r or degree(t) >= 3:
                    continue
                linked.append((f, g))
                freq[t] += 1
                for ell in (1, 3, 4, 5):
                    mod = mul(h, ell)
                    if gcd(mod, mul(x, y)) != 1:
                        continue
                    top = 7 - e - 1
                    label = (ell, rem(x, mod), rem(y, mod), x // Q[top], y // Q[top])
                    read = (rem(t, ell), t // 9)
                    check(observed.setdefault(label, read) == read, "joint tag")
        check(len(linked) == len(set(x for x, _ in linked)) ==
              len(set(y for _, y in linked)) == Q[n])
        check(freq == [3] * 27)
        check(sum(c * window[add(sub(i, b), a)] for i, c in enumerate(freq)) == Q[n])
        print("RAY", h, len(linked), len(observed))


def point_set(u, v, h, span):
    _, inverse = bezout(u, v)
    c = rem(neg(mul(h, inverse)), u)
    d = quotient(add(h, mul(v, c)), u)
    result = []
    for t in range(Q[span]):
        x = sub(1, poly_div(mul(c, t), u)[0])
        a = add(mul(u, x), mul(c, t))
        b = add(mul(v, x), mul(d, t))
        check(a in monics(degree(u)) and b in monics(degree(v)))
        check(sub(mul(u, b), mul(v, a)) == mul(h, t))
        relative = gcd(x, t) == 1
        primitive = gcd(a, b) == 1
        check(not primitive or relative)
        if relative:
            result.append((x, t, a, b, primitive))
    return result


def relative_lattice():
    # Two tiny models, both without the good filters. Each tests identities.
    # For y=1 use the arithmetic root once. For y=2 replay the trace
    # compressed at both ends, repeated over each choice of root.
    for y, h in [(1, x) for x in (2, 10, 14, 17, 164, neg(mul(10, 10)))] + [
            (2, x) for x in (2, 3, 9, 2 * Q[4], 2 * Q[4] + 1)]:
        labels = list(combinations([p for p in PRIMES[y] if rem(h, p)], 3 - y))
        if y == 1:
            check(all(rem(h, p) for p in PRIMES[y]), "bad band")
        total = raw = extended = restricted = 0
        roots = 0
        for u, v in product(monics(4), monics(2)):
            if gcd(u, v) != 1:
                continue
            roots += 1
            points = point_set(u, v, h, 2)
            total += len(points)
            raw += sum(p[-1] for p in points)
            states = [(x, t, a, b, prim, g)
                      for x, t, a, b, prim in points for g in labels
                      if not rem(a, mul(*g) if y == 1 else g[0])]
            def edge(p, r):
                if p[5] == r[5]:
                    return 0
                common = next(iter(set(p[5]) & set(r[5])), 1)
                b0, = set(p[5]) - set(r[5])
                a0, = set(r[5]) - set(p[5])
                delta = sub(mul(p[0], r[1]), mul(p[1], r[0]))
                det = sub(mul(p[2], r[3]), mul(p[3], r[2]))
                check(det == mul(h, delta))
                t0 = quotient(delta, common)
                check(t0 < Q[y])
                return Q[y] * (t0 == sub(b0, a0)) - 1
            for p in states:
                if not p[4] or (y == 1 and p[1] != 0):
                    continue
                for r in states:
                    e = [edge(p, t) * edge(t, r) for t in states]
                    extended += sum(e) ** 2
                    if r[4]:
                        restricted += sum(a for a, t in zip(e, states) if t[4]) ** 2
        check(roots == 486 and restricted <= extended)
        print("LATTICE", y, h, roots, total, raw, restricted, extended)
        if y == 1:
            check((total, raw, restricted, extended) == {
                2: (3402, 3402, 612, 612), 10: (3564, 3078, 1222, 1834),
                14: (3564, 3078, 1222, 1834), 17: (3564, 3078, 1222, 1834),
                164: (3726, 2898, 1006, 2194), 173: (3564, 3150, 1802, 2384)}[h])
            continue
        check((total, raw, restricted, extended) == {
            2: (3402, 3402, 237222, 237222), 3: (3240, 2484, 170816, 263276),
            9: (3402, 2484, 53636, 257736),
            162: (3402, 2646, 731222, 799942),
            163: (3402, 1890, 90282, 172302)}[h], "compression", h,
              total, raw, restricted, extended)
        # y=2 compares whole block traces, including repetitions over roots.


def all_shifts(n, f, name, real, other):
    size = Q[n]
    p = [int(OM[x] == 1) for x in monics(n)]
    u = [0] * size
    fourier(p, u)
    for s in (1, -1):
        x = []
        y = []
        for a, b, c, d in zip(real, other, p, u):
            if s == 1:
                c, d = c - d, -d
            x.append(a * c - b * d)
            y.append(a * d + b * c - b * d)
        fourier(x, y, True)
        check(not any(y) and not any(w % size for w in x))
        check(sum(x) == size * len(PRIMES[n]) * real[0], "convolution mass")
        for label, sg, h in targets(n):
            if s == sg:
                direct = sum(f[target(t, s, h)] for t in PRIMES[n])
                check(x[h % size] == direct * size, "prime shifts", n, s, label)
        if s == 1:
            check(x[0] == -size * len(PRIMES[n]), "zero shift")
            x[0] = 0
        mx = max(map(abs, x))
        at = next(i for i, z in enumerate(x) if abs(z) == mx)
        check((s == -1 or at > 0) and mx <= size * len(PRIMES[n]))
        if n == 9:
            check((at if s == 1 else at + 2 * size, x[at] // size) == {
                ("mu", 1): (6801, -139), ("li", 1): (6708, -190),
                ("mu", -1): (40245, -205), ("li", -1): (40245, -258)}[name, s])
        print("PRIME_MAX", n, name, s, "targets", size - int(s == 1),
              "shift_code", at if s == 1 else at + 2 * size, "signed",
              x[at] // size, "ratio", Fraction(mx, size * len(PRIMES[n])))


def primes_excluded_test():
    # A small nonprimitive stress test for the two progressions of Section 10.
    c, g0, p = 16, 4, 3
    check(mul(4, 4) == c)
    vals = [0] * 4
    mset = [x for x in monics(4) if not rem(x, c)]
    for a, b in product(PRIMES[3], repeat=2):
        if a == b or rem(sub(b, a), p):
            continue
        for m in mset:
            if rem(m, p):
                continue
            for r, k, s in product(mset, monics(4), monics(4)):
                if s % 3 or not rem(k, 4) or not rem(s, 4):
                    continue
                f, w = mul(m, k), mul(r, s)
                h, err = poly_div(sub(mul(b, f), mul(a, w)), sub(b, a))
                if (err or h == 0 or degree(h) > 8 or
                        (degree(h) == 8 and lc(h) != 2)):
                    continue
                if gcd(c, h) != g0 or gcd(h, mul(k, s)) != 1:
                    continue
                check(not rem(sub(b, a), mul(g0, p)))
                t = gcd(f, mul(mul(a, c), s))
                z = gcd(w, mul(mul(mul(b, c), p), k))
                check(not rem(mul(c, gcd(s, sub(b, a))), t))
                check(not rem(mul(mul(c, p), gcd(k, sub(b, a))), z))
                vals[0] += 1
                vals[1] += degree(h) == 8
                vals[2] += not rem(k, p)
                vals[3] += not rem(s, 9)
    check(vals == [33141, 16554, 7620, 8531], "nonprimitive test", vals)
    print("NONPRIMITIVE", vals)


def tensor_identity():
    # Direct integration versus one free line register at each state.
    # K=1, J=1, d=y=1. Store the three unnormalised local kernels.
    primes = PRIMES[1]
    lists = list(combinations(range(3), 2))
    for rho in range(3):
        positions = []
        for i in range(9):
            x = sub(1, rho * (i // 3) % 3)
            if gcd(x, i) != 1:
                continue
            lines = []
            for p in primes:
                a, b = rem(x, p), rem(i, p)
                lines.append((b * a) % 3 if a else 3)
            for g in lists:
                positions.append((x, i, g, lines))

        def local(u, v):
            if u[2] == v[2]:
                return 0
            j, = set(u[2]) & set(v[2])
            if u[3][j] != v[3][j]:
                return 0
            b, = set(u[2]) - set(v[2])
            a, = set(v[2]) - set(u[2])
            t = quotient(sub(mul(u[0], v[1]), mul(u[1], v[0])), primes[j])
            return 3 * (t == sub(primes[b], primes[a])) - 1

        def moments(mat, v):
            out = []
            for _ in range(4):
                v = [sum(w * b for w, b in zip(row, v)) for row in mat]
                out.append(sum(b * b for b in v))
            return out

        for root in lists:
            direct = [0] * 4
            for conf in product(range(4), repeat=3):
                admitted = [p for p in positions
                            if all(p[3][j] == conf[j] for j in p[2])]
                mat = [[local(p, r) for r in admitted] for p in admitted]
                vec = [int(p[1] == 0 and p[2] == root) for p in admitted]
                direct = [x + y for x, y in zip(direct, moments(mat, vec))]
            states = [(p, t) for p in positions for t in range(4)]
            mat = []
            for u, t in states:
                i = 3 - sum(u[2])
                mat.append([local(u, v) if t == v[3][i] and
                            s == u[3][3 - sum(v[2])] else 0 for v, s in states])
            vec = [int(u[1] == 0 and u[2] == root) for u, _ in states]
            check(moments(mat, vec) == direct, "tensor", root, rho)
            check(direct == ([12, 108, 1452, 22188] if rho == 0
                             else [7, 23, 87, 343]), rho, root, direct)
        print("REGISTERS", rho, len(positions), direct)


def four_edges():
    # A=0,...,Q-1 are field elements as residues modulo a prime.
    for p in (3, 10):
        size = Q[degree(p)]
        hits = [0] * 16
        for a, b, c, d in product(range(size), repeat=4):
            mask = sum((1 << i) for i, (x, y) in
                       enumerate(((a, c), (b, c), (b, d), (a, d)))
                       if rem(mul(x, y), p) == 1)
            hits[mask] += 1
        for forbidden in range(16):
            j = forbidden.bit_count()
            ok = sum(r for i, r in enumerate(hits) if not (i & forbidden))
            check(ok <= size ** 4 - j * (size - 1) * size ** 2
                  + (j * (j - 1) // 2) * size ** 2)
        print("FOUR_EDGES", p, hits)


def padic_slice_tests():
    count = 0
    singular = 0
    for j in range(6):
        for d in monics(j):
            mult = {}
            for p in factors_of(d):
                mult[p] = mult.get(p, 0) + 1
            a = b = c = 1
            for p, e in mult.items():
                for _ in range(e // 3):
                    a = mul(a, p)
                if e % 3 == 1:
                    c = mul(c, p)
                if e % 3 == 2:
                    b = mul(b, p)
            ab = mul(a, b)
            check(mul(cube(a), mul(mul(b, b), c)) == d)
            tau = next(t for t in range(Q[degree(c)]) if not rem(sub(cube(t), 3), c))
            residues = []
            for x in range(27):
                u, e = poly_div(x, ab)
                residues.append((u, e))
            for x, y in product(range(27), repeat=2):
                u, a1 = residues[x]
                v, b1 = residues[y]
                right = not a1 and not b1 and not rem(add(u, mul(v, tau)), c)
                check((not rem(join(x, y, 0), d)) == right, "lattice", d, x, y)
                count += 1
                singular += not MU[d]
    check((count, singular) == (265356, 87480))
    print("LATTICE_MODULI", count, singular)
    # Every residue, including empty fibres and non-squarefree moduli.
    triples = empty = nd = 0
    for n in (3, 4, 6, 7, 9):
        m = n // 3
        rows = slice_rows(n)
        for j in range(2 * m):
            for d in monics(j):
                parts = {}
                for g in rows:
                    b = rem(g, d)
                    x, y = parts.get(b, (0, 0))
                    parts[b] = (x + 1, y + LI[g])
                check(len(set(t[0] for t in parts.values())) == 1)
                by_c = []
                for l in range(m + 1):
                    for c in monics(l):
                        u = gcd(cube(c), d)
                        modulus = quotient(d, u)
                        gen = quotient(cube(c), u)
                        inv, _ = bezout(gen, modulus)
                        mu = {}
                        for f in slice_rows(n - 3 * l):
                            r = rem(f, modulus)
                            mu[r] = mu.get(r, 0) + MU[f]
                        by_c.append((LI[c], u, modulus, inv, mu))
                for b in range(Q[j]):
                    answer = 0
                    for w, u, mod, inv, mu in by_c:
                        x, err = poly_div(b, u)
                        if not err:
                            answer += w * mu.get(rem(mul(x, inv), mod), 0)
                    check(answer == parts.get(b, (0, 0))[1], "Liouville residue")
                    empty += b not in parts
                    triples += 1
                nd += 1
    print("RESIDUES", nd, triples, empty)
    check((nd, triples, empty) == (452, 68090, 5022))


def moment_euler():
    # Compare full moments with Euler coefficients. Inspect the even-root
    # correction independently using point counts in each residue field.
    cases = {(1, 1, 0): 9, (1, 2, 4): 48816, (1, 3, 4): 335664,
             (2, 2, 4): 416988, (2, 3, 3): 236196}
    for (h, k, l), expected in cases.items():
        direct = 0
        for d in monics(l):
            if MU[d]:
                for x in range(Q[l]):
                    s = sum(jac(add(x, b), d) for b in range(Q[h]))
                    direct += s ** 2 if k == 1 else s ** 4 if k == 2 else s ** 6
        primes = [p for j in range(1, l + 1) for p in PRIMES[j]]
        tab = {p: [[jac(add(x, b), p) for x in range(Q[degree(p)])]
                   for b in range(Q[h])] for p in primes}
        squares = {}
        for p in primes:
            counts = [0] * Q[degree(p)]
            for x in range(len(counts)):
                counts[rem(mul(x, x), p)] += 1
            squares[p] = counts
        total = good = corrections = 0
        for labels in combinations_with_replacement(range(Q[h]), 2 * k):
            weight = 1
            for i, b in enumerate(labels):
                weight = weight * (i + 1) // (labels[:i].count(b) + 1)
            # The above running integer is the current multinomial.
            odd = [b for b in sorted(set(labels)) if labels.count(b) % 2]
            even = sorted(set(labels) - set(odd))
            coeff = [1] + [0] * l
            for p in primes:
                j = degree(p)
                s = 0
                for row in zip(*(tab[p][i] for i in labels)):
                    value = 1
                    for v in row:
                        value *= v
                    s += value
                for i in range(l, j - 1, -1):
                    coeff[i] += coeff[i - j] * s
                if (odd and len({rem(v, p) for v in set(labels)}) ==
                        len(set(labels))):
                    def poly_value(x):
                        value = 1
                        for b in odd:
                            value = rem(mul(value, add(x, b)), p)
                        return value
                    points = 2 + sum(squares[p][poly_value(x)] for x in range(Q[j]))
                    trace = 1 + Q[j] - points
                    correction = sum(jac(poly_value(neg(b)), p) for b in even)
                    check(s == -1 - trace - correction, "negative trace")
                    good += 1
                    corrections += bool(even)
            total += weight * coeff[l]
        check(total == direct == expected, "Euler", h, k, l, total, direct)
        print("MOMENT", h, k, l, total, "good", good, "with_even", corrections)


def slice_prime_identity():
    # Test both ends of the exact half-weight splitting, including powers.
    for n in (3, 4, 6, 7, 9, 10, 12):
        fs = slice_rows(n)
        counts = [f for f in fs if OM[f] == 1]
        check(len(counts) == {3: 2, 4: 6, 6: 15, 7: 24, 9: 78, 10: 240,
                              12: 472}[n])
        for f in fs:
            x, y, _ = split(f)
            common = gcd(x, y)
            check(MU[f] ** 2 == sum(MU[d] for d in divisors(common)))
            low = high = seam = 0
            for d in divisors(f):
                e = quotient(f, d)
                j = degree(e)
                if 3 * j < n:
                    high += MU[f] * MU[e] * (3 * j - n)
                elif 3 * j > n:
                    low += MU[f] ** 2 * MU[d] * (3 * j - n)
                else:
                    seam += MU[f] * MU[e] * (3 * j - n)
            check(low + high + seam == 3 * n * int(OM[f] == 1),
                  "two-sided identity", f)
        if n <= 10:
            for s in (1, -1):
                shifts = ((sub(g, Q[n]) if s == 1 else add(g, Q[n]))
                          for g in fs)
                sums = [sum(MU[target(p, s, h)] for p in counts)
                        for h in shifts if h]
                print("FLAT_PRIME", n, s, len(fs), len(counts), len(sums),
                      min(sums), max(sums))


def axis_resultants():
    vals = [0] * 4
    for m in range(1, 4):
        n = 3 * m
        for x, y, w in product(monics(m), range(Q[m]), range(1, Q[m])):
            f = join(x, w, y)
            d = sub(cube(w), 3 * cube(y))
            ell = sub(3 * cube(w), cube(x))
            check(d == fder(f) and ell == sub(neg(f), 3 * d))
            val = dsign(n, degree(d), lc(d)) * jac(f, d)
            check(val == MU[f], "infinity axis")
            vals[0] += 1
            if x % 3:
                v = dsign(n, degree(ell), lc(ell)) * chi(x) * jac(f, ell)
                vals[1] += 1
            elif w % 3:
                f1, e1 = f // 3, ell // 3
                v = -dsign(n - 1, degree(e1), lc(e1)) * chi(w) * jac(f1, e1)
                vals[2] += 1
            else:
                v = 0
                vals[3] += 1
            check(v == val, "finite axis")
    check(vals[:3] == [19620, 13080, 4542])
    print("AXIS_RESULTANTS", vals)


def swapped_checks():
    # Direct trial of both signs in (15.2) with nonconstant C allowed.
    checks = [0] * 8
    for n in (6, 7, 9, 10):
        for sig, h in [(1, 1), (1, 3), (1, 28), (-1, 2 * Q[n] + 1),
                       (-1, 2 * Q[n] + 4), (-1, 2 * Q[n] + 28)]:
            h0, h1, zz = split(h)
            check(not zz)
            for l in range(min(2, n // 3 - 1) + 1):
                for c in monics(l):
                    if gcd(c, h) != 1:
                        continue
                    recorded = {}
                    for f in slice_rows(n - 3 * l):
                        x, u, _ = split(f)
                        ha, hf = h0, h1
                        if not h1:
                            x, u, ha, hf = u, x, h1, h0
                        v = sub(mul(c, u), hf)
                        p = scale(sub(mul(cube(c), f), h), sig)
                        check(p in monics(n))
                        checks[0] += 1
                        if degree(u) < 1 or degree(v) < 1:
                            continue
                        lhs = MU[f] * MU[p]
                        rhs = jac(x, u) * jac(sub(mul(c, x), ha), v)
                        checks[1] += 1
                        checks[2] += not h1
                        checks[3] += l > 0
                        checks[4] += sig < 0
                        checks[5] += x == 0
                        checks[6] += gcd(u, v) != 1
                        check(bool(lhs) == bool(rhs), "zero in 15.2")
                        if rhs:
                            checks[7] += 1
                            tag = (u, x // Q[n // 3 - l])
                            check(recorded.setdefault(tag, lhs * rhs) == lhs * rhs,
                                  "unit in 15.2")
    check(checks == [26127, 24957, 10377, 6057, 12834, 687, 5019, 11332],
          "joint symbols", checks)
    print("JOINT_SYMBOLS", checks)


def cartier_product(a, b):
    x, y, z = split(a)
    u, v, w = split(b)
    return (add(mul(x, u), 3 * add(mul(y, w), mul(z, v))),
            add(add(mul(x, v), mul(y, u)), 3 * mul(z, w)),
            add(add(mul(x, w), mul(y, v)), mul(z, u)))


def flat_intersections():
    for a, b in ((2, 6), (3, 6), (3, 9)):
        n = a + b
        width = (b + 2) // 3
        # One flat layer and one affine layer. Count intersecting columns.
        runs = {}
        for x in monics(a):
            bins = [0, 0]
            for i, y in enumerate(monics(b)):
                f = mul(x, y)
                cur = split(f)
                check(cur == cartier_product(x, y), "Cartier product")
                if cur[2] in (0, 1):
                    bins[cur[2]] |= 1 << i
            runs[x] = bins
        dependent = 0
        hm = [0, 0]
        for x in monics(a):
            for y in monics(a):
                if x == y:
                    continue
                r, t, u = split(x)
                f, s, v = split(y)
                dep = mul(r, s) == mul(t, f) and mul(r, v) == mul(u, f) and (
                    mul(t, v) == mul(u, s))
                g = gcd(x, y)
                check(dep == (not fder(quotient(x, g)) and not fder(quotient(y, g))))
                dependent += dep
                for j in range(2):
                    count = (runs[x][j] & runs[y][j]).bit_count()
                    if not dep:
                        check(count <= Q[width], "independent common columns")
                        hm[j] = max(hm[j], count)
                    elif j == 1:
                        check(count == 0, "dependent common columns")
        print("INTERSECTION", n, a, "dependent", dependent, "max", hm)


def wronskian(x, y):
    return sub(mul(x, fder(y)), mul(fder(x), y))


def direction_test():
    checks = [0] * 6
    for n in (6, 7):
        for sig, h in [(1, 13), (1, 12), (-1, 2 * Q[n] + 13),
                       (-1, 2 * Q[n] + 12)]:
            h0, h1, h2 = split(h)
            check(h2)
            for c0 in (1, 3, 4):
                l = degree(c0)
                c3 = cube(c0)
                for f in slice_rows(n - 3 * l):
                    x, u, _ = split(f)
                    g = mul(c3, f)
                    p = scale(sub(g, h), sig)
                    xx, uu, vv = split(p)
                    check(vv == scale(h2, -sig) and p in monics(n))
                    for s, t in product(range(3), repeat=2):
                        if not (s or t):
                            continue
                        slope = join(s, t, 0)
                        ns = scale(mul(c3, slope), sig)
                        y = sub(mul(s, u), mul(t, x))
                        raw = wronskian(ns, p)
                        form = mul(c3, sub(mul(c3, cube(y)), wronskian(slope, h)))
                        check(raw == form != 0)
                        check(fder(raw) == neg(mul(cube(vv), ns)))
                        check(wronskian(slope, p) ==
                              join(sub(mul(s, uu), mul(t, xx)), neg(mul(s, vv)),
                                   mul(t, vv)))
                        checks[0] += 1
                        checks[1] += l > 0
                        # Constants have third power equal to themselves.
                        for z in (1, 2):
                            q = add(p, scale(ns, z))
                            f1 = add(f, scale(slope, z))
                            check(target(q, sig, h) == mul(c3, f1))
                            check(wronskian(ns, q) == raw)
                        for d in divisors(gcd(p, ns)):
                            if not MU[d]:
                                continue
                            d0 = gcd(d, c0)
                            d1 = quotient(d, d0)
                            check(not rem(h, d0))
                            check(not rem(add(mul(c3, cube(y)), mul(cube(t), h)), d1))
                            a, b = quotient(p, d1), quotient(ns, d1)
                            e = gcd(a, b)
                            e1 = mul(d1, e)
                            check(wronskian(quotient(b, e), quotient(a, e)) ==
                                  quotient(raw, mul(e1, e1)))
                            checks[2] += 1
                            checks[3] += d0 > 1
                            checks[4] += d1 > 1
                            checks[5] += e > 1
    check(min(checks) > 0)
    print("DIRECTIONS", checks)


def partitions(items):
    if not items:
        yield ()
        return
    item = items[0]
    for part in partitions(items[1:]):
        yield ((item,),) + part
        for i, block in enumerate(part):
            yield part[:i] + ((item,) + block,) + part[i + 1:]


def wall():
    # An abstract labelled factorization test, degree scale n=60.
    fac = [1, 1, 2, 6, 24, 120]
    m1, m2 = {}, {}
    prime_mass = Fraction(0)
    support = 0
    for label in range(7):
        sizes = ([15] * 4 if label == 0 else
                 [12] * 5 if label == 6 else [12, 16, 16, 16])
        k = len(sizes)
        weight = -15 if label == 0 else -4 if label == 6 else 4
        for part in partitions(tuple(range(k))):
            mass = Fraction(weight * sign(len(part) - 1), fac[k - 1])
            tags = []
            for block in part:
                mass *= fac[len(block) - 1]
                deg = sum(sizes[i] for i in block)
                if len(block) == 1 and deg == 12:
                    tag = (block[0] + 1 if label == 6 else label, ())
                else:
                    tag = (label + 10, block)
                tags.append((deg, tag))
            if len(part) == 1:
                prime_mass += mass
            support += 1
            for count in range(len(part) + 1):
                for chosen in combinations(tags, count):
                    d = sum(a for a, _ in chosen)
                    key = tuple(sorted(chosen))
                    if d <= 40:
                        m1[key] = m1.get(key, 0) + mass
                    if d <= 13:
                        m2[key] = m2.get(key, 0) + sign(len(part)) * mass
    check(prime_mass == 1 and not any(m1.values()) and not any(m2.values()))
    print("PARTITION_WALL", support, len(m1), len(m2), prime_mass)


def run():
    suites = {
        "algebra": (cartier_algebra, joint_parity, hilbert_identity, axis_resultants),
        "slice": (slice_data, padic_slice_tests, moment_euler, slice_prime_identity,
                  swapped_checks, direction_test, wall),
        "kernel": (transversal, kh, flat_intersections),
        "spectrum": (spectrum,),
        "determinant": (vaughan_marks, ray_test, relative_lattice, tensor_identity,
                        primes_excluded_test, four_edges)}
    selected = sys.argv[1:] or list(suites)
    check(all(k in suites for k in selected), "unknown suite", selected)
    sieve()
    for group in selected:
        for task in suites[group]:
            task()
        print("SUITE_OK", group)
    print("ALL_SELECTED_OK", ",".join(selected))


if __name__ == "__main__":
    run()
