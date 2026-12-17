"""Zero-float Python 3.14 exact oracle for the Multiplicity-Boosted Cartier Shift R = R_0^k.

Strict coding standards:
- Python 3.14 standard library only.
- Zero float literals, zero complex literals, zero true-division '/' operators,
  zero float()/complex()/float-returning math calls (enforced by built-in AST self-audit).
- Exact integer and fractions.Fraction arithmetic throughout.
- Supports --reverse to reverse iteration order of all major loops; normal and --reverse
  runs produce byte-identical canonical JSON payloads and SHA-256 hashes.
"""

from __future__ import annotations

import argparse
import ast
from collections import Counter
from fractions import Fraction
import hashlib
import json
import math
from pathlib import Path
import random
import sys


# ---------------------------------------------------------------------------
# Strict Zero-Float AST Self-Audit
# ---------------------------------------------------------------------------

ALLOWED_IMPORTS = frozenset(
    {
        "__future__",
        "argparse",
        "ast",
        "collections",
        "fractions",
        "hashlib",
        "json",
        "math",
        "pathlib",
        "random",
        "sys",
    }
)

FORBIDDEN_CALL_NAMES = frozenset({"float", "complex"})
FORBIDDEN_MATH_ATTRS = frozenset(
    {
        "acos",
        "acosh",
        "asin",
        "asinh",
        "atan",
        "atan2",
        "atanh",
        "cbrt",
        "ceil",
        "copysign",
        "cos",
        "cosh",
        "degrees",
        "dist",
        "erf",
        "erfc",
        "exp",
        "exp2",
        "expm1",
        "fabs",
        "floor",
        "fmod",
        "frexp",
        "fsum",
        "gamma",
        "hypot",
        "ldexp",
        "lgamma",
        "log",
        "log10",
        "log1p",
        "log2",
        "modf",
        "pow",
        "radians",
        "remainder",
        "sin",
        "sinh",
        "sqrt",
        "tan",
        "tanh",
        "trunc",
    }
)


def run_ast_zero_float_audit(script_path: Path) -> dict[str, object]:
    source = script_path.read_text(encoding="utf-8")
    tree = ast.parse(source, filename=str(script_path))

    float_literals = 0
    complex_literals = 0
    true_div_ops = 0
    forbidden_calls = 0
    disallowed_imports: list[str] = []
    imports_found: set[str] = set()

    for node in ast.walk(tree):
        if isinstance(node, ast.Constant):
            if isinstance(node.value, float):
                float_literals += 1
            elif isinstance(node.value, complex):
                complex_literals += 1
        elif isinstance(node, (ast.BinOp, ast.AugAssign)):
            if isinstance(node.op, ast.Div):
                true_div_ops += 1
        elif isinstance(node, ast.Call):
            fn = node.func
            if isinstance(fn, ast.Name) and fn.id in FORBIDDEN_CALL_NAMES:
                forbidden_calls += 1
            elif isinstance(fn, ast.Attribute):
                if fn.attr in FORBIDDEN_CALL_NAMES:
                    forbidden_calls += 1
                if (
                    isinstance(fn.value, ast.Name)
                    and fn.value.id == "math"
                    and fn.attr in FORBIDDEN_MATH_ATTRS
                ):
                    forbidden_calls += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                top = alias.name.split(".")[0]
                imports_found.add(top)
                if top not in ALLOWED_IMPORTS:
                    disallowed_imports.append(top)
        elif isinstance(node, ast.ImportFrom):
            if node.module:
                top = node.module.split(".")[0]
                imports_found.add(top)
                if top not in ALLOWED_IMPORTS:
                    disallowed_imports.append(top)

    passed = (
        float_literals == 0
        and complex_literals == 0
        and true_div_ops == 0
        and forbidden_calls == 0
        and len(disallowed_imports) == 0
    )
    assert passed, (
        f"Zero-float AST audit FAILED: float={float_literals}, complex={complex_literals}, "
        f"div={true_div_ops}, calls={forbidden_calls}, imports={disallowed_imports}"
    )
    return {
        "passed": passed,
        "float_literals": float_literals,
        "complex_literals": complex_literals,
        "true_div_ops": true_div_ops,
        "forbidden_calls": forbidden_calls,
        "disallowed_imports": sorted(disallowed_imports),
        "imports_verified": sorted(imports_found),
    }


# ---------------------------------------------------------------------------
# Exact Formatting Helpers (Zero-Float)
# ---------------------------------------------------------------------------


def frac_str(fr: Fraction) -> str:
    if fr.denominator == 1:
        return str(fr.numerator)
    return f"{fr.numerator}/{fr.denominator}"


def frac_to_dec(fr: Fraction, digits: int = 8) -> str:
    sign = "-" if fr < 0 else ""
    a = abs(fr.numerator)
    b = fr.denominator
    scale = 10 ** digits
    scaled = (a * scale * 2 + b) // (2 * b)
    whole, frac = divmod(scaled, scale)
    return f"{sign}{whole}.{frac:0{digits}d}"


def frac_obj(fr: Fraction, digits: int = 8) -> dict[str, str]:
    return {"exact": frac_str(fr), "dec": frac_to_dec(fr, digits)}


def maybe_rev(seq: list, rev: bool) -> list:
    return list(reversed(seq)) if rev else list(seq)


# ---------------------------------------------------------------------------
# General Finite Field F_q (Prime F_p and Extension F_{25} = F_5[w]/(w^2 - 2))
# ---------------------------------------------------------------------------


class FiniteField:
    """Exact finite field with integer-coded elements 0..q-1."""

    def __init__(self, p: int, ext_deg: int = 1, non_square: int = 2) -> None:
        self.p = p
        self.ext_deg = ext_deg
        self.q = p ** ext_deg
        self.zero = 0
        self.one = 1

        if ext_deg == 1:
            self.add_tbl = [[(a + b) % p for b in range(p)] for a in range(p)]
            self.sub_tbl = [[(a - b) % p for b in range(p)] for a in range(p)]
            self.mul_tbl = [[(a * b) % p for b in range(p)] for a in range(p)]
            self.neg_tbl = [(-a) % p for a in range(p)]
            self.inv_tbl = [0] + [pow(a, p - 2, p) for a in range(1, p)]
            self.frob_tbl = list(range(p))
            self.inv_frob_tbl = list(range(p))
        elif ext_deg == 2:
            # F_{p^2} = F_p[w] / (w^2 - non_square), code(a + b*w) = a + p*b
            q = p * p
            self.add_tbl = [[0] * q for _ in range(q)]
            self.sub_tbl = [[0] * q for _ in range(q)]
            self.mul_tbl = [[0] * q for _ in range(q)]
            self.neg_tbl = [0] * q
            self.inv_tbl = [0] * q
            self.frob_tbl = [0] * q
            self.inv_frob_tbl = [0] * q

            for x in range(q):
                a, b = x % p, x // p
                self.neg_tbl[x] = ((-a) % p) + p * ((-b) % p)
                for y in range(q):
                    c, d = y % p, y // p
                    self.add_tbl[x][y] = ((a + c) % p) + p * ((b + d) % p)
                    self.sub_tbl[x][y] = ((a - c) % p) + p * ((b - d) % p)
                    re = (a * c + non_square * b * d) % p
                    im = (a * d + b * c) % p
                    self.mul_tbl[x][y] = re + p * im

            # Verify non_square is indeed a non-square mod p and build inv/frob
            assert pow(non_square, (p - 1) // 2, p) == p - 1
            for x in range(1, q):
                # Find inverse directly and verify uniqueness
                inv_x = None
                for y in range(1, q):
                    if self.mul_tbl[x][y] == 1:
                        inv_x = y
                        break
                assert inv_x is not None
                self.inv_tbl[x] = inv_x

            for x in range(q):
                # x^p
                cur = 1
                base = x
                e = p
                while e:
                    if e & 1:
                        cur = self.mul_tbl[cur][base]
                    base = self.mul_tbl[base][base]
                    e >>= 1
                self.frob_tbl[x] = cur
            # Since ext_deg == 2, inverse Frobenius == Frobenius
            for x in range(q):
                assert self.frob_tbl[self.frob_tbl[x]] == x
                self.inv_frob_tbl[self.frob_tbl[x]] = x
        else:
            raise ValueError("Only ext_deg in {1, 2} supported")

    def pow_elem(self, x: int, e: int) -> int:
        res = 1
        base = x
        while e:
            if e & 1:
                res = self.mul_tbl[res][base]
            base = self.mul_tbl[base][base]
            e >>= 1
        return res

    def quad_char(self, x: int) -> int:
        if x == 0:
            return 0
        val = self.pow_elem(x, (self.q - 1) // 2)
        if val == 1:
            return 1
        if val == self.neg_tbl[1]:
            return -1
        raise AssertionError(f"Unexpected quadratic character value {val}")


# ---------------------------------------------------------------------------
# Polynomial Arithmetic over FiniteField
# ---------------------------------------------------------------------------


def gf_poly_trim(a: list[int]) -> list[int]:
    while a and a[-1] == 0:
        a.pop()
    return a


def gf_poly_add(a: list[int], b: list[int], gf: FiniteField) -> list[int]:
    add = gf.add_tbl
    la, lb = len(a), len(b)
    n = la if la >= lb else lb
    c = [0] * n
    for i in range(la):
        c[i] = a[i]
    for i in range(lb):
        c[i] = add[c[i]][b[i]]
    return gf_poly_trim(c)


def gf_poly_sub(a: list[int], b: list[int], gf: FiniteField) -> list[int]:
    sub = gf.sub_tbl
    la, lb = len(a), len(b)
    n = la if la >= lb else lb
    c = [0] * n
    for i in range(la):
        c[i] = a[i]
    for i in range(lb):
        c[i] = sub[c[i]][b[i]]
    return gf_poly_trim(c)


def gf_poly_scale(a: list[int], s: int, gf: FiniteField) -> list[int]:
    if s == 0 or not a:
        return []
    mul_s = gf.mul_tbl[s]
    return gf_poly_trim([mul_s[x] for x in a])


def gf_poly_mul(a: list[int], b: list[int], gf: FiniteField) -> list[int]:
    if not a or not b:
        return []
    add = gf.add_tbl
    mul = gf.mul_tbl
    c = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            mul_ai = mul[ai]
            for j, bj in enumerate(b):
                if bj:
                    c[i + j] = add[c[i + j]][mul_ai[bj]]
    return gf_poly_trim(c)


def gf_poly_divmod(a: list[int], b: list[int], gf: FiniteField) -> tuple[list[int], list[int]]:
    r = list(a)
    gf_poly_trim(r)
    b = gf_poly_trim(list(b))
    assert b, "Division by zero polynomial"
    db = len(b) - 1
    if len(r) - 1 < db:
        return [], r
    inv_lb = gf.inv_tbl[b[-1]]
    mul = gf.mul_tbl
    sub = gf.sub_tbl
    q = [0] * (len(r) - db)
    while r and len(r) - 1 >= db:
        shift = len(r) - 1 - db
        coef = mul[r[-1]][inv_lb]
        q[shift] = coef
        mul_c = mul[coef]
        for i in range(db + 1):
            r[shift + i] = sub[r[shift + i]][mul_c[b[i]]]
        gf_poly_trim(r)
    return gf_poly_trim(q), r


def gf_poly_mod(a: list[int], b: list[int], gf: FiniteField) -> list[int]:
    _, r = gf_poly_divmod(a, b, gf)
    return r


def gf_poly_gcd(a: list[int], b: list[int], gf: FiniteField) -> list[int]:
    a = gf_poly_trim(list(a))
    b = gf_poly_trim(list(b))
    while b:
        _, r = gf_poly_divmod(a, b, gf)
        a, b = b, r
    if a:
        inv = gf.inv_tbl[a[-1]]
        a = gf_poly_scale(a, inv, gf)
    return a


def gf_poly_inv_mod(a: list[int], m: list[int], gf: FiniteField) -> list[int]:
    r0, r1 = gf_poly_trim(list(m)), gf_poly_trim(list(a))
    t0, t1 = [], [1]
    while r1:
        q, r2 = gf_poly_divmod(r0, r1, gf)
        r0, r1 = r1, r2
        t0, t1 = t1, gf_poly_sub(t0, gf_poly_mul(q, t1, gf), gf)
    assert len(r0) == 1, "Polynomial not invertible modulo m"
    return gf_poly_scale(t0, gf.inv_tbl[r0[0]], gf)


def gf_poly_deriv(a: list[int], gf: FiniteField) -> list[int]:
    p = gf.p
    mul = gf.mul_tbl
    res = [mul[i % p][a[i]] for i in range(1, len(a))]
    return gf_poly_trim(res)


def gf_poly_pow(a: list[int], e: int, gf: FiniteField) -> list[int]:
    res = [1]
    base = gf_poly_trim(list(a))
    while e:
        if e & 1:
            res = gf_poly_mul(res, base, gf)
        base = gf_poly_mul(base, base, gf)
        e >>= 1
    return res


def gf_poly_pow_mod(a: list[int], e: int, m: list[int], gf: FiniteField) -> list[int]:
    res = [1]
    base = gf_poly_mod(a, m, gf)
    while e:
        if e & 1:
            res = gf_poly_mod(gf_poly_mul(res, base, gf), m, gf)
        base = gf_poly_mod(gf_poly_mul(base, base, gf), m, gf)
        e >>= 1
    return res


def gf_wronskian(B: list[int], U: list[int], gf: FiniteField) -> list[int]:
    return gf_poly_sub(
        gf_poly_mul(B, gf_poly_deriv(U, gf), gf),
        gf_poly_mul(gf_poly_deriv(B, gf), U, gf),
        gf,
    )


def gf_cartier_poly(F: list[int], gf: FiniteField) -> list[int]:
    """True semilinear Cartier operator: Car(sum f_j T^j) = sum f_{p*i + p - 1}^{q/p} T^i."""
    p = gf.p
    inv_f = gf.inv_frob_tbl
    out: list[int] = []
    idx = p - 1
    while idx < len(F):
        out.append(inv_f[F[idx]])
        idx += p
    return gf_poly_trim(out)


def gf_cartier_naive_linear(F: list[int], gf: FiniteField) -> list[int]:
    """Deliberately WRONG linear Cartier (omitting inverse Frobenius) for F_25 negative control."""
    p = gf.p
    out: list[int] = []
    idx = p - 1
    while idx < len(F):
        out.append(F[idx])
        idx += p
    return gf_poly_trim(out)


def gf_is_squarefree(f: list[int], gf: FiniteField) -> bool:
    if not f:
        return False
    return len(gf_poly_gcd(f, gf_poly_deriv(f, gf), gf)) == 1


def gf_poly_resultant(f: list[int], g: list[int], gf: FiniteField) -> int:
    """Exact polynomial resultant Res(f, g) in F_q via Euclidean recurrence."""
    a = gf_poly_trim(list(f))
    b = gf_poly_trim(list(g))
    if not a or not b:
        return 0
    res = 1
    mul = gf.mul_tbl
    neg1 = gf.neg_tbl[1]
    while len(b) > 1:
        da = len(a) - 1
        db = len(b) - 1
        _, r = gf_poly_divmod(a, b, gf)
        if not r:
            return 0
        dr = len(r) - 1
        if (da * db) & 1:
            res = mul[res][neg1]
        res = mul[res][gf.pow_elem(b[-1], da - dr)]
        a, b = b, r
    # len(b) == 1 (nonzero constant)
    da = len(a) - 1
    res = mul[res][gf.pow_elem(b[0], da)]
    return res


def gf_mat_rank(rows: list[list[int]], ncols: int, gf: FiniteField) -> int:
    M = [list(r) for r in rows]
    mul = gf.mul_tbl
    sub = gf.sub_tbl
    inv = gf.inv_tbl
    rank = 0
    nrows = len(M)
    for col in range(ncols):
        piv = None
        for r in range(rank, nrows):
            if M[r][col] != 0:
                piv = r
                break
        if piv is None:
            continue
        M[rank], M[piv] = M[piv], M[rank]
        iv = inv[M[rank][col]]
        mul_iv = mul[iv]
        row_p = [mul_iv[x] for x in M[rank]]
        M[rank] = row_p
        for r in range(rank + 1, nrows):
            f = M[r][col]
            if f:
                row_r = M[r]
                mul_f = mul[f]
                for c in range(col, ncols):
                    row_r[c] = sub[row_r[c]][mul_f[row_p[c]]]
        rank += 1
    return rank


def gf_poly_from_code(code: int, deg_bound: int, gf: FiniteField) -> list[int]:
    q = gf.q
    poly: list[int] = []
    tmp = code
    for _ in range(deg_bound):
        poly.append(tmp % q)
        tmp //= q
    return gf_poly_trim(poly)


def gf_monic_from_code(code: int, deg: int, gf: FiniteField) -> list[int]:
    q = gf.q
    poly: list[int] = []
    tmp = code
    for _ in range(deg):
        poly.append(tmp % q)
        tmp //= q
    poly.append(1)
    return poly


def gf_rand_monic_sqfree(
    deg: int, gf: FiniteField, rng: random.Random, avoid: list[int] | None = None
) -> list[int]:
    while True:
        f = [rng.randrange(gf.q) for _ in range(deg)] + [1]
        if gf_is_squarefree(f, gf):
            if avoid is None or len(gf_poly_gcd(f, avoid, gf)) == 1:
                return f


# ---------------------------------------------------------------------------
# Deterministic Factorization & Mobius over F_p[T] (Prime Fields)
# ---------------------------------------------------------------------------


def fp_poly_mobius_direct(f: list[int], gf: FiniteField) -> int:
    """Exact mu(f) for monic f in F_q[T] via squarefree check + distinct-degree factorization."""
    assert f and f[-1] == 1, "Expect monic polynomial"
    if len(f) == 1:
        return 1
    if not gf_is_squarefree(f, gf):
        return 0
    rem = list(f)
    q = gf.q
    xp = gf_poly_mod([0, 1], rem, gf)
    num_factors = 0
    d = 1
    while len(rem) > 1:
        if 2 * d > len(rem) - 1:
            num_factors += 1
            break
        xp = gf_poly_pow_mod(xp, q, rem, gf)
        diff = gf_poly_sub(xp, [0, 1], gf)
        g = gf_poly_gcd(rem, diff, gf)
        if len(g) > 1:
            dg = len(g) - 1
            assert dg % d == 0
            num_factors += dg // d
            rem, _ = gf_poly_divmod(rem, g, gf)
            if len(rem) > 1:
                xp = gf_poly_mod(xp, rem, gf)
        d += 1
    return -1 if (num_factors & 1) else 1


def fp_pth_root_poly(f: list[int], gf: FiniteField) -> list[int]:
    """Compute exact p-th root of a polynomial whose derivative is 0 over F_q."""
    p = gf.p
    inv_f = gf.inv_frob_tbl
    out: list[int] = []
    for i in range(0, len(f), p):
        out.append(inv_f[f[i]])
    return gf_poly_trim(out)


def fp_squarefree_factorization(f: list[int], gf: FiniteField) -> list[tuple[list[int], int]]:
    """Yun/Musser squarefree factorization of monic f over F_q[T]."""
    assert f and f[-1] == 1
    if len(f) == 1:
        return []
    p = gf.p
    res: list[tuple[list[int], int]] = []
    fp = gf_poly_deriv(f, gf)
    if not fp:
        root = fp_pth_root_poly(f, gf)
        for fac, mult in fp_squarefree_factorization(root, gf):
            res.append((fac, mult * p))
        return res

    c = gf_poly_gcd(f, fp, gf)
    w, _ = gf_poly_divmod(f, c, gf)
    i = 1
    while len(w) > 1:
        y = gf_poly_gcd(w, c, gf)
        z, _ = gf_poly_divmod(w, y, gf)
        if len(z) > 1:
            res.append((z, i))
        w = y
        c, _ = gf_poly_divmod(c, y, gf)
        i += 1
    if len(c) > 1:
        root = fp_pth_root_poly(c, gf)
        for fac, mult in fp_squarefree_factorization(root, gf):
            res.append((fac, mult * p))
    return res


def fp_split_equal_degree_det(
    g: list[int], d: int, gf: FiniteField
) -> list[list[int]]:
    """Deterministic Cantor-Zassenhaus splitting of monic squarefree product of deg-d irreducibles."""
    dg = len(g) - 1
    if dg == d:
        return [g]
    assert dg % d == 0
    q = gf.q
    exp = (q ** d - 1) // 2
    factors = [g]
    finished: list[list[int]] = []
    # Deterministic sequence of probe polynomials a(T) = T, T+1, ..., T^2, ...
    probe_code = q  # starts at T (0 + 1*T)
    while factors:
        cur = factors.pop()
        if len(cur) - 1 == d:
            finished.append(cur)
            continue
        split_done = False
        code = probe_code
        while not split_done:
            # Build polynomial from base-q digits of code
            a: list[int] = []
            tmp = code
            while tmp:
                a.append(tmp % q)
                tmp //= q
            code += 1
            a = gf_poly_mod(a, cur, gf)
            if len(a) <= 1:
                continue
            g1 = gf_poly_gcd(a, cur, gf)
            if 1 < len(g1) < len(cur):
                g2, _ = gf_poly_divmod(cur, g1, gf)
                factors.append(g1)
                factors.append(g2)
                split_done = True
                break
            ap = gf_poly_pow_mod(a, exp, cur, gf)
            g1 = gf_poly_gcd(gf_poly_sub(ap, [1], gf), cur, gf)
            if 1 < len(g1) < len(cur):
                g2, _ = gf_poly_divmod(cur, g1, gf)
                factors.append(g1)
                factors.append(g2)
                split_done = True
                break
    finished.sort()
    return finished


def fp_factor_monic(f: list[int], gf: FiniteField) -> list[tuple[list[int], int]]:
    """Complete deterministic irreducible factorization of monic f in F_q[T]."""
    assert f and f[-1] == 1
    counts: dict[tuple[int, ...], int] = {}
    q = gf.q
    for sqf, mult in fp_squarefree_factorization(f, gf):
        rem = list(sqf)
        xp = gf_poly_mod([0, 1], rem, gf)
        d = 1
        while len(rem) > 1:
            if 2 * d > len(rem) - 1:
                key = tuple(rem)
                counts[key] = counts.get(key, 0) + mult
                break
            xp = gf_poly_pow_mod(xp, q, rem, gf)
            g = gf_poly_gcd(rem, gf_poly_sub(xp, [0, 1], gf), gf)
            if len(g) > 1:
                for irred in fp_split_equal_degree_det(g, d, gf):
                    key = tuple(irred)
                    counts[key] = counts.get(key, 0) + mult
                rem, _ = gf_poly_divmod(rem, g, gf)
                if len(rem) > 1:
                    xp = gf_poly_mod(xp, rem, gf)
            d += 1
    result = [(list(k), v) for k, v in sorted(counts.items())]
    # Self-check reconstruction
    prod = [1]
    for irred, mult in result:
        prod = gf_poly_mul(prod, gf_poly_pow(irred, mult, gf), gf)
    assert prod == f, f"Factorization reconstruction mismatch: {prod} != {f}"
    return result


def fp_quad_char_mod_irred(C: list[int], pi: list[int], gf: FiniteField) -> int:
    """Quadratic character chi_pi(C) in {-1, 0, +1} for monic irreducible pi."""
    rem = gf_poly_mod(C, pi, gf)
    if not rem:
        return 0
    d = len(pi) - 1
    exp = (gf.q ** d - 1) // 2
    val = gf_poly_pow_mod(rem, exp, pi, gf)
    if val == [1]:
        return 1
    if val == [gf.neg_tbl[1]]:
        return -1
    raise AssertionError(f"Unexpected chi_pi value: {val} mod {pi}")


# ---------------------------------------------------------------------------
# Experiment 1: Exact Bijection & Fiber Count (F_5, F_7, AND F_25!)
# ---------------------------------------------------------------------------


def build_lattice_basis(
    B: list[int], c_mod: list[int], dim_total: int, gf: FiniteField
) -> list[list[int]]:
    b = len(B) - 1
    cols: list[list[int]] = []
    for j in range(dim_total):
        ej = [0] * j + [1]
        diff = gf_poly_sub(gf_poly_deriv(ej, gf), gf_poly_mul(c_mod, ej, gf), gf)
        rem = gf_poly_mod(diff, B, gf)
        cols.append(rem + [0] * (b - len(rem)))
    A = [[cols[j][r] for j in range(dim_total)] for r in range(b)]
    mul = gf.mul_tbl
    sub = gf.sub_tbl
    inv = gf.inv_tbl
    neg = gf.neg_tbl
    piv_cols: list[int] = []
    r = 0
    for col in range(dim_total):
        piv = None
        for i in range(r, b):
            if A[i][col] != 0:
                piv = i
                break
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        iv = inv[A[r][col]]
        mul_iv = mul[iv]
        A[r] = [mul_iv[x] for x in A[r]]
        for i in range(b):
            if i != r and A[i][col] != 0:
                f = A[i][col]
                mul_f = mul[f]
                for j in range(col, dim_total):
                    A[i][j] = sub[A[i][j]][mul_f[A[r][j]]]
        piv_cols.append(col)
        r += 1
    piv_set = set(piv_cols)
    free_cols = [j for j in range(dim_total) if j not in piv_set]
    basis: list[list[int]] = []
    for fc in free_cols:
        vec = [0] * dim_total
        vec[fc] = 1
        for idx, pc in enumerate(piv_cols):
            vec[pc] = neg[A[idx][fc]]
        basis.append(gf_poly_trim(vec))
    return basis


def run_single_bijection_case(
    label: str,
    gf: FiniteField,
    B: list[int],
    R0: list[int],
    m: int,
    k: int,
    mode: str,
    rev: bool,
) -> dict[str, object]:
    """Exhaustive bijection + fiber count + Cartier vanishing check over all x in V_m."""
    p = gf.p
    q = gf.q
    b = len(B) - 1
    r0 = len(R0) - 1
    n = b + m
    assert (p - k) * r0 < m, "Require (p-k) r0 < m for nontrivial fibers"

    # Build base C0 monic of deg n = b + m:
    # - mode == "h=1": C = A + 1 with A = B * T^m (monic deg n) => C0 = B * T^m + 1, lam = +1
    # - mode == "H=2T^n": C = 2*T^n - A with A = B * T^m => C0 = 2*T^n - B*T^m (monic deg n), lam = -1
    Tm = [0] * m + [1]
    A0 = gf_poly_mul(B, Tm, gf)
    if mode == "h=1":
        C0 = gf_poly_add(A0, [1], gf)
        lam = 1
    elif mode == "H=2T^n":
        two_Tn = [0] * n + [2 % p]
        C0 = gf_poly_sub(two_Tn, A0, gf)
        lam = gf.neg_tbl[1]
    else:
        raise ValueError(mode)
    assert len(C0) == n + 1 and C0[-1] == 1, "C0 must be monic of degree n"

    R0p = gf_poly_deriv(R0, gf)
    R0k1 = gf_poly_pow(R0, k - 1, gf)
    B2 = gf_poly_mul(B, B, gf)
    Bpm2 = gf_poly_pow(B, p - 2, gf)
    k_elem = k % p

    def compute_K0(C_poly: list[int]) -> list[int]:
        t1 = gf_poly_mul(R0, gf_wronskian(B, C_poly, gf), gf)
        t2 = gf_poly_scale(gf_poly_mul(B, gf_poly_mul(C_poly, R0p, gf), gf), k_elem, gf)
        return gf_poly_add(t1, t2, gf)

    K0_base = compute_K0(C0)
    xi = gf_poly_mod(K0_base, B2, gf)

    # Precompute B * lam
    lam_B = gf_poly_scale(B, lam, gf)
    deg_diff_bound = 2 * b + m + r0 - 2

    codes = list(range(q ** m))
    if rev:
        codes.reverse()

    seen: dict[tuple[int, ...], int] = {}
    max_deg_diff = -1
    for code in codes:
        x = gf_poly_from_code(code, m, gf)
        C = gf_poly_add(C0, gf_poly_mul(lam_B, x, gf), gf)
        K0 = compute_K0(C)
        # 1. Congruence mod B^2
        assert gf_poly_mod(K0, B2, gf) == xi
        # 2. Degree bound on K0 - K0_base
        diff = gf_poly_sub(K0, K0_base, gf)
        if diff:
            d_diff = len(diff) - 1
            assert d_diff <= deg_diff_bound
            if d_diff > max_deg_diff:
                max_deg_diff = d_diff
        # 3. Exact semilinear Cartier vanishing: Car(R0^(k-1) K0 B^(p-2)) == 0
        car_val = gf_cartier_poly(
            gf_poly_mul(gf_poly_mul(R0k1, K0, gf), Bpm2, gf), gf
        )
        assert car_val == [], f"Nonzero Cartier value {car_val}"
        key = tuple(K0)
        seen[key] = seen.get(key, 0) + 1

    fibers = sorted(set(seen.values()))
    c0_pred = (m - (p - k) * r0 + p - 1) // p
    expected_fiber = q ** c0_pred
    assert fibers == [expected_fiber], f"Unexpected fibers {fibers} != [{expected_fiber}]"

    # Exact dimension of affine target space:
    # {Z : deg Z <= m + r0 - 2, Car(R0^(k-1) Z) = 0}
    # Note: Car(F) = 0 iff sigma(Car(F)) = 0, which is strictly F_q-linear!
    deg_Z = m + r0 - 2
    dim_Z_space = deg_Z + 1
    out_len = ((k - 1) * r0 + deg_Z) // p + 1
    M_car = [[0] * dim_Z_space for _ in range(out_len)]
    for j in range(dim_Z_space):
        ej = [0] * j + [1]
        prod = gf_poly_mul(R0k1, ej, gf)
        # F_q-linear map sigma(Car(prod)) takes coefficients at p*t + p - 1
        t = 0
        idx = p - 1
        while idx < len(prod):
            M_car[t][j] = prod[idx]
            t += 1
            idx += p
    rk_car = gf_mat_rank(M_car, dim_Z_space, gf)
    null_dim = dim_Z_space - rk_car
    target_size = q ** null_dim
    exact_surjection = len(seen) == target_size
    assert exact_surjection, f"Not surjective: {len(seen)} != {target_size}"
    assert len(seen) * expected_fiber == q ** m

    return {
        "label": label,
        "p": p,
        "q": q,
        "b": b,
        "m": m,
        "r0": r0,
        "k": k,
        "mode": mode,
        "n": n,
        "V_m_size": q ** m,
        "distinct_K0": len(seen),
        "c0_pred": c0_pred,
        "fiber_sizes": fibers,
        "expected_fiber": expected_fiber,
        "max_deg_diff": max_deg_diff,
        "deg_diff_bound": deg_diff_bound,
        "target_null_dim": null_dim,
        "target_size": target_size,
        "exact_surjection": exact_surjection,
    }


def run_f25_semilinear_cartier_control(gf25: FiniteField, rev: bool) -> dict[str, object]:
    """Verify semilinear inverse Frobenius in Car(R0^(k-1) U_i V_j B^(p-2)) / B over F_25."""
    p = gf25.p
    # Choose B, R0 NOT in F_5[T]: w has code 5 (0 + 1*w)
    B = [1 + 5 * 2, 5, 1]  # T^2 + w*T + (1 + 2w)
    R0 = [2 + 5 * 1, 1]    # T + (2 + w)
    assert gf_is_squarefree(B, gf25) and len(gf_poly_gcd(B, R0, gf25)) == 1
    b = len(B) - 1
    k = 3
    w_dim = 4
    z_dim = 4
    c_poly = [3 + 5 * 4, 1 + 5 * 2]  # non-F_5 coefficients

    Bp = gf_poly_deriv(B, gf25)
    Bpp = gf_poly_deriv(Bp, gf25)
    R0p = gf_poly_deriv(R0, gf25)
    inv_Bp = gf_poly_inv_mod(Bp, B, gf25)
    inv_R0 = gf_poly_inv_mod(R0, B, gf25)
    t1 = gf_poly_mod(gf_poly_mul(Bpp, inv_Bp, gf25), B, gf25)
    t2 = gf_poly_mod(
        gf_poly_mul(gf_poly_scale(R0p, (k - 1) % p, gf25), inv_R0, gf25), B, gf25
    )
    c_star = gf_poly_mod(gf_poly_sub(gf_poly_sub(t1, t2, gf25), c_poly, gf25), B, gf25)

    Ub = build_lattice_basis(B, c_poly, b + w_dim, gf25)
    Vb = build_lattice_basis(B, c_star, b + z_dim, gf25)
    assert len(Ub) == w_dim and len(Vb) == z_dim

    R0k1 = gf_poly_pow(R0, k - 1, gf25)
    Bpm2 = gf_poly_pow(B, p - 2, gf25)

    semilinear_zero_rem = 0
    naive_nonzero_rem = 0
    pairs = [(i, j) for i in range(w_dim) for j in range(z_dim)]
    for i, j in maybe_rev(pairs, rev):
        F = gf_poly_mul(gf_poly_mul(R0k1, Ub[i], gf25), Vb[j], gf25)
        FB = gf_poly_mul(F, Bpm2, gf25)
        car_true = gf_cartier_poly(FB, gf25)
        _, rem_true = gf_poly_divmod(car_true, B, gf25)
        assert rem_true == [], f"Semilinear Cartier failed divisibility by B at ({i},{j})"
        semilinear_zero_rem += 1
        car_naive = gf_cartier_naive_linear(FB, gf25)
        _, rem_naive = gf_poly_divmod(car_naive, B, gf25)
        if rem_naive:
            naive_nonzero_rem += 1

    assert naive_nonzero_rem > 0, "Expected naive linear Cartier to fail over F_25!"
    return {
        "field": "F_25 = F_5[w]/(w^2 - 2)",
        "B_codes": B,
        "R0_codes": R0,
        "total_basis_pairs": len(pairs),
        "semilinear_zero_remainder_count": semilinear_zero_rem,
        "naive_linear_failure_count": naive_nonzero_rem,
    }


def run_experiment_1(rev: bool) -> dict[str, object]:
    gf5 = FiniteField(5, 1)
    gf7 = FiniteField(7, 1)
    gf25 = FiniteField(5, 2, non_square=2)

    specs = [
        ("F5_k2_r1_m4_h1", gf5, [2, 1, 1], [1, 1], 4, 2, "h=1"),
        ("F5_k2_r1_m4_H2Tn", gf5, [2, 1, 1], [1, 1], 4, 2, "H=2T^n"),
        ("F5_k3_r2_m5_h1", gf5, [2, 0, 1], [3, 1, 1], 5, 3, "h=1"),
        ("F5_k3_r2_m5_H2Tn", gf5, [2, 0, 1], [3, 1, 1], 5, 3, "H=2T^n"),
        ("F7_k4_r1_m4_h1", gf7, [3, 1, 1], [2, 1], 4, 4, "h=1"),
        ("F7_k4_r1_m4_H2Tn", gf7, [3, 1, 1], [2, 1], 4, 4, "H=2T^n"),
        ("F7_k5_r2_m5_h1", gf7, [1, 0, 1], [1, 1, 1], 5, 5, "h=1"),
        ("F7_k5_r2_m5_H2Tn", gf7, [1, 0, 1], [1, 1, 1], 5, 5, "H=2T^n"),
        ("F25_k3_r1_m3_h1", gf25, [1 + 5 * 2, 5, 1], [2 + 5 * 1, 1], 3, 3, "h=1"),
        ("F25_k3_r1_m3_H2Tn", gf25, [1 + 5 * 2, 5, 1], [2 + 5 * 1, 1], 3, 3, "H=2T^n"),
    ]
    results = []
    for spec in maybe_rev(specs, rev):
        label, gf, B, R0, m, k, mode = spec
        assert gf_is_squarefree(B, gf) and gf_is_squarefree(R0, gf)
        assert len(gf_poly_gcd(B, R0, gf)) == 1
        results.append(run_single_bijection_case(label, gf, B, R0, m, k, mode, rev))
    results.sort(key=lambda d: str(d["label"]))

    f25_ctrl = run_f25_semilinear_cartier_control(gf25, rev)
    return {
        "cases": results,
        "f25_semilinear_control": f25_ctrl,
        "all_exact_surjections": all(bool(r["exact_surjection"]) for r in results),
    }


# ---------------------------------------------------------------------------
# Experiment 2: Exact Pellet Formula & Shift Invariance Check
# ---------------------------------------------------------------------------


def run_single_pellet_case(
    label: str,
    gf: FiniteField,
    E: list[int],
    D: list[int],
    R0: list[int],
    m: int,
    k: int,
    mode: str,
    rev: bool,
) -> dict[str, object]:
    p = gf.p
    q = gf.q
    B = gf_poly_mul(E, D, gf)
    BR0 = gf_poly_mul(B, R0, gf)
    b = len(B) - 1
    r0 = len(R0) - 1
    n = b + m
    assert gf_is_squarefree(BR0, gf)
    c0 = (m - (p - k) * r0 + p - 1) // p
    assert c0 >= 1

    # Construct base C of degree n = b + m coprime to B*R0:
    # Pick A0 = B * Q0 monic deg n, then C = A0 + 1 (h=1, lam=+1) or C = 2T^n - A0 (H=2T^n, lam=-1)
    # Adjust Q0 deterministically so gcd(BR0, C) == 1 and K0 != 0.
    lam = 1 if mode == "h=1" else gf.neg_tbl[1]
    C_base = None
    for shift_c in range(q ** 3):
        Q0 = [0] * m + [1]
        tmp_s = shift_c
        for pos in range(min(3, m)):
            Q0[pos] = tmp_s % q
            tmp_s //= q
        A0 = gf_poly_mul(B, Q0, gf)
        if mode == "h=1":
            cand = gf_poly_add(A0, [1], gf)
        else:
            two_Tn = [0] * n + [2 % p]
            cand = gf_poly_sub(two_Tn, A0, gf)
        if (
            len(cand) == n + 1
            and cand[-1] == 1
            and len(gf_poly_gcd(BR0, cand, gf)) == 1
            and not gf_is_squarefree(cand, gf)
        ):
            C_base = cand
            break
    assert C_base is not None

    R0p = gf_poly_deriv(R0, gf)
    K0 = gf_poly_add(
        gf_poly_mul(R0, gf_wronskian(B, C_base, gf), gf),
        gf_poly_scale(gf_poly_mul(B, gf_poly_mul(C_base, R0p, gf), gf), k % p, gf),
        gf,
    )
    assert K0, "K0 must be nonzero"
    lc_K0 = K0[-1]
    K0_monic = gf_poly_scale(K0, gf.inv_tbl[lc_K0], gf)
    K0_factors = fp_factor_monic(K0_monic, gf)

    res_base = gf_poly_resultant(BR0, C_base, gf)
    assert res_base != 0

    # Explicit theoretical Pellet constant kappa in {-1, +1} independent of z:
    # mu(C_z) = (-1)^n * chi_2((-1)^(n(n-1)/2 + n(b + r0 + deg K0))) * chi_2(Res(BR0, C)) * chi_2(lc(K0))^n * prod chi_pi(C_z)^v_pi
    sign_n = -1 if (n & 1) else 1
    neg1_exp = (n * (n - 1)) // 2 + n * (b + r0 + len(K0) - 1)
    chi_neg1 = gf.quad_char(gf.neg_tbl[1]) if (neg1_exp & 1) else 1
    chi_res = gf.quad_char(res_base)
    chi_lc = gf.quad_char(lc_K0) if (n & 1) else 1
    kappa = sign_n * chi_neg1 * chi_res * chi_lc

    shift_pref = gf_poly_scale(
        gf_poly_mul(B, gf_poly_pow(R0, p - k, gf), gf), lam, gf
    )

    z_codes = list(range(q ** c0))
    if rev:
        z_codes.reverse()

    errors = 0
    res_constant = True
    k0_cong_ok = True
    mu_counts = {-1: 0, 0: 0, 1: 0}

    for zc in z_codes:
        z_poly = gf_poly_from_code(zc, c0, gf)
        zp = gf_poly_pow(z_poly, p, gf)
        C_z = gf_poly_add(C_base, gf_poly_mul(shift_pref, zp, gf), gf)
        assert len(C_z) == n + 1 and C_z[-1] == 1

        # 1. Res(E*D*R0, C_z) is CONSTANT in z
        if gf_poly_resultant(BR0, C_z, gf) != res_base:
            res_constant = False

        # 2. K0 == E*D*R0*C_z' mod C_z
        lhs_mod = gf_poly_mod(K0, C_z, gf)
        rhs_mod = gf_poly_mod(
            gf_poly_mul(BR0, gf_poly_deriv(C_z, gf), gf), C_z, gf
        )
        if lhs_mod != rhs_mod:
            k0_cong_ok = False

        # 3. Direct mu(C_z) vs Pellet quadratic-character product
        mu_direct = fp_poly_mobius_direct(C_z, gf)
        prod_chi = 1
        for pi, mult in K0_factors:
            chi_v = fp_quad_char_mod_irred(C_z, pi, gf)
            prod_chi *= pow(chi_v, mult)
        mu_pellet = kappa * prod_chi
        if mu_direct != mu_pellet:
            errors += 1
        mu_counts[mu_direct] += 1

    assert res_constant, f"Resultant varied in {label}"
    assert k0_cong_ok, f"K0 congruence failed in {label}"
    assert errors == 0, f"Pellet mismatch ({errors} errors) in {label}"
    assert mu_counts[0] > 0 and (mu_counts[1] + mu_counts[-1]) > 0, (
        f"Expected both squarefree and non-squarefree C_z in {label}: {mu_counts}"
    )

    return {
        "label": label,
        "p": p,
        "k": k,
        "mode": mode,
        "b": b,
        "r0": r0,
        "m": m,
        "n": n,
        "c0": c0,
        "z_count": q ** c0,
        "res_BR0_Cz_const": res_base,
        "res_constant": res_constant,
        "k0_congruence_ok": k0_cong_ok,
        "kappa": kappa,
        "K0_deg": len(K0) - 1,
        "K0_num_distinct_primes": len(K0_factors),
        "mu_counts": {"-1": mu_counts[-1], "0": mu_counts[0], "+1": mu_counts[1]},
        "pellet_errors": errors,
    }


def run_experiment_2(rev: bool) -> dict[str, object]:
    gf5 = FiniteField(5, 1)
    gf7 = FiniteField(7, 1)
    specs = [
        ("F5_k2_h1", gf5, [1, 1], [2, 1], [3, 1], 9, 2, "h=1"),
        ("F5_k2_H2Tn", gf5, [1, 1], [2, 1], [3, 1], 9, 2, "H=2T^n"),
        ("F5_k3_r1_h1", gf5, [1, 1], [2, 1], [3, 1], 8, 3, "h=1"),
        ("F5_k3_r1_H2Tn", gf5, [1, 1], [2, 1], [3, 1], 8, 3, "H=2T^n"),
        ("F5_k3_r2_h1", gf5, [1, 1], [2, 1], [2, 0, 1], 10, 3, "h=1"),
        ("F5_k3_r2_H2Tn", gf5, [1, 1], [2, 1], [2, 0, 1], 10, 3, "H=2T^n"),
        ("F7_k4_h1", gf7, [1, 1], [2, 1], [3, 1], 11, 4, "h=1"),
        ("F7_k4_H2Tn", gf7, [1, 1], [2, 1], [3, 1], 11, 4, "H=2T^n"),
        ("F7_k5_r2_h1", gf7, [1, 1], [2, 1], [1, 0, 1], 12, 5, "h=1"),
        ("F7_k5_r2_H2Tn", gf7, [1, 1], [2, 1], [1, 0, 1], 12, 5, "H=2T^n"),
    ]
    results = [
        run_single_pellet_case(*spec, rev=rev) for spec in maybe_rev(specs, rev)
    ]
    results.sort(key=lambda d: str(d["label"]))
    total_z = sum(int(r["z_count"]) for r in results)
    total_errors = sum(int(r["pellet_errors"]) for r in results)
    return {
        "cases": results,
        "total_z_checked": total_z,
        "total_pellet_errors": total_errors,
    }


# ---------------------------------------------------------------------------
# Experiment 3: Decisive Step-5 Scaling, Off-Diagonal Covariance & Character Spectrum
# ---------------------------------------------------------------------------


def build_irred_tables_f5(max_deg: int, gf5: FiniteField) -> dict[int, list[list[int]]]:
    """Precompute all monic irreducibles of degree 1..max_deg over F_5."""
    tables: dict[int, list[list[int]]] = {}
    for d in range(1, max_deg + 1):
        irreds: list[list[int]] = []
        for code in range(5 ** d):
            f = gf_monic_from_code(code, d, gf5)
            # Check no divisor of deg <= d // 2
            is_irr = True
            for sd in range(1, d // 2 + 1):
                for pr in tables[sd]:
                    if not gf_poly_mod(f, pr, gf5):
                        is_irr = False
                        break
                if not is_irr:
                    break
            if is_irr:
                irreds.append(f)
        tables[d] = irreds
    return tables


def fp5_poly_mod_monic(a: list[int], m: list[int]) -> list[int]:
    """Fast remainder of a mod monic m over F_5."""
    r = list(a)
    dm = len(m) - 1
    while len(r) > dm:
        coef = r.pop()
        if coef:
            shift = len(r) - dm
            for i in range(dm):
                mi = m[i]
                if mi:
                    r[shift + i] = (r[shift + i] - coef * mi) % 5
    while r and r[-1] == 0:
        r.pop()
    return r


def fp5_pow5_mod_monic(a: list[int], m: list[int]) -> list[int]:
    """Compute a^5 mod monic m over F_5 via Frobenius (sum a_i T^i)^5 = sum a_i T^{5i}."""
    if not a:
        return []
    out = [0] * (5 * (len(a) - 1) + 1)
    for i, ai in enumerate(a):
        if ai:
            out[5 * i] = ai
    return fp5_poly_mod_monic(out, m)


def fp5_gcd_monic(a: list[int], b: list[int]) -> list[int]:
    a = list(a)
    b = list(b)
    while a and a[-1] == 0:
        a.pop()
    while b and b[-1] == 0:
        b.pop()
    inv5 = (0, 1, 3, 2, 4)
    while b:
        db = len(b) - 1
        inv_lb = inv5[b[-1]]
        while len(a) > db:
            top = a.pop()
            if top:
                coef = (top * inv_lb) % 5
                shift = len(a) - db
                for i in range(db):
                    bi = b[i]
                    if bi:
                        a[shift + i] = (a[shift + i] - coef * bi) % 5
        while a and a[-1] == 0:
            a.pop()
        a, b = b, a
    if a and a[-1] != 1:
        iv = inv5[a[-1]]
        a = [(x * iv) % 5 for x in a]
    return a


def fp5_div_exact_monic(a: list[int], b: list[int]) -> list[int]:
    """Exact quotient a // b where b is monic over F_5."""
    r = list(a)
    while r and r[-1] == 0:
        r.pop()
    db = len(b) - 1
    q = [0] * (len(r) - db)
    while len(r) > db:
        coef = r.pop()
        if coef:
            shift = len(r) - db
            q[shift] = coef
            for i in range(db):
                bi = b[i]
                if bi:
                    r[shift + i] = (r[shift + i] - coef * bi) % 5
    while q and q[-1] == 0:
        q.pop()
    return q


def is_smooth_f5_no_linear(rem: list[int], d_s: int) -> bool:
    """Exact d_s-smoothness (d_s in {2, 3}) for monic rem over F_5 with NO linear factors."""
    deg = len(rem) - 1
    if deg <= 2:
        return True
    if deg == 3:
        return d_s >= 3
    if d_s == 2 and deg == 5:
        return False

    # Make monic
    inv5 = (0, 1, 3, 2, 4)
    if rem[-1] != 1:
        iv = inv5[rem[-1]]
        rem = [(x * iv) % 5 for x in rem]

    # Derivative for squarefree reduction
    fp = [(i * rem[i]) % 5 for i in range(1, len(rem))]
    while fp and fp[-1] == 0:
        fp.pop()
    if not fp:
        # Pure 5th power: take exact 5th root
        root = [rem[i] for i in range(0, len(rem), 5)]
        return is_smooth_f5_no_linear(root, d_s)

    g = fp5_gcd_monic(rem, fp)
    if len(g) > 1:
        sqf = fp5_div_exact_monic(rem, g)
        return is_smooth_f5_no_linear(sqf, d_s) and is_smooth_f5_no_linear(g, d_s)

    # Now rem is monic, squarefree, deg >= 4, and has NO linear factors!
    # Compute T^5 mod rem, then T^25 = (T^5)^5 mod rem (using Frobenius: zero poly muls!)
    x5 = fp5_pow5_mod_monic([0, 1], rem)
    x25 = fp5_pow5_mod_monic(x5, rem)
    if x25 == [0, 1]:
        return True
    if d_s == 2:
        return False

    # d_s == 3: strip all deg-2 factors via gcd(rem, x25 - T)
    diff2 = list(x25)
    if len(diff2) < 2:
        diff2 += [0] * (2 - len(diff2))
    diff2[1] = (diff2[1] - 1) % 5
    while diff2 and diff2[-1] == 0:
        diff2.pop()
    g2 = fp5_gcd_monic(rem, diff2)
    if len(g2) > 1:
        rem = fp5_div_exact_monic(rem, g2)
    deg = len(rem) - 1
    if deg <= 3:
        return True
    if deg in (4, 5):
        return False
    # Remaining deg >= 6, squarefree, no deg-1 or deg-2 factors: smooth iff T^125 == T mod rem
    x25_r = fp5_poly_mod_monic(x25, rem)
    x125 = fp5_pow5_mod_monic(x25_r, rem)
    return x125 == [0, 1]


def is_smooth_f5_fast(
    f: list[int],
    d_s: int,
    deg2_irreds: list[list[int]],
    deg3_irreds: list[list[int]],
) -> bool:
    """Ultra-fast exact d_s-smoothness test over F_5 (d_s in {2, 3}) using Frobenius DDF."""
    if not f:
        return False
    rem = list(f)
    while rem and rem[-1] == 0:
        rem.pop()
    if len(rem) <= 2:
        return True
    # Strip T factors (root 0) with zero division
    if rem[0] == 0:
        nz = 1
        while nz < len(rem) and rem[nz] == 0:
            nz += 1
        rem = rem[nz:]
        if len(rem) <= 2:
            return True
    # Strip linear factors (T - a) for a in 1..4 via zero-allocation Horner test first
    for a in (1, 2, 3, 4):
        while len(rem) > 1:
            acc = rem[-1]
            for i in range(len(rem) - 2, -1, -1):
                acc = (acc * a + rem[i]) % 5
            if acc != 0:
                break
            deg = len(rem) - 1
            q = [0] * deg
            c = rem[deg]
            q[deg - 1] = c
            for i in range(deg - 1, 0, -1):
                c = (c * a + rem[i]) % 5
                q[i - 1] = c
            rem = q
        if len(rem) <= 2:
            return True
    return is_smooth_f5_no_linear(rem, d_s)


def divisors_sorted(n: int) -> list[int]:
    divs: list[int] = []
    d = 1
    while d * d <= n:
        if n % d == 0:
            divs.append(d)
            if d * d != n:
                divs.append(n // d)
        d += 1
    divs.sort()
    return divs


def mobius_int(n: int) -> int:
    if n == 1:
        return 1
    cnt = 0
    d = 2
    tmp = n
    while d * d <= tmp:
        if tmp % d == 0:
            cnt += 1
            tmp //= d
            if tmp % d == 0:
                return 0
        d += 1
    if tmp > 1:
        cnt += 1
    return -1 if (cnt & 1) else 1


def euler_phi(n: int) -> int:
    res = n
    tmp = n
    d = 2
    while d * d <= tmp:
        if tmp % d == 0:
            while tmp % d == 0:
                tmp //= d
            res -= res // d
        d += 1
    if tmp > 1:
        res -= res // tmp
    return res


def find_primitive_root_mod_irred(E: list[int], gf: FiniteField) -> list[list[int]]:
    """Return ordered list [1, g, g^2, ..., g^(N-1)] of all units in (F_q[T]/E)^*."""
    b = len(E) - 1
    N = gf.q ** b - 1
    # Prime factors of N
    primes: list[int] = []
    tmp = N
    d = 2
    while d * d <= tmp:
        if tmp % d == 0:
            primes.append(d)
            while tmp % d == 0:
                tmp //= d
        d += 1
    if tmp > 1:
        primes.append(tmp)

    for code in range(1, gf.q ** b):
        cand = gf_poly_from_code(code, b, gf)
        if not cand:
            continue
        ok = True
        for pr in primes:
            if gf_poly_pow_mod(cand, N // pr, E, gf) == [1]:
                ok = False
                break
        if ok:
            powers = [[1]]
            cur = [1]
            for _ in range(N - 1):
                cur = gf_poly_mod(gf_poly_mul(cur, cand, gf), E, gf)
                powers.append(cur)
            assert len({tuple(u) for u in powers}) == N
            return powers
    raise AssertionError("No primitive root found")


def exact_order_energy_spectrum(vals: list[Fraction]) -> dict[int, Fraction]:
    """Exact Parseval energy W_d = sum_{ord(chi) = d} |f_hat(chi)|^2 for all d | N via Mobius inversion."""
    N = len(vals)
    divs = divisors_sorted(N)
    # E_div[m] = (1/N) sum_{j=0}^{N-1} (avg over coset j mod m)^2 = (1/m) sum_{r=0}^{m-1} ((m/N) sum_{j=r mod m} vals[j])^2
    E_div: dict[int, Fraction] = {}
    for m in divs:
        coset_size = N // m
        sq_sum = Fraction(0)
        for r in range(m):
            s = sum((vals[j] for j in range(r, N, m)), Fraction(0))
            avg_r = Fraction(s, coset_size)
            sq_sum += avg_r * avg_r
        E_div[m] = Fraction(sq_sum, m)

    W: dict[int, Fraction] = {}
    for d in divs:
        total = Fraction(0)
        for m in divs:
            if d % m == 0:
                mu_val = mobius_int(d // m)
                if mu_val != 0:
                    total += mu_val * E_div[m]
        W[d] = total
    return W


def run_step5_case(
    gf5: FiniteField,
    E: list[int],
    r0: int,
    m: int,
    k: int,
    d_s: int,
    deg2_irreds: list[list[int]],
    deg3_irreds: list[list[int]],
    units_ordered: list[list[int]],
    rev: bool,
    irred_only: bool = False,
    irred_pool: list[list[int]] | None = None,
) -> dict[str, object]:
    b = len(E) - 1
    N_U = len(units_ordered)
    unit_to_idx = {tuple(u): idx for idx, u in enumerate(units_ordered)}

    # Collect monic squarefree (or monic irreducible) R0 of degree r0 coprime to E
    R0_list: list[list[int]] = []
    if irred_only:
        assert irred_pool is not None
        for R0 in irred_pool:
            if len(gf_poly_gcd(R0, E, gf5)) == 1:
                R0_list.append(R0)
    else:
        for code in range(5 ** r0):
            R0 = gf_monic_from_code(code, r0, gf5)
            if gf_is_squarefree(R0, gf5) and len(gf_poly_gcd(R0, E, gf5)) == 1:
                R0_list.append(R0)
    M = len(R0_list)
    assert M >= 2

    # Precompute E^2, x in V_m, x', T^{b+m} - (T^{b+m} mod E)
    E2 = gf_poly_mul(E, E, gf5)
    Tm = [0] * (b + m) + [1]
    Tm_mod_E = gf_poly_mod(Tm, E, gf5)
    C_anchor = gf_poly_sub(Tm, Tm_mod_E, gf5)
    # Precompute W(E, C_anchor) and W(E, zeta) for each unit zeta
    W_E_anchor = gf_wronskian(E, C_anchor, gf5)
    W_E_units = [gf_wronskian(E, zeta, gf5) for zeta in units_ordered]
    E_C_units = [gf_poly_mul(E, gf_poly_add(C_anchor, zeta, gf5), gf5) for zeta in units_ordered]

    x_polys = [gf_poly_from_code(code, m, gf5) for code in range(5 ** m)]
    xp_polys = [gf_poly_deriv(x, gf5) for x in x_polys]
    Vm_size = 5 ** m
    k_elem = k % 5

    # Compute exact integer smooth counts counts_mat[ri][ui] in 0..Vm_size
    counts_mat = [[0] * N_U for _ in range(M)]
    r_indices = list(range(M))
    u_indices = list(range(N_U))
    for ri in maybe_rev(r_indices, rev):
        R0 = R0_list[ri]
        R0p = gf_poly_deriv(R0, gf5)
        kR0p = gf_poly_scale(R0p, k_elem, gf5)

        # Build shift multiset S(x) = E^2 * (R0 * x' + k * R0' * x) ONCE per R0!
        shift_counts: Counter[tuple[int, ...]] = Counter()
        for xi in maybe_rev(list(range(Vm_size)), rev):
            t1 = gf_poly_mul(R0, xp_polys[xi], gf5)
            t2 = gf_poly_mul(kR0p, x_polys[xi], gf5)
            S_x = gf_poly_mul(E2, gf_poly_add(t1, t2, gf5), gf5)
            shift_counts[tuple(S_x)] += 1
        shift_items = sorted(shift_counts.items())

        R0_W_anchor = gf_poly_mul(R0, W_E_anchor, gf5)

        for ui in maybe_rev(u_indices, rev):
            K0_base = gf_poly_add(
                gf_poly_add(R0_W_anchor, gf_poly_mul(R0, W_E_units[ui], gf5), gf5),
                gf_poly_mul(E_C_units[ui], kR0p, gf5),
                gf5,
            )
            cnt = 0
            # Fast inline addition mod 5
            lb = len(K0_base)
            for s_tup, mult in shift_items:
                ls = len(s_tup)
                if lb >= ls:
                    K0 = list(K0_base)
                    for idx in range(ls):
                        K0[idx] = (K0[idx] + s_tup[idx]) % 5
                else:
                    K0 = list(s_tup)
                    for idx in range(lb):
                        K0[idx] = (K0[idx] + K0_base[idx]) % 5
                if is_smooth_f5_fast(K0, d_s, deg2_irreds, deg3_irreds):
                    cnt += mult
            counts_mat[ri][ui] = cnt

    # Convert to exact Fractions
    p_mat = [
        [Fraction(counts_mat[ri][ui], Vm_size) for ui in range(N_U)]
        for ri in range(M)
    ]

    # (a) Mean smoothness density mu
    mu_by_R0 = [
        Fraction(sum(p_mat[ri], Fraction(0)), N_U) for ri in range(M)
    ]
    mu_all = Fraction(sum(mu_by_R0, Fraction(0)), M)

    # (b) Average single-R0 variance
    single_vars: list[Fraction] = []
    single_max_devs: list[Fraction] = []
    for ri in range(M):
        m_r = mu_by_R0[ri]
        diffs = [p_mat[ri][ui] - m_r for ui in range(N_U)]
        single_vars.append(Fraction(sum((d * d for d in diffs), Fraction(0)), N_U))
        single_max_devs.append(max(abs(d) for d in diffs))
    avg_single_var = Fraction(sum(single_vars, Fraction(0)), M)
    avg_single_max_dev = Fraction(sum(single_max_devs, Fraction(0)), M)

    # (c) R0-averaged profile and variance
    p_avg = [
        Fraction(sum((p_mat[ri][ui] for ri in range(M)), Fraction(0)), M)
        for ui in range(N_U)
    ]
    mu_avg = Fraction(sum(p_avg, Fraction(0)), N_U)
    assert mu_avg == mu_all
    avg_diffs = [v - mu_avg for v in p_avg]
    var_avg = Fraction(sum((d * d for d in avg_diffs), Fraction(0)), N_U)

    # (d) Exact Off-Diagonal Covariance (computed directly from pairs R0 != R0' AND verified!)
    centered = [
        [p_mat[ri][ui] - mu_by_R0[ri] for ui in range(N_U)] for ri in range(M)
    ]
    # Direct exact identity: sum_{ri != rj} <c_ri, c_rj> = ||sum c_ri||^2 - sum ||c_ri||^2
    # Also verify directly by double loop when M <= 30 (and exact algebraic sum always!)
    if M <= 30:
        cov_sum = Fraction(0)
        for ri in maybe_rev(list(range(M)), rev):
            ci = centered[ri]
            for rj in maybe_rev(list(range(M)), rev):
                if ri == rj:
                    continue
                cj = centered[rj]
                cov_sum += Fraction(
                    sum((ci[ui] * cj[ui] for ui in range(N_U)), Fraction(0)), N_U
                )
        off_diag_cov = Fraction(cov_sum, M * (M - 1))
    else:
        off_diag_cov = Fraction(M * var_avg - avg_single_var, M - 1)

    # Verify exact variance-covariance decomposition identity
    assert var_avg == Fraction(avg_single_var, M) + Fraction(M - 1, M) * off_diag_cov

    off_diag_ratio = (
        Fraction(off_diag_cov, avg_single_var) if avg_single_var != 0 else Fraction(0)
    )
    perfect_cancel_ratio = Fraction(-1, M - 1)
    reduction_factor = (
        Fraction(avg_single_var, var_avg) if var_avg != 0 else Fraction(0)
    )

    # (e) Exact multiplicative-character spectrum (order-d energy breakdown)
    W_avg = exact_order_energy_spectrum(p_avg)
    W_single_sum: dict[int, Fraction] = {d: Fraction(0) for d in W_avg}
    for ri in range(M):
        W_ri = exact_order_energy_spectrum(p_mat[ri])
        for d, val in W_ri.items():
            W_single_sum[d] += val
    W_single = {d: Fraction(v, M) for d, v in W_single_sum.items()}

    # Assert exact Parseval identities!
    assert sum((v for d, v in W_avg.items() if d > 1), Fraction(0)) == var_avg
    assert sum((v for d, v in W_single.items() if d > 1), Fraction(0)) == avg_single_var

    # Also compute exact character-sum attenuation of R0 mod E itself:
    # Let h(u) = (N_U / M) * #{R0 in R0_list : R0 = u mod E}; then h_hat(chi) = (1/M) sum_{R0} chi(R0)!
    r0_hist = [Fraction(0)] * N_U
    for R0 in R0_list:
        rem_u = gf_poly_mod(R0, E, gf5)
        r0_hist[unit_to_idx[tuple(rem_u)]] += Fraction(N_U, M)
    W_R0_charsum = exact_order_energy_spectrum(r0_hist)

    spectrum_by_order: dict[str, dict[str, object]] = {}
    for d in sorted(W_avg):
        if d == 1:
            continue
        phi_d = euler_phi(d)
        avg_char_sq = Fraction(W_R0_charsum[d], phi_d)
        ratio_d = (
            Fraction(W_avg[d], W_single[d]) if W_single[d] != 0 else Fraction(0)
        )
        spectrum_by_order[str(d)] = {
            "num_chars": phi_d,
            "W_single": frac_obj(W_single[d], 8),
            "W_avg": frac_obj(W_avg[d], 8),
            "W_avg_over_W_single": frac_obj(ratio_d, 6),
            "R0_charsum_avg_sq": frac_obj(avg_char_sq, 6),
        }

    max_dev = max(abs(d) for d in avg_diffs)
    max_dev_rel = Fraction(max_dev, mu_all) if mu_all != 0 else Fraction(0)

    return {
        "deg_E": b,
        "num_units": N_U,
        "r0": r0,
        "r0_family": "irreducible" if irred_only else "squarefree",
        "num_R0": M,
        "m": m,
        "k": k,
        "d_s": d_s,
        "mean_density": frac_obj(mu_all, 8),
        "avg_single_R0_var": frac_obj(avg_single_var, 8),
        "R0_avg_var": frac_obj(var_avg, 8),
        "variance_reduction": frac_obj(reduction_factor, 4),
        "off_diag_cov": frac_obj(off_diag_cov, 8),
        "off_diag_over_diag": frac_obj(off_diag_ratio, 6),
        "perfect_cancel_benchmark": frac_obj(perfect_cancel_ratio, 6),
        "min_avg_p": frac_obj(min(p_avg), 6),
        "max_avg_p": frac_obj(max(p_avg), 6),
        "max_dev": frac_obj(max_dev, 6),
        "max_dev_over_mean": frac_obj(max_dev_rel, 6),
        "avg_single_max_dev": frac_obj(avg_single_max_dev, 6),
        "spectrum_by_order": spectrum_by_order,
    }


def run_experiment_3(rev: bool) -> dict[str, object]:
    gf5 = FiniteField(5, 1)
    irreds = build_irred_tables_f5(3, gf5)
    deg2_irreds = irreds[2]
    deg3_irreds = irreds[3]

    # Self-certify fast Frobenius-DDF smoothness checker against exact factorization
    rng_chk = random.Random(20261217)
    chk_polys = [
        [rng_chk.randrange(5) for _ in range(rng_chk.randint(1, 10))]
        + [rng_chk.randint(1, 4)]
        for _ in range(120)
    ]
    for f_chk in maybe_rev(chk_polys, rev):
        mon = gf_poly_scale(f_chk, gf5.inv_tbl[f_chk[-1]], gf5)
        facs = fp_factor_monic(mon, gf5)
        max_d = max((len(pr) - 1 for pr, _ in facs), default=0)
        assert is_smooth_f5_fast(f_chk, 2, deg2_irreds, deg3_irreds) == (max_d <= 2)
        assert is_smooth_f5_fast(f_chk, 3, deg2_irreds, deg3_irreds) == (max_d <= 3)

    # E2 = T^2 + 2 (irreducible over F_5, 24 units)
    E2 = [2, 0, 1]
    # E3 = T^3 + T + 1 (irreducible over F_5, 124 units)
    E3 = [1, 1, 0, 1]
    assert E2 in deg2_irreds and E3 in deg3_irreds
    units_E2 = find_primitive_root_mod_irred(E2, gf5)
    units_E3 = find_primitive_root_mod_irred(E3, gf5)

    specs = [
        # deg E = 2 (24 units): r0 = 1, 2, 3 at m = 3, d_s = 2 (all squarefree); plus m = 4, r0 = 2, d_s = 3
        (E2, units_E2, 1, 3, 1, 2, False, None),
        (E2, units_E2, 1, 3, 2, 2, False, None),
        (E2, units_E2, 1, 3, 3, 2, False, None),
        (E2, units_E2, 2, 3, 1, 2, False, None),
        (E2, units_E2, 2, 3, 2, 2, False, None),
        (E2, units_E2, 2, 3, 3, 2, False, None),
        (E2, units_E2, 3, 3, 1, 2, False, None),
        (E2, units_E2, 3, 3, 2, 2, False, None),
        (E2, units_E2, 3, 3, 3, 2, False, None),
        (E2, units_E2, 2, 4, 1, 3, False, None),
        (E2, units_E2, 2, 4, 2, 3, False, None),
        (E2, units_E2, 2, 4, 3, 3, False, None),
        # deg E = 3 (124 units): r0 = 1, 2 (all squarefree) and r0 = 3 (all 39 monic irreducibles)
        (E3, units_E3, 1, 3, 1, 2, False, None),
        (E3, units_E3, 1, 3, 2, 2, False, None),
        (E3, units_E3, 1, 3, 3, 2, False, None),
        (E3, units_E3, 2, 3, 1, 2, False, None),
        (E3, units_E3, 2, 3, 2, 2, False, None),
        (E3, units_E3, 2, 3, 3, 2, False, None),
        (E3, units_E3, 3, 3, 1, 2, True, deg3_irreds),
        (E3, units_E3, 3, 3, 2, 2, True, deg3_irreds),
        (E3, units_E3, 3, 3, 3, 2, True, deg3_irreds),
    ]

    results = []
    for E, units_ord, r0, m, k, d_s, irred_only, pool in maybe_rev(specs, rev):
        results.append(
            run_step5_case(
                gf5,
                E,
                r0,
                m,
                k,
                d_s,
                deg2_irreds,
                deg3_irreds,
                units_ord,
                rev,
                irred_only=irred_only,
                irred_pool=pool,
            )
        )
    results.sort(
        key=lambda d: (
            int(d["deg_E"]),
            int(d["m"]),
            int(d["r0"]),
            int(d["d_s"]),
            int(d["k"]),
        )
    )
    return {
        "smooth_checker_self_audit_passed": True,
        "smooth_checker_crosscheck_count": len(chk_polys) * 2,
        "cases": results,
        "all_parseval_and_cov_identities_verified": True,
    }


# ---------------------------------------------------------------------------
# Experiment 4: Exact 2nd-Moment Identity, SNF Rank Law, & Surjectivity Rate
# ---------------------------------------------------------------------------


def build_cartier_tensor(
    gf: FiniteField,
    B: list[int],
    R0: list[int],
    w: int,
    z: int,
    k: int,
    c_poly: list[int],
) -> tuple[int, list[list[list[int]]]]:
    p = gf.p
    b = len(B) - 1
    Bp = gf_poly_deriv(B, gf)
    Bpp = gf_poly_deriv(Bp, gf)
    R0p = gf_poly_deriv(R0, gf)
    inv_Bp = gf_poly_inv_mod(Bp, B, gf)
    inv_R0 = gf_poly_inv_mod(R0, B, gf)
    t1 = gf_poly_mod(gf_poly_mul(Bpp, inv_Bp, gf), B, gf)
    t2 = gf_poly_mod(
        gf_poly_mul(gf_poly_scale(R0p, (k - 1) % p, gf), inv_R0, gf), B, gf
    )
    c_star = gf_poly_mod(gf_poly_sub(gf_poly_sub(t1, t2, gf), c_poly, gf), B, gf)

    Ub = build_lattice_basis(B, c_poly, b + w, gf)
    Vb = build_lattice_basis(B, c_star, b + z, gf)
    assert len(Ub) == w and len(Vb) == z

    R0k1 = gf_poly_pow(R0, k - 1, gf)
    Bpm2 = gf_poly_pow(B, p - 2, gf)
    C_mat: list[list[list[int]]] = [[[] for _ in range(z)] for _ in range(w)]
    a_star = 0
    for i in range(w):
        RUi = gf_poly_mul(R0k1, Ub[i], gf)
        for j in range(z):
            car = gf_cartier_poly(
                gf_poly_mul(gf_poly_mul(RUi, Vb[j], gf), Bpm2, gf), gf
            )
            qp, rem = gf_poly_divmod(car, B, gf)
            assert rem == [], f"Nonzero residue at ({i},{j})"
            C_mat[i][j] = qp
            if len(qp) > a_star:
                a_star = len(qp)
    return a_star, C_mat


def verify_2nd_moment_identity_case(
    label: str,
    gf: FiniteField,
    B: list[int],
    R0: list[int],
    w: int,
    z: int,
    k: int,
    c_poly: list[int],
    rev: bool,
) -> dict[str, object]:
    p = gf.p
    a_star, C_mat = build_cartier_tensor(gf, B, R0, w, z, k, c_poly)

    # Precompute slices H_t (w x z matrix for T^t coefficient)
    H_slices = [
        [[C_mat[i][j][t] if t < len(C_mat[i][j]) else 0 for j in range(z)] for i in range(w)]
        for t in range(a_star)
    ]

    # Precompute all H_{alpha M} for alpha in V_{a*} (size p^{a*})
    n_alpha = p ** a_star
    H_by_alpha: list[list[list[int]]] = []
    for code in range(n_alpha):
        alpha = []
        tmp = code
        for _ in range(a_star):
            alpha.append(tmp % p)
            tmp //= p
        mat = [[0] * z for _ in range(w)]
        for t in range(a_star):
            at = alpha[t]
            if at:
                Ht = H_slices[t]
                for i in range(w):
                    row_m = mat[i]
                    row_h = Ht[i]
                    for j in range(z):
                        row_m[j] = (row_m[j] + at * row_h[j]) % p
        H_by_alpha.append(mat)

    # LHS: sum_{(alpha, alpha') != (0,0)} p^{-rk([H_{alpha M} | H_{alpha' M}])}
    lhs_sum = Fraction(0)
    rk_hist: Counter[int] = Counter()
    a1_list = list(range(n_alpha))
    a2_list = list(range(n_alpha))
    for a1 in maybe_rev(a1_list, rev):
        M1 = H_by_alpha[a1]
        for a2 in maybe_rev(a2_list, rev):
            if a1 == 0 and a2 == 0:
                continue
            M2 = H_by_alpha[a2]
            concat = [M1[i] + M2[i] for i in range(w)]
            rk = gf_mat_rank(concat, 2 * z, gf)
            rk_hist[rk] += 1
            lhs_sum += Fraction(1, p ** rk)

    # RHS: exact dual over x in V_w \ {0}
    # L_x : V_z -> V_{a*}, matrix a* x z with (L_x)[t][j] = sum_i x_i * H_slices[t][i][j]
    corank_hist: Counter[int] = Counter()
    rhs_x_sum = Fraction(0)
    x_codes = list(range(1, p ** w))
    for xc in maybe_rev(x_codes, rev):
        x_vec = []
        tmp = xc
        for _ in range(w):
            x_vec.append(tmp % p)
            tmp //= p
        Lx = [[0] * z for _ in range(a_star)]
        for i in range(w):
            xi = x_vec[i]
            if xi:
                for t in range(a_star):
                    row_l = Lx[t]
                    row_h = H_slices[t][i]
                    for j in range(z):
                        row_l[j] = (row_l[j] + xi * row_h[j]) % p
        rk_Lx = gf_mat_rank(Lx, z, gf)
        corank = a_star - rk_Lx
        corank_hist[corank] += 1
        rhs_x_sum += Fraction(p ** (2 * corank) - 1, 1)

    exact_rhs = Fraction(p ** (2 * a_star) - 1, p ** w) + Fraction(rhs_x_sum, p ** w)
    prompt_rhs = Fraction(p ** (2 * a_star), p ** w) + Fraction(rhs_x_sum, p ** w)
    assert lhs_sum == exact_rhs, f"2nd-moment identity FAILED: {lhs_sum} != {exact_rhs}"
    assert prompt_rhs - lhs_sum == Fraction(1, p ** w)

    # Also verify full sum including (0,0): 1 + lhs == p^{2a* - w} + p^{-w} sum_{x != 0} p^{2 corank(L_x)}
    full_lhs = Fraction(1) + lhs_sum
    full_rhs = Fraction(p ** (2 * a_star), p ** w) + Fraction(
        sum(cnt * (p ** (2 * cr)) for cr, cnt in corank_hist.items()), p ** w
    )
    assert full_lhs == full_rhs

    return {
        "label": label,
        "p": p,
        "w": w,
        "z": z,
        "k": k,
        "a_star": a_star,
        "num_alpha_pairs_nonzero": n_alpha * n_alpha - 1,
        "num_nonzero_x": p ** w - 1,
        "lhs_exact": frac_obj(lhs_sum, 8),
        "exact_rhs": frac_obj(exact_rhs, 8),
        "prompt_rhs_minus_lhs": frac_str(prompt_rhs - lhs_sum),
        "expected_x0_boundary_term": frac_str(Fraction(1, p ** w)),
        "literal_equality_holds": lhs_sum == exact_rhs,
        "full_sum_including_zero_holds": full_lhs == full_rhs,
        "rank_hist": {str(rk): rk_hist[rk] for rk in sorted(rk_hist)},
        "corank_Lx_hist": {str(cr): corank_hist[cr] for cr in sorted(corank_hist)},
    }


def laurent_coeffs_of_rat(P: list[int], Q: list[int], a_star: int, gf: FiniteField) -> list[int]:
    dq = len(Q) - 1
    inv_lq = gf.inv_tbl[Q[-1]]
    mul = gf.mul_tbl
    sub = gf.sub_tbl
    rem = list(P) + [0] * max(0, dq - len(P))
    rem = rem[:dq]
    coeffs: list[int] = []
    for _ in range(a_star):
        c = mul[rem[dq - 1]][inv_lq]
        coeffs.append(c)
        new_rem = [0] * dq
        mul_c = mul[c]
        for i in range(dq):
            prev = rem[i - 1] if i > 0 else 0
            new_rem[i] = sub[prev][mul_c[Q[i]]]
        rem = new_rem
    return coeffs


def eval_H_alpha_rank(
    C_mat: list[list[list[int]]], w: int, z: int, alpha: list[int], gf: FiniteField
) -> int:
    L = len(alpha)
    p = gf.p
    rows = []
    for i in range(w):
        row = []
        for j in range(z):
            poly = C_mat[i][j]
            val = 0
            lim = len(poly) if len(poly) < L else L
            for t in range(lim):
                val += alpha[t] * poly[t]
            row.append(val % p)
        rows.append(row)
    return gf_mat_rank(rows, z, gf)


def run_snf_rank_law(rev: bool) -> list[dict[str, object]]:
    specs = [
        (5, 4, 15, 5, 2),
        (5, 4, 15, 5, 3),
        (7, 4, 21, 7, 4),
        (7, 4, 21, 7, 5),
        (11, 4, 33, 11, 8),
        (11, 4, 33, 11, 9),
    ]
    out: list[dict[str, object]] = []
    for p, b, m, r0, k in maybe_rev(specs, rev):
        gf = FiniteField(p, 1)
        rng = random.Random(5500 + p * 100 + k)
        B = gf_rand_monic_sqfree(b, gf, rng)
        Q1 = [1, 1]
        while len(gf_poly_gcd(Q1, B, gf)) > 1:
            Q1 = [(Q1[0] + 1) % p, 1]
        Q2 = gf_rand_monic_sqfree(2, gf, rng, avoid=gf_poly_mul(B, Q1, gf))
        Q3 = gf_rand_monic_sqfree(
            r0 - 3, gf, rng, avoid=gf_poly_mul(B, gf_poly_mul(Q1, Q2, gf), gf)
        )
        R0 = gf_poly_mul(gf_poly_mul(Q1, Q2, gf), Q3, gf)
        assert gf_is_squarefree(R0, gf) and len(gf_poly_gcd(B, R0, gf)) == 1
        Q_ext = [0, 1]
        while len(gf_poly_gcd(Q_ext, R0, gf)) > 1:
            Q_ext = [(Q_ext[0] + 1) % p, 1]

        d0 = m + r0
        w = (d0 // (2 * p)) * p
        z = d0 - w
        c_poly = gf_poly_trim([rng.randrange(p) for _ in range(b)])
        a_star, C_mat = build_cartier_tensor(gf, B, R0, w, z, k, c_poly)

        mult_factor = p - k + 1
        Q1Q2 = gf_poly_mul(Q1, Q2, gf)

        def pick_coprime_monic(deg_p: int, g_mod: list[int]) -> list[int]:
            if deg_p == 0:
                return [1]
            for code in range(p ** deg_p):
                cand = gf_monic_from_code(code, deg_p, gf)
                if len(gf_poly_gcd(cand, g_mod, gf)) == 1:
                    return cand
            raise AssertionError("No coprime numerator found")

        P_deg1 = pick_coprime_monic(1, Q2)
        P_deg2 = pick_coprime_monic(2, Q1Q2)
        P_full = pick_coprime_monic(r0 - 1, R0)
        tests = [
            ("Q1_deg1", [1], Q1, mult_factor * 1),
            ("Q2_deg2_P1", [1], Q2, mult_factor * 2),
            ("Q2_deg2_P2", P_deg1, Q2, mult_factor * 2),
            ("Q1Q2_deg3", P_deg2, Q1Q2, mult_factor * 3),
            ("R0_full", P_full, R0, mult_factor * r0),
            ("Q_ext_coprime", [1], Q_ext, p),
        ]
        checks = []
        mat_cap = min(w, z)
        for tname, P_poly, g_poly, snf_theory in tests:
            assert len(gf_poly_gcd(P_poly, g_poly, gf)) == 1
            alpha = laurent_coeffs_of_rat(P_poly, g_poly, a_star, gf)
            rk = eval_H_alpha_rank(C_mat, w, z, alpha, gf)
            saturated = snf_theory > mat_cap
            if not saturated:
                assert rk == snf_theory, (
                    f"SNF rank law mismatch at p={p}, k={k}, {tname}: {rk} != {snf_theory}"
                )
            else:
                assert rk >= mat_cap - 1, (
                    f"Unexpected low rank in saturated case p={p}, k={k}, {tname}: {rk} vs cap {mat_cap}"
                )
            checks.append(
                {
                    "test": tname,
                    "deg_g": len(g_poly) - 1,
                    "rank": rk,
                    "snf_untruncated_pred": snf_theory,
                    "matrix_cap": mat_cap,
                    "saturated": saturated,
                    "exact_snf_match": (rk == snf_theory) if not saturated else None,
                }
            )

        out.append(
            {
                "p": p,
                "k": k,
                "p_minus_k_plus_1": mult_factor,
                "m": m,
                "r0": r0,
                "w": w,
                "z": z,
                "a_star": a_star,
                "checks": checks,
                "all_matched": True,
            }
        )
    out.sort(key=lambda d: (int(d["p"]), int(d["k"])))
    return out


def random_matrix_full_rank_prob(rows: int, cols: int, p: int) -> Fraction:
    """Exact probability that a uniform random rows x cols matrix over F_p has full row rank."""
    prob = Fraction(1)
    for j in range(rows):
        prob *= Fraction(p ** (cols - j) - 1, p ** (cols - j))
    return prob


def run_2nd_moment_surjectivity(rev: bool) -> dict[str, object]:
    # 1. Exhaustive check on small F_5 instance with w > 2a*, z > a*!
    gf5 = FiniteField(5, 1)
    B_sm = [2, 0, 1]
    R0_sm = [3, 1, 1]
    # m=6, r0=2, k=3 -> d0=8, w=5, z=3 -> a* = (4 + 8 - 1)//5 = 2! So w=5 > 2a*=4, z=3 > a*=2!
    c_sm = [3, 1]
    a_sm, C_sm = build_cartier_tensor(gf5, B_sm, R0_sm, 5, 3, 3, c_sm)
    assert a_sm == 2 and 5 > 2 * a_sm and 3 > a_sm

    # Precompute M_y (a_sm x w matrix) for all y in V_3 (125 vectors)
    n_y = 5 ** 3
    M_by_y: list[list[list[int]]] = []
    y_vecs: list[list[int]] = []
    for code in range(n_y):
        yv = []
        tmp = code
        for _ in range(3):
            yv.append(tmp % 5)
            tmp //= 5
        y_vecs.append(yv)
        My = [[0] * 5 for _ in range(a_sm)]
        for i in range(5):
            for j in range(3):
                yj = yv[j]
                if yj:
                    poly = C_sm[i][j]
                    for t in range(len(poly)):
                        My[t][i] = (My[t][i] + poly[t] * yj) % 5
        M_by_y.append(My)

    indep_hist: Counter[int] = Counter()
    dep_hist: Counter[int] = Counter()
    indep_total = 0
    for y1i in maybe_rev(list(range(n_y)), rev):
        M1 = M_by_y[y1i]
        v1 = y_vecs[y1i]
        for y2i in maybe_rev(list(range(n_y)), rev):
            M2 = M_by_y[y2i]
            v2 = y_vecs[y2i]
            # Check linear independence of v1, v2 in F_5^3
            is_indep = gf_mat_rank([v1, v2], 3, gf5) == 2
            rk = gf_mat_rank(M1 + M2, 5, gf5)
            if is_indep:
                indep_hist[rk] += 1
                indep_total += 1
            else:
                dep_hist[rk] += 1

    indep_full_rate = Fraction(indep_hist[2 * a_sm], indep_total)
    rand_pred_sm = random_matrix_full_rank_prob(2 * a_sm, 5, 5)
    exhaustive_small = {
        "p": 5,
        "b": 2,
        "m": 6,
        "r0": 2,
        "k": 3,
        "w": 5,
        "z": 3,
        "a_star": a_sm,
        "total_pairs": n_y * n_y,
        "lin_indep_pairs": indep_total,
        "indep_rank_hist": {str(rk): indep_hist[rk] for rk in sorted(indep_hist)},
        "dep_rank_hist": {str(rk): dep_hist[rk] for rk in sorted(dep_hist)},
        "indep_full_rank_rate": frac_obj(indep_full_rate, 6),
        "random_matrix_full_rank_pred": frac_obj(rand_pred_sm, 6),
        "max_corank_among_lin_indep": 2 * a_sm - min(indep_hist),
    }

    # 2. High-degree sampled checks at p = 5, 7, 11 for k = p - 2 (r0 -> m/2!)
    sampled_specs = [
        (5, 4, 26, 12, 3, 25, 13, 10, 120),
        (5, 4, 30, 13, 3, 28, 15, 11, 120),
        (7, 4, 30, 13, 5, 28, 15, 12, 120),
        (11, 4, 30, 13, 9, 28, 15, 13, 120),
        (11, 4, 40, 18, 9, 38, 20, 14, 80),
    ]
    sampled_out = []
    for p, b, m, r0, k, w, z, seed, n_samples in maybe_rev(sampled_specs, rev):
        gf = FiniteField(p, 1)
        rng = random.Random(seed)
        B = gf_rand_monic_sqfree(b, gf, rng)
        R0 = gf_rand_monic_sqfree(r0, gf, rng, avoid=B)
        c_poly = gf_poly_trim([rng.randrange(p) for _ in range(b)])
        a_star, C_mat = build_cartier_tensor(gf, B, R0, w, z, k, c_poly)

        # Generate deterministic pairs BEFORE reversing so normal and --reverse test identical pairs!
        pair_list = [
            ([rng.randrange(p) for _ in range(z)], [rng.randrange(p) for _ in range(z)])
            for _ in range(n_samples)
        ]
        hist: Counter[int] = Counter()
        for y1, y2 in maybe_rev(pair_list, rev):
            rows = [[0] * w for _ in range(2 * a_star)]
            for i in range(w):
                for j in range(z):
                    yj1, yj2 = y1[j], y2[j]
                    if yj1 or yj2:
                        poly = C_mat[i][j]
                        for t in range(len(poly)):
                            c = poly[t]
                            if c:
                                if yj1:
                                    rows[t][i] = (rows[t][i] + c * yj1) % p
                                if yj2:
                                    rows[a_star + t][i] = (rows[a_star + t][i] + c * yj2) % p
            rk = gf_mat_rank(rows, w, gf)
            hist[rk] += 1
        full_cnt = hist[2 * a_star]
        rate = Fraction(full_cnt, n_samples)
        pred = random_matrix_full_rank_prob(2 * a_star, w, p)
        sampled_out.append(
            {
                "p": p,
                "b": b,
                "m": m,
                "r0": r0,
                "k": k,
                "r0_over_m": frac_obj(Fraction(r0, m), 6),
                "w": w,
                "z": z,
                "a_star": a_star,
                "w_minus_2a_star": w - 2 * a_star,
                "z_minus_a_star": z - a_star,
                "n_samples": n_samples,
                "full_rank_count": full_cnt,
                "full_rank_rate": frac_obj(rate, 6),
                "random_matrix_pred": frac_obj(pred, 6),
                "rank_hist": {str(rk): hist[rk] for rk in sorted(hist)},
                "max_corank_observed": 2 * a_star - min(hist),
            }
        )
    sampled_out.sort(key=lambda d: (int(d["p"]), int(d["m"]), int(d["r0"])))
    return {
        "exhaustive_small_F5": exhaustive_small,
        "high_degree_sampled": sampled_out,
    }


def run_experiment_4(rev: bool) -> dict[str, object]:
    gf5 = FiniteField(5, 1)
    # Part 4A: Literal exact 2nd-moment identity on F_5[T] for a* = 2 (625 pairs) and TRUE a* = 3 (15,625 pairs!)
    id_specs = [
        # (label, B, R0, w, z, k, c_poly, expected_a_star)
        # Case 1: b=2, r0=2, k=3, w=4, z=3 -> actual a* = 2 (625 pairs)
        ("F5_a2_k3_w4_z3", [2, 0, 1], [3, 1, 1], 4, 3, 3, [3, 1], 2),
        # Case 2: b=2, r0=3, k=2, w=6, z=6 -> actual a* = 2 (625 pairs)
        ("F5_a2_k2_w6_z6", [2, 0, 1], [1, 1, 0, 1], 6, 6, 2, [4, 2], 2),
        # Case 3: b=2, r0=3, k=3, w=6, z=5 -> actual a* = 3 (5^6 = 15,625 pairs!)
        ("F5_a3_k3_w6_z5", [2, 0, 1], [1, 1, 0, 1], 6, 5, 3, [2, 3], 3),
    ]
    id_results = []
    for label, B, R0, w, z, k, c_poly, exp_a in maybe_rev(id_specs, rev):
        assert gf_is_squarefree(B, gf5) and gf_is_squarefree(R0, gf5)
        assert len(gf_poly_gcd(B, R0, gf5)) == 1
        res_id = verify_2nd_moment_identity_case(label, gf5, B, R0, w, z, k, c_poly, rev)
        assert res_id["a_star"] == exp_a, f"Expected a*={exp_a}, got {res_id['a_star']}"
        id_results.append(res_id)
    id_results.sort(key=lambda d: str(d["label"]))

    snf_results = run_snf_rank_law(rev)
    surj_results = run_2nd_moment_surjectivity(rev)

    return {
        "second_moment_identities": id_results,
        "snf_rank_law": snf_results,
        "surjectivity_checks": surj_results,
    }


# ---------------------------------------------------------------------------
# Experiment 5: Exact Rational Geometry Ledger
# ---------------------------------------------------------------------------

Point = tuple[Fraction, Fraction]


def clip_polygon_halfplane(
    poly: list[Point], a: Fraction, b: Fraction, c: Fraction
) -> list[Point]:
    """Clip convex polygon (possibly empty, point, or segment) by a*u + b*v >= c."""
    if not poly:
        return []

    def val(pt: Point) -> Fraction:
        return a * pt[0] + b * pt[1] - c

    if len(poly) == 1:
        return list(poly) if val(poly[0]) >= 0 else []

    out: list[Point] = []
    n = len(poly)
    for i in range(n):
        p1 = poly[i]
        p2 = poly[(i + 1) % n]
        v1 = val(p1)
        v2 = val(p2)
        in1 = v1 >= 0
        in2 = v2 >= 0
        if in1 and in2:
            out.append(p2)
        elif in1 and not in2:
            t = Fraction(v1, v1 - v2)
            inter = (p1[0] + t * (p2[0] - p1[0]), p1[1] + t * (p2[1] - p1[1]))
            out.append(inter)
        elif not in1 and in2:
            t = Fraction(v1, v1 - v2)
            inter = (p1[0] + t * (p2[0] - p1[0]), p1[1] + t * (p2[1] - p1[1]))
            out.append(inter)
            out.append(p2)

    # Deduplicate consecutive/all duplicate points while preserving order
    dedup: list[Point] = []
    for pt in out:
        if pt not in dedup:
            dedup.append(pt)
    return dedup


def polygon_area(poly: list[Point]) -> Fraction:
    if len(poly) < 3:
        return Fraction(0)
    s = Fraction(0)
    n = len(poly)
    for i in range(n):
        x1, y1 = poly[i]
        x2, y2 = poly[(i + 1) % n]
        s += x1 * y2 - x2 * y1
    return abs(s) * Fraction(1, 2)


def run_experiment_5(rev: bool) -> dict[str, object]:
    # Start with unit square [0, 1]^2 (CCW)
    box: list[Point] = [
        (Fraction(0), Fraction(0)),
        (Fraction(1), Fraction(0)),
        (Fraction(1), Fraction(1)),
        (Fraction(0), Fraction(1)),
    ]
    # Half-planes defining Delta_rem:
    #   1) v - u >= 0       (u <= v)
    #   2) 4u - v >= 1      (lower-left boundary)
    #   3) -2u - 5v >= -3   (2u + 5v <= 3)
    halfplanes_rem = [
        (Fraction(-1), Fraction(1), Fraction(0)),
        (Fraction(4), Fraction(-1), Fraction(1)),
        (Fraction(-2), Fraction(-5), Fraction(-3)),
    ]
    delta_rem = list(box)
    for a, b, c in maybe_rev(halfplanes_rem, rev):
        delta_rem = clip_polygon_halfplane(delta_rem, a, b, c)

    verts_rem = sorted(delta_rem)
    area_rem = polygon_area(delta_rem)
    expected_rem = sorted(
        [
            (Fraction(1, 3), Fraction(1, 3)),
            (Fraction(4, 11), Fraction(5, 11)),
            (Fraction(3, 7), Fraction(3, 7)),
        ]
    )
    assert verts_rem == expected_rem, f"Delta_rem vertices mismatch: {verts_rem}"
    assert area_rem == Fraction(1, 231), f"Delta_rem area mismatch: {area_rem}"

    # Clip by 2v - u >= 1/2 (k = p - 3)
    delta_km3 = clip_polygon_halfplane(
        delta_rem, Fraction(-1), Fraction(2), Fraction(1, 2)
    )
    verts_km3 = sorted(delta_km3)
    area_km3 = polygon_area(delta_km3)
    expected_km3 = sorted(
        [
            (Fraction(5, 14), Fraction(3, 7)),
            (Fraction(4, 11), Fraction(5, 11)),
            (Fraction(7, 18), Fraction(4, 9)),
        ]
    )
    assert verts_km3 == expected_km3, f"k=p-3 vertices mismatch: {verts_km3}"
    assert area_km3 == Fraction(1, 2772), f"k=p-3 area mismatch: {area_km3}"
    ratio_km3 = Fraction(area_km3, area_rem)
    assert ratio_km3 == Fraction(1, 12)

    # Clip by 3v - u >= 1 (k = p - 2)
    delta_km2 = clip_polygon_halfplane(
        delta_rem, Fraction(-1), Fraction(3), Fraction(1)
    )
    verts_km2 = sorted(delta_km2)
    area_km2 = polygon_area(delta_km2)
    expected_km2 = [(Fraction(4, 11), Fraction(5, 11))]
    assert verts_km2 == expected_km2, f"k=p-2 vertices mismatch: {verts_km2}"
    assert area_km2 == Fraction(0)

    def fmt_pts(pts: list[Point]) -> list[list[str]]:
        return [[frac_str(u), frac_str(v)] for u, v in pts]

    return {
        "delta_rem": {
            "halfplanes": ["v - u >= 0", "4u - v >= 1", "2u + 5v <= 3"],
            "vertices": fmt_pts(verts_rem),
            "area": frac_obj(area_rem, 10),
        },
        "delta_rem_cap_k_p_minus_3": {
            "cut": "2v - u >= 1/2",
            "vertices": fmt_pts(verts_km3),
            "area": frac_obj(area_km3, 10),
            "fraction_of_delta_rem": frac_obj(ratio_km3, 10),
        },
        "delta_rem_cap_k_p_minus_2": {
            "cut": "3v - u >= 1",
            "vertices": fmt_pts(verts_km2),
            "area": frac_obj(area_km2, 10),
            "is_single_point": len(verts_km2) == 1,
        },
    }


# ---------------------------------------------------------------------------
# Main Driver & Canonical JSON / SHA-256 Output
# ---------------------------------------------------------------------------


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Zero-float exact verification oracle for R = R_0^k Cartier shift."
    )
    parser.add_argument(
        "--reverse",
        action="store_true",
        help="Reverse iteration order of all major loops for determinism verification.",
    )
    parser.add_argument(
        "--json-out",
        type=str,
        default="",
        help="Optional path to write canonical JSON payload.",
    )
    args = parser.parse_args()
    rev = bool(args.reverse)

    script_path = Path(__file__).resolve()
    ast_audit = run_ast_zero_float_audit(script_path)

    payload = {
        "oracle": "verify_s307_rk_cartier",
        "ast_zero_float_audit": ast_audit,
        "experiment_1_bijection_and_f25": run_experiment_1(rev),
        "experiment_2_pellet_and_invariance": run_experiment_2(rev),
        "experiment_3_step5_scaling_and_spectrum": run_experiment_3(rev),
        "experiment_4_second_moment_and_snf": run_experiment_4(rev),
        "experiment_5_rational_geometry_ledger": run_experiment_5(rev),
    }

    canonical_json = json.dumps(
        payload, sort_keys=True, separators=(",", ":"), ensure_ascii=True
    )
    sha256_hex = hashlib.sha256(canonical_json.encode("utf-8")).hexdigest()

    if args.json_out:
        Path(args.json_out).write_text(canonical_json + "\n", encoding="utf-8")

    # Deterministic stdout summary + canonical JSON hash (identical under normal & --reverse!)
    print(f"AST_ZERO_FLOAT_AUDIT=PASS ({ast_audit})")
    print(
        f"EXP1_BIJECTION_CASES={len(payload['experiment_1_bijection_and_f25']['cases'])} "
        f"ALL_SURJECTIVE={payload['experiment_1_bijection_and_f25']['all_exact_surjections']} "
        f"F25_NAIVE_FAILS={payload['experiment_1_bijection_and_f25']['f25_semilinear_control']['naive_linear_failure_count']}"
    )
    print(
        f"EXP2_PELLET_TOTAL_Z={payload['experiment_2_pellet_and_invariance']['total_z_checked']} "
        f"ERRORS={payload['experiment_2_pellet_and_invariance']['total_pellet_errors']}"
    )
    print(
        f"EXP3_STEP5_CASES={len(payload['experiment_3_step5_scaling_and_spectrum']['cases'])}"
    )
    print(
        f"EXP4_IDENTITIES={len(payload['experiment_4_second_moment_and_snf']['second_moment_identities'])} "
        f"SNF_CASES={len(payload['experiment_4_second_moment_and_snf']['snf_rank_law'])}"
    )
    print(
        f"EXP5_AREAS=Delta_rem:{payload['experiment_5_rational_geometry_ledger']['delta_rem']['area']['exact']} "
        f"k=p-3:{payload['experiment_5_rational_geometry_ledger']['delta_rem_cap_k_p_minus_3']['area']['exact']} "
        f"k=p-2:{payload['experiment_5_rational_geometry_ledger']['delta_rem_cap_k_p_minus_2']['area']['exact']}"
    )
    print(f"CANONICAL_JSON_BYTES={len(canonical_json)}")
    print(f"CANONICAL_JSON_SHA256={sha256_hex}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
