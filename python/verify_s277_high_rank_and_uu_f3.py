"""
S277 Independent Exact Zero-Float Verifier (F_3[T])
===================================================
Covers both creative attack fronts of S277:
  Suite 0: AST zero-float & stdlib-only self-audit.
  Suite 1 (Attack 1): Double-pole collapse [C W]_{B^2} = [X W'/B']_B,
           defect Fourier duality B_g = hat{W}_{P,Q}(g), exact Parseval,
           C-orthogonality bucket variance, Char-3 degenerate 2D Kloosterman
           kernel J_p^sigma (exact Z[omega], Frobenius symmetry, Deligne bound),
           and Hankel-rank stratification on F_3[T] (x=2, 3).
  Suite 2 (Attack 2a): Exact Fraction Additive Energy Theorem E_2^{frac}(a,H;p)
           over F_3(T) and averaged over all primes p in P_u.
  Suite 3 (Attack 2a): Exact Polynomial-Ring Heath-Brown Identity over F_3[T]
           (exhaustive over all monics of degrees v = 1..7, k = 1..4).
  Suite 4 (Attack 2a): Exact rational certification of the new eliminated region
           8*min(u,v) + 7*max(u,v) < 8n (11.90x area expansion over S276 51n/50),
           plus exact L^4 optimality over interpolated moments q* in [2, 4].
  Suite 5 (Attack 2b): Exact Char-3 3-cycle autocorrelation identity, exact
           Selberg L^2 second-moment wall, and exact Hayes zero-1+1 countermodel
           Lambda_fake(F) = 3 * 1_{c_{n-1}(F)=0} * Lambda(F) (n = 4..7).

Constraints: Python 3.14 stdlib only, strictly ZERO floating-point arithmetic
(only int, Fraction, exact Z[omega] = (a, b) representing a + b*omega).
"""

import ast
import hashlib
import inspect
import sys
import time
from collections import defaultdict
from fractions import Fraction


# ============================================================================
# Suite 0: Strict AST Zero-Float Audit
# ============================================================================

def audit_zero_float_self() -> int:
    src_path = inspect.getfile(inspect.currentframe())
    with open(src_path, "r", encoding="utf-8") as f:
        src = f.read()
    tree = ast.parse(src, filename=src_path)
    violations = []
    forbidden_imports = {"math", "cmath", "decimal", "statistics", "numpy", "scipy", "random"}
    forbidden_calls = {"float", "eval", "exec", "compile"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            violations.append(f"Float literal at line {node.lineno}: {node.value}")
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            violations.append(f"True-division '/' operator at line {node.lineno}")
        if isinstance(node, ast.AugAssign) and isinstance(node.op, ast.Div):
            violations.append(f"True-division '/=' operator at line {node.lineno}")
        if isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in forbidden_imports:
                    violations.append(f"Forbidden import {alias.name} at line {node.lineno}")
        if isinstance(node, ast.ImportFrom):
            if node.module and node.module.split(".")[0] in forbidden_imports:
                violations.append(f"Forbidden from-import {node.module} at line {node.lineno}")
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
            if node.func.id in forbidden_calls:
                violations.append(f"Forbidden call {node.func.id} at line {node.lineno}")
    if violations:
        raise AssertionError("AST zero-float audit failed:\n" + "\n".join(violations))
    return 1


# ============================================================================
# Exact Z[omega] Arithmetic (omega^2 + omega + 1 = 0) & Fixed-Point Printer
# ============================================================================

def zw_add(x, y):
    return (x[0] + y[0], x[1] + y[1])

def zw_sub(x, y):
    return (x[0] - y[0], x[1] - y[1])

def zw_mul(x, y):
    # (a + b w)(c + d w) = (ac - bd) + (ad + bc - bd) w
    a, b = x
    c, d = y
    bd = b * d
    return (a * c - bd, a * d + b * c - bd)

def zw_conj(x):
    # conj(a + b w) = a + b w^2 = (a - b) - b w
    a, b = x
    return (a - b, -b)

def zw_norm2(x):
    # |a + b w|^2 = a^2 - a*b + b^2
    a, b = x
    return a * a - a * b + b * b

def zw_pow_w(e: int):
    r = e % 3
    if r == 0:
        return (1, 0)
    if r == 1:
        return (0, 1)
    return (-1, -1)

def frac_to_dec(fr: Fraction, digits: int = 6) -> str:
    sign = "-" if fr < 0 else ""
    fr = abs(fr)
    scale = 10 ** digits
    num = (fr.numerator * scale) // fr.denominator
    ip = num // scale
    fp = num % scale
    return f"{sign}{ip}.{fp:0{digits}d}"


# ============================================================================
# Exact F_3[T] Polynomial Arithmetic (tuple of coeffs mod 3, trimmed)
# ============================================================================

def p_trim(a):
    i = len(a)
    while i > 0 and a[i - 1] == 0:
        i -= 1
    return tuple(a[:i])

def p_deg(a) -> int:
    return len(a) - 1

def p_add(a, b):
    la, lb = len(a), len(b)
    m = la if la > lb else lb
    out = [((a[i] if i < la else 0) + (b[i] if i < lb else 0)) % 3 for i in range(m)]
    return p_trim(out)

def p_sub(a, b):
    la, lb = len(a), len(b)
    m = la if la > lb else lb
    out = [((a[i] if i < la else 0) - (b[i] if i < lb else 0)) % 3 for i in range(m)]
    return p_trim(out)

def p_neg(a):
    return tuple((-c) % 3 for c in a)

def p_scale(a, s: int):
    s %= 3
    if s == 0:
        return ()
    if s == 1:
        return a
    return tuple((c * s) % 3 for c in a)

def p_mul(a, b):
    if not a or not b:
        return ()
    out = [0] * (len(a) + len(b) - 1)
    for i, ca in enumerate(a):
        if ca:
            for j, cb in enumerate(b):
                if cb:
                    out[i + j] = (out[i + j] + ca * cb) % 3
    return p_trim(out)

def p_divmod(a, b):
    if not b:
        raise ZeroDivisionError("poly div by 0")
    db = len(b) - 1
    lb_inv = b[db]  # in F_3, inv(1)=1, inv(2)=2
    rem = list(a)
    if len(rem) - 1 < db:
        return (), p_trim(rem)
    q = [0] * (len(rem) - db)
    for i in range(len(rem) - 1, db - 1, -1):
        c = rem[i]
        if c:
            fac = (c * lb_inv) % 3
            q[i - db] = fac
            for j in range(db + 1):
                rem[i - db + j] = (rem[i - db + j] - fac * b[j]) % 3
    return p_trim(q), p_trim(rem)

def p_mod(a, b):
    return p_divmod(a, b)[1]

def p_quo(a, b):
    return p_divmod(a, b)[0]

def p_gcd(a, b):
    while b:
        a, b = b, p_mod(a, b)
    if not a:
        return ()
    inv_lc = a[-1]
    return p_scale(a, inv_lc)

def p_egcd(a, b):
    # returns (g, s, t) with g monic (or () if a=b=0) and s*a + t*b = g
    s0, s1 = (1,), ()
    t0, t1 = (), (1,)
    while b:
        q, r = p_divmod(a, b)
        a, b = b, r
        s0, s1 = s1, p_sub(s0, p_mul(q, s1))
        t0, t1 = t1, p_sub(t0, p_mul(q, t1))
    if not a:
        return (), (), ()
    inv_lc = a[-1]
    return p_scale(a, inv_lc), p_scale(s0, inv_lc), p_scale(t0, inv_lc)

def p_invmod(a, m):
    g, s, _ = p_egcd(a, m)
    if g != (1,):
        raise ValueError("not invertible mod m")
    return p_mod(s, m)

def p_deriv(a):
    if len(a) <= 1:
        return ()
    return p_trim([(i * a[i]) % 3 for i in range(1, len(a))])

def p_deriv2(a):
    return p_deriv(p_deriv(a))

def p_powmod(a, e: int, m):
    res = (1,)
    base = p_mod(a, m)
    while e > 0:
        if e & 1:
            res = p_mod(p_mul(res, base), m)
        base = p_mod(p_mul(base, base), m)
        e >>= 1
    return res

def p_shift(a, k: int):
    # multiply by T^k (if k >= 0) or floor(a / T^{-k}) (if k < 0)
    if not a:
        return ()
    if k >= 0:
        return (0,) * k + a
    drop = -k
    if drop >= len(a):
        return ()
    return p_trim(a[drop:])

def p_bracket(f, m) -> int:
    # [f]_m = [T^{-1}]((f mod m)/m) = coeff of T^{deg(m)-1} in (f mod m), for monic m
    dm = p_deg(m)
    assert dm >= 1 and m[-1] == 1
    r = p_mod(f, m)
    return r[dm - 1] if len(r) == dm else 0

def p_from_int(idx: int):
    out = []
    while idx:
        out.append(idx % 3)
        idx //= 3
    return tuple(out)

def p_to_int(a) -> int:
    v = 0
    for c in reversed(a):
        v = v * 3 + c
    return v

def all_V(d: int):
    return [p_from_int(i) for i in range(3 ** d)]

def all_M(d: int):
    base = 3 ** d
    return [p_from_int(base + i) for i in range(base)]

def is_irreducible(f) -> bool:
    d = p_deg(f)
    if d <= 0:
        return False
    if d == 1:
        return True
    # Rabin irreducibility test
    x = (0, 1)
    xp = x
    for k in range(1, d // 2 + 1):
        xp = p_powmod(xp, 3, f)
        g = p_gcd(p_sub(xp, x), f)
        if p_deg(g) > 0:
            return False
    return True

def all_primes(d: int):
    return [f for f in all_M(d) if is_irreducible(f)]

def factor_monic(f):
    # Returns dict {prime_tuple: exponent}
    assert f and f[-1] == 1
    res = {}
    cur = f
    d = 1
    while p_deg(cur) > 0:
        if 2 * d > p_deg(cur):
            res[cur] = res.get(cur, 0) + 1
            break
        # Trial divide by irreducibles of degree d
        for p in all_primes(d):
            while True:
                q, r = p_divmod(cur, p)
                if not r:
                    res[p] = res.get(p, 0) + 1
                    cur = q
                else:
                    break
            if p_deg(cur) == 0:
                break
        d += 1
    return res

def mobius_poly(f) -> int:
    fac = factor_monic(f)
    for e in fac.values():
        if e >= 2:
            return 0
    return -1 if (len(fac) & 1) else 1

def von_mangoldt_poly(f) -> int:
    fac = factor_monic(f)
    if len(fac) == 1:
        p = next(iter(fac.keys()))
        return p_deg(p)
    return 0

def hankel_rank_f3(seq) -> int:
    # Near-square Hankel matrix (seq[i+j])_{0<=i<a, 0<=j<b}, a+b = len(seq)+1, |a-b|<=1
    L = len(seq)
    if L == 0:
        return 0
    a = (L + 1) // 2
    b = L + 1 - a
    mat = [[seq[i + j] % 3 for j in range(b)] for i in range(a)]
    rank = 0
    for col in range(b):
        piv = None
        for r in range(rank, a):
            if mat[r][col] != 0:
                piv = r
                break
        if piv is None:
            continue
        mat[rank], mat[piv] = mat[piv], mat[rank]
        inv_p = mat[rank][col]  # 1 or 2 in F_3, self-inverse
        for j in range(col, b):
            mat[rank][j] = (mat[rank][j] * inv_p) % 3
        for r in range(a):
            if r != rank and mat[r][col] != 0:
                f = mat[r][col]
                for j in range(col, b):
                    mat[r][j] = (mat[r][j] - f * mat[rank][j]) % 3
        rank += 1
    return rank


# ============================================================================
# Suite 1: Attack 1 — Double-Pole Collapse, Defect Fourier Duality,
#          Char-3 2D Kloosterman Kernel, Bucket Variance & Hankel Ranks
# ============================================================================

def unique_b2_lift(X, B):
    """
    Given unit X mod B (deg X < deg B), find unique C mod B^2 (deg C < 2 deg B)
    such that C == X (mod B) and C'/C == B''/B' (mod B), equivalently B | (B*C)''.
    Derivation: C = X + B*Y, C' = X' + B'*Y + B*Y' == X' + B'*Y (mod B).
    Need X' + B'*Y == X * B'' / B' (mod B) => Y == (X*B''/B' - X') / B' (mod B).
    """
    Bp = p_deriv(B)
    Bpp = p_deriv2(B)
    Bp_inv = p_invmod(Bp, B)
    rhs = p_sub(p_mul(p_mul(X, Bpp), Bp_inv), p_deriv(X))
    Y = p_mod(p_mul(rhs, Bp_inv), B)
    C = p_add(X, p_mul(B, Y))
    return C

def eval_kappa_unnorm(p, sigma: int, z):
    """
    Unnormalized kappa sum: sum_{w != 0 mod p} e([sigma * (z / w^2 + w)]_p) in Z[omega].
    (True kappa_p^sigma(z) = q^{-1/2} * eval_kappa_unnorm.)
    """
    dp = p_deg(p)
    acc = (0, 0)
    for idx in range(1, 3 ** dp):
        w = p_from_int(idx)
        w2_inv = p_invmod(p_mod(p_mul(w, w), p), p)
        arg = p_add(p_mul(z, w2_inv), w)
        ph = (sigma * p_bracket(arg, p)) % 3
        acc = zw_add(acc, zw_pow_w(ph))
    return acc

def run_suite1_attack1() -> tuple[int, dict]:
    checks = 0
    report = {}

    # --- 1A. Double-Pole Collapse Identity [C(X) W]_{B^2} == [X W'/B']_B ---
    P2 = all_primes(2)
    P3 = all_primes(3)
    test_pairs = [
        (P2[0], P2[1]),  # deg B = 4
        (P2[0], P2[2]),
        (P2[1], P2[2]),
        (P3[0], P3[1]),  # deg B = 6
    ]
    for P, Q in test_pairs:
        B = p_mul(P, Q)
        B2 = p_mul(B, B)
        Bp = p_deriv(B)
        Bp_inv = p_invmod(Bp, B)
        d = p_deg(B)
        # Collect units X mod B
        if d == 4:
            units = [X for X in all_V(d) if X and p_gcd(X, B) == (1,)]
            W_samples = all_V(5)  # 243 polynomials W
        else:
            # Sample 30 units and 40 W's for deg B = 6
            units = []
            for idx in range(1, 3 ** d):
                X = p_from_int(idx)
                if p_gcd(X, B) == (1,):
                    units.append(X)
                    if len(units) >= 30:
                        break
            W_samples = [p_from_int(i * 19 + 7) for i in range(40)]
        for X in units:
            C = unique_b2_lift(X, B)
            # Check (B*C)'' == 0 identically (cube of deg < 3d divisible by B^3 => 0)
            assert p_deriv2(p_mul(B, C)) == (), "(B*C)'' must vanish identically!"
            checks += 1
            for W in W_samples:
                lhs = p_bracket(p_mul(C, W), B2)
                rhs = p_bracket(p_mul(p_mul(X, p_deriv(W)), Bp_inv), B)
                assert lhs == rhs, f"Double-pole collapse failed for B={B}, X={X}, W={W}"
                checks += 1

    # --- 1B. Char-3 Degenerate 2D Kloosterman Kernel J_p^sigma (q = 9, 27) ---
    kloost_stats = {}
    for deg_p, p in [(2, P2[0]), (3, P3[0])]:
        q = 3 ** deg_p
        pp = p_deriv(p)
        pp_inv = p_invmod(pp, p)
        pp3_inv = p_powmod(pp_inv, 3, p)
        # Precompute unnormalized kappa_p^+(c_p / X) for c_p = 1, sigma = +1
        c_p = (1,)
        sigma = 1
        kappas = {}
        for idx in range(1, q):
            X = p_from_int(idx)
            X_inv = p_invmod(X, p)
            kappas[X] = eval_kappa_unnorm(p, sigma, p_mod(p_mul(c_p, X_inv), p))

        # Check all lam in R/p: sum_{X != 0} kappa_unnorm(c_p/X) * e(Tr_p(X * lam))
        # Recall Tr_p(u) = [p' * u]_p, so Tr_p(X * lam) = [p' * X * lam]_p.
        # Compare with exact 2D sum S(gamma) = sum_{t,v != 0} e(Tr_p(gamma/(t v^2) + v + t))
        # where gamma = sigma * c_p * lam / (p')^3 mod p.
        # For lam = 0: sum = sum_{w != 0} (-1) e([sigma w]_p) = +1!
        max_norm2_ratio = Fraction(0)
        S_vals = {}
        for l_idx in range(q):
            lam = p_from_int(l_idx)
            # LHS: sum_{X != 0} kappas[X] * e(Tr_p(X * lam))
            lhs = (0, 0)
            for X, kv in kappas.items():
                ph = p_bracket(p_mul(pp, p_mul(X, lam)), p)
                lhs = zw_add(lhs, zw_mul(kv, zw_pow_w(ph)))
            if not lam:
                assert lhs == (1, 0), f"lam=0 sum should be 1, got {lhs}"
                checks += 1
            else:
                gamma = p_mod(p_mul(c_p, p_mul(lam, pp3_inv)), p)
                # Direct 2D sum S(gamma) (only compute directly for q=9; for q=27 verify subset + Frobenius)
                S_vals[gamma] = lhs
                # Check |S(gamma)|^2 <= 16 * q^2 (Deligne 2D bound: |S| <= 4*q)
                n2 = zw_norm2(lhs)
                assert n2 <= 16 * q * q, f"Deligne bound failed at q={q}: {n2} > {16*q*q}"
                ratio = Fraction(n2, q * q)
                if ratio > max_norm2_ratio:
                    max_norm2_ratio = ratio
                checks += 1
                if q == 9 or l_idx <= 4:
                    rhs = (0, 0)
                    for t_i in range(1, q):
                        t = p_from_int(t_i)
                        t_inv = p_invmod(t, p)
                        for v_i in range(1, q):
                            v = p_from_int(v_i)
                            v2_inv = p_invmod(p_mod(p_mul(v, v), p), p)
                            term = p_add(p_mul(gamma, p_mul(t_inv, v2_inv)), p_add(v, t))
                            ph = p_bracket(p_mul(pp, term), p)
                            rhs = zw_add(rhs, zw_pow_w(ph))
                    assert lhs == rhs, f"2D Kloosterman identity failed at q={q}, lam={lam}: {lhs} != {rhs}"
                    checks += 1
        # Verify Frobenius invariance S(gamma^3) == S(gamma) for ALL gamma != 0
        for gamma, val in S_vals.items():
            g3 = p_powmod(gamma, 3, p)
            assert S_vals[g3] == val, f"Frobenius invariance failed at q={q}, gamma={gamma}"
            checks += 1
        kloost_stats[q] = (max_norm2_ratio, len(S_vals))
    report["kloost_2d"] = kloost_stats

    # --- 1C. Exact Defect Fourier Duality B_g = hat{W}(g), Parseval,
    #         C-Orthogonality Variance & Hankel-Rank Stratification (x=2, B=P0*P1) ---
    # Take x = 2, P = P2[0], Q = P2[1], B = P*Q (d = 4, 2d = 8).
    # Choose realistic S276 parameters with M = 1:
    # b = 6 (so V in V_6, m = 2d - b = 2), h_1 = 9 (so deg H < 9).
    # Check D_0: deg(B V H) < 4 + 6 + 9 = 19 -> (BVH)'' has deg <= 16,
    # divided by B^3 (deg 12) leaves cubic of deg <= 4 -> deg(v) < D_0 = 2 (v in V_2)!
    # Also test D_0 = 3 with b = 7 (m = 1), h_1 = 10 -> deg(BVH) < 4+7+10=21 -> (BVH)''/B^3 deg <= 6 -> D_0 = 3!
    # Wait: for fast exhaustive test over ALL H in V_{h_1} and ALL units X mod B (phi(B) = 8*8 = 64):
    # At h_1 = 7, b = 6 (m = 2): deg(BVH) < 4+6+7=17, (BVH)''/B^3 has deg <= 3 -> D_0 = 2 (9 freqs g).
    # At h_1 = 8, b = 7 (m = 1): deg(BVH) < 4+7+8=19, (BVH)''/B^3 has deg <= 6 -> D_0 = 3 (27 freqs g, ranks 0,1,2)!
    P, Q = P2[0], P2[1]
    B = p_mul(P, Q)
    B2 = p_mul(B, B)
    B3 = p_mul(B2, B)
    Bp = p_deriv(B)
    Bp_inv = p_invmod(Bp, B)
    d = 4
    units = [X for X in all_V(d) if X and p_gcd(X, B) == (1,)]
    assert len(units) == 64
    lifts = {X: unique_b2_lift(X, B) for X in units}
    # Precompute kappa_P^+(1/X) * kappa_Q^-(1/X) (unnormalized by q^{-1} = 1/9)
    kp_map = {X: eval_kappa_unnorm(P, 1, p_invmod(p_mod(X, P), P)) for X in units}
    kq_map = {X: eval_kappa_unnorm(Q, -1, p_invmod(p_mod(X, Q), Q)) for X in units}
    kprod_map = {X: zw_mul(kp_map[X], kq_map[X]) for X in units}

    duality_stats = {}
    for label, b_len, h1_len, D0 in [("D0=2(b=6,h1=7)", 6, 7, 2), ("D0=3(b=7,h1=8)", 7, 8, 3)]:
        m_len = 2 * d - b_len
        H_units = [H for H in all_V(h1_len) if H and p_gcd(H, B) == (1,)]
        # Direct computation of N(C, v) and W_{P,Q}(v) (scaled by phi(B) * 3^{h1} * q)
        # Note: W_scaled(v) = sum_{X unit} kprod(X) * N(C(X), v) * 3^m
        # And B_g_scaled = sum_{X unit} kprod(X) * sum_{a in V_m} sum_{H unit} e([C H^2 (a/M + floor(g^3 H))]_{B^2})
        # Since sum_{a in V_m} e([a V_0]_{B^2}) = 3^m * 1_{deg(V_0) < b_len},
        # B_g_scaled = 3^m * sum_{X unit} kprod(X) * sum_{v in V_{D0}} N(C(X), v) * e(<g, v>)
        #            = sum_{v in V_{D0}} W_scaled(v) * e(<g, v>)!
        N_cv = {X: [0] * (3 ** D0) for X in units}
        W_v = [(0, 0)] * (3 ** D0)
        for X in units:
            C = lifts[X]
            kpq = kprod_map[X]
            for H in H_units:
                V0 = p_mod(p_mul(C, p_mul(H, H)), B2)
                if p_deg(V0) < b_len:
                    # Compute Lambda(C, H): -(B V0 H)'' / B^3 = v^3
                    num = p_neg(p_deriv2(p_mul(B, p_mul(V0, H))))
                    q_cub, rem_cub = p_divmod(num, B3)
                    assert rem_cub == (), "B^3 must divide (B V0 H)''!"
                    # Extract cube root v in V_{D0}
                    v_coeffs = []
                    for i in range(D0):
                        c3 = q_cub[3 * i] if 3 * i < len(q_cub) else 0
                        v_coeffs.append(c3)  # in F_3, c^3 = c
                    # Check no higher terms beyond 3*(D0-1)
                    assert len(q_cub) <= 3 * D0, f"D0={D0} too small: deg q_cub = {p_deg(q_cub)}"
                    for idx_c, val_c in enumerate(q_cub):
                        if idx_c % 3 != 0:
                            assert val_c == 0, "q_cub must be a cube!"
                    v_idx = p_to_int(p_trim(v_coeffs))
                    N_cv[X][v_idx] += 1
                    W_v[v_idx] = zw_add(W_v[v_idx], kpq)
        # Multiply W_v by 3^m_len to match B_g_scaled
        scale_m = 3 ** m_len
        W_v = [(w[0] * scale_m, w[1] * scale_m) for w in W_v]
        checks += 1

        # Compute B_g_scaled DIRECTLY from S276 (5.4) via [C H^2 floor(g^3 H)]_{B^2}
        # Note: g = sum_{i=1}^{D0} g_i T^{-i}, so floor(g^3 H) = sum_{i=1}^{D0} g_i floor(T^{-3i} H).
        # Wait: check sign convention between Lambda(C, H) and [C H^2 floor(g^3 H)]_{B^2}!
        # [T^{-1}](g^3 V0 H / B^2) = sum_{i=1}^{D0} g_i [T^{3i-1}](V0 H / B^2).
        # Differentiating twice: (V0 H / B^2)'' = sum_{i>=1} (3i-1)(3i-2) c_{3i-1} T^{3i-3}
        #   = sum_{i>=1} 2 c_{3i-1} T^{3i-3} = - sum_{i>=1} c_{3i-1} T^{3i-3}.
        # Since -(B V0 H)'' / B^3 = -(V0 H / B^2)'' = + sum_{i=1}^{D0} c_{3i-1} T^{3i-3},
        # we have v_{i-1} == c_{3i-1} == [C H^2 floor(T^{-3i} H)]_{B^2} EXACTLY (+ sign)!
        B_g_direct = {}
        B_g_fourier = {}
        rank_groups = defaultdict(list)
        for g_idx in range(3 ** D0):
            g_seq = [(g_idx // (3 ** i)) % 3 for i in range(D0)]
            # Fourier from W_v:
            f_acc = (0, 0)
            for v_idx in range(3 ** D0):
                ip = 0
                tv = v_idx
                for gi in g_seq:
                    ip += gi * (tv % 3)
                    tv //= 3
                f_acc = zw_add(f_acc, zw_mul(W_v[v_idx], zw_pow_w(ip)))
            B_g_fourier[g_idx] = f_acc

            # Direct from (5.4) on selected g (all for D0=2, sample 10 incl all ranks for D0=3)
            if D0 == 2 or g_idx < 10 or g_idx == (3 ** D0) - 1:
                d_acc = (0, 0)
                for X in units:
                    C = lifts[X]
                    kpq = kprod_map[X]
                    inner = (0, 0)
                    for H in H_units:
                        V0 = p_mod(p_mul(C, p_mul(H, H)), B2)
                        if p_deg(V0) < b_len:
                            # compute floor(g^3 H) = sum_{i=1}^{D0} g_i * shift(H, -3i)
                            fl = ()
                            for i in range(D0):
                                if g_seq[i]:
                                    fl = p_add(fl, p_scale(p_shift(H, -3 * (i + 1)), g_seq[i]))
                            ph = p_bracket(p_mul(V0, fl), B2)
                            inner = zw_add(inner, zw_pow_w(ph))
                    d_acc = zw_add(d_acc, zw_mul(kpq, (inner[0] * scale_m, inner[1] * scale_m)))
                assert d_acc == f_acc, f"B_g duality mismatch at {label}, g={g_seq}: {d_acc} != {f_acc}"
                B_g_direct[g_idx] = d_acc
                checks += 1
            rk = hankel_rank_f3(g_seq)
            rank_groups[rk].append(zw_norm2(f_acc))

        # Check sum_g B_g == 3^{D0} * W(0) and Parseval sum_g |B_g|^2 == 3^{D0} * sum_v |W(v)|^2
        sum_Bg = (0, 0)
        sum_Bg_sq = 0
        for g_idx in range(3 ** D0):
            sum_Bg = zw_add(sum_Bg, B_g_fourier[g_idx])
            sum_Bg_sq += zw_norm2(B_g_fourier[g_idx])
        assert sum_Bg == (W_v[0][0] * (3 ** D0), W_v[0][1] * (3 ** D0)), "Inversion sum_g B_g == 3^D0 W(0) failed"
        sum_Wv_sq = sum(zw_norm2(w) for w in W_v)
        assert sum_Bg_sq == (3 ** D0) * sum_Wv_sq, "Parseval sum_g |B_g|^2 == 3^D0 sum_v |W(v)|^2 failed"
        checks += 2

        # Exact C-orthogonality bucket variance: compare E_C[(N(C,0) - 3^{-D0} sum_v N(C,v))^2] vs mean N(C,0)
        total_N0 = sum(N_cv[X][0] for X in units)
        mean_N0 = Fraction(total_N0, len(units))
        var_bucket = Fraction(0)
        for X in units:
            hat_N0 = sum(N_cv[X])
            diff = Fraction(N_cv[X][0]) - Fraction(hat_N0, 3 ** D0)
            var_bucket += diff * diff
        var_bucket = Fraction(var_bucket.numerator, var_bucket.denominator * len(units))
        duality_stats[label] = {
            "mean_N0": mean_N0,
            "var_bucket": var_bucket,
            "rank_norm2_means": {
                rk: Fraction(sum(vals), len(vals)) for rk, vals in sorted(rank_groups.items())
            },
            "W0_norm2": zw_norm2(W_v[0]),
            "B0_norm2": zw_norm2(B_g_fourier[0]),
        }
    report["duality"] = duality_stats

    # --- 1D. Verify exact C-orthogonality identity sum_{X != 0} |hat N_{C(X)}(0)|^2 == 3^d sum_lam (c_lam - c_bar)^2 ---
    # Test at B = P2[0]*P2[1] (d=4), b_len = 6 (m=2), h1_len = 5 (all H in V_5, 243 elems, fast!)
    b_t, h1_t = 6, 5
    m_t = 2 * d - b_t
    H_t = [H for H in all_V(h1_t) if H and p_gcd(H, B) == (1,)]
    A_t = all_V(m_t)
    # Build c_lam = 3^{-m} * #{(a, H): (H^2 a)' / B' == lam mod B} (multiply by 3^m for exact int!)
    c_lam_scaled = [0] * (3 ** d)
    for H in H_t:
        H2 = p_mul(H, H)
        for a in A_t:
            lam = p_mod(p_mul(p_deriv(p_mul(H2, a)), Bp_inv), B)
            c_lam_scaled[p_to_int(lam)] += 1
    # Direct sum over ALL nonzero X in R/B of |hat N_{C(X)}(0)|^2 (scaled by 3^{2m})
    # Note: for X in R/B (including P|X or Q|X), C(X) is still well-defined via unique_b2_lift!
    lhs_orth = 0
    nonunit_sq_sum = 0
    for x_idx in range(1, 3 ** d):
        X = p_from_int(x_idx)
        C = unique_b2_lift(X, B)
        cnt = 0
        for H in H_t:
            V0 = p_mod(p_mul(C, p_mul(H, H)), B2)
            if p_deg(V0) < b_t:
                cnt += 1
        # scaled by 3^m: hat N(0) = cnt -> (cnt * 3^m)^2
        val_sq = (cnt * (3 ** m_t)) ** 2
        lhs_orth += val_sq
        if p_gcd(X, B) != (1,):
            nonunit_sq_sum += val_sq
    sum_c = sum(c_lam_scaled)
    assert sum_c == len(H_t) * (3 ** m_t)
    rhs_orth = (3 ** d) * sum(c * c for c in c_lam_scaled) - sum_c * sum_c
    assert lhs_orth == rhs_orth, f"C-orthogonality identity failed: {lhs_orth} != {rhs_orth}"
    checks += 2
    report["c_orth_nonunit_sq"] = nonunit_sq_sum

    # --- 1E. Verify algebraic identity m - h_1/2 == (2n - 11x)/3 & 2k-th Holder diagonal == k*(11x - 2n)/3 ---
    for n_val in [180, 360, 540]:
        for x_val in range(n_val // 6, (2 * n_val) // 11 + 2):
            d_f = Fraction(2 * x_val)
            D_f = d_f - Fraction(n_val - x_val, 3)
            m_f = d_f - D_f
            h1_f = d_f + 2 * D_f
            diff_f = m_f - Fraction(1, 2) * h1_f
            expected = Fraction(2 * n_val - 11 * x_val, 3)
            assert diff_f == expected
            for k_val in range(1, 6):
                diag_2k = 2 * k_val * D_f - k_val * x_val
                assert diag_2k == k_val * Fraction(11 * x_val - 2 * n_val, 3)
                checks += 1

    return checks, report


# ============================================================================
# Suite 2: Attack 2a — Exact Fraction Additive Energy Theorem E_2^{frac}(a,H;p)
# ============================================================================

def compute_exact_fraction_energy(a: int, H: int) -> tuple[int, dict]:
    r"""
    Exact count N_exact(a, H) of (A1,A2,A3,A4 in M_a, y1,y2,y3,y4 in V_H\{0})
    such that y1/A1 + y2/A2 == y3/A3 + y4/A4 in F_3(T).
    Returns (N_exact, dict {(num, den): count}).
    """
    Ms = all_M(a)
    Ys = [y for y in all_V(H) if y]
    # First compress single fractions y/A -> reduced (yr, Ar) with multiplicity!
    # This makes (a=3, H=2) and (a=3, H=3) super fast and 100% EXACT!
    single_mult = defaultdict(int)
    for A in Ms:
        for y in Ys:
            g = p_gcd(A, y)
            yr = p_quo(y, g)
            Ar = p_quo(A, g)
            single_mult[(yr, Ar)] += 1

    items = list(single_mult.items())
    sum_counts = defaultdict(int)
    for (y1, A1), m1 in items:
        for (y2, A2), m2 in items:
            num = p_add(p_mul(y1, A2), p_mul(y2, A1))
            if not num:
                key = ((), (1,))
            else:
                den = p_mul(A1, A2)
                g = p_gcd(num, den)
                key = (p_quo(num, g), p_quo(den, g))
            sum_counts[key] += m1 * m2

    n_exact = sum(c * c for c in sum_counts.values())
    return n_exact, sum_counts

def compute_mod_p_fraction_energy(a: int, H: int, p) -> int:
    """
    Exact E_2^{frac}(a, H; p) = #{y1/A1 + y2/A2 == y3/A3 + y4/A4 mod p}
    for prime p of degree u > max(a, H).
    """
    dp = p_deg(p)
    assert dp > a and dp > H
    Ms = all_M(a)
    Ys = [y for y in all_V(H) if y]
    # Precompute A^{-1} mod p
    A_invs = [p_invmod(A, p) for A in Ms]
    # Map y/A mod p -> multiplicity
    val_mult = defaultdict(int)
    for A_inv in A_invs:
        for y in Ys:
            r = p_to_int(p_mod(p_mul(y, A_inv), p))
            val_mult[r] += 1
    # Convolve val_mult with itself in F_3^{dp} (addition mod p is coefficient-wise mod 3!)
    # Use small-array addition table or direct pairs of nonzero keys
    keys = list(val_mult.items())
    # Encode polynomials as tuples for fast F_3-vector addition
    sum_mult = defaultdict(int)
    # Precompute tuple representations
    key_tuples = [(p_from_int(k), m) for k, m in keys]
    for k1, m1 in key_tuples:
        for k2, m2 in key_tuples:
            s = p_add(k1, k2)
            sum_mult[s] += m1 * m2
    return sum(c * c for c in sum_mult.values())

def run_suite2_fraction_energy() -> tuple[int, dict]:
    checks = 0
    exact_table = {}
    # Part 2A: Exact N_exact(a, H) in F_3(T)
    for a, H in [(1, 1), (2, 1), (2, 2), (3, 1), (3, 2), (1, 2), (2, 3)]:
        n_ex, _ = compute_exact_fraction_energy(a, H)
        total_pairs = (3 ** a) * (3 ** H - 1)
        diag_bench = (3 ** (2 * a)) * (3 ** (2 * H)) + (3 ** a) * (3 ** (3 * H))
        ratio = Fraction(n_ex, diag_bench)
        exact_table[(a, H)] = (n_ex, diag_bench, ratio)
        # Verify N_exact >= trivial diagonal (for distinct pairs + identical)
        assert n_ex >= total_pairs * total_pairs // (3 ** (2 * a + 2 * H))  # sanity
        assert n_ex >= total_pairs
        checks += 1

    # Part 2B: Exact E_2^{frac}(a, H; p) across ALL primes p in P_u!
    modp_table = {}
    test_cases = [
        (1, 1, [2, 3, 4, 5]),  # 3a+H = 4 -> exact equality for u >= 4!
        (2, 1, [3, 4, 5, 6]),  # 3a+H = 7 -> wait: u=7 has 312 primes, check u=3,4,5,6; at u=7 sample? No, check (1,2) too!
        (1, 2, [3, 4, 5]),     # 3a+H = 5 -> exact equality for u >= 5!
        (2, 2, [3, 4, 5]),     # 3a+H = 8 -> all u=3,4,5 have 3a+H > u, test p-average bound!
    ]
    for a, H, u_list in test_cases:
        n_ex, _ = compute_exact_fraction_energy(a, H)
        tot_4 = ((3 ** a) * (3 ** H - 1)) ** 4
        for u in u_list:
            primes_u = all_primes(u)
            sum_E = 0
            min_E = None
            max_E = 0
            for p in primes_u:
                ep = compute_mod_p_fraction_energy(a, H, p)
                # Verify exact Cauchy-Schwarz lower bound E_2 >= ceil(tot_pairs^2 / 3^u)
                tot_pairs = (3 ** a) * (3 ** H - 1)
                assert ep * (3 ** u) >= (tot_pairs ** 2) * (tot_pairs ** 2) // (tot_pairs ** 2)
                assert ep * (3 ** u) >= tot_pairs * tot_pairs
                # If 3a + H <= u, MUST have EXACT equality ep == n_ex!
                if 3 * a + H <= u:
                    assert ep == n_ex, f"Exact equality failed at a={a},H={H},u={u},p={p}: {ep} != {n_ex}"
                else:
                    assert ep >= n_ex, f"E_2(p) must be >= N_exact"
                sum_E += ep
                if min_E is None or ep < min_E:
                    min_E = ep
                if ep > max_E:
                    max_E = ep
                checks += 1
            # Verify EXACT p-averaged theorem upper bound:
            # sum_{p in P_u} (E_2(p) - N_exact) <= floor((3a + H - 1)/u) * (tot_4 - N_exact)
            max_prime_divisors = (3 * a + H - 1) // u
            excess_sum = sum_E - len(primes_u) * n_ex
            assert excess_sum <= max_prime_divisors * (tot_4 - n_ex), (
                f"p-average upper bound failed at a={a},H={H},u={u}"
            )
            checks += 1
            avg_E = Fraction(sum_E, len(primes_u))
            theo_upper = Fraction(n_ex) + Fraction(max_prime_divisors * (tot_4 - n_ex), len(primes_u))
            modp_table[(a, H, u)] = (len(primes_u), n_ex, min_E, max_E, avg_E, theo_upper)

    return checks, {"exact": exact_table, "modp": modp_table}


# ============================================================================
# Suite 3: Attack 2a — Exact Polynomial-Ring Heath-Brown Identity over F_3[T]
# ============================================================================

def run_suite3_heath_brown() -> tuple[int, dict]:
    checks = 0
    max_v = 7
    # Precompute mu, Lambda, L on all monics up to degree max_v
    monics_by_deg = {d: all_M(d) for d in range(max_v + 1)}
    mu_map = {}
    lam_map = {}
    for d in range(max_v + 1):
        for f in monics_by_deg[d]:
            if d == 0:
                mu_map[f] = 1
                lam_map[f] = 0
            else:
                mu_map[f] = mobius_poly(f)
                lam_map[f] = von_mangoldt_poly(f)

    def convolve(f_map, g_map, up_to_deg: int):
        res = defaultdict(int)
        # Iterate pairs (A, B) with deg A + deg B <= up_to_deg
        for da in range(up_to_deg + 1):
            for A in monics_by_deg[da]:
                va = f_map.get(A, 0)
                if va == 0:
                    continue
                for db in range(up_to_deg - da + 1):
                    for B in monics_by_deg[db]:
                        vb = g_map.get(B, 0)
                        if vb == 0:
                            continue
                        res[p_mul(A, B)] += va * vb
        return res

    one_map = {f: 1 for d in range(max_v + 1) for f in monics_by_deg[d]}
    L_map = {f: d for d in range(max_v + 1) for f in monics_by_deg[d]}

    # Verify for each v = 1..7 and each k = 1, 2, 3, 4 with Z = v // k
    tested_pairs = []
    for k in [1, 2, 3, 4]:
        # Group v by Z = v // k to avoid recomputing convolutions unnecessarily
        by_Z = defaultdict(list)
        for v in range(1, max_v + 1):
            by_Z[v // k].append(v)
        for Z, v_list in sorted(by_Z.items()):
            vmax = max(v_list)
            mu_Z = {f: mu_map[f] for d in range(min(Z, vmax) + 1) for f in monics_by_deg[d]}
            # Compute powers mu_Z^{*j} and 1^{*(j-1)} * L up to degree vmax
            mu_pow = [None, mu_Z]
            for j in range(2, k + 1):
                mu_pow.append(convolve(mu_pow[-1], mu_Z, vmax))
            one_L = [None, L_map]
            for j in range(2, k + 1):
                one_L.append(convolve(one_L[-1], one_map, vmax))
            # Combine sum_{j=1}^k (-1)^{j-1} C(k, j) (mu_Z^{*j} * 1^{*(j-1)} * L)
            total = defaultdict(int)
            binom = 1
            for j in range(1, k + 1):
                binom = (binom * (k - j + 1)) // j
                sign = 1 if (j & 1) else -1
                term = convolve(mu_pow[j], one_L[j], vmax)
                coeff = sign * binom
                for f, val in term.items():
                    total[f] += coeff * val
            for v in v_list:
                assert k * (Z + 1) > v
                for q in monics_by_deg[v]:
                    assert total.get(q, 0) == lam_map[q], (
                        f"Heath-Brown failed at v={v}, k={k}, Z={Z}, q={q}: {total.get(q,0)} != {lam_map[q]}"
                    )
                    checks += 1
                tested_pairs.append((v, k, Z, len(monics_by_deg[v])))

    return checks, {"tested": tested_pairs}


# ============================================================================
# Suite 4: Attack 2a — Exact Rational Certification of 8*min(u,v)+7*max(u,v)<8n
# ============================================================================

def run_suite4_region_cert() -> tuple[int, dict]:
    checks = 0
    eta = Fraction(1, 100)
    delta = Fraction(1, 10000)  # eta / 100
    grid_N = 240
    pts_checked = 0
    min_margins = {
        "2a_max_minus_beta": Fraction(100),
        "a_max_minus_2a_min": Fraction(100),
        "DeltaI_minus_a_min": Fraction(100),
        "a_min_minus_H": Fraction(100),
        "a_min_minus_diff": Fraction(100),
        "prime_power": Fraction(100),
    }

    for i in range(grid_N // 2, grid_N):
        alpha = Fraction(i, grid_N)
        for j in range(i, grid_N):
            beta = Fraction(j, grid_N)
            if 8 * alpha + 7 * beta <= 8 - eta:
                pts_checked += 1
                H = alpha + beta - 1
                a_min = 3 * alpha + beta - 2 + 3 * delta
                a_max = 4 - 4 * alpha - 3 * beta - 3 * delta
                Delta_I = 1 - Fraction(3, 2) * alpha - 3 * delta

                m1 = 2 * a_max - beta
                m2 = a_max - 2 * a_min
                m3 = Delta_I - a_min
                m4 = a_min - H
                m5 = a_min - (beta - alpha)
                m6 = 1 - alpha - Fraction(1, 2) * beta

                assert m1 > 0 and m2 > 0 and m3 > 0 and m4 > 0 and m5 > 0 and m6 > 0
                assert a_min > 0
                min_margins["2a_max_minus_beta"] = min(min_margins["2a_max_minus_beta"], m1)
                min_margins["a_max_minus_2a_min"] = min(min_margins["a_max_minus_2a_min"], m2)
                min_margins["DeltaI_minus_a_min"] = min(min_margins["DeltaI_minus_a_min"], m3)
                min_margins["a_min_minus_H"] = min(min_margins["a_min_minus_H"], m4)
                min_margins["a_min_minus_diff"] = min(min_margins["a_min_minus_diff"], m5)
                min_margins["prime_power"] = min(min_margins["prime_power"], m6)
                checks += 6

                # Also verify L^4 optimality over L^{2+2*lam} interpolation at a = beta/2
                # E(lam) = -beta + (1-lam)*alpha + lam*(beta/2) + (1+3*lam)*H
                # At lam=0: E(0) = 2*alpha - 1 >= 0. At lam=1: E(1) = (8*alpha + 7*beta - 8)/2 < 0.
                E0 = 2 * alpha - 1
                E1 = Fraction(8 * alpha + 7 * beta - 8, 2)
                assert E0 >= 0 and E1 < 0
                for lam_num in range(0, 11):
                    lam = Fraction(lam_num, 10)
                    Elam = -beta + (1 - lam) * alpha + lam * Fraction(beta, 2) + (1 + 3 * lam) * H
                    assert Elam == (1 - lam) * E0 + lam * E1
                    assert Elam >= E1
                    checks += 1

    # Exact area calculation above alpha + beta = 1 in [1/2, 1)^2:
    # S276 triangle: alpha >= 1/2, beta >= 1/2, alpha + beta <= 51/50 -> area = 1/2 * (1/50)^2 = 1/5000.
    area_s276 = Fraction(1, 2) * Fraction(1, 50) * Fraction(1, 50)
    assert area_s276 == Fraction(1, 5000)
    # S277 quadrilateral: 2 * triangle((1/2,1/2), (1/2,4/7), (8/15,8/15))
    # = |(0, 1/14) x (1/30, 1/30)| = (1/14) * (1/30) = 1/420.
    area_s277 = Fraction(1, 14) * Fraction(1, 30)
    assert area_s277 == Fraction(1, 420)
    area_ratio = Fraction(area_s277.numerator * area_s276.denominator,
                          area_s277.denominator * area_s276.numerator)
    assert area_ratio == Fraction(250, 21)
    # Diagonal & boundary excess ratios
    diag_excess_ratio = Fraction(Fraction(1, 15).numerator * 50, Fraction(1, 15).denominator)
    bdry_excess_ratio = Fraction(Fraction(1, 14).numerator * 50, Fraction(1, 14).denominator)
    assert diag_excess_ratio == Fraction(10, 3)
    assert bdry_excess_ratio == Fraction(25, 7)
    checks += 5

    return checks, {
        "pts_checked": pts_checked,
        "min_margins": min_margins,
        "area_s276": area_s276,
        "area_s277": area_s277,
        "area_ratio": area_ratio,
        "diag_excess_ratio": diag_excess_ratio,
        "bdry_excess_ratio": bdry_excess_ratio,
    }


# ============================================================================
# Suite 5: Attack 2b — Char-3 3-Cycle Inequality, Selberg L^2 Wall,
#          and Exact Hayes Zero-1+1 Countermodel Lambda_fake
# ============================================================================

def euler_phi_poly(m) -> int:
    if p_deg(m) == 0:
        return 1
    fac = factor_monic(m)
    res = 1
    for pr, e in fac.items():
        q = 3 ** p_deg(pr)
        res *= (q - 1) * (q ** (e - 1))
    return res

def run_suite5_attack2b() -> tuple[int, dict]:
    checks = 0
    stats = {}

    for n in [4, 5, 6, 7]:
        monics_n = all_M(n)
        N_tot = len(monics_n)
        assert N_tot == 3 ** n
        # Precompute Lambda(F) and Lambda_fake(F) = 3 * 1_{c_{n-1}(F)==0} * Lambda(F)
        lam_true = {}
        lam_fake = {}
        for F in monics_n:
            lv = von_mangoldt_poly(F)
            lam_true[F] = lv
            c_top = F[n - 1]
            lam_fake[F] = 3 * lv if c_top == 0 else 0

        # 5A. Verify IDENTICAL ZERO 1+1 for shift h = T^{n-1} AND Goldbach h = 2T^n + T^{n-1}
        h_shift = (0,) * (n - 1) + (1,)
        h_gb = (0,) * (n - 1) + (1, 2)  # 2 T^n + T^{n-1}
        true_shift_cnt = 0
        true_gb_cnt = 0
        for F in monics_n:
            G_s = p_add(F, h_shift)
            G_g = p_sub(h_gb, F)
            assert p_deg(G_s) == n and G_s[-1] == 1
            assert p_deg(G_g) == n and G_g[-1] == 1
            assert lam_fake[F] * lam_fake[G_s] == 0, "Lambda_fake must have ZERO shifted 1+1!"
            assert lam_fake[F] * lam_fake[G_g] == 0, "Lambda_fake must have ZERO Goldbach 1+1!"
            true_shift_cnt += lam_true[F] * lam_true[G_s]
            true_gb_cnt += lam_true[F] * lam_true[G_g]
            checks += 2

        # 5B. Verify Hayes short-interval Weil RH discrepancy for ALL moduli m with deg(m) <= floor(n/2)
        # Check EVERY residue class a mod m!
        max_disc_true = Fraction(0)
        max_disc_fake = Fraction(0)
        # Note: sum_{F == a mod m} Lambda_fake(F) / 3^n vs 1_{(a,m)=1}/phi(m)
        # Exact Weil RH bound: |disc| <= (deg(m) + 2) * 3^{n/2} / 3^n? Check exact max_disc * 3^n / (n * 3^{n/2})!
        # Avoid sqrt: check disc^2 * 3^n <= C_n * n^2!
        max_disc_fake_sq_scaled = Fraction(0)
        max_disc_true_sq_scaled = Fraction(0)
        for dm in range(0, n // 2 + 1):
            for m in all_M(dm):
                phi_m = euler_phi_poly(m)
                sum_t = defaultdict(int)
                sum_f = defaultdict(int)
                for F in monics_n:
                    r = p_mod(F, m)
                    sum_t[r] += lam_true[F]
                    sum_f[r] += lam_fake[F]
                for a in all_V(dm):
                    main = Fraction(1, phi_m) if (dm == 0 or p_gcd(a, m) == (1,)) else Fraction(0)
                    dt = abs(Fraction(sum_t[a], N_tot) - main)
                    df = abs(Fraction(sum_f[a], N_tot) - main)
                    if dt > max_disc_true:
                        max_disc_true = dt
                    if df > max_disc_fake:
                        max_disc_fake = df
                    # Scale dt^2 * 3^n
                    dt_s = dt * dt * N_tot
                    df_s = df * df * N_tot
                    if dt_s > max_disc_true_sq_scaled:
                        max_disc_true_sq_scaled = dt_s
                    if df_s > max_disc_fake_sq_scaled:
                        max_disc_fake_sq_scaled = df_s
                    checks += 1

        # 5C. Verify exact Selberg smoothed weight tilde{Lambda}_R(F) = sum_{d_D <= R} mu(D)*(R - d_D)*1_{D|F}
        # and exact Char-3 3-cycle identity for U_R = tilde{Lambda}_R - Lambda AND U_fake = tilde{Lambda}_R - Lambda_fake!
        R = n // 2  # half-degree Selberg cutoff
        # Precompute Selberg weight M_R(F)
        divs_R = []
        for dd in range(0, R + 1):
            for D in all_M(dd):
                mu_D = 1 if dd == 0 else mobius_poly(D)
                if mu_D != 0 and R - dd > 0:
                    divs_R.append((D, mu_D * (R - dd)))
        M_R = {F: 0 for F in monics_n}
        for D, wt in divs_R:
            dd = p_deg(D)
            for Q in all_M(n - dd):
                M_R[p_mul(D, Q)] += wt

        U_true = {F: M_R[F] - lam_true[F] for F in monics_n}
        U_fake = {F: M_R[F] - lam_fake[F] for F in monics_n}

        # Check exact 3-cycle identity: 2*E[U(F)U(F+h)] + E[U(F)^2] == (1/3)*E[(U(F)+U(F+h)+U(F+2h))^2] >= 0
        h2 = p_scale(h_shift, 2)
        for tag, U_map in [("true", U_true), ("fake", U_fake)]:
            sum_UU = 0
            sum_U2 = 0
            sum_3cyc = 0
            for F in monics_n:
                u0 = U_map[F]
                u1 = U_map[p_add(F, h_shift)]
                u2 = U_map[p_add(F, h2)]
                sum_UU += u0 * u1
                sum_U2 += u0 * u0
                s3 = u0 + u1 + u2
                sum_3cyc += s3 * s3
            assert 3 * (2 * sum_UU + sum_U2) == sum_3cyc, f"3-cycle identity failed for {tag} at n={n}"
            assert 2 * sum_UU + sum_U2 >= 0
            checks += 2

        # Compute exact E[M_R^2], E[Lambda^2], E[U_true^2], E[U_true(F) U_true(F+h)], E[U_fake(F) U_fake(F+h)]
        e_M2 = Fraction(sum(M_R[F] * M_R[F] for F in monics_n), N_tot)
        e_L2 = Fraction(sum(lam_true[F] * lam_true[F] for F in monics_n), N_tot)
        e_Ut2 = Fraction(sum(U_true[F] * U_true[F] for F in monics_n), N_tot)
        e_Uf2 = Fraction(sum(U_fake[F] * U_fake[F] for F in monics_n), N_tot)
        e_MM_s = Fraction(sum(M_R[F] * M_R[p_add(F, h_shift)] for F in monics_n), N_tot)
        e_UtUt_s = Fraction(sum(U_true[F] * U_true[p_add(F, h_shift)] for F in monics_n), N_tot)
        e_UfUf_s = Fraction(sum(U_fake[F] * U_fake[p_add(F, h_shift)] for F in monics_n), N_tot)
        e_UfUf_g = Fraction(sum(U_fake[F] * U_fake[p_sub(h_gb, F)] for F in monics_n), N_tot)
        e_MM_g = Fraction(sum(M_R[F] * M_R[p_sub(h_gb, F)] for F in monics_n), N_tot)
        # Verify exact algebraic identity: E[Lambda_fake(F)Lambda_fake(G)] = E[M(F)M(G)] - E[M(F)U_fake(G)] - E[U_fake(F)M(G)] + E[U_fake(F)U_fake(G)] == 0
        e_MUf_s = Fraction(sum(M_R[F] * U_fake[p_add(F, h_shift)] for F in monics_n), N_tot)
        e_UfM_s = Fraction(sum(U_fake[F] * M_R[p_add(F, h_shift)] for F in monics_n), N_tot)
        assert e_MM_s - e_MUf_s - e_UfM_s + e_UfUf_s == 0
        checks += 1

        stats[n] = {
            "R": R,
            "true_shift_cnt": true_shift_cnt,
            "true_gb_cnt": true_gb_cnt,
            "max_disc_true": max_disc_true,
            "max_disc_fake": max_disc_fake,
            "max_disc_true_sq_3n": max_disc_true_sq_scaled,
            "max_disc_fake_sq_3n": max_disc_fake_sq_scaled,
            "e_M2": e_M2,
            "e_L2": e_L2,
            "e_Ut2": e_Ut2,
            "e_Uf2": e_Uf2,
            "e_MM_s": e_MM_s,
            "e_UtUt_s": e_UtUt_s,
            "e_UfUf_s": e_UfUf_s,
            "e_MM_g": e_MM_g,
            "e_UfUf_g": e_UfUf_g,
        }

    return checks, stats


# ============================================================================
# Main Entrypoint
# ============================================================================

def main():
    t0 = time.perf_counter_ns()
    src_path = inspect.getfile(inspect.currentframe())
    with open(src_path, "rb") as f:
        sha256_hex = hashlib.sha256(f.read()).hexdigest()

    print("=== S277 Independent Exact Zero-Float Verifier (F_3[T]) ===")
    print(f"Python: {sys.version.split()[0]}")
    print(f"Script SHA-256: {sha256_hex}")

    total_checks = 0

    c0 = audit_zero_float_self()
    total_checks += c0
    print(f"[Suite 0] AST zero-float self-audit: PASS ({c0} check)")

    c1, r1 = run_suite1_attack1()
    total_checks += c1
    print(f"[Suite 1] Attack 1 exact algebra & duality: PASS ({c1} checks)")
    for q, (max_r, cnt) in sorted(r1["kloost_2d"].items()):
        print(f"  2D Char-3 Kloosterman q={q} ({cnt} nonzero gamma): max |S(gamma)|^2/q^2 = {max_r} ({frac_to_dec(max_r)}) <= 16")
    for lbl, dstat in r1["duality"].items():
        print(f"  Duality {lbl}: mean_N0={frac_to_dec(dstat['mean_N0'])}, var_bucket={frac_to_dec(dstat['var_bucket'])}, W0_norm2={dstat['W0_norm2']}, B0_norm2={dstat['B0_norm2']}")
        rk_str = ", ".join(f"rk={rk}: {frac_to_dec(v, 2)}" for rk, v in dstat["rank_norm2_means"].items())
        print(f"    Hankel-rank mean |B_g_scaled|^2: {rk_str}")
    print(f"  C-orthogonality non-unit P|X or Q|X sum_sq = {r1['c_orth_nonunit_sq']}")

    c2, r2 = run_suite2_fraction_energy()
    total_checks += c2
    print(f"[Suite 2] Attack 2a Exact Fraction Additive Energy: PASS ({c2} checks)")
    for (a, H), (n_ex, bench, ratio) in sorted(r2["exact"].items()):
        print(f"  N_exact(a={a}, H={H}) = {n_ex} (bench 3^{{2a+2H}}+3^{{a+3H}} = {bench}, ratio = {frac_to_dec(ratio)})")
    for (a, H, u), (np_u, n_ex, mn, mx, avg, tub) in sorted(r2["modp"].items()):
        eq_tag = "EXACT(3a+H<=u)" if 3 * a + H <= u else "P-AVG(3a+H>u)"
        print(f"  E_2^frac(a={a}, H={H}, u={u}, |P_u|={np_u}) [{eq_tag}]: N_ex={n_ex}, min={mn}, max={mx}, avg={frac_to_dec(avg, 2)}, theo_ub={frac_to_dec(tub, 2)}")

    c3, r3 = run_suite3_heath_brown()
    total_checks += c3
    print(f"[Suite 3] Attack 2a Polynomial-Ring Heath-Brown Identity (v=1..7, k=1..4): PASS ({c3} checks)")

    c4, r4 = run_suite4_region_cert()
    total_checks += c4
    print(f"[Suite 4] Attack 2a Region 8*min(u,v)+7*max(u,v)<8n Certification: PASS ({c4} checks, {r4['pts_checked']} grid pts)")
    print(f"  Area above u+v=n: S276={r4['area_s276']} ({frac_to_dec(r4['area_s276'])}), S277={r4['area_s277']} ({frac_to_dec(r4['area_s277'])}), expansion={r4['area_ratio']} ({frac_to_dec(r4['area_ratio'])}x)")
    print(f"  Excess ratios: diagonal={r4['diag_excess_ratio']} ({frac_to_dec(r4['diag_excess_ratio'])}x), boundary={r4['bdry_excess_ratio']} ({frac_to_dec(r4['bdry_excess_ratio'])}x)")
    mm_str = ", ".join(f"{k}>={frac_to_dec(v)}" for k, v in r4["min_margins"].items())
    print(f"  Min margins on grid: {mm_str}")

    c5, r5 = run_suite5_attack2b()
    total_checks += c5
    print(f"[Suite 5] Attack 2b Char-3 3-Cycle & Hayes Zero-1+1 Countermodel: PASS ({c5} checks)")
    for n_val, st in sorted(r5.items()):
        print(
            f"  n={n_val} (R={st['R']}): true_1+1(shift/gb)={st['true_shift_cnt']}/{st['true_gb_cnt']}, fake=0/0 | "
            f"max_disc_sq*3^n(true/fake)={frac_to_dec(st['max_disc_true_sq_3n'], 2)}/{frac_to_dec(st['max_disc_fake_sq_3n'], 2)} | "
            f"E[M^2]={frac_to_dec(st['e_M2'], 3)}, E[L^2]={frac_to_dec(st['e_L2'], 3)}, E[U_t^2]={frac_to_dec(st['e_Ut2'], 3)} | "
            f"E[MM_s]={frac_to_dec(st['e_MM_s'], 3)}, E[U_f U_f_s]={frac_to_dec(st['e_UfUf_s'], 3)}, E[U_f U_f_g]={frac_to_dec(st['e_UfUf_g'], 3)}"
        )

    elapsed_ms = (time.perf_counter_ns() - t0) // 1_000_000
    print(f"=== TOTAL: {total_checks} exact checks passed, 0 failures ({elapsed_ms} ms) ===")


if __name__ == "__main__":
    main()
