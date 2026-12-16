"""Zero-float sanity verification for adversarial audit of S278 §§0-4, 8, 11.1."""
from itertools import product

Q = 3

def poly_trim(a):
    a = list(a)
    while a and a[-1] % Q == 0:
        a.pop()
    return tuple(c % Q for c in a)

def poly_deg(a):
    return len(a) - 1

def poly_add(a, b):
    n = max(len(a), len(b))
    res = [( (a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0) ) % Q for i in range(n)]
    return poly_trim(res)

def poly_sub(a, b):
    n = max(len(a), len(b))
    res = [( (a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0) ) % Q for i in range(n)]
    return poly_trim(res)

def poly_mul(a, b):
    if not a or not b:
        return ()
    res = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            res[i + j] = (res[i + j] + x * y) % Q
    return poly_trim(res)

def poly_divmod(a, b):
    a = list(a)
    db = poly_deg(b)
    inv_lb = pow(b[-1], Q - 2, Q)
    q = [0] * max(0, len(a) - db)
    while len(a) - 1 >= db and a:
        d = len(a) - 1 - db
        c = (a[-1] * inv_lb) % Q
        q[d] = c
        for i in range(len(b)):
            a[d + i] = (a[d + i] - c * b[i]) % Q
        while a and a[-1] == 0:
            a.pop()
    return poly_trim(q), poly_trim(a)

def poly_gcd(a, b):
    while b:
        _, r = poly_divmod(a, b)
        a, b = b, r
    if not a:
        return ()
    inv_l = pow(a[-1], Q - 2, Q)
    return tuple((c * inv_l) % Q for c in a)

def monics(d):
    if d == 0:
        return [(1,)]
    return [tuple(list(c) + [1]) for c in product(range(Q), repeat=d)]

def is_irred(p):
    d = poly_deg(p)
    if d <= 0:
        return False
    for k in range(1, d // 2 + 1):
        for q in monics(k):
            if poly_divmod(p, q)[1] == ():
                return False
    return True

def factorize(f):
    res = {}
    rem = f
    d = 1
    while poly_deg(rem) >= 2 * d:
        for p in monics(d):
            if not is_irred(p):
                continue
            while True:
                q, r = poly_divmod(rem, p)
                if r == ():
                    res[p] = res.get(p, 0) + 1
                    rem = q
                else:
                    break
        d += 1
    if poly_deg(rem) > 0:
        res[rem] = res.get(rem, 0) + 1
    return res

def mu_fn(f):
    fac = factorize(f)
    for e in fac.values():
        if e >= 2:
            return 0
    return -1 if (len(fac) % 2 == 1) else 1

def lam_fn(f):
    fac = factorize(f)
    tot = sum(fac.values())
    return -1 if (tot % 2 == 1) else 1

def Lambda_fn(f):
    fac = factorize(f)
    if len(fac) == 1:
        p = next(iter(fac))
        return poly_deg(p)
    return 0

def divisors(f):
    fac = list(factorize(f).items())
    res = [(1,)]
    for p, e in fac:
        new_res = []
        pw = (1,)
        for k in range(e + 1):
            for x in res:
                new_res.append(poly_mul(x, pw))
            pw = poly_mul(pw, p)
        res = new_res
    return res

def test_section2_and_3():
    # 1. Test rough-semigroup Vaughan (2.4) and mu*R_Z = mu * 1_smooth on all monics deg <= 5
    h = (1, 0, 1)  # T^2 + 1
    Z = 1
    U = 2
    def R_Z(f):
        fac = factorize(f)
        for p in fac:
            if poly_deg(p) <= Z or poly_divmod(h, p)[1] == ():
                return 0
        return 1
    def is_smooth(f):
        fac = factorize(f)
        for p in fac:
            if not (poly_deg(p) <= Z or poly_divmod(h, p)[1] == ()):
                return 0
        return 1

    for d in range(6):
        for F in monics(d):
            # Test mu*R_Z == mu * 1_smooth
            lhs = mu_fn(F) * R_Z(F)
            rhs = sum(mu_fn(div) * is_smooth(poly_divmod(F, div)[0]) for div in divisors(F))
            assert lhs == rhs, f"mu*R_Z mismatch at {F}: {lhs} != {rhs}"

            # Test Vaughan (2.4)
            lhs_v = Lambda_fn(F) * R_Z(F)
            t1 = sum(mu_fn(D) * R_Z(D) * poly_deg(poly_divmod(F, D)[0]) * R_Z(poly_divmod(F, D)[0])
                     for D in divisors(F) if poly_deg(D) <= U)
            t2 = 0
            for d1 in divisors(F):
                if poly_deg(d1) > U:
                    continue
                rem1 = poly_divmod(F, d1)[0]
                for d2 in divisors(rem1):
                    if poly_deg(d2) > U:
                        continue
                    d3 = poly_divmod(rem1, d2)[0]
                    t2 += mu_fn(d1) * R_Z(d1) * R_Z(d3) * Lambda_fn(d2) * R_Z(d2)
            t3 = Lambda_fn(F) * R_Z(F) if poly_deg(F) <= U else 0
            t4 = 0
            for m in divisors(F):
                if poly_deg(m) <= U:
                    continue
                k = poly_divmod(F, m)[0]
                if poly_deg(k) <= U:
                    continue
                b_k = R_Z(k) * sum(Lambda_fn(l) for l in divisors(k) if poly_deg(l) > U)
                t4 += mu_fn(m) * R_Z(m) * b_k
            rhs_v = t1 - t2 + t3 + t4
            assert lhs_v == rhs_v, f"Vaughan mismatch at {F}: {lhs_v} != {rhs_v}"
    print("CHECK 1 PASS: mu*R_Z = mu * 1_smooth and Vaughan (2.4) exact on all deg <= 5.")

def test_section4_star_and_psi():
    # Test §4 identities including j=0 (lambda_0 = -1, deg H = n, H non-monic) and (f1, H) > 1
    n = 4
    y = 3
    L = 2
    # Reflection case: lambda_0 = -1, H = h = 2 T^4 + T^2 + 2 T + 1 (non-monic, deg 4 => j=0)
    H = (1, 2, 1, 0, 2)
    h_star = poly_deg(H)
    j = n - h_star
    assert j == 0
    # Choose f1 sharing a factor with H! Note H(1) = 1+2+1+2 = 6 = 0 mod 3, so (T - 1) | H
    f1 = poly_mul((2, 1), (1, 1))  # (T-1)(T+1) = T^2 - 1, shares T-1 with H!
    assert poly_deg(poly_gcd(f1, H)) == 1
    c1 = (1, 2)  # 2T + 1, deg < 2

    # Compute Laurent expansion of c1/f1 up to T^{-y-2}
    # c1/f1 = sum_{r>=1} coeff_r T^{-r}
    # In F_3[[x]] where x = T^{-1}: c1(x^{-1})/f1(x^{-1}) = x^{deg f1 - deg c1} c1*(x)/f1*(x)
    def poly_rev(p, d):
        # x^d p(x^{-1}) as list of coeffs of x^0 .. x^d
        return [p[d - i] if (d - i) < len(p) else 0 for i in range(d + 1)]

    def series_div(num, den, N):
        # num / den mod x^N, den[0] != 0
        inv0 = pow(den[0], Q - 2, Q)
        out = [0] * N
        for i in range(N):
            s = num[i] if i < len(num) else 0
            for k in range(1, min(i + 1, len(den))):
                s = (s - den[k] * out[i - k]) % Q
            out[i] = (s * inv0) % Q
        return out

    # c1/f1 in x = T^{-1}: (x^2 c1(x^{-1})) / (x^2 f1(x^{-1}))
    # Note: c1 = 2T + 1 => x^2 c1(x^{-1}) = 2x + x^2
    num_c1 = poly_rev(c1, poly_deg(f1))
    den_f1 = poly_rev(f1, poly_deg(f1))
    laurent_c1f1 = series_div(num_c1, den_f1, y + 3)  # coeff of x^r = T^{-r}
    assert laurent_c1f1[0] == 0

    # eta has first y - L = 1 digit zero, nonzero in T^{-2}, T^{-3}
    eta = [0, 0, 2, 1]  # 2 T^{-2} + 1 T^{-3}
    # xi truncated to V_y^vee (T^{-1}..T^{-y})
    xi = [(laurent_c1f1[r] + (eta[r] if r < len(eta) else 0)) % Q for r in range(y + 1)]

    def bracket_Tm1(xi_vec, poly):
        # [T^{-1}] (xi * poly) where xi_vec[r] is coeff of T^{-r}
        s = 0
        for r in range(1, len(xi_vec)):
            m = r - 1
            if m < len(poly):
                s = (s + xi_vec[r] * poly[m]) % Q
        return s

    # Verify (1): on all b in M_y coprime to f1, bracket_Tm1(-xi, b) depends ONLY on S(b) = (b mod f1, b* mod x^{L+1})
    seen_S = {}
    for b in monics(y):
        if poly_gcd(b, f1) != (1,):
            continue
        b_mod_f1 = poly_divmod(b, f1)[1]
        b_star_L = tuple(poly_rev(b, y)[:L + 1])
        key = (b_mod_f1, b_star_L)
        val = (-bracket_Tm1(xi, b)) % Q
        if key in seen_S:
            assert seen_S[key] == val, f"psi(-xi b) not determined by S(b) at {b}"
        else:
            seen_S[key] = val

    # Verify (2): X*(x) - (X')*(x) = x^j H*(x) x^y t(x^{-1}) and psi(xi t) determined by Gamma(X), Gamma(X')
    Hf1 = poly_mul(H, f1)
    H_star = poly_rev(H, h_star)
    seen_G = {}
    # Test all t in V_y and several X' in M_{n+y} coprime to Hf1
    X_list = [x for x in monics(n + y) if poly_gcd(x, Hf1) == (1,)][:60]
    t_list = [poly_trim(c) for c in product(range(Q), repeat=y)]
    for Xp in X_list:
        for t in t_list:
            X = poly_add(Xp, poly_mul(H, t))
            if poly_deg(X) != n + y or X[-1] != 1:
                continue
            if poly_gcd(X, Hf1) != (1,):
                continue
            # Check star identity
            Xs = poly_rev(X, n + y)
            Xps = poly_rev(Xp, n + y)
            diff_star = [(Xs[i] - Xps[i]) % Q for i in range(n + y + 1)]
            # RHS = x^j * H_star * (x^y t(x^{-1}))
            t_rev = poly_rev(t, y)
            rhs = [0] * (n + y + 1)
            for a_i, ca in enumerate(H_star):
                for b_i, cb in enumerate(t_rev):
                    if j + a_i + b_i <= n + y:
                        rhs[j + a_i + b_i] = (rhs[j + a_i + b_i] + ca * cb) % Q
            assert diff_star == rhs, f"Star identity failed!"

            # Check Gamma(X), Gamma(X') determine bracket_Tm1(xi, t)
            gX = (poly_divmod(X, Hf1)[1], tuple(Xs[:j + L + 1]))
            gXp = (poly_divmod(Xp, Hf1)[1], tuple(Xps[:j + L + 1]))
            val = bracket_Tm1(xi, t)
            key = (gX, gXp)
            if key in seen_G:
                assert seen_G[key] == val, f"psi(xi t) not determined by Gamma!"
            else:
                seen_G[key] = val
    print(f"CHECK 2 PASS: §4 star identity, S(b)-determination ({len(seen_S)} classes), and Gamma-determination ({len(seen_G)} pairs) verified with j=0, non-monic H, (f1,H)>1.")

def test_exact_2_2():
    # Test (2.2) with 3 disjoint "segments" of primes of degrees 1, 2, 3 (no h excluded) and K=2
    from itertools import combinations
    from math import comb
    segs = [[p for p in monics(d) if is_irred(p)] for d in (1, 2, 3)]
    K = 2
    for fname, fn in [("mu", mu_fn), ("lambda_L", lam_fn)]:
        for d in range(1, 6):
            for G in monics(d):
                fac = factorize(G)
                # skip if divisible by square of segment prime (all primes deg <= 3 here)
                if any(poly_deg(p) <= 3 and e >= 2 for p, e in fac.items()):
                    continue
                nu = [sum(1 for p in seg if p in fac) for seg in segs]
                rG = sum(1 for x in nu if x > 0)
                lhs = fn(G) if rG >= K else 0
                rhs_num = 0
                from fractions import Fraction
                rhs = Fraction(0)
                for I in combinations(range(3), K):
                    # iterate a in A_I with a | G
                    choices = [[p for p in segs[i] if p in fac] for i in I]
                    for tup in product(*choices):
                        a = (1,)
                        for p in tup:
                            a = poly_mul(a, p)
                        L, rem = poly_divmod(G, a)
                        assert rem == ()
                        facL = factorize(L)
                        nuL = [sum(1 for p in seg if p in facL) for seg in segs]
                        c_out = sum(1 for i in range(3) if i not in I and nuL[i] > 0)
                        denom = comb(K + c_out, K)
                        for i in I:
                            denom *= (1 + nuL[i])
                        rhs += Fraction(((-1) ** K) * fn(L), denom)
                assert rhs == lhs, f"(2.2) failed for {fname} at {G}: {lhs} != {rhs}"
    print("CHECK 3 PASS: Exact identity (2.2) verified for BOTH mu and lambda_L on all deg <= 5.")

if __name__ == "__main__":
    test_section2_and_3()
    test_section4_star_and_psi()
    test_exact_2_2()
