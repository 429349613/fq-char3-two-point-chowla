"""Adversarial exact (zero-float) verification of key algebraic/combinatorial
identities in S278 §§5-7 over F_3[T]."""

from fractions import Fraction
from itertools import product

Q = 3

def p_trim(a):
    a = [c % Q for c in a]
    while a and a[-1] == 0:
        a.pop()
    return tuple(a)

def p_deg(a):
    return len(a) - 1  # -1 for 0

def p_add(a, b):
    n = max(len(a), len(b))
    res = [((a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)) % Q for i in range(n)]
    return p_trim(res)

def p_sub(a, b):
    n = max(len(a), len(b))
    res = [((a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0)) % Q for i in range(n)]
    return p_trim(res)

def p_mul(a, b):
    if not a or not b:
        return ()
    res = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                res[i + j] = (res[i + j] + x * y) % Q
    return p_trim(res)

def p_divmod(a, b):
    assert b, "div by 0"
    a = list(a)
    db = len(b) - 1
    inv_lb = pow(b[-1], -1, Q)
    if len(a) - 1 < db:
        return (), p_trim(a)
    q = [0] * (len(a) - db)
    for i in range(len(a) - 1, db - 1, -1):
        if a[i] != 0:
            c = (a[i] * inv_lb) % Q
            q[i - db] = c
            for j in range(db + 1):
                a[i - db + j] = (a[i - db + j] - c * b[j]) % Q
    return p_trim(q), p_trim(a)

def p_mod(a, b):
    return p_divmod(a, b)[1]

def p_gcd(a, b):
    while b:
        a, b = b, p_mod(a, b)
    if not a:
        return ()
    inv_l = pow(a[-1], -1, Q)
    return tuple((c * inv_l) % Q for c in a)

def p_extgcd(a, b):
    """Returns (g, x, y) with a*x + b*y = g, g monic."""
    x0, x1 = (1,), ()
    y0, y1 = (), (1,)
    while b:
        q, r = p_divmod(a, b)
        a, b = b, r
        x0, x1 = x1, p_sub(x0, p_mul(q, x1))
        y0, y1 = y1, p_sub(y0, p_mul(q, y1))
    if a:
        inv_l = pow(a[-1], -1, Q)
        a = tuple((c * inv_l) % Q for c in a)
        x0 = tuple((c * inv_l) % Q for c in x0)
        y0 = tuple((c * inv_l) % Q for c in y0)
    return a, x0, y0

def p_invmod(a, m):
    g, x, _ = p_extgcd(a, m)
    assert g == (1,), f"not invertible: gcd={g}"
    return p_mod(x, m)

def all_V(d):
    """All polynomials in V_d (deg < d)."""
    if d <= 0:
        return [()]
    return [p_trim(c) for c in product(range(Q), repeat=d)]

def all_M(d):
    """All monic polynomials of degree d."""
    return [p_trim(list(c) + [1]) for c in product(range(Q), repeat=d)]

def t_inv_coeff(num, den):
    """Coefficient of T^{-1} in rational function num/den in F_3((T^{-1}))."""
    _, r = p_divmod(num, den)
    if not r:
        return 0
    if p_deg(r) < p_deg(den) - 1:
        return 0
    # deg(r) == deg(den) - 1
    return (r[-1] * pow(den[-1], -1, Q)) % Q

# Exact arithmetic in Z[omega] where omega^2 + omega + 1 = 0
def z_add(a, b):
    return (a[0] + b[0], a[1] + b[1])

def z_mul(a, b):
    # (a0 + a1 w)(b0 + b1 w) = (a0 b0 - a1 b1) + (a0 b1 + a1 b0 - a1 b1) w
    return (a[0]*b[0] - a[1]*b[1], a[0]*b[1] + a[1]*b[0] - a[1]*b[1])

def z_norm2(a):
    # |a0 + a1 w|^2 = a0^2 - a0 a1 + a1^2
    return a[0]*a[0] - a[0]*a[1] + a[1]*a[1]

OMEGA_POW = [(1, 0), (0, 1), (-1, -1)]

def psi_val(num, den):
    return OMEGA_POW[t_inv_coeff(num, den)]

def tau3_poly(u):
    # Count ordered triples (d1, d2, d3) of monic polynomials with d1*d2*d3 = u
    deg = p_deg(u)
    monics = []
    for d in range(deg + 1):
        monics.extend(all_M(d))
    cnt = 0
    for d1 in monics:
        q1, r1 = p_divmod(u, d1)
        if r1:
            continue
        for d2 in monics:
            q2, r2 = p_divmod(q1, d2)
            if not r2 and q2 and q2[-1] == 1:
                cnt += 1
    return cnt

# ==========================================================
# TEST 1: Kloosterman 4th moment & orbit size (6.2)
# ==========================================================
print("=== TEST 1: Kloosterman 4th moment & orbit size ===")
test_moduli = [
    (0, 0, 1),          # T^2 (non-squarefree!)
    (0, 0, 0, 1),       # T^3 (high prime power!)
    (0, 1, 1),          # T(T+1)
    (0, 0, 1, 1),       # T^2(T+1) (mixed!)
    (1, 0, 1),          # T^2 + 1 (irreducible)
]
for u in test_moduli:
    du = p_deg(u)
    size_u = Q ** du
    elems = all_V(du)
    units = [x for x in elems if p_gcd(x, u) == (1,)]
    invs = {x: p_invmod(x, u) for x in units}
    kl = {}
    mom4 = 0
    for r in elems:
        for t in elems:
            s = (0, 0)
            for x in units:
                num = p_add(p_mul(r, x), p_mul(t, invs[x]))
                s = z_add(s, psi_val(num, u))
            kl[(r, t)] = s
            n2 = z_norm2(s)
            mom4 += n2 * n2
    t3 = tau3_poly(u)
    bound = t3 * (size_u ** 4)
    assert mom4 <= bound, f"4th moment exceeded for {u}: {mom4} > {bound}"
    # Check orbit invariance and exact orbit size phi(u / (r, t, u))
    for r in elems:
        for t in elems:
            orb = set()
            for a in units:
                ra = p_mod(p_mul(a, r), u)
                ta = p_mod(p_mul(invs[a], t), u)
                assert kl[(ra, ta)] == kl[(r, t)], "Kl not orbit invariant!"
                orb.add((ra, ta))
            g = p_gcd(p_gcd(r, t), u)
            u_red, _ = p_divmod(u, g)
            phi_red = sum(1 for x in all_V(p_deg(u_red)) if p_gcd(x, u_red) == (1,))
            assert len(orb) == phi_red, f"Orbit size mismatch: {len(orb)} vs {phi_red}"
    print(f"  u={u} (deg {du}): mom4={mom4} <= tau3*q^(4d)={bound} (tau3={t3}), all orbits exact!")

# ==========================================================
# TEST 2: Character folding psi(A c_P / S_1 + B c_P / u) == psi(b c_P / u)
# ==========================================================
print("=== TEST 2: Character folding & deg(b, u) < deg(S_1) + j_0 ===")
u = (1, 2, 0, 1, 1)  # deg 4: T^4 + T^3 + 2T + 1
S1 = (0, 1, 1)       # deg 2: T(T+1), check gcd(S1, u) == 1
assert p_gcd(S1, u) == (1,)
j0 = 2
for A in all_V(p_deg(S1)):
    for B in all_V(j0):
        q_au, r_au = p_divmod(p_mul(A, u), S1)
        b = p_add(q_au, B)
        # Check exact identity for ALL c_P in V_{deg u}
        for cP in all_V(p_deg(u)):
            lhs_coeff = (t_inv_coeff(p_mul(A, cP), S1) + t_inv_coeff(p_mul(B, cP), u)) % Q
            rhs_coeff = t_inv_coeff(p_mul(b, cP), u)
            assert lhs_coeff == rhs_coeff, f"Char folding failed for A={A}, B={B}, cP={cP}"
        if A or B:
            g = p_gcd(b, u)
            assert p_deg(g) < p_deg(S1) + j0, f"gcd bound failed: {g}"
print("  All (A, B, c_P) matched EXACTLY and deg(b, u) < deg(S_1) + j_0!")

# ==========================================================
# TEST 3: Root-change invariance & r_z perturbation identity (line 367-369)
# ==========================================================
print("=== TEST 3: Root-change invariance & r_z perturbation ===")
# Check algebraic identity for (w1 + rho' w2)/(z1 + rho' z2) - (w1 + rho w2)/(z1 + rho z2)
# Over truncated power series F_3[[T^{-1}]] up to T^{-D}
def ser_mul(a, b, D):
    res = [0] * D
    for i in range(D):
        if a[i]:
            for j in range(D - i):
                res[i + j] = (res[i + j] + a[i] * b[j]) % Q
    return tuple(res)

def ser_inv(a, D):
    assert a[0] != 0
    inv0 = pow(a[0], -1, Q)
    res = [0] * D
    res[0] = inv0
    for i in range(1, D):
        s = 0
        for j in range(1, i + 1):
            s = (s + a[j] * res[i - j]) % Q
        res[i] = (-inv0 * s) % Q
    return tuple(res)

# Test concrete primitive P=(u, v) and Q=g_P z truly primitive, check r_z = c_Q/Q_1
H = (2, 1, 2, 2)  # non-monic, deg 3
U1, U2 = 3, 2     # note U2 < U1!
u_p = (1, 0, 1, 1)  # T^3 + T^2 + 1
v_p = (2, 1, 1)     # T^2 + T + 2
assert p_gcd(u_p, v_p) == (1,)
c_p = p_mod(p_mul(p_sub((), H), p_invmod(v_p, u_p)), u_p)
e_p, rem = p_divmod(p_add(H, p_mul(v_p, c_p)), u_p)
assert not rem
assert p_sub(p_mul(u_p, e_p), p_mul(v_p, c_p)) == H

# Pick a z with z2 in V_2 and tau(z) in 1 + T (i.e. deg(u*z1 + c_p*z2) = U1 monic)
checked_q = 0
for z2 in all_V(2):
    # z1 = 1 - [rho z2] = 1 - [c_p z2 / u_p]
    q_part, _ = p_divmod(p_mul(c_p, z2), u_p)
    z1 = p_sub((1,), q_part)
    if p_gcd(z1, z2) != (1,):
        continue
    Q1 = p_add(p_mul(u_p, z1), p_mul(c_p, z2))
    Q2 = p_add(p_mul(v_p, z1), p_mul(e_p, z2))
    assert p_deg(Q1) == U1 and Q1[-1] == 1
    assert p_deg(Q2) == U2 and Q2[-1] == 1
    if p_gcd(Q1, Q2) != (1,):
        continue
    # Complement w_z: det(z, w_z) = z1*w2 - z2*w1 = 1
    g, w2, neg_w1 = p_extgcd(z1, z2)
    assert g == (1,)
    w1 = p_sub((), neg_w1)
    assert p_sub(p_mul(z1, w2), p_mul(z2, w1)) == (1,)
    # Check tau(w_z)/tau(z) mod R == c_Q / Q1
    # tau(w_z)/tau(z) = (u_p*w1 + c_p*w2) / (u_p*z1 + c_p*z2) = num / Q1
    num = p_add(p_mul(u_p, w1), p_mul(c_p, w2))
    _, r_num = p_divmod(num, Q1)
    c_Q = p_mod(p_mul(p_sub((), H), p_invmod(Q2, Q1)), Q1)
    assert r_num == c_Q, f"r_z != c_Q/Q1: {r_num} vs {c_Q}"
    checked_q += 1
print(f"  Verified {checked_q} truly primitive Q in block: r_z == c_Q/Q_1 EXACTLY!")

# ==========================================================
# TEST 4: Hankel rank lemma (7.4) & exact operator norm of M_xi
# ==========================================================
print("=== TEST 4: Hankel rank lemma (7.4) & M_xi norm ===")
def gf3_rank(mat):
    """Exact rank over F_3."""
    if not mat:
        return 0
    rows = [list(r) for r in mat]
    m, n = len(rows), len(rows[0])
    rk = 0
    for col in range(n):
        piv = None
        for r in range(rk, m):
            if rows[r][col] % Q != 0:
                piv = r
                break
        if piv is None:
            continue
        rows[rk], rows[piv] = rows[piv], rows[rk]
        inv_p = pow(rows[rk][col], -1, Q)
        rows[rk] = [(x * inv_p) % Q for x in rows[rk]]
        for r in range(m):
            if r != rk and rows[r][col] != 0:
                f = rows[r][col]
                rows[r] = [(rows[r][c] - f * rows[rk][c]) % Q for c in range(n)]
        rk += 1
    return rk

y = 6
L = 2
# Build major arc M: all xi = (xi_1, ..., xi_y) whose first y-L coords agree with c1/f1, deg f1 <= L
major_arc = set()
for deg_f in range(L + 1):
    for f1 in all_M(deg_f):
        for c1 in all_V(deg_f):
            # Compute first y-L coefficients of c1/f1 in F_3((T^{-1}))
            # T^k * c1 / f1 -> [T^{-1}] gives coeff of T^{-(k+1)}
            pref = []
            tk = (1,)
            for k in range(y - L):
                pref.append(t_inv_coeff(p_mul(tk, c1), f1))
                tk = (0,) + tk
            # Last L coords arbitrary
            for tail in product(range(Q), repeat=L):
                major_arc.add(tuple(pref) + tail)

# Check symmetry of major_arc under negation!
for xi in major_arc:
    neg_xi = tuple((-c) % Q for c in xi)
    assert neg_xi in major_arc, "major_arc not closed under negation!"

# Check Hankel lemma for ALL xi in F_3^y and all l1 in (L, y - L]
all_xi = list(product(range(Q), repeat=y))
for xi in all_xi:
    # Hankel matrix H_i: (j, k) -> xi_{j + k + 1} for 0 <= j < i, 0 <= k < y + 1 - i
    ranks = {}
    for i in range(1, y + 1):
        mat = [[xi[j + k] for k in range(y + 1 - i)] for j in range(i)]
        ranks[i] = gf3_rank(mat)
    # Check symmetry d_i == d_{y+1-i}
    for i in range(1, y + 1):
        assert ranks[i] == ranks[y + 1 - i]
    # Check monotonicity once d_i < i
    for i in range(1, y):
        if ranks[i] < i:
            assert ranks[i + 1] <= ranks[i]
    # Check (7.4): xi not in major_arc => d_{l1} > L for all L < l1 < y + 1 - L
    if xi not in major_arc:
        for l1 in range(L + 1, y + 1 - L):
            assert ranks[l1] > L, f"Hankel lemma FAILED for xi={xi}, l1={l1}, rank={ranks[l1]} <= L={L}"

# Check exact Gram spectrum of A_+ for a minor-arc xi and l1 = 3, l2 = 4 (l1 + l2 = y + 1 = 7)
l1, l2 = 3, 4
xi_test = next(xi for xi in all_xi if xi not in major_arc)
r_val = gf3_rank([[xi_test[j + k] for k in range(l2)] for j in range(l1)])
# Compute Gram matrix G_+ = A_+ A_+^* on V_{l1}
V1 = all_V(l1)
V2 = all_V(l2)
def eval_xi(p, xi):
    s = 0
    for idx, c in enumerate(p):
        if idx < len(xi):
            s = (s + c * xi[idx]) % Q
    return s

# Check G_+(x, x') is q^{l2} if x - x' in K_{l1}, else 0
K_l1 = [x for x in V1 if all(eval_xi(p_mul(x, y2), xi_test) == 0 for y2 in V2)]
assert len(K_l1) == Q ** (l1 - r_val)
for x in V1:
    for xp in V1:
        diff = p_sub(x, xp)
        s = (0, 0)
        for y2 in V2:
            s = z_add(s, OMEGA_POW[eval_xi(p_mul(diff, y2), xi_test)])
        expected = (Q ** l2, 0) if diff in K_l1 else (0, 0)
        assert s == expected
print(f"  Hankel lemma verified for ALL {len(all_xi)} functionals in V_{y}^v (major_arc size {len(major_arc)})!")
print(f"  Gram matrix exact block structure verified: |K_l1|=3^{l1-r_val}, ||A_+||^2 = 3^{l1+l2-r_val}!")

print("\nALL TESTS PASSED WITH ZERO ERRORS!")
