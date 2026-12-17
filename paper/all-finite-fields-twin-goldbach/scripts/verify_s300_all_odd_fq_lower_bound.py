"""Exact companion to S300_ALL_ODD_FQ_UNIFORM_PRIME_PAIRS_LOWER_BOUND.md.

Python 3.14, standard library.  This proves finite inequalities, not the
analytic lemmas.  Use -I -B.  --reverse uses the independent tally order.
No output files are created.
"""
import ast
import hashlib
import itertools
import json
from collections import Counter
from fractions import Fraction as F
from functools import cache
from math import comb, factorial
from pathlib import Path
import sys

if sys.version_info[:2] != (3, 14) or not __debug__:
    raise SystemExit("Run under Python 3.14 with assertions enabled")
SOURCE = Path(__file__).read_bytes()
TREE = ast.parse(SOURCE)
for node in ast.walk(TREE):
    assert not (isinstance(node, ast.Constant) and type(node.value) in (float, complex))
    assert not isinstance(node,ast.Div)
    if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Pow):
        assert not (isinstance(node.right, ast.UnaryOp) and isinstance(node.right.op, ast.USub))
    if isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
        assert node.func.id not in {"float", "complex", "eval", "exec", "pow"}
    if isinstance(node, (ast.Import, ast.ImportFrom)):
        assert all(a not in {"numpy", "scipy", "decimal", "mpmath"}
                   for a in ([node.module] if isinstance(node, ast.ImportFrom)
                             else [p.name for p in node.names]))
REVERSE = sys.argv[1:] == ["--reverse"]
assert REVERSE or not sys.argv[1:]
stats = {}
Z = F(0)
ONE = F(1)
HALF = F(1, 2)
K = F(71, 125)
UNIT = 10**26


def order(seq):
    return reversed(seq) if REVERSE else iter(seq)


def up(x, unit=UNIT):
    return -((-x.numerator * unit) // x.denominator)


def ceil_text(x, n=12):
    z = up(x, 10**n)
    assert z >= 0
    return str(z // 10**n) + "." + str(z % 10**n).zfill(n)


def floor_text(x, n=12):
    z = (x.numerator * 10**n) // x.denominator
    assert z >= 0
    return str(z // 10**n) + "." + str(z % 10**n).zfill(n)


@cache
def series(x):
    # atanh on [1,2].  All truncations have explicit positive tails.
    assert ONE <= x <= 2
    w = F(x - 1, x + 1)
    lower = 2 * sum(F(w**j, j) for j in order(range(1, 40, 2)))
    return lower, lower + F(2*w**41, 41*(1-w*w))


@cache
def log_box(x):
    assert x > 0
    k = 0
    while x >= 2:
        x *= HALF
        k += 1
    while x < 1:
        x *= 2
        k -= 1
    a, b = series(x)
    l, r = series(F(2))
    a += k*(l if k >= 0 else r)
    b += k*(r if k >= 0 else l)
    assert a <= b and b-a < F(1, 10**18)
    d = 10**38
    return F(-up(-a, d), d), F(up(b, d), d)


def log_hi(x):
    return log_box(x)[1]


def mobius_sieve_upper(s):
    assert s > 0
    t = min(s, F(5, 2))
    g_lower = t if t <= ONE else 2*t - 1 - t*log_hi(t)
    assert g_lower > 0 and log_hi(F(5, 2)) < 1
    return F(1, g_lower)


def five(a, b):
    assert b > a
    return [(a+F(i, 5)*(b-a), a+F(i+1, 5)*(b-a)) for i in range(5)]


def chen_appendix():
    # C4887--4929 and C4953--5312.  Endpoints are always rational.
    B, C, A = F(36, 100), F(417, 1000), F(44, 100)
    r, b0, rp, c, d = F(26, 1000), F(8, 100), F(5, 1000), F(46, 100), F(119, 1000)
    z = F(F(4997, 10000) - A, 3)
    alpha, beta = F(2), F(121, 100)
    m = c - (B-r*HALF)
    gamma, eta = F(m, b0), F(c-C-rp*HALF, A-C-rp)
    assert (z, m, gamma, eta) == (F(199, 10000), F(113, 1000), F(113, 80), F(9, 4))
    assert B < C < A < c and 2*rp <= A-C and r <= b0 and eta > 0
    assert B-r-b0 > 7*z and 2*z < d and d+2*A < 1 and 2*beta <= 3
    assert A+3*z == F(4997, 10000) < F(4998, 10000) < HALF
    assert 8*F(49, 100)+5*C > 6 and F(26, 100)+2*B < 1
    intervals = ((B-r-b0, B-b0), (B-r, B), (C, C+rp), (A-rp, A))
    coeff = (gamma, -1-gamma, 1-eta, eta)
    assert sum(coeff) == sum(a*(u+v)*HALF for a,(u,v) in zip(coeff, intervals)) == 0
    assert sum(coeff[2:]) == 1
    assert sum(a*(u+v)*HALF for a,(u,v) in zip(coeff[2:], intervals[2:])) == c
    D = eta*(1-eta)*(A-C-rp)**2
    h1 = (m*(m+b0)+D+F(rp*rp-r*r,12))*HALF
    assert h1 == sum(a*F(u*u+u*v+v*v, 6) for a,(u,v) in zip(coeff, intervals))

    def h2(x):
        return HALF*((c-x)**2+max(0,D)+F(rp*rp,12))

    def U(x,t):
        assert x < F(4998,10000) and t > 0
        return mobius_sieve_upper(F(F(4998,10000)-x,2*z*t))

    def T(fun, mass, tail):
        # Collect endpoint coefficients before replacing U by upper bounds.
        pts = [B]+[hi for lo,hi in five(B,C)]+[A]
        levels = [mass]+[tail(t) for t in pts[:-1]]+[Z]
        weights = [a-b for a,b in zip(levels, levels[1:])]
        assert min(weights) >= 0 and sum(weights) == mass
        return sum(weights[i]*fun(pts[i]) for i in order(range(7)))

    def j1(t):
        return T(lambda x: U(x+t*z, max(t,beta)), 2*m, lambda x:c-x)

    def j2(t):
        t0=max(1,t)
        return ((2*gamma+1)*U(B+2*t*z,t0) + abs(1-eta)*U(C+rp+2*t*z,t0)
                + eta*U(A+2*t*z,t0))

    i0 = F(K,(alpha*z)**2)*T(lambda x: U(x,alpha),h1,h2)
    i1 = F(K,z)*(sum(F(v-u,beta**2)*j1(v) for u,v in five(Z,beta))+
                  sum((F(1,u)-F(1,v))*j1(v) for u,v in five(beta,alpha)))
    i2 = K*(sum((v*v-u*u)*HALF*j2(v) for u,v in five(Z,ONE))+
            sum(log_hi(F(v,u))*j2(v) for u,v in five(ONE,beta)))
    l2, r2 = log_box(F(2))
    assert 0 < l2 < r2 < 1 and 16*(1-l2)**2 < F(151,100)
    assert mobius_sieve_upper(F(3,2)) < F(73,100) and z*HALF > rp

    def L(x,l):
        return F(x,l) if x <= l else 1+log_hi(F(x,l))

    i3 = K*((2*gamma+1)*min(F(151,100),U(B+3*z,ONE))*L(z,r)
            +(abs(1-eta)+eta)*(F(73,100)*L(z*HALF,rp)+F(151,100)*r2))
    bounds = (i0,i1,i2,i3)
    assert [up(v,1000) for v in bounds] == [2860,6027,3076,5559]
    assert all(v < F(cap,1000) for v,cap in zip(bounds, (2861,6027,3077,5560)))
    assert sum(bounds) < F(17525,1000) < 18
    slab = F(K*K,d*d)*F(1,100)*(F(495,1000)-c)
    assert 18*slab < F(15,100)
    stats["appendix_A_up"] = [ceil_text(v) for v in (*bounds,sum(bounds),18*slab)]
    return slab*sum(bounds)


def original():
    a0=F(238,1000)
    c,l0,H=F(46,100),F(24,1000),F(8,100)
    assert 5*a0>1 and 2*H+l0<F(24,100) and 4*a0<1
    assert F(1,4)<F(1+l0,4) and 2*F(24,100)+F(1,4)<1
    d4=F((1-4*a0)**3, factorial(3)*factorial(4)*a0**4)
    # Geometric tail from the first omitted term in the series for exp(1).
    e_up=sum(F(1,factorial(i)) for i in range(19))+F(20,19*factorial(19))
    assert e_up < F(27183,10000)
    assert log_hi(F(1,K)) < K
    w=F((c+l0)*K*K*e_up*e_up,H-l0)
    small=2*d4*w
    assert d4 < F(24,100000) and w < F(2061,100) and small < F(11,1000)
    assert 2*F(24,100000)*F(2061,100) < F(11,1000)
    stats["short_up"]=[ceil_text(v) for v in (d4,w,small)]

    def J(x,y):
        if REVERSE:
            if x<=c<=y:
                return ((c-x)**2+(y-c)**2)*HALF
            return (y-x)*abs((x+y)*HALF-c)
        return ((y-c)*abs(y-c)-(x-c)*abs(x-c))*HALF

    def D(t,d):
        return max(F(1,t), F(K,d))

    for mode in range(3):
        costs=[Z]*5
        count=[0]*4
        for i in order(range(24,49)):
            for j in order(range(24,i+1)):
                a,b,l,e=F(i,100),F(i+1,100),F(j,100),F(j+1,100)
                sh = 50*l>=17 and min(2*a+3*l-2,4*a+3*l-3,9*a+2*l-5,1-3*b+2*l)>0
                if (mode==0 and 8*i+5*j>600) or (mode>0 and sh):
                    count[0]+=1
                    continue
                if mode==2 and 7*j>300:
                    count[1]+=1
                    continue
                dy=min(1-2*b,F(1+a,4))-F(1,10000)
                r=min(F(1-2*e,6),F(199,100)*dy)
                dx=min(l,1-2*e-2*r)-F(1,10000)
                assert 0<dx<l and dx+2*(e+r)<1 and 0<r<2*dy and e+r<HALF
                if e<=dy:
                    count[2]+=1
                    continue
                count[3]+=1
                costs[(i-24)//5]+=J(a,b)*J(l,e)*D(a,dx)*D(1-b,dx)*D(l,dy)*F(2,r)
        assert sum(count)==325
        assert count==([8,0,60,257],[24,0,60,241],[24,7,60,234])[mode]
        caps=[up(t,10**4) for t in costs]
        assert caps==([0,59,569,617,1256],[0,59,569,617,674],[0,59,569,603,634])[mode]
        stats["grid100_"+str(mode)]=[count,caps,ceil_text(sum(costs))]
        if not mode:
            mid=sum(costs)
    strip=chen_appendix()
    assert mid<F(251,1000) and 1-2*(small+mid+strip)>F(1,5)
    assert 1-2*(F(11,1000)+F(251,1000)+F(15,100))==F(22,125)>F(1,6)
    stats["C19_direct_down"]=floor_text(1-2*(small+mid+strip))


# The following optimization is in degree units (one unit = 1/nmesh).
# The arithmetic grid for coefficients is independent of the prime degree.
COEF=10**9
PRICE=10**44

@cache
def buch(i,d):
    assert i>0 and d>0
    if i+1 <= 2*d:
        # At equality this is an iterated limit.  The density is continuous at 2d.
        return F(1,i)
    top=F(K,d)
    if i>=2*d and i+1<=3*d:
        # log x <= log x0+(x-x0)/x0.  A fixed rational net suffices.
        x=F(i+1-d,d)
        t=F((x*256).__floor__(),256)
        bound=log_hi(t)+F(x-t,t)
        top=min(top,F(1+bound,i))
        return top
    return max(F(1,i),top)


def prepare_grid(n):
    assert n%600==0
    lo,hi=n//3,19*n//40
    data=[]
    counts=[0]*5
    for i in order(range(lo,hi)):
        b=i+1
        y=n-2*b
        for j in order(range(lo,i+1)):
            e=j+1
            x=n-2*e
            if 50*j>=17*n and min(2*i+3*j-2*n,4*i+3*j-3*n,9*i+2*j-5*n,n-3*b+2*j)>0:
                counts[0]+=1
                continue
            if 4*x>n and i+2*x>n:
                counts[1]+=1
                continue
            tag=2 if 7*j>3*n else (3 if 2*i+5*j>3*n else 4)
            assert tag!=2 or 2*i+5*j>3*n
            counts[tag]+=1
            # All these tests are strict in the open parameters of the proof.
            assert 6*y>x and 2*x<3*j and 4*x<3*(n-b)
            assert 0<x<=j and 0<y<=i and 6*e+2*x<3*n
            assert 4*x<=n+j and 4*y<=n+i
            density=buch(i,x)*buch(j,y)
            factor=F(12*K,x*x)*density*F(1,8 if i==j else 4)
            if REVERSE:
                w=(factor.numerator*PRICE+factor.denominator-1)//factor.denominator
            else:
                w=up(factor,PRICE)
            assert w>0 and (w-1)*factor.denominator<factor.numerator*PRICE<=w*factor.denominator
            data.append((i,j,w,tag))
    assert sum(counts)==(hi-lo)*(hi-lo+1)//2
    return data,counts


def median_certificate(n,cpermil,slope2,rows,level):
    # The upper envelope is piecewise affine in an unrestricted constant.
    # The weighted median provides a finite primal and subgradient certificate.
    c=F(n*cpermil,1000)
    cnum=int(c*COEF)
    assert F(cnum,COEF)==c
    cut=n//3
    gs={}
    for i in range(cut,19*n//40):
        v=max(cut+2,min(F(9*n,20),cut+F(slope2,2)*(i+1-cut)))
        g=F((i+1-c)*(v-c),v-cut) if 8*(i+1)<3*n and slope2 else Z
        gs[i]=(g*COEF).__floor__()
    atoms=Counter()
    for i,j,w,tag in rows:
        if tag<=level:
            continue
        gi,gj=gs[i],gs[j]
        for s,u in ((i,j),(i,j+1),(i+1,j),(i+1,j+1)):
            y=(s*COEF-cnum)*(u*COEF-cnum)-(gj*(s-cut)+gi*(u-cut))*COEF
            atoms[y]+=w
    total=atoms.total()
    left=0
    for point in sorted(atoms):
        if 2*(left+atoms[point])>=total:
            break
        left+=atoms[point]
    assert 2*left<=total<=2*(left+atoms[point])
    cost=sum(abs(v-point)*w for v,w in atoms.items())
    if REVERSE:
        # Reconstruct by integrating the cumulative distribution on its spacings.
        vals=sorted(atoms, reverse=True)
        mass=0
        alt=0
        for a,b in zip(vals, vals[1:]):
            mass+=atoms[a]
            alt+=(a-b)*min(mass,total-mass)
        assert cost==alt
    else:
        assert cost<=sum(abs(v)*w for v,w in atoms.items())
    return cost,point


def run_grid(n,menu):
    data,counts=prepare_grid(n)
    out=[]
    for level,(centers,slopes) in enumerate(menu,1):
        best=min((cost,c,k,shift) for c in order(centers) for k in order(slopes)
                 for cost,shift in [median_certificate(n,c,k,data,level)])
        cost,c,k,shift=best
        answer=1-F(2*cost,PRICE*COEF**2)
        out.append([level,c,k,shift,floor_text(answer,15),cost])
    stats["opt_"+str(n)]=[counts,out]
    return out


def eight_boxes():
    cuts=[F(x,1000) for x in (240,309,400,455,475)]
    tally=[]
    for i in range(4):
        a,b=cuts[i:i+2]
        c=F(425,1000)

        def f(x):
            return (x-c)*abs(x-c)*HALF

        def D(t,d):
            return max(F(1,t),F(K,d))

        row=[]
        for j in range(i+1):
            l,e=cuts[j:j+2]
            dy=min(1-2*b,F(1+a,4))-F(1,10000)
            if e<=dy or (50*l>=17 and min(2*a+3*l-2,4*a+3*l-3,9*a+2*l-5,1-3*b+2*l)>0):
                row.append(0)
                continue
            r=F(1-2*e,6)
            dx=min(l,1-2*e-2*r)-F(1,10000)
            assert 0<dx<l and dx+2*(e+r)<1 and 0<r<2*dy
            val=(f(b)-f(a))*(f(e)-f(l))*D(a,dx)*D(1-b,dx)*D(l,dy)*F(2,r)
            row.append(up(val*(HALF if i==j else ONE),10**6))
        tally.append(row)
    assert tally==[[0],[66817,72627],[9303,33704,22021],[16653,63708,83246,0]]
    sm=sum(map(sum,tally))
    assert sm==368079 and 1-F(2*sm,10**6)>F(1,6)
    stats["eight_boxes_up_1e6"]=tally


def margins():
    # The equal-degree bridge and the half strip.
    a,b,l,d=F(475,1000),HALF,F(368,1000),F(263,1000)
    assert [2*a+3*l-2,4*a+3*l-3,9*a+2*l-5,1-3*b+2*l]==[F(x,1000) for x in (54,4,11,236)]
    assert 1-2*d<a and 2*d>HALF and d+2*l<1 and d<F(1+F(24,100),4)
    assert F(9,19)<a and 8*F(49,100)+5*F(417,1000)>6
    s=F(501,1000)
    u=F(6-8*s,5)
    assert [2*s+3*u-2,4*s+3*u-3,11*F(6,13)-5,1-3*s+2*u]==[
        F(1972,10000),F(1992,10000),F(1,13),F(2938,10000)]
    assert 50*u>17 and 8*HALF+5*F(45,100)>6
    # The four S inequalities are affine; check the conversion on an affine basis.
    for i,j in ((0,0),(1,0),(0,1),(2,3),(49,36)):
        R,C,H=100-i,100-j,100-i-j
        assert (R-3*H,C-4*H,4*C-3*R-6*H,3*R-2*C)==(
            2*i+3*j-200,4*i+3*j-300,9*i+2*j-500,100-3*i+2*j)
    # Bounds per eta-unit in the optional spectral extension, with room for all tests.
    r,t=F(1,1000),F(1,20)
    assert F(2-8*r,3)>3*t and F(1-4*r,3)>2*t
    assert t>4*r and F(3,4)*(t-r)>r and HALF>5*r+t+F(1,100)
    # Small-box reciprocal test for the distinction between the two fourth rules.
    v,w=F(49,100),F(35,100)
    assert 5*v+2*w>3 and 2*v+5*w<3 and 7*w<3


def all_parts(n,lo):
    if n==0:
        yield ()
    else:
        for x in range(lo,n+1):
            if 0<n-x<x:
                continue
            for u in all_parts(n-x,x):
                yield (x,)+u


@cache
def subsets(parts):
    out=[(0,0)]
    for a in parts:
        out += [(s+a,r+1) for s,r in out]
    return out


def pattern_checks():
    trials=0
    for n in order(range(1,121)):
        for parts in all_parts(n, (238*n+999)//1000):
            m=len(parts)
            mu=(-1)**m
            isprime=int(m==1)
            assert m<=4
            mark=[(s,k,1 if 2*s==n else 2) for s,k in subsets(parts) if 2*s<=n]
            t=sum((-1)**k*w for s,k,w in mark)
            assert mu*t==-t
            assert sum((-1)**k*(n-s) for s,k in subsets(parts))==n*isprime
            assert (1-mu)*sum(w*(-1)**k*(n-2*s) for s,k,w in mark)==4*n*isprime
            qtwice=sum(w for s,k,w in mark if k in (1,2))
            assert qtwice==[0,2,6,14][m-1]
            assert 6*isprime==4-2*mu-qtwice+12*int(m==4)
            if 4*min(parts)>n:
                assert (mu-1)*sum(w*(-1)**k*(3*s-n) for s,k,w in mark if s)==0
            if 1000*min(parts)>=263*n and m%2:
                assert not any(1000*s>=475*n for s,k,w in mark)
            trials+=1
    # Enumerate labelled unions.  The designated item is removed from both sets.
    for r in range(10):
        v=sum((-1)**(a.bit_count()+b.bit_count())
              for a in range(1<<r) for b in range(1<<r) if (a|b)==(1<<r)-1)
        assert v==(-1)**r
        if r:
            assert -((-1)**(r-1))==v
    stats["short_patterns"]=trials


def signed_lists():
    # Finite equalities for the nested square, before the untouched tail is replaced.
    trials=0
    for n in (24,49,96):
        for y in order(range(1,n)):
            a=[ONE]
            b=[ONE]
            A=[ONE]
            for j in range(1,n+1):
                a.append(F(sum(a[:max(0,j-y)]),j))
                b.append(-F(sum(b[:max(0,j-y)]),j))
                A.append(A[-1]+b[-1])
                assert 0<=A[-1]<=F(1,factorial(j//y))
                assert b[j]*j==(-A[j-y-1] if j>y else 0)
                assert sum(a[t]*b[j-t] for t in range(j+1))==0
                assert sum(a[t]*A[j-t] for t in range(j+1))==1
            k=7
            delta=F(1,6*k)
            hi=(n+5)//6
            vec=[Z]*(hi+1)
            for r in range(1,k+1):
                test=[min(ONE,max(Z,r-F(t,n*delta))) for t in range(hi+2)]
                for_t=[sum(b[j]*test[t+j] for j in range(hi+1-t)) for t in range(hi+1)]
                for t,u in enumerate(for_t):
                    assert u>=0 and u==sum(A[j]*(test[t+j]-test[t+j+1]) for j in range(hi+1-t))
                    vec[t]+=u
                assert sum(a[t]*u for t,u in enumerate(for_t))==1
            assert n*delta*max(vec)<=sum(A)
            trials+=1
    stats["list_convolution"]=trials


def signed_signature():
    # The original S287 atom and a direct violation of the first deletion.
    h=Counter()
    def put(items,a):
        h[tuple(sorted(items))]+=a

    def triple(i,j,k,a):
        put((i,j,k),a)
        for x in (i,j,k):
            put((x,100-x),-a)
        put((100,),2*a)

    triple(33,33,34,1)
    z=(17,20,23,40)
    put(z,1)
    counts=Counter()
    for x,y in itertools.combinations(z,2):
        if x+y<50:
            put((x,y,100-x-y),-1)
            counts[x]+=1
            counts[y]+=1
    for x in z:
        put((x,100-x),counts[x]-1)
    for i in range(17,43):
        w=2 if i<20 else 4 if i<23 else 6 if i<33 else 4 if i==33 else 3 if i<37 else 2 if i<=38 else -98 if i==39 else 1
        triple(i,47,53-i,w)
        triple(i+1,46,53-i,-w)
    unsigned=Counter()
    signed=Counter()
    drop=0
    for t,v in h.items():
        if v==0:
            continue
        assert sum(t)==100 and min(t)>=11
        for k in range(len(t)+1):
            for x in itertools.combinations(t,k):
                if sum(x)<50:
                    unsigned[x]+=v
                charge=(-1)**(len(t)-k)*v
                signed[sum(x)]+=charge
                if sum(x)==40 and 100*min(x)<1799:
                    drop+=charge
    assert not any(unsigned.values()) and h[(100,)]==2
    assert {k:v for k,v in signed.items() if v}=={39:-200,40:200}
    assert drop==2 and F(drop*signed[40]*6**2,100**2)==F(36,25)
    assert h[(17,20,23,40)]==1 and 18+2*40<100
    stats["S287"]=[sum(bool(t) for t in h.values()),drop,signed[39],signed[40]]


class Ring:
    """Polynomials in ascending order, over a prime or quadratic field."""
    def __init__(self,p,q):
        assert q==p or (q==p*p and p in (3,5))   # X^2 - 2 is irreducible here
        self.p,self.q=p,q
        self.plus=[[((x%p+y%p)%p)+p*((x//p+y//p)%p)
                    for y in range(q)] for x in range(q)]
        self.times=[[(x%p*(y%p)+2*(x//p)*(y//p))%p+
                     p*((x%p*(y//p)+(x//p)*(y%p))%p)
                     for y in range(q)] for x in range(q)]
        self.negative=[a.index(0) for a in self.plus]
        self.inv=[0]+[self.times[x].index(1) for x in range(1,q)]
        self.X=(0,1)

    @staticmethod
    def trim(a):
        a=list(a)
        while a and not a[-1]:
            a.pop()
        return tuple(a)

    def add(self,a,b):
        return self.trim(self.plus[x][y] for x,y in itertools.zip_longest(a,b,fillvalue=0))

    def sc(self,a,t):
        return tuple(self.times[x][t] for x in a) if t else ()

    def sub(self,a,b):
        return self.add(a,self.sc(b,self.p-1))

    def mul(self,*items):
        a=(1,)
        for b in items:
            if not b:
                return ()
            c=[0]*(len(a)+len(b)-1)
            for i,x in enumerate(a):
                if x:
                    for j,y in enumerate(b):
                        c[i+j]=self.plus[c[i+j]][self.times[x][y]]
            a=tuple(c)
        return a

    def divrem(self,a,b):
        assert b
        c=list(a)
        s=[0]*max(0,len(a)-len(b)+1)
        while len(c)>=len(b):
            j=len(c)-len(b)
            k=self.times[c[-1]][self.inv[b[-1]]]
            s[j]=k
            for i,x in enumerate(b):
                c[i+j]=self.plus[c[i+j]][self.negative[self.times[k][x]]]
            while c and not c[-1]:
                c.pop()
        return tuple(s),tuple(c)

    def rem(self,a,b):
        return self.divrem(a,b)[1]

    def exact(self,a,b):
        c,r=self.divrem(a,b)
        assert not r
        return c

    def gcd(self,a,b):
        while b:
            a,b=b,self.rem(a,b)
        return self.sc(a,self.inv[a[-1]]) if a else ()

    def modpow(self,a,k,b):
        t=(1,)
        while k:
            if k%2:
                t=self.rem(self.mul(t,a),b)
            a=self.rem(self.mul(a,a),b)
            k//=2
        return t

    def der(self,a):
        return self.trim(self.times[v][i%self.p] for i,v in enumerate(a) if i)

    def wr(self,a,b):
        return self.sub(self.mul(a,self.der(b)),self.mul(self.der(a),b))

    def mu(self,f):
        if len(self.gcd(f,self.der(f)))>1:
            return 0
        # The degree of gcd(f, X^(q^d)-X) counts factors of degrees dividing d.
        z=self.X
        counts=[0]*len(f)
        for d in range(1,len(f)):
            z=self.modpow(z,self.q,f)
            m=len(self.gcd(f,self.sub(z,self.X)))-1
            m-=sum(i*counts[i] for i in range(1,d) if d%i==0)
            assert m>=0 and m%d==0
            counts[d]=m//d
            if sum(i*t for i,t in enumerate(counts))==len(f)-1:
                break
        assert sum(i*t for i,t in enumerate(counts))==len(f)-1
        return (-1)**sum(counts)

    def determinant(self,rows):
        d=1
        for i in range(len(rows)):
            j=next((k for k in range(i,len(rows)) if rows[k][i]),None)
            if j is None:
                return 0
            if i!=j:
                rows[i],rows[j]=rows[j],rows[i]
                d=self.negative[d]
            d=self.times[d][rows[i][i]]
            for k in range(i+1,len(rows)):
                t=self.times[rows[k][i]][self.inv[rows[i][i]]]
                if t:
                    for col in range(i,len(rows)):
                        rows[k][col]=self.plus[rows[k][col]][self.negative[self.times[t][rows[i][col]]]]
        return d

    def resultant(self,f,g):
        if not g:
            return 0
        a,b=len(f)-1,len(g)-1
        assert a>=0
        rows=[]
        for h,num in ((f,b),(g,a)):
            for t in range(num):
                rows.append([0]*t+list(reversed(h))+[0]*(num-1-t))
        return self.determinant(rows)

    def signs(self,B,C,K,Cz):
        assert self.gcd(B,C)==(1,) and self.wr(B,Cz)==K
        c=len(C)-1
        parity=c*(c-1)//2+c*(len(K)-len(B))
        z=self.times[self.resultant(K,Cz)][self.inv[self.resultant(B,C)]]
        if parity%2:
            z=self.negative[z]
        sq={self.times[t][t] for t in range(1,self.q)}
        ans=(-1)**c*(1 if z in sq else -1 if z else 0)
        direct=self.mu(Cz)
        assert ans==direct
        return direct


def local_checks():
    totals=Counter()
    for p,q in order(((3,3),(5,5),(7,7),(3,9),(5,25),(11,11),(13,13))):
        k=Ring(p,q)
        for r,s,t in itertools.product(range(q),range(1,q),range(1,q)):
            for look in (False,True):
                forbidden={k.times[r][k.inv[s]],k.times[r][k.inv[t]]}
                if look:
                    forbidden.add(0)
                assert len(forbidden)==(1 if not r else 1+int(s!=t)+int(look))
                assert (len(forbidden)==q)==(q==3 and look and r!=0 and s!=t)
                totals["local_roots"]+=1
        # The three disjoint sieve events in the optional spectral proof.
        for h in (0,1):
            buckets=Counter()
            for l in (1,p-1):
                for a,e,c in itertools.product(range(q),repeat=3):
                    if not h and (not a or not c):
                        continue
                    y=k.plus[k.times[k.times[l][a]][e]][h]
                    js=[k.times[y][k.inv[c]]] if c else (range(q) if not y else ())
                    for j in js:
                        assert k.times[j][c]==y
                        assert int(not a)+int(not y)+int(bool(h) and not e and bool(a))<=1
                        if not a:
                            cls="L"
                        elif not y:
                            cls="D" if not c else "J"
                        elif h and not e:
                            cls="W"
                        else:
                            cls="ok"
                        assert (cls=="ok")==bool(a and e and j and c)
                        buckets[cls]+=1
                        totals["positive_sieve_residues"]+=1
            got=[buckets[m] for m in ("L","D","J","W","ok")]
            expected=([q*(q-1),q*(q-1),(q-1)**2,(q-1)**2,(q-1)**2*(q-2)]
                      if h else [0,0,(q-1)**2,0,(q-1)**3])
            assert got==[2*v for v in expected]
        if q in (11,13):
            continue
        E=(1,1)
        E2=(2,1)
        D=(0,1)
        R=(p-1,1)
        DS=k.mul(D,*([R]*(p-1)))
        B=k.mul(E,DS)
        quadratics=[(a,b,1) for a in range(1,q) for b in range(q)
                    if all(k.rem((a,b,1),(c,1)) for c in range(q))]
        J1,J2=quadratics[:2]
        U=k.mul(J1,J2)
        for n in (3*p,3*p+1):
            for lam,h in ((1,(1,)),(1,(0,)*p+(1,)),(p-1,(0,)*n+(2,))):
                assert (not k.der(h))==(lam==1 or n%p==0)
                assert h and (h[n] if len(h)>n else 0)==(1-lam)%p
                # The empty-mark top monomial is not forced to vanish.
                s=n%p+p
                assert (n-1-s)%p==p-1
                H0=k.wr((1,)+(0,)*(s-1)+(1,),(0,)*(n-1)+(1,))
                assert len(H0)==n+s-1 and H0[-1]==p-1
                A0=(0,)*(n-1)+(1,)
                for r in range(1,min(q,5)):
                    A=k.add(A0,(r,))
                    C=k.add(k.sc(k.mul(E,A),lam),h)
                    assert len(C)==n+1 and C[-1]==1
                    W=k.wr(k.mul(E,D),k.mul(C,R))
                    H=k.wr(D,k.mul(A,R))
                    t=E
                    K1=k.wr(D,k.mul(h,R))
                    ans=k.sub(k.add(k.mul(K1,t),k.sc(k.mul(H,t,t),lam)),k.mul(D,R,h,k.der(t)))
                    assert W==ans
                    totals["common_cofactor"]+=1
                    for z in ((1,),(r,1)):
                        zp=k.mul(*([z]*p))
                        assert len(zp)-1+len(DS)-1<n-1
                        A1=k.add(A,k.mul(DS,zp))
                        C1=k.add(C,k.sc(k.mul(B,zp),lam))
                        assert C1==k.add(k.sc(k.mul(E,A1),lam),h)
                        assert k.wr(k.mul(E,D),k.mul(C1,R))==W
                        assert k.wr(D,k.mul(A1,R))==H
                        W1=k.mul(W,*([R]*(p-2)))
                        assert k.wr(B,C1)==W1
                        totals["translation"]+=1
                        if W1 and k.gcd(B,C)==(1,):
                            sign=k.signs(B,C,W1,C1)
                            totals["pellet"]+=1
                            totals["repeated_root"]+=int(sign==0)
                            totals["reflection"]+=int(lam!=1)
                # Two-copy CRT in the equal-degree box.
                A=A0
                for e,j,other in ((E,J1,J2),(E2,J2,J1)):
                    inv=k.modpow(k.mul(e,other),q*q-2,j)
                    diff=k.sub(k.sc(h,k.p-lam),k.mul(e,A))
                    A=k.add(A,k.mul(other,k.rem(k.mul(diff,inv),j)))
                for r in range(q):
                    x=k.trim([r])
                    Ax=k.add(A,k.mul(U,x))
                    cs=[]
                    for e,j,other in ((E,J1,J2),(E2,J2,J1)):
                        f=k.exact(k.add(h,k.sc(k.mul(e,Ax),lam)),j)
                        assert len(f)==n-1 and f[-1]==1
                        assert k.gcd(f,k.mul(e,other))==(1,)
                        cs.append(f)
                    assert k.sub(k.mul(E,J2,cs[1]),k.mul(E2,J1,cs[0]))==k.mul(h,k.sub(E,E2))
                    totals["two_copy"]+=1
    assert totals["pellet"]>0 and totals["reflection"]>0 and totals["repeated_root"]>0
    stats["finite_fields"]=dict(totals)


def partial_model():
    # Test a limitation of the pattern rules.  No polynomial realization is claimed.
    lo1,hi1=F(75,192)-F(1,1000),F(76,192)+F(1,1000)
    lo2,hi2=F(95,216)-F(1,1000),F(96,216)+F(1,1000)
    min1=F(38,192)-F(1,2000)
    min2=F(48,216)-F(1,2000)
    assert F(3,8)<lo1<hi1<lo2<hi2<F(45,100)
    assert min2+2*lo1>1 and min1+2*lo2>1
    assert 5*lo2-3*hi1>1 and 4*lo2-hi1>1
    assert 4*hi2+3*hi1<3 and 2*hi2+5*hi1<3 and 7*hi1<3
    bound=sum(F(c*factorial(k)*4000**(k-1),k**k) for k,c in enumerate((0,2,433,442,1)) if k)
    assert bound<10**10 and 2*bound**2<10**21
    checks=[]
    for d,a in ((192,38),(216,48)):
        b=d-4*a
        k=d//3-a
        assert 6*(2*k-b//2)==d
        for n in (1728,3456,5184,6912):
            assert n%d==0
            step=n//d
            r=n//2000
            triples=[(x,y,-x-y) for x,y in itertools.product(range(-r,r+1),repeat=2) if abs(x+y)<=r]
            den=len(triples)
            assert den==3*r*r+3*r+1
            nu=Counter(x for x,_,_ in triples)
            assert all(v==2*r+1-abs(x) for x,v in nu.items())
            dist=[Counter({0:1}),nu]
            for h in (2,3):
                arr=Counter()
                for x,v in dist[-1].items():
                    for y,t in nu.items():
                        arr[x+y]+=v*t
                dist.append(arr)
            atoms=Counter()

            def mass(parts,weight):
                assert sum(parts)==n and min(parts)>0
                atoms[tuple(sorted(parts))]+=weight

            def pair(i,noise,scale):
                for x,t in dist[noise].items():
                    mass((i*step+x,n-i*step-x),scale*t*den**(3-noise))

            def tri(i,j,l,scale):
                assert i+j+l==d
                for x,v in nu.items():
                    for y,t in nu.items():
                        mass((i*step+x,j*step+y,l*step-x-y),scale*v*t*den)

            mass((n,),2*den**3)
            pair(a,1,-3)
            pair(d-3*a,3,-1)
            pair(2*a,2,-(d-3))
            pair(2*a-1,2,d)
            tri(a,a,d-2*a,-3)
            for v in triples:
                mass(tuple(n//3+x for x in v),4*den**2)
            tri(d//2-a,d//2-a,2*a,-3)
            for i in list(range(k))+list(range(b//2,k)):
                tri(a+i,a+b-i,2*a,6)
                tri(a+i+1,a+b-i,2*a-1,-6)
            for x,y,z in itertools.product(nu,repeat=3):
                mass((a*step+x,a*step+y,a*step+z,(d-3*a)*step-x-y-z),nu[x]*nu[y]*nu[z])

            unsigned=Counter()
            signed=Counter()
            for pat,val in atoms.items():
                if not val:
                    continue
                assert min(pat)>=a*step-r
                for i in range(len(pat)+1):
                    for subset in itertools.combinations(pat,i):
                        if 2*sum(subset)<=n:
                            unsigned[subset]+=val
                            signed[subset]+=(-1)**(len(pat)-i)*val
            expected=Counter()
            for x,v in dist[2].items():
                expected[(2*a*step+x,)]+=(2*d-6)*den*v
                expected[((2*a-1)*step+x,)]-=2*d*den*v
            assert atoms[(n,)]==2*den**3 and all(x==0 for x in unsigned.values())
            for x,y in itertools.product(nu,repeat=2):
                key=tuple(sorted((a*step+x,a*step+y)))
                expected[key]+=6*nu[x]*nu[y]*den
            assert signed==expected
            scalar=Counter()
            for t,v in signed.items():
                scalar[sum(t)]+=v
            for x,v in dist[2].items():
                assert scalar[2*a*step+x]==2*d*den*v
                assert scalar[(2*a-1)*step+x]==-2*d*den*v
            checks.append((d,n,len(atoms),len(expected)))
    stats["restricted_model"]=checks


def main():
    margins()
    original()
    eight_boxes()
    pattern_checks()
    signed_lists()
    signed_signature()
    partial_model()
    local_checks()
    # Coarse search, confirmation at a finer resolution, final fixed refinement.
    coarse=run_grid(1200,[(range(420,436,2),[4,5,6,7]),
                          (range(404,417,2),[4,5,6,7]),
                          (range(397,412,2),[4,5,6,7])])
    mid=run_grid(3600,[(range(426,431),[6]),(range(408,413),[6]),(range(401,407),[6])])
    final=run_grid(7200,[([428],[6]),([410],[6]),(range(402,405),[6])])
    assert [r[1] for r in mid]==[428,410,403]
    assert stats["opt_7200"][0]==[59151,129233,21526,11400,299400]
    for i,c in enumerate([F(98352,100000),F(98922,100000),F(99134,100000)]):
        assert coarse[i][5]>mid[i][5]>final[i][5]
        assert 1-F(2*final[i][5],PRICE*COEF**2)>c
    stats["ast"]="no floating or complex literals, no true division"
    out=json.dumps(stats,ensure_ascii=True,sort_keys=True,separators=(",",":"))
    print("source_sha256="+hashlib.sha256(SOURCE).hexdigest())
    print(out)
    print("payload_sha256="+hashlib.sha256(out.encode("ascii")).hexdigest())
    print("PASS: FINITE only")


if __name__ == "__main__":
    main()
