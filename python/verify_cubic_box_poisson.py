"""Exact F_3[T] tests for S260. Finite audits, not asymptotic certification."""
from itertools import product
from collections import Counter
from fractions import Fraction as F
from time import perf_counter
from pathlib import Path
from hashlib import sha256

START = perf_counter()
CHECKS = 0
T = (0, 1)
ONE = (1,)
Z = ()

def ck(x, label):
    global CHECKS
    CHECKS += 1
    if not x:
        raise AssertionError(f"check {CHECKS}: {label}")

def trim(x):
    a = list(x)
    while a and a[-1] == 0:
        a.pop()
    return tuple(a)

def coef(a, i):
    return a[i] if 0 <= i < len(a) else 0

def add(a, b, sign=1):
    return trim((coef(a, i)+sign*coef(b, i)) % 3 for i in range(max(len(a),len(b))))

def mul(a,b):
    if not a or not b:
        return Z
    c = [0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j]=(c[i+j]+x*y)%3
    return trim(c)

def mod(a,r):
    a = list(a)
    while len(a)>=len(r):
        k=len(a)-len(r)
        t=a[-1]*r[-1]%3
        for j,y in enumerate(r):
            a[k+j]=(a[k+j]-t*y)%3
        while a and a[-1]==0:
            a.pop()
    return tuple(a)

def cube(a):
    return trim(coef(a,i//3) if i%3==0 else 0 for i in range(max(0,3*len(a)-2)))

def box(k):
    return tuple(trim(a) for a in product(range(3),repeat=max(k,0)))

def e(a,r):
    return coef(mod(a,r),len(r)-2)

def deriv(a):
    return trim(i*a[i]%3 for i in range(1,len(a)))

def plus_counts(counts):
    return counts[0]-counts[2], counts[1]-counts[2]

def check_poisson(m0,m1,k1,k2):
    r=mul(m0,m1)
    d=len(r)-1
    full=box(d)
    roots={mod(cube(x),r):x for x in full}
    ck(len(roots)==len(full),"squarefree Frobenius")
    gamma=roots[mod(T,r)]
    inv01=next(x for x in box(len(m1)-1) if mod(mul(m0,x),m1)==ONE)
    inv10=next(x for x in box(len(m0)-1) if mod(mul(m1,x),m0)==ONE)
    uv=[]
    sy=box(k2)
    for u in full:
        v=mod(mul(gamma,u),r)
        direct=all(e(mul(u,x),r)==0 for x in box(k1)) and all(e(mul(v,y),r)==0 for y in sy)
        short=(len(u)<=max(d-k1,0) and len(v)<=max(d-k2,0))
        ck(short==direct,"dual short boxes")
        ck(mod(add(cube(v),mul(T,cube(u)),-1),r)==Z,"dual cubic")
        if short:
            uv.append((u,v))
    domain=[(x,y,add(cube(x),mul(T,cube(y)),-1)) for x in box(k1) for y in sy]
    for axis in box(2):
        h=(1,0,1)
        b=deriv(mul(add((0,0,1),axis),h))
        u0=(2,)+(0,)*8+(1,)
        q=cube((2,1))
        qi=[x for x in full if mod(mul(q,x),r)==ONE]
        if not qi:
            continue
        qi=qi[0]
        a0=roots[mod(mul(qi,u0),r)]
        a1=roots[mod(mul(qi,add(u0,b)),r)]
        c=add(mul(mul(m1,inv10),a0),mul(mul(m0,inv01),a1))
        c=mod(add(Z,c,-1),r)
        count=0
        for x,y,f in domain:
            u=add(u0,mul(q,f))
            original=mod(u,m0)==Z and mod(add(u,b),m1)==Z
            ck(original==(mod(add(add(x,mul(gamma,y),-1),c,-1),r)==Z),"CRT linearization")
            count+=original
        terms=Counter()
        for u,v in uv:
            p=e(mul(u,c),r)
            split=(-e(mul(mul(u,a0),inv10),m0)-e(mul(mul(u,a1),inv01),m1))%3
            ck(p==split,"CRT phase")
            terms[p]+=1
        ck(plus_counts(terms)==(count*3**(d-k1-k2),0) if d>=k1+k2 else
           tuple(x*3**(k1+k2-d) for x in plus_counts(terms))==(count,0),"exact Poisson")
    return d,len(uv)

def check_axes():
    # Exact Parseval for an affine axis: multiplicity collisions, not automatic saving.
    r=3
    axes=box(r)
    phases=[((1,0,0),1,0),((1,0,0),2,0),((0,1,1),3,1),((1,1,2),2,2)]
    total=Counter()
    for a in axes:
        data=[((sum(coef(a,i)*l[i] for i in range(r))+t)%3,w) for l,w,t in phases]
        for p,w in data:
            for q,v in data:
                total[(p-q)%3]+=w*v
    diag=Counter()
    for l,w,t in phases:
        for L,v,s in phases:
            if l==L:
                diag[(t-s)%3]+=w*v
    ck(plus_counts(total)==tuple(3**r*x for x in plus_counts(diag)),"axis exact collisions")
    ck(plus_counts(diag)==(22,0),"collision exceeds sum of term squares")

def check_single():
    # A disjoint CRT character vanishes on the plant; a shared-factor character need not.
    p=(1,0,1)
    q=(2,1,1)
    r=(2,1)
    rows=[add(cube(x),mul(T,cube(y)),-1) for x in box(3) for y in box(3)]
    vals=Counter(mod(u,mul(mul(p,q),r)) for u in rows)
    ck(len(vals)==3**5 and len(set(vals.values()))==1,"disjoint product rank")
    for d,answer in [(r,(0,0)),(p,(9,0))]:
        c=Counter(e(u,d) for u in rows if mod(u,mul(p,q))==Z)
        ck(plus_counts(c)==answer,"single planting Fourier disjoint/overlap")

def check_zero_fibre():
    pi=(1,0,1)
    n=7
    t7=(0,)*n+(1,)
    zero={add(t7,f) for f in box(n) if deriv(mul(pi,add(t7,f)))==Z}
    expected={mul(mul(pi,pi),cube(add(T,a))) for a in box(1)}
    ck(zero==expected and len(zero)==3,"zero fibre of derivative on monic F")
    p,q=(1,0,1),(2,1,1)
    g=lambda u: F(int(mod(u,mul(p,q))==Z))*3**4
    gfix=lambda u: g(u) if u else F(0)
    ck(g(Z)==81 and gfix(Z)==0 and gfix(mul(p,q))==g(mul(p,q)),
       "zero deletion only removes exceptional fibre")
    ck(F(778,1000)-F(2,100)-F(101,150)==F(127,1500)>0,
       "positive zero-fibre variance exponent")

def check_thresholds():
    # A .37 plant alone does not bound the combined large-prime mass.
    n=10000
    planted=3700
    ck(n-planted>=6300 and 6300+3300>6400,"one-sided false implication")
    ck(2*F(365,1000)+2*F(32,100)==F(137,100),"two added giant test degrees")
    ck(2*(1-F(365,1000))>F(64,100),"double giant unexcluded")
    ck(F(2,3)*(1+F(1,100))==F(101,150),"raw dimension threshold")
    ck(F(1369,512)<F(65,24),"symmetric rational certificate")
    # Abstract two-indicator model only; not matching all arithmetic moments.
    fake={(1,0):F(1,2),(0,1):F(1,2)}
    match={(1,1):F(1,2),(0,0):F(1,2)}
    for j in (0,1):
        ck(sum(k[j]*v for k,v in fake.items())==sum(k[j]*v for k,v in match.items()),"coarse coupling equal marginal")
    ck(fake.get((0,0),0)==0 and match[(0,0)]==F(1,2),"coarse coupling can erase good event")

def main():
    a=(1,0,1)
    b=(2,1,1)
    c=(2,2,1)
    cases=[(T,a,1,1),(a,mul(T,b),1,2),(mul(a,c),T,2,2),(a,b,2,1)]
    for p,q,j,k in cases:
        print("POISSON d, dual size =",check_poisson(p,q,j,k))
    check_axes()
    check_single()
    check_thresholds()
    check_zero_fibre()
    print(f"CHECKS={CHECKS} FAILURES=0 ELAPSED={perf_counter()-START:.6f}s")
    p=Path(__file__)
    if p.is_file():
        print("SHA256="+sha256(p.read_bytes()).hexdigest().upper())

if __name__=="__main__":
    main()

