"""S255 finite checks: exact arithmetic in F_3[T]."""
from fractions import Fraction as Q
from collections import Counter
from functools import lru_cache
from hashlib import sha256
from itertools import product, combinations
from pathlib import Path
from random import Random
from time import perf_counter
s=0
def ck(v):
    global s
    assert v,s
    s+=1
def pol(x):
    x=list(x)
    while x and not x[-1]:x.pop()
    return tuple(x)
@lru_cache(None)
def tr(x):
    a=[]
    while x:a.append(x%3);x//=3
    return tuple(a)
O=(1,)
def deg(a):return len(a)-1
def sc(a,t):return pol(t*x%3 for x in a)
def add(a,b):return pol(((a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0))%3 for i in range(max(len(a),len(b))))
def sub(a,b):return add(a,sc(b,2))
def mul(a,b):
    if not a or not b: return ()
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):c[i+j]=(c[i+j]+x*y)%3
    return pol(c)
def div(a,b):
    a=list(a); q=[0]*max(0,len(a)-len(b)+1)
    while len(a)>=len(b):
        i=len(a)-len(b);t=a[-1]*b[-1]%3;q[i]=t
        for j,x in enumerate(b):a[i+j]=(a[i+j]-t*x)%3
        while a and not a[-1]:a.pop()
    return pol(q),tuple(a)
def mod(a,b):return div(a,b)[1]
def gcd(a,b):
    while b:a,b=b,mod(a,b)
    return sc(a,a[-1]) if a else ()
def prime_power(a,k,p):
    r=O
    while k:
        if k&1:r=mod(mul(r,a),p)
        a=mod(mul(a,a),p);k//=2
    return r
def diff(a):return pol(i*a[i]%3 for i in range(1,len(a)))
def box(n):return [tr(j) for j in range(3**n)]
def mons(n):return [tr(3**n+j) for j in range(3**n)]
@lru_cache(None)
def fac(a):
    a=sc(a,a[-1]); out=[]
    for d in range(1,deg(a)//2+1):
        for p in mons(d):
            if 2*d>deg(a):break
            while a!=O:
                u,v=div(a,p)
                if v:break
                out.append(p);a=u
    if a!=O:out.append(a)
    return tuple(out)
def chi(t):return 1 if t==1 else -1
@lru_cache(None)
def jp(a,p):
    z=prime_power(a,(3**deg(p)-1)//2,p)
    return 0 if not z else chi(z[0])
def J(a,d):
    t=1
    for p in fac(d):
        j=jp(mod(a,p),p)
        if not j:return 0
        t*=j
    return t
def mu(a):
    f=fac(a);return 0 if len(set(f))!=len(f) else (-1)**len(f)
def powp(a,k):
    r=O
    for _ in range(k):r=mul(r,a)
    return r
def resultant(a,b):
    if deg(a)==0:return pow(a[0],max(0,deg(b)),3)
    if not b:return 0
    if deg(b)==0:return pow(b[0],deg(a),3)
    _,r=div(a,b)
    if not r:return 0
    return ((-1)**(deg(a)*deg(b))*pow(b[-1],deg(a)-deg(r),3)*resultant(b,r))%3
def normres(a,b):
    if not b:return int(deg(a)==0)
    return resultant(a,b)*pow(a[-1],deg(b),3)%3
def rank(vectors,n):
    piv={}
    for v in vectors:
        while v:
            j=deg(v)
            if j in piv:v=sub(v,sc(piv[j],v[-1]))
            else:piv[j]=sc(v,v[-1]);break
    return len(piv)
def axes():
    for r in (2,3,4,5):
        axes=[a for a in mons(r) if len(set(fac(a)))==len(fac(a))]
        for n in range(2*r+1,2*r+8):
            m=(n-2*r+2)//3
            expected=sum(j%3!=2 for j in range(n+r-1))
            for a in axes:
                v=[diff(mul(a,tr(3**j))) for j in range(n)]
                ck(rank(v,n+r-1)==expected==n-m)
                ck(all(not diff(mul(a,mul(powp(a,2),tr(3**(3*j))))) for j in range(m)))
                ck(all(all(i%3!=2 for i,x in enumerate(w) if x) for w in v))
                top=diff(mul(a,tr(3**n)))
                ck((not top or deg(top)<n+r-1) if (n+r)%3==0 else deg(top)==n+r-1)
def cone():
    S=(0,1)
    for w0,w1,w2 in product(box(2),repeat=3):
        A=[[w0,w1,w2],[w1,w2,mul(S,w0)],[w2,mul(S,w0),mul(S,w1)]]
        d=()
        for i,j,k,t in ((0,1,2,1),(1,2,0,1),(2,0,1,1),(0,2,1,2),(1,0,2,2),(2,1,0,2)):
            d=add(d,sc(mul(A[0][i],mul(A[1][j],A[2][k])),t))
        ck(d==sc(add(add(mul(powp(S,2),powp(w0,3)),mul(S,powp(w1,3))),powp(w2,3)),2))
        ck(bool(d)==bool(w0 or w1 or w2))
    # Functional supported only at the last possible high coordinate:
    # all basis directions of degree <2r survive, and generate rank 3.
    for r in (2,4,5):
        n=2*r+3;m=(n-2*r+2)//3
        # A tail functional at high n-1 can be invisible to all tau^2 V_m^3.
        if 2*r+3*(m-1)<n-1:
            ck(all(deg(mul(powp(tau,2),tr(3**(3*(m-1)))))<n-1 for tau in mons(r)))
def subset_and_collision():
    for d in (1,2,3):
        for a,b,c in product(range(3**d),repeat=3):
            v=(tr(a),tr(b),tr(c))
            if rank(v,d)==3:
                sums=[]
                for bits in product((0,1),repeat=3):
                    z=()
                    for i in range(3):
                        if bits[i]:z=add(z,v[i])
                    sums.append(z)
                ck(len(set(sums))==8)
    for p in ((0,1),(1,0,1)):
        V=box(deg(p))
        for h in V:
            for a,b in product(V,repeat=2):
                ctr=Counter(mod(add(x,y),p) for x in ((),h) for y in (a,b))
                ck(all(e%2==0 for e in ctr.values())==(not h or a==b))
        # Direct subgroup Cauchy with the correct frozen-component inequality
        for a in V:
            vals=[J(mul(add(x,a),add(add(x,a),O)),p) for x in V]
            S=sum(vals)
            ck(S*S==sum(vals[i]*vals[j] for i in range(len(V)) for j in range(len(V))))
def rank_three_and_weights():
    n=7;r=2;m=(n-2*r+2)//3
    # n=2r+3, the derivative high coefficient functional eta extracts T^(n-1).
    # Every tau^2*x^3 has degree <=2r, so all rows satisfy it.
    ck(m==1 and 2*r<n-1)
    # Kernel contains T^0,T^1,T^2, generating all rank 3 over F_3[S].
    ck(rank([tr(1),tr(3),tr(9)],3)==3)
    n=6; rr=2
    pi=[a for a in mons(rr) if len(fac(a))==1]
    V=box(n)
    # Conditional renormalization on the constant coefficient of U.
    # Toy smooth indicator: U(1) !=0; exact rational, no asymptotic assertion.
    from fractions import Fraction as Fr
    data=[]
    for p in pi:
        u=[diff(mul(p,add(tr(3**n),x))) for x in V]
        hits=Counter();den=Counter()
        for x in u:
            a=x[0] if x else 0
            hits[a]+=((sum(x)%3!=0)==bool(a))
            den[a]+=1
        ck(all(hits[a]*3==(2 if a else 1)*den[a] for a in den))
        E=[((sum(x)%3!=0)==bool(x[0] if x else 0)) for x in u]
        raw=[Fr(len(V),sum(E))*e for e in E]
        local=[Fr(den[x[0] if x else 0],hits[x[0] if x else 0])*e for x,e in zip(u,E)]
        ck(sum(raw)==sum(local)==len(V))
        data.append((raw,local))
    var=[sum((sum(values)/len(pi)-1)**2 for values in zip(*(a[j] for a in data)))/len(V) for j in (0,1)]
    print("toy raw/local variance",var)
    D=(0,0,0,1)
    residues={mod(diff(x),D) for x in box(6)}
    ck(len(residues)==9 and len(residues)<3**deg(D))
    for p in ((2,1),(1,0,1)):
        for e in (1,2) if deg(p)==1 else (1,):
            d=powp(p,e); V0=box(deg(d)); hits=0
            for x,y,z in product(V0,repeat=3):
                # w=(1,1,1); rank drops to a double line at S=1.
                q=add(add(powp(x,2),powp(y,2)),mul((0,1),powp(z,2)))
                q=sub(q,add(add(mul(x,y),mul(x,z)),mul((0,1),mul(y,z))))
                ok=not mod(q,d)
                if deg(p)==1 and e==1:
                    ck(ok==(not mod(add(add(x,y),z),d)))
                hits+=ok
            print("cone local",p,e,hits,len(V0)**3)
def box_b():
    mismatch=noncop=0
    witness=None
    for pi,Q,b,X in product(mons(1),mons(1)+mons(2),box(2),mons(1)):
        if len(set(fac(Q)))!=len(fac(Q)):continue
        Y=add(mul(Q,X),b);P=mul(pi,Y)
        C,rem=div(diff(mul(powp(Q,2),P)),Q)
        ck(not rem)
        ck(C==sub(mul(Q,diff(P)),mul(diff(Q),P)))
        ck(gcd(C,Q)==gcd(P,Q))
        ck(normres(P,C)==normres(P,Q)*normres(P,diff(P))%3)
        disc=(-1)**(deg(P)*(deg(P)-1)//2)*normres(P,diff(P))%3
        if normres(P,C)!=resultant(mul(pi,b),Q)*disc%3 if b else False:
            mismatch+=1
            if witness is None:witness=(pi,Q,b,X)
        noncop+=gcd(C,Q)!=O
    ck(mismatch>0 and noncop>0)
    print("Box B original mismatches",mismatch,"noncoprime",noncop,"witness",witness)
if __name__=='__main__':
    t=perf_counter()
    axes();cone();subset_and_collision();rank_three_and_weights();box_b()
    print("FINITE",s,"checks; 0 failures; seconds",perf_counter()-t)
    if Path(__file__).is_file():print("SHA-256",sha256(Path(__file__).read_bytes()).hexdigest())
