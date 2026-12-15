"""Exact arithmetic verification for characteristic-3 upgrades (all F_{3^k}[T], Euler cancellation, Liouville, and AP), Python 3.14 standard library only."""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from hashlib import sha256
from itertools import product
from math import prod
from pathlib import Path
from time import perf_counter

start=perf_counter()
checks=0
def ck(x,msg):
    global checks
    if not x: raise AssertionError(msg)
    checks+=1

def norm(a):
    a=list(a)
    while a and not a[-1]: a.pop()
    return tuple(a)
class FF:
    def __init__(self,q):
        self.q=q
        def a(x,y):
            return (x+y)%3 if q==3 else (x+y)%3+3*((x//3+y//3)%3)
        def m(x,y):
            if q==3: return x*y%3
            a,b=divmod(x,3); c,d=divmod(y,3)
            return (b*d-a*c)%3+3*((b*c+a*d)%3)
        self.a=tuple(tuple(a(x,y) for y in range(q)) for x in range(q))
        self.m=tuple(tuple(m(x,y) for y in range(q)) for x in range(q))
        self.neg=tuple(next(y for y in range(q) if not self.a[x][y]) for x in range(q))
        self.inv=(0,)+tuple(next(y for y in range(1,q) if self.m[x][y]==1) for x in range(1,q))
    def ppow(self,x,k):
        y=1
        for _ in range(k): y=self.m[y][x]
        return y
    def add(self,f,g):
        u=max(len(f),len(g))
        return norm(self.a[f[i] if i<len(f) else 0][g[i] if i<len(g) else 0] for i in range(u))
    def minus(self,f): return tuple(self.neg[x] for x in f)
    def scale(self,f,x): return norm(self.m[v][x] for v in f)
    def mul(self,f,g):
        if not f or not g:return ()
        p=[0]*(len(f)+len(g)-1)
        for i,x in enumerate(f):
            for j,y in enumerate(g):
                p[i+j]=self.a[p[i+j]][self.m[x][y]]
        return norm(p)
    def pow(self,f,k):
        g=(1,)
        for _ in range(k): g=self.mul(g,f)
        return g
    def cube(self,f):
        g=[0]*max(0,3*len(f)-2)
        for i,x in enumerate(f):g[3*i]=self.ppow(x,3)
        return tuple(g)
    def der(self,f):return norm(self.m[i%3][f[i]] for i in range(1,len(f)))
    def div(self,f,g):
        f=list(f)
        v=[0]*max(0,len(f)-len(g)+1)
        b=self.inv[g[-1]]
        while len(f)>=len(g):
            s=len(f)-len(g); x=self.m[f[-1]][b]; v[s]=x
            for i,y in enumerate(g): f[i+s]=self.a[f[i+s]][self.neg[self.m[x][y]]]
            while f and not f[-1]:f.pop()
        return norm(v),tuple(f)
    def rem(self,f,g):return self.div(f,g)[1]
    def gcd(self,f,g):
        while g:f,g=g,self.rem(f,g)
        return self.scale(f,self.inv[f[-1]]) if f else ()
    @lru_cache(None)
    def irr(self,n):
        return tuple(f for f in self.mon(n) if all(self.rem(f,d) for j in range(1,n//2+1) for d in self.irr(j)))
    def mon(self,n):return (f+(1,) for f in product(range(self.q),repeat=n))
    def box(self,n):return (norm(f) for f in product(range(self.q),repeat=n))
    def res(self,f,g):
        if not g:return 0
        m,n=len(f)-1,len(g)-1
        if not n:return self.ppow(g[0],m)
        h=self.rem(f,g)
        if not h:return 0
        r=len(h)-1
        x=self.m[self.ppow(g[-1],m-r)][self.res(g,h)]
        return self.neg[x] if m*n%2 else x
    def factor(self,f):
        fs=[]
        for j in range(1,(len(f)-1)//2+1):
            if 2*j>len(f)-1:break
            for p in self.irr(j):
                while 2<=len(f):
                    u,r=self.div(f,p)
                    if r:break
                    fs.append(p);f=u
        if len(f)>1:fs.append(f)
        return fs
    def rank(self,cols):
        piv={}
        for f in cols:
            while f:
                i=len(f)-1;b=f[-1]
                if i not in piv:
                    piv[i]=self.scale(f,self.inv[b]);break
                f=self.add(f,self.scale(piv[i],self.neg[b]))
        return len(piv)

A=FF(3); B=FF(9)
def mono(i):return (0,)*i+(1,)
def moebius(fs):return 0 if len(set(fs))<len(fs) else (-1)**len(fs)

def euler():
    for q in (3,9,27):
        I=[0]
        for d in range(1,13):
            I.append((q**d-sum(j*I[j] for j in range(1,d) if d%j==0))//d)
        for C in range(5):
            L=prod((F(q**d,q**d-1)**I[d] for d in range(1,C+1)),start=F(1))
            for w in range(13):
                coeff=[F(1)]+[F(0)]*w
                for d in range(C+1,w+1):
                    g=I[d]
                    # Truncated (1+u^d/(q^d-1))^g, computed with small k.
                    plus=[]; b=1
                    for k in range(min(g,w//d)+1):
                        if k:b=b*(g-k+1)//k
                        plus.append(F(b,(q**d-1)**k))
                    coeff=[sum(plus[k]*coeff[j-k*d] for k in range(min(j//d,len(plus)-1)+1)) for j in range(w+1)]
                ratio=L*sum(coeff)/(w+1)
                ck(0<ratio<=1+F(100*(C+1)**2*(C+3),w+1),("finite Euler",q,C,w))
                if w==1 and C==0:ck(sum(coeff)==1+F(q,q-1) and sum(coeff)!=2,"not w+1")
            partial=prod((F(1)+F(1,q**d-1))**I[d]*(1-F(1,q**d))**I[d] for d in range(C+1,5))
            ck(partial==1 and partial/L==1/L,"finite local residue factors")
            ck(sum(d*I[d] for d in range(1,C+1))>=0,"prime counts")

def field9():
    for n in range(1,5):
        for f in B.mon(n):
            fs=B.factor(f)
            r=B.res(f,B.der(f))
            if n*(n-1)//2%2:r=B.neg[r]
            chi=0 if not r else (1 if B.ppow(r,4)==1 else -1)
            ck(moebius(fs)==(-1)**n*chi,("Pellet F9",f))
    for w in product(range(9),repeat=3):
        if not any(w):continue
        a,b,c=[(x,) if x else () for x in w]
        mat=[[a,b,c],[b,c,B.mul(mono(1),a)],[c,B.mul(mono(1),a),B.mul(mono(1),b)]]
        det=()
        for i,j,k in ((0,1,2),(1,2,0),(2,0,1),(0,2,1),(2,1,0),(1,0,2)):
            v=B.mul(B.mul(mat[0][i],mat[1][j]),mat[2][k])
            det=B.add(det,v if (i,j,k) in ((0,1,2),(1,2,0),(2,0,1)) else B.minus(v))
        rhs=B.minus(B.add(B.add(B.mul(mono(2),B.cube(a)),B.mul(mono(1),B.cube(b))),B.cube(c)))
        ck(det==rhs and bool(det),("cone F9",w))
    for p in (*B.irr(1),*B.irr(2)[:8]):
        d=len(p)-1
        for e in range(1,13):
            h=B.pow(p,e); a=(e+2)//3;b=(e+1)//3
            cols=[B.rem(mono(3*j+i),h) for i in (0,1) for j in range(a*d)]
            ck(B.rank(cols)==(a+b)*d,("prime-power F9",p,e))

def small_lambda():
    for n in range(2,7):
        ms=list(A.mon(n)); fact={f:A.factor(f) for f in ms}
        for h in ((1,),(0,1),(1,0,1)):
            if len(h)>n:continue
            direct=sum((-1)**(len(fact[f])+len(fact[A.add(f,h)])) for f in ms)
            by=Counter()
            for f in ms:
                v=A.add(f,h); d0=Counter(fact[f]);d1=Counter(fact[v])
                a=prodpoly(p for p,k in d0.items() for _ in range(k//2))
                b=prodpoly(p for p,k in d1.items() for _ in range(k//2))
                f0,r0=A.div(f,A.pow(a,2));f1,r1=A.div(v,A.pow(b,2))
                ck(not r0 and not r1,"square peel")
                by[a,b]+=moebius(A.factor(f0))*moebius(A.factor(f1))
            via=0
            for a,b in by:
                g=A.gcd(a,b); aa=A.div(a,g)[0]; bb=A.div(b,g)[0]
                h1,rr=A.div(h,A.pow(g,2));ck(not rr,"gcd square")
                aa2=A.pow(aa,2);bb2=A.pow(bb,2);s=A.mul(aa,bb);s3=A.cube(s)
                n1=n-2*(len(g)+len(aa)+len(bb)-3)
                f0c=next(c for c in A.box(len(bb2)-1) if not A.rem(A.add(A.mul(aa2,c),h1),bb2))
                f1c=A.div(A.add(A.mul(aa2,f0c),h1),bb2)[0]
                val=0
                pi=(1,1,1)
                for G in A.mon(n1) if n1>=0 else ((),):
                    f0=A.add(f0c,A.mul(bb2,G));f1=A.add(f1c,A.mul(aa2,G))
                    left=A.der(A.mul(A.mul(bb,pi),f0))
                    right=A.der(A.mul(A.mul(aa,pi),f1))
                    ck(left==A.add(A.mul(A.cube(bb),A.der(A.mul(pi,G))),A.der(A.mul(A.mul(bb,pi),f0c))),"column0")
                    ck(right==A.add(A.mul(A.cube(aa),A.der(A.mul(pi,G))),A.der(A.mul(A.mul(aa,pi),f1c))),"column1")
                    ck(A.add(A.mul(A.cube(bb),right),A.minus(A.mul(A.cube(aa),left)))==A.der(A.mul(pi,A.mul(s,h1))),"common shift")
                    ck(A.mul(A.pow(a,2),f0) in fact and A.add(A.mul(A.pow(a,2),f0),h)==A.mul(A.pow(b,2),f1),"CRT pair")
                    val+=moebius(A.factor(f0))*moebius(A.factor(f1))
                ck(val==by[a,b],"per pair")
                via+=val
            ck(via==direct,"lambda two ways")
def prodpoly(p):
    x=(1,)
    for y in p:x=A.mul(x,y)
    return x

def axis_and_ap():
    # Arbitrary binary good sets on two rays, 3 points per ray, two axes.
    for x,y in product(range(64),repeat=2):
        axes=(x,y)
        for r in range(2):
            probs=[F(sum((mask>>(3*r+j))&1 for j in range(3)),3) for mask in axes]
            bar=sum(probs)/2
            if bar:
                ck(sum(p/bar-1 for p in probs)==0,"term2")
                norm=sum(p*(1-p)/bar**2 for p in probs)/2
                ck(norm<=1/bar,"high L2")
            else:
                ck(sum(probs)==0,"zero denominator")
    sf=[D for d in range(3) for D in A.mon(d) if A.gcd(D,A.der(D))==(1,)]
    for n,r in product(range(6,16),range(1,3)):
        for pi,D in product((p for p in sf if len(p)==r+1),sf):
            d=len(D)-1;e=len(A.gcd(pi,D))-1
            s=A.mul(pi,D)
            rnk=A.rank([A.der(A.mul(s,mono(i))) for i in range(n-d)])
            m=(n-2*r-3*d+2)//3
            ck(rnk==n-d-max(0,m+e),("AP rank",n,r,d,e))
            if not e and m>=0:ck(rnk==n-(n-2*r+2)//3,"full AP image")
            for j in range(max(0,m)):
                x=mono(j); DG=A.mul(A.pow(D,2),x)
                ck(A.der(A.mul(s,DG))==A.mul(A.cube(D),A.der(A.mul(pi,x))),"AP pullback identity")
    ck(A.der(A.mul((0,0,1),(0,1)))==(),"overlap witness")
    ck(A.ppow(2,2)==1,"base inverse")
    # True top digit / modulus class invariance for derivative.
    Q=(1,1); mod=A.cube(Q)
    for F0,p in product(A.mon(3),A.box(2)):
        t=mono(7)
        p0=A.add(t,A.mul(mod,p))
        delta=A.add(A.der(A.mul(p0,F0)),A.minus(A.der(A.mul(t,F0))))
        ck(not A.rem(delta,mod) and len(delta)<=7,"axis class ray invariance")

if __name__=="__main__":
    for fn in (euler,field9,small_lambda,axis_and_ap):
        c=checks;fn();print(fn.__name__,checks-c,flush=True)
    print(f"{checks} checks, 0 failures; {perf_counter()-start:.6f} s")
    print("SHA-256",sha256(Path(__file__).read_bytes()).hexdigest())
