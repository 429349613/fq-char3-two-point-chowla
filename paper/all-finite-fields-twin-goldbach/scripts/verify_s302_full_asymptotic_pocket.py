"""S302. Exact finite certificates. No analytic inference from samples."""
import ast
import hashlib
import json
import sys
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from pathlib import Path

source=Path(__file__).read_bytes()
assert __debug__ and sys.version_info[:2]==(3,14)
for node in ast.walk(ast.parse(source)):
    assert not isinstance(node,ast.Div)
    assert not isinstance(node,ast.Constant) or type(node.value) not in (float,complex)
    if isinstance(node,ast.Call) and isinstance(node.func,ast.Name):
        assert node.func.id not in ("float","complex","eval","exec","pow")
    if isinstance(node,ast.BinOp) and isinstance(node.op,ast.Pow):
        assert not isinstance(node.right,ast.UnaryOp)
reverse=sys.argv[1:]==["--reverse"]
assert reverse or not sys.argv[1:]
out={}

def vertices(planes):
    # Each triple means a*u+b*s<=c.
    pts=set()
    for (a,b,c),(d,e,f) in combinations(planes,2):
        det=a*e-b*d
        if det:
            u,s=F(e*c-b*f,det),F(a*f-d*c,det)
            if all(p*u+r*s<=t for p,r,t in planes):
                pts.add((u,s))
    return sorted(pts)

def subs(axis):
    v={0}
    for x in axis:
        v|={t+x for t in v}
    return v

def tri(R,T,U,L,n):
    return (L-R,n-2*L-T-2*U,2*n-L-R-5*T-2*U)

def check_geometry():
    base=[(-3,0,-1),(1,-1,0),(-4,1,-1),(2,9,5),(5,2,3),(0,40,19)]
    old=vertices(base)
    new=vertices(base+[(2,5,3)])
    assert old==[(F(1,3),F(1,3)),(F(7,19),F(9,19)),(F(17,41),F(19,41)),(F(3,7),F(3,7))]
    assert new==[old[0],(F(4,11),F(5,11)),old[-1]]
    assert max(s for u,s in old)==F(9,19)>F(15,32)
    assert all(a*F(3,8)+b*F(47,100)<c for a,b,c in base)
    for u,s in old:
        assert 4*(1-2*u)>=1-s and 3*s-2*u<1 and s+2*u>=1
    u,s=F(393,1000),F(442,1000)
    m,V=1-s,1-u
    w=F(s+u,3)
    assert 3-5*s-2*u==F(1,250)
    assert w==F(167,600) and F(m,2)-w==F(1,1500)
    assert tri(F(m,2),F(m,2),0,F(V,2),1)==(F(49,2000),F(114,1000),F(45,2000))
    x,y=F(76,192),F(96,216)
    assert 5*y+2*x-3-F(7,1000)==F(31,4500)>0
    assert 2*192*2*216==165888
    assert 3*x>1 and y-x>F(2,1000)
    # The balanced two-factor menu and the free three-factor relaxation.
    assert F(1,2)-F(4,28)>F(2,7) and 2-3*F(4,7)==F(2,7)
    assert 2*F(5,8)-1==F(2-2*F(5,8),3)
    assert F(m,2)<F(607,2000)<2-3*m
    for k in (3,4):
        assert not any(F(m,2)<F(t,k)<min(F(1,2)-F(m,4),2-3*m) for t in range(k+1))
    out["old"]=[[str(u),str(s)] for u,s in old]
    out["new"]=[[str(u),str(s)] for u,s in new]
    # Fixed degrees from the opposing examples; not an optimization grid.
    n=2000
    X=(884,558,558)
    Y=(786,557,657)
    tally=[0]*5
    for one,two in ((X,Y),(Y,X)):
        for i in range(3):
            A=one[:i]+one[i+1:]
            for cols in product(range(3),repeat=2):
                R,T,U=[sum(x for x,t in zip(A,cols) if t==j) for j in range(3)]
                for L in subs(two)-{0,n}:
                    assert min(tri(R,T,U,L,n))<=0
                    tally[0]+=1
            for R in subs(A):
                for L in two:
                    assert not (R<L and 4*(sum(A)-R)+max(0,R-(n-L))<n+L-R)
                    tally[1]+=1
            for j in range(3):
                B=two[:j]+two[j+1:]
                sig=sum(A)+sum(B)-n
                for z in subs(A+B):
                    assert not (sig<z and 3*z<n-sig)
                    tally[2]+=1
                for a,b in product(A,B):
                    assert 2*(sum(A)+sum(B)-a-b)>=n
                    assert 2*sig+sum(B)>=2*a
                    tally[3]+=1
                    tally[4]+=1
    out["failed_menu_tests"]=tally

def small_prime_tail():
    cases={}
    for q in (3,5,9):
        r=120
        n=q**(r+2)
        pi=[0]
        for i in range(1,r+1):
            t=q**i-sum(j*pi[j] for j in range(1,i) if i%j==0)
            assert t%i==0
            pi.append(t//i)
        assert sum(j*pi[j] for j in range(1,r+1))<n
        least=0
        for a in range(61,119,3):
            least+=a
            assert sum(F(pi[j],q**j) for j in range(a,a+3))>=F(1,160)
        assert least==1790>9*(r+2) and q**r>6*161**20
        cases[q]=(least,9*(r+2))
    out["cutoff"]=cases

check_geometry()
small_prime_tail()

# F_3[T], least significant trit first.
q=3
cache=lru_cache(maxsize=None)
@cache
def digits(a):
    x=[]
    while a:
        a,r=divmod(a,q)
        x.append(r)
    return tuple(x)

def deg(a): return len(digits(a))-1
def mono(d): return range(q**d,2*q**d)
def at(a,i): return a//q**i%q
def add(a,b,s=1):
    return sum((at(a,i)+s*at(b,i))%q*q**i for i in range(max(deg(a),deg(b))+1))
def sub(a,b): return add(a,b,-1)

def mul(*args):
    a=1
    for b in args:
        if not a or not b: return 0
        d=[0]*(deg(a)+deg(b)+1)
        for i,v in enumerate(digits(a)):
            for j,w in enumerate(digits(b)):
                d[i+j]+=v*w
        a=sum(x%3*3**i for i,x in enumerate(d))
    return a

def qr(a,b):
    assert b
    k=0
    while a and deg(a)>=deg(b):
        z=digits(a)[-1]*digits(b)[-1]%3
        t=deg(a)-deg(b)
        k+=z*3**t
        a=sub(a,mul(z,b)*3**t)
    return k,a

def rem(a,b):return qr(a,b)[1]

@cache
def inv(a,b):
    x,y,m,n=1,0,a,b
    while n:
        t,u=qr(m,n)
        x,y,m,n=y,sub(x,mul(t,y)),n,u
    assert deg(m)==0
    z=rem(mul(x,m),b)
    assert rem(mul(a,z),b)==1
    return z

def res(a,b):return at(rem(a,b),deg(b)-1)
@cache
def primes(d):
    return tuple(a for a in mono(d) if all(rem(a,b) for i in range(1,1+d//2) for b in mono(i)))

def dot(a,b):return sum(x*y for x,y in zip(a,b,strict=True))

def traces(X):
    G=[[dot(x,y) for y in X] for x in X]
    return (sum(G[i][i] for i in range(len(G))),sum(dot(x,x) for x in G),
            sum(z*dot(x,y) for x in G for y,z in zip(G,x,strict=True)))

def maxbox(X):
    return max(sum(abs(dot(row,(1,)+b)) for row in X)
               for b in product((-1,1),repeat=len(X[0])-1))

def dispersion():
    data=[(r,v,w,qr(sub(w,v),r)[0]) for r in primes(2) for v in primes(3)
          for w in primes(3) if w!=v and not rem(sub(w,v),r)]
    assert len(data)==6 and data[0]==(10,43,53,1)
    U,V=primes(4)[:9],primes(4)[9:]
    assert U[0]==86 and V[0]==121
    for a in (2,2*3**10):
        mats=[]
        bad=topcount=0
        for r,v,w,k in data:
            assert w==add(v,mul(r,k))
            X=[]
            for c in U:
                row=[]
                for d in V:
                    rc=mul(r,c)
                    N=mul(rc,d)
                    b=rem(mul(a,inv(v,rc)),rc)
                    t=rem(mul(sub(a,mul(w,b)),inv(mul(w,rc),d)),d)
                    x=add(b,mul(rc,t))
                    assert rem(sub(mul(v,x),a),rc)==0
                    assert rem(sub(mul(w,x),a),mul(r,d))==0
                    row.append(27*int(x//3**7==1)-1)
                    if (c,d)!=(86,121): continue
                    for z in (reversed(range(27)) if reverse else range(27)):
                        lhs=res(mul(z,x),N)
                        top=res(mul(z,a),mul(v,N))
                        mid=-res(mul(z,a,inv(N,v)),v)
                        last=-res(mul(z,a,k,inv(mul(v,w,c),d)),d)
                        wrong=-res(mul(z,a,a,k,inv(mul(v,w,c),d)),d)
                        once=res(mul(z,a,k,inv(mul(v,d),mul(w,c))),mul(w,c))
                        assert (lhs-top-mid-last)%3==(lhs-top-once)%3==0
                        assert top==at(a,10)*at(z,2)%3
                        bad+=int((lhs-top-mid-wrong)%3!=0)
                        topcount+=int(top!=0)
                        if r==10 and v==43 and z==(1 if a==2 else 9):
                            out["crt_"+str(a)]=(x,lhs,top,mid%3,last%3,wrong%3)
                X.append(row)
            mats.append(X)
        assert bad>0 and (topcount>0)==(a!=2)
        agg=[[sum(z[i][j] for z in mats) for j in range(9)] for i in range(9)]
        first=traces(mats[0]),sum(map(sum,mats[0])),maxbox(mats[0])
        combined=traces(agg),maxbox(agg)
        if a==2:
            assert first==((3456,4257360,5576272632),54,170)
            assert combined==((23328,130262094,878368342005),576)
        else:
            assert first==((1431,952803,658140471),-27,103)
            assert combined==((12717,36013329,129191712777),411)
        out["matrix_"+str(a)]=(first,tuple(map(sum,zip(*(traces(x) for x in mats)))),
                               sum(maxbox(x) for x in mats),combined,bad,topcount)

def triple(x,y):
    # x times conjugate y in Z[C_3]; specialize at a primitive cube root at the end.
    a,b,c=x
    j,k,l=y
    return (a*j+b*k+c*l,a*l+b*j+c*k,a*k+b*l+c*j)

def real(M):
    assert all(b==c for row in M for a,b,c in row)
    return [[a-b for a,b,c in row] for row in M]

def circle():
    n=7
    E=primes(3)
    A=tuple(x for x in mono(4) if all(rem(x,p) for p in primes(1)))
    assert len(E)==8 and len(A)==24
    products=[[mul(e,t) for e in E] for t in A]
    x=[[tuple(at(t,i) for i in range(n-1,-1,-1)) for t in row] for row in products]
    def freq(D):
        return {tuple(at(qr(j*3**n,D)[0],i) for i in range(n)) for j in range(1,3**deg(D))}
    major={(0,)*n}.union(*(freq(D) for D in primes(1)))
    marked={alpha:{i for i,t in enumerate(A) if not rem(t,D)} for D in primes(2) for alpha in freq(D)}
    assert len(major)==7 and len(marked)==24
    def zero():return [[[0,0,0] for j in A] for i in A]
    B,Bbig,Bdiv=zero(),zero(),zero()
    Km,KM=[{1:zero(),-1:zero()} for _ in range(2)]
    for alpha in product((2,1,0) if reverse else range(3),repeat=n):
        vec=[]
        for row in x:
            w=[0,0,0]
            for u in row: w[dot(alpha,u)%3]+=1
            vec.append(w)
        minus=[(aa,c,b) for aa,b,c in vec]
        norm=sum(triple(t,t)[0]-triple(t,t)[1] for t in vec)
        active=KM if alpha in major else Km
        if not norm: continue
        for i in range(len(A)):
            for j in range(len(A)):
                term=triple(vec[i],vec[j])
                other=triple(minus[i],vec[j])
                for t in range(3):
                    active[1][i][j][t]+=term[(t-alpha[n-1])%3]
                    active[-1][i][j][t]+=other[t]
                    if alpha in major: continue
                    B[i][j][t]+=norm*term[t]
                    if alpha in marked:
                        Bbig[i][j][t]+=norm*term[t]
                        if i in marked[alpha] and j in marked[alpha]:
                            Bdiv[i][j][t]+=norm*term[t]
    for lam,h in [(1,1),(-1,2*3**n)]:
        M,m=real(KM[lam]),real(Km[lam])
        phys=[[sum(int(j==add(h,e,lam)) for e in xs for j in ys) for ys in products] for xs in products]
        assert all(3**n*phys[i][j]==M[i][j]+m[i][j] for i in range(len(A)) for j in range(len(A)))
        out["circle_"+str(lam)]=(sum(map(sum,phys)),traces(m))
    assert out["circle_1"]==(12,(56703276,268025225706828,1269894012803592127596))
    assert out["circle_-1"]==(24,(110432088,1017622219331376,11666088578489978392632))
    out["paired"]=[sum(dot(row,row) for row in real(W)) for W in (B,Bbig,Bdiv)]
    assert out["paired"]==[305673576587586,687726577332,585915973632]

dispersion()
circle()
payload=json.dumps(out,sort_keys=True,separators=(",",":"))
print("source_sha256="+hashlib.sha256(source).hexdigest())
print(payload)
print("payload_sha256="+hashlib.sha256(payload.encode("ascii")).hexdigest())
print("PASS: FINITE")
