"""S275 exact local audit. Run with py -3.14 -I -B."""
import ast
from fractions import Fraction as F
from functools import lru_cache
from hashlib import sha256
from itertools import product
from collections import Counter
from math import comb
from pathlib import Path
from time import perf_counter_ns

start = perf_counter_ns()
checks = 0
def ck(ok, label):
    global checks
    if not ok:
        raise AssertionError(label)
    checks += 1

class Field:
    def __init__(self, n):
        self.n, self.q = n, 3**n
        self.dig = [tuple((i//3**k)%3 for k in range(n)) for i in range(self.q)]
        self.add = [[self.enc(x+y for x,y in zip(a,b)) for b in self.dig] for a in self.dig]
        if n==1:
            self.mod=(0,)
        else:
            for c in self.dig[1:]:
                if c[0]:
                    if not any(self.divides(c,d+(1,)) for k in range(1,n//2+1)
                               for d in product(range(3),repeat=k)):
                        self.mod=c
                        break
            else: raise AssertionError('irreducible not found')
        self.mul=[[self.mul0(a,b) for b in self.dig] for a in self.dig]
        self.inv=[0]+[row.index(1) for row in self.mul[1:]]
        self.tr=[]
        for a in range(self.q):
            out,x=0,a
            for _ in range(n):
                out=self.add[out][x]; x=self.pow(x,3)
            ck(out<3 and x==a,('field trace',n,a))
            self.tr.append(out)
        ck(any(self.tr),'nontrivial trace')
    @staticmethod
    def enc(a):
        return sum((x%3)*3**i for i,x in enumerate(a))
    @staticmethod
    def divides(c,d):
        r=list(c)+[1]; k=len(d)-1
        for i in range(len(c),k-1,-1):
            a=r[i]
            for j,v in enumerate(d):
                r[i-k+j]=(r[i-k+j]-a*v)%3
        return not any(r[:k])
    def mul0(self,a,b):
        z=[0]*(2*self.n-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b):
                z[i+j]+=x*y
        for j in range(len(z)-1,self.n-1,-1):
            for i,c in enumerate(self.mod):
                z[j-self.n+i]-=z[j]*c
        return self.enc(z[:self.n])
    def pow(self,a,j):
        z=1
        while j:
            if j&1:z=self.mul[z][a]
            a=self.mul[a][a];j//=2
        return z

def norm(c):
    x,y=c[0]-c[2],c[1]-c[2]
    return x*x-x*y+y*y


def plus(x,y): return x[0]+y[0],x[1]+y[1]
def minus(x):return -x[0],-x[1]
def times(x,y):
    a,b=x;c,d=y
    return a*c-b*d,a*d+b*c-b*d
def cn(x):return x[0]-x[1],-x[1]
def nsq(x):return x[0]**2-x[0]*x[1]+x[1]**2
def scale(a,x):return a*x[0],a*x[1]
def total(items):
    a=b=0
    for r,s in items:a+=r;b+=s
    return a,b
omega=((1,0),(0,1),(-1,-1))

@lru_cache(None)
def digits(a):
    out=[]
    while a:
        a,b=divmod(a,3);out.append(b)
    return tuple(out)
def enc(a):return sum((v%3)*3**i for i,v in enumerate(a))
def deg(a):return len(digits(a))-1
def add(a,b):
    p,q=digits(a),digits(b)
    return enc((p[i] if i<len(p) else 0)+(q[i] if i<len(q) else 0) for i in range(max(len(p),len(q))))
def neg(a):return enc(-v for v in digits(a))
def sub(a,b):return add(a,neg(b))
def mul(a,b):
    if not a or not b:return 0
    p,q=digits(a),digits(b);r=[0]*(len(p)+len(q)-1)
    for i,x in enumerate(p):
        for j,y in enumerate(q):r[i+j]+=x*y
    return enc(r)
def mon(a):return a if digits(a)[-1]==1 else neg(a)
def div(a,b):
    assert b
    r=list(digits(a));p=digits(b); out=[0]*max(0,len(r)-len(p)+1)
    for i in range(len(out)-1,-1,-1):
        c=r[i+len(p)-1]*p[-1]%3;out[i]=c
        for j,v in enumerate(p):r[i+j]=(r[i+j]-c*v)%3
    return enc(out),enc(r)
def rem(a,b):return div(a,b)[1]
def gcd(a,b):
    while b:a,b=b,rem(a,b)
    return mon(a) if a else 0
def cube(a):return sum(c*3**(3*i) for i,c in enumerate(digits(a)))
def monics(d):return range(3**d,2*3**d)
@lru_cache(None)
def primes(d):
    return tuple(v for v in monics(d) if all(rem(v,p) for e in range(1,d//2+1) for p in primes(e)))
@lru_cache(None)
def fac(a):
    z=[]
    for d in range(1,deg(a)//2+1):
        for p in primes(d):
            while a>2:
                q,r=div(a,p)
                if r:break
                z.append(p);a=q
    if a>2:z.append(mon(a))
    return tuple(z)
def sign(a,l):
    v=fac(a)
    if not l and len(set(v))<len(v):return 0
    return (-1)**len(v)
def rank(rows,k):
    basis={}
    for row in rows:
        z=list(row)
        for j in range(k):
            v=z[j]%3
            if not v:continue
            if j not in basis:
                basis[j]=[x*v%3 for x in z];break
            z=[(x-v*y)%3 for x,y in zip(z,basis[j])]
    return len(basis)

def fmt(z):return str(z)
def int_coordinates(k):
    K=Field(k);q=K.q;A=K.add;M=K.mul
    def trim(p):
        p=list(p)
        while p and not p[-1]:p.pop()
        return tuple(p)
    def pa(a,b):
        return trim(A[a[i] if i<len(a) else 0][b[i] if i<len(b) else 0] for i in range(max(len(a),len(b))))
    def sc(a,c):return trim(M[x][c] for x in a)
    def pm(a,b):
        if not a or not b:return ()
        r=[0]*(len(a)+len(b)-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b):r[i+j]=A[r[i+j]][M[x][y]]
        return trim(r)
    def po(a,e):
        b=(1,)
        for _ in range(e):b=pm(b,a)
        return b
    def pd(a):return trim(M[x][i%3] for i,x in enumerate(a) if i)
    def neg(a):return sc(a,2)
    def div(a,b):
        r=list(a);out=[0]*max(0,len(r)-len(b)+1)
        for i in range(len(out)-1,-1,-1):
            z=M[r[i+len(b)-1]][K.inv[b[-1]]];out[i]=z
            for j,v in enumerate(b):
                r[i+j]=A[r[i+j]][M[2][M[z][v]]]
        return trim(out),trim(r)
    def eqrem(a,m):return div(a,m)[1]
    def pols(n):return map(trim,product(range(q),repeat=n))
    L0=(0,1);L1=(1,1);S=pm(L0,L1);S3=po(S,3)
    def C(p,Y,L,a,lam):
        return pd(pm(pm(po(L,2),p),pa(sc(pm(L,Y),lam),a)))
    pi0=(1,0,0,0,0,0,0,1)
    for lam in (1,2):
        for a,b in [(1,2),(4%q,0),(2,5%q)]:
            a0=(a,);a1=trim((b,1))
            H=pa(sc(pm(div(S3,L1)[0],a1),lam),neg(pm(div(S3,L0)[0],a0)))
            ck(bool(H),'nonproportional rows')
            images=set()
            for P in pols(2):
                pi=pa(pi0,pm(S3,P))
                d0=pd(pm(P,pm(div(S3,L0)[0],a0)))
                d1=pd(sc(pm(P,pm(div(S3,L1)[0],a1)),lam))
                w=pd(pm(P,H));ck(pa(d1,neg(d0))==w,'normalized translation exact'); images.add(w)
                for Y0 in pols(1):
                    Y=pa((0,0,1),Y0);U=pd(pm(pi,Y))
                    U0=pd(pm(pi0,Y))
                    rows=[]
                    for L,a_i,d_i,li in ((L0,a0,d0,1),(L1,a1,d1,lam)):
                        cc=C(pi,Y,L,a_i,li)
                        cc0=C(pi0,Y,L,a_i,li)
                        b0=pd(pm(pm(po(L,2),pi0),a_i))
                        ck(cc==pa(b0,sc(pm(po(L,3),pa(U,d_i)),li)),'intrinsic exact')
                        ck(cc0==pa(b0,sc(pm(po(L,3),U0),li)),'fixed offset')
                        ck(C(pi,pa(Y,pm(po(pi,2),po(Y0,3))),L,a_i,li)==cc,'cubic fibre')
                        rows.append(cc)
                    ck(pa(pm(po(L0,3),sc(rows[1],lam)),neg(pm(po(L1,3),rows[0])))==pd(pm(pi,H)),
                       'cross-scaled determinant')
                    # Trace character pullback conjugation with any nontrivial trace coefficient
                    for c in range(q):
                        v=pa(U,d0);u=v[0] if v else 0
                        x=U[0] if U else 0;y=d0[0] if d0 else 0
                        ck(K.tr[M[c][u]]==(K.tr[M[c][x]]+K.tr[M[c][y]])%3,'unit phase')
            ck(len(images)>=q,'subgroup rank')
    # Y=x0+lcm(A²,B²)Z for reflected or shifted source congruences, including overlap.
    for lam in (1,2):
        for B in (L0,L1):
            AA=po(L0,2);BB=po(B,2)
            modulus=AA if L0==B else pm(AA,BB)
            for h in ((0,1),(0,0,1),(1,1)):
                reps={y for y in pols(deg0(modulus)) if not eqrem(y,AA) and not eqrem(pa(sc(y,lam),h),BB)}
                ck(len(reps) in (0,1),'square CRT residue')
                for y in pols(deg0(modulus)+1 if q==3 else deg0(modulus)):
                    target=not eqrem(y,AA) and not eqrem(pa(sc(y,lam),h),BB)
                    ck(target==(eqrem(y,modulus) in reps),'squares reflected CRT')
    # Intrinsic toy: support size over x is 1+(enc(x) mod q), Fourier on x with all q trace characters.
    # G is DFT-conjugate to diag(sizes/q), hence min exact 1/q. Show ambient collapsed char counterexample.
    sizes=tuple(1+x for x in range(q));eigen=tuple(F(s,q) for s in sizes)
    for u in range(q):
        ft0=total(scale(F(s,q*q)*F(q,s),omega[(-K.tr[M[u][x]])%3]) for x,s in enumerate(sizes))
        ck(ft0==(int(u==0),0),'intrinsic Gv=e0')
    ck(min(eigen)==F(1,q),'positive intrinsic min')
    val=sum(F(s,q*q)*F(q,s)**2 for s in sizes)
    ck(val==sum(F(1,s) for s in sizes),'minimum norm')
    ck(any(K.tr) and all(K.tr[M[c][0]]==0 for c in range(q)),'ambient forced x=0')
    print('intrinsic q',q,'lambda_min',min(eigen),'norm_squared',val)

def deg0(p):return len(p)-1
def linear_rank(rows,k):
    basis={}
    for row in rows:
        z=list(row)
        for j in range(k):
            v=z[j]%3
            if not v:continue
            if j not in basis:basis[j]=[x*v%3 for x in z];break
            z=[(x-v*y)%3 for x,y in zip(z,basis[j])]
    return len(basis)
def windows(n,x):
    A=n-x;qA=3**A;qN=3**n; d0=[digits(i)+(0,)*(A-len(digits(i))) for i in range(qA)]
    plus=[[enc(x+y for x,y in zip(a,b)) for b in d0] for a in d0]
    f0=[sign(qN+i,0) for i in range(qN)];f1=[sign(qN+i,1) for i in range(qN)]
    full=[0,0]; short=[[[0,0] for _ in range(n+1)] for _ in range(2)]
    hist=Counter()
    for ix,X in enumerate(monics(A)):
        rows=[mul(X,D)-qN for D in monics(x)]
        # Leading digit n removed; remainder translation freely runs V_A.
        v=[[0]*qA for _ in range(2)]
        for low,high in (divmod(y,qA)[::-1] for y in rows):
            table=plus[low];s=high*qA
            for r,index in enumerate(table):
                v[0][r]+=f0[s+index];v[1][r]+=f1[s+index]
        v=[[z*z for z in w] for w in v]; f=[sum(z) for z in v]
        full[0]+=f[0];full[1]+=f[1]
        center=rem(3**(n-1)+2,X)
        for c in range(2):
            for H in range(1,n+1):
                dH=3**min(H,A)
                for a in range(2):
                    r=f[a] if H>=A else sum(v[a][i] for i in plus[center if c else 0][:dH])
                    ck(r<=f[a] and (H<A or r==f[a]),'short quotient exact')
                    short[c][H][a]+=r
        if ix<8:
            # Explicit rank pairs from shared low coordinates in a monic recurrence space.
            xx=digits(X)
            def extend(z):
                z=list(z)
                for i in range(x):z.append(-sum(xx[j]*z[i+j] for j in range(A))%3)
                return tuple(z)
            for H in range(1,n):
                for u in range(12):
                    t=d0[(u*81+5*ix+13)%qA];v1=d0[(u*17+2*ix+5)%qA]
                    s=t[:min(H,A)]+v1[min(H,A):]
                    tt,ss=extend(t),extend(s)
                    ck(tt[:H]==ss[:H],'Hankel shared low')
                    mat=[list(z[i:i+A]) for z in (tt,ss) for i in range(x)]
                    rk=linear_rank(mat,A)
                    rk0=linear_rank(mat[:x],A);rk1=linear_rank(mat[x:],A)
                    ck(max(rk0,rk1)<=rk<=min(A,rk0+rk1),'joint rank')
                    if x-1<=H<A and tt!=ss:
                        ck(linear_rank([[tt[i+j]-ss[i+j] for j in range(A)] for i in range(x)],A)==x,'difference full row rank')
                    hist[H,rk]+=1
    for c in range(2):
        print('window',n,x,'center',c)
        for H in range(1,n):
            den=qA*3**(2*x+min(H,A))
            vals=tuple(F(z,den) for z in short[c][H])
            for val,f in zip(vals,full):ck(val<=F(f,qA**2*3**(2*x))*3**max(0,A-H),'loss q^(A-H)')
            print('  H',H,'mu/lambda',*vals)
    print('rank samples',n,x,sorted(hist.items()))
    # Reflection independently on its degree-n affine slice; remainder of 2T^n changes centre.
    X=next(iter(monics(A)))
    for h0 in (0,1,3**(n-1)+2):
        h=2*qN+h0
        for l in (0,1):
            left=sum(sign(sub(h,mul(X,D)),l) for D in monics(x))
            rr=rem(h,X)
            right=sum(sign(add(mul(X,D),rr),l) for D in monics(x))
            ck(left==right,'reflection canonical remainder')

def project(N,P,Q):
    x=deg(P);q=3**x;m=(q-1)//2
    sq0={rem(mul(u,u),P) for u in range(1,q)}
    sq1={rem(mul(u,u),Q) for u in range(1,q)}
    rows=Counter();cols=Counter();rect=Counter()
    for (u,v),z in N.items():
        c,d=u in sq0,v in sq1
        rows[c,d,u]+=z;cols[c,d,v]+=z;rect[c,d]+=z
    l2=sum(z*z for z in N.values());M=sum(N.values())
    raw=F(l2)-F(M*M,(q-1)**2)
    cen=F(l2)-F(sum(z*z for z in rows.values())+sum(z*z for z in cols.values()),m)+F(sum(z*z for z in rect.values()),m*m)
    ck(0<=cen<=raw,'square coset orthogonal decomposition')
    check=F(0)
    for i,j in product(range(1,q),repeat=2):
        c,d=i in sq0,j in sq1
        residual=N[i,j]-F(rows[c,d,i]+cols[c,d,j],m)+F(rect[c,d],m*m)
        check+=residual*residual
    ck(check==cen,'ANOVA double centering')
    return raw,cen

def unit():
    for x,t,ell,cap in [(2,5,4,3),(3,9,5,4)]:
        pp=primes(x);pairs=[(pp[i],pp[j]) for i in range(len(pp)) for j in range(i+1,len(pp))][:cap]
        pi=primes(2)[-1]
        j=(deg(pi)+ell+t)//3; K=3**(3*j);hi=3*j+2*x-t-2
        cubeC=[cube(c) for c in range(3**j)]
        for P,Q in pairs:
            B=mul(P,Q);counts=[Counter(),Counter()]
            for U in range(1,3**ell):
                up,uq=rem(U,P),rem(U,Q)
                if not up or not uq:continue
                V=mul(mul(B,pi),U)
                for c in cubeC:
                    b,r=divmod(mul(V,c),K)
                    if deg(r)>hi:continue
                    for i,b0 in enumerate((b,add(b,1))):
                        a,c0=rem(b0,P),rem(b0,Q)
                        if a and c0:
                            w=rem(mul(up,mul(a,a)),P),rem(mul(uq,mul(c0,c0)),Q)
                            counts[i][w]+=1
            for i,N in enumerate(counts):
                raw,cen=project(N,P,Q)
                print('unit',x,t,ell,'P,Q',P,Q,'test affine offset',i,'mass',sum(N.values()),
                    'raw',raw,'projected',cen,'ratio',cen/raw if raw else 0)

def endpoint():
    a=F(1,6);b=1-2*a;num=12288;tot=0
    for i in range(num):
        x=a+(b-a)*i/num;y=x+(b-a)/num
        z=((1-x-a)/a);t=(z-1)/(z+1)
        p=2*sum(t**(2*j+1)/F(2*j+1) for j in range(15))+2*t**31/(31*(1-t*t))
        tot+=-(-p*10**18//min(x*(1-x),y*(1-y)))
    upper=F(tot,10**18)*(b-a)/(3*num)+F(1,960)
    ck(upper<F(6849,10000),'endpoint <.6849')
    print('parity upper / 10^9:',-(-upper*10**9//1))

if __name__=='__main__':
    for k in (1,2):int_coordinates(k)
    for n,x in ((6,2),(7,2),(8,3)):windows(n,x)
    unit()
    endpoint()
    ns=perf_counter_ns()-start
    print(f'checks={checks} failures=0 elapsed={ns//10**9}.{ns%10**9:09d}s')
    print('script SHA256',sha256(Path(__file__).read_bytes()).hexdigest())
