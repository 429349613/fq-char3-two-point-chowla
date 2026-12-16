"""S273 exact local audit. Run with py -3.14 -I -B."""
import ast
from fractions import Fraction as F
from functools import lru_cache
from hashlib import sha256
from itertools import product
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

def phases(K,torus):
    q=K.q
    tr=[[K.tr[x] for x in row] for row in K.mul]
    isq=[K.mul[x][x] for x in K.inv]
    top=0
    for a in range(1,q):
        ac=tr[a]
        for b in range(q):
            bc=tr[b]; c=[0,0,0]
            for x in range(1,q):c[(ac[isq[x]]+bc[x])%3]+=1
            v=norm(c);ck(v<=9*q,('inverse-square',q,a,b));top=max(top,v)
    print('inverse-square',q,'max_squared',top)
    if torus:
        # kappa absorbed via t=kappa*t_new; all a,b retained for kappa=1.
        top=0
        for b in range(q):
            rows=[]
            for s in range(1,q):
                c=[0,0,0]
                for t in range(1,q):
                    c[(tr[isq[s]][K.inv[t]]+tr[b][t])%3]+=1
                rows.append(c)
            for a in range(q):
                c=[0,0,0]
                for s,row in enumerate(rows,1):
                    p=tr[a][s]
                    for i,val in enumerate(row):c[(i+p)%3]+=val
                v=norm(c);top=max(v,top)
                ck(v<=16*q*q,('torus',q,a,b))
                if b==0:
                    ck((c[0]-c[2],c[1]-c[2])==(1-q*(a==0),0),'torus b=0')
        print('torus',q,'normalized_kappa_1 max_squared',top)

def poly(K):
    add,mul=K.add,K.mul; q=K.q
    def trim(p):
        p=list(p)
        while p and p[-1]==0:p.pop()
        return tuple(p)
    def pa(p,r):
        return trim(add[p[i] if i<len(p) else 0][r[i] if i<len(r) else 0] for i in range(max(len(p),len(r))))
    def pm(p,r):
        if not p or not r:return ()
        z=[0]*(len(p)+len(r)-1)
        for i,a in enumerate(p):
            for j,b in enumerate(r):z[i+j]=add[z[i+j]][mul[a][b]]
        return trim(z)
    def rem(p,r):
        p=list(trim(p))
        while len(p)>=len(r):
            c=p[-1]; d=len(p)-len(r)
            for j,x in enumerate(r):p[d+j]=add[p[d+j]][mul[2][mul[c][x]]]
            p=list(trim(p))
        return tuple(p)
    def power(p,j):
        z=(1,)
        for _ in range(j):z=pm(z,p)
        return z
    def pc(p):
        z=[0]*(3*len(p))
        for i,a in enumerate(p):z[3*i]=K.pow(a,3)
        return trim(z)
    # Recurrence denominator correction and explicit failure of the old lift.
    wrong=0
    for a,b in product(range(q),repeat=2):
        p=(a,b,1); root=tuple(K.pow(x,q//3) for x in p)
        rebuilt=trim(x for a in p for x in (a,0,0))
        ck(pc(root)==rebuilt,'Hankel cube root')
        wrong+=pc(p)!=rebuilt
    ck(wrong>0,'unrepaired substitution must fail')
    for pi in ((1,1),(4,2,1),(7,0,1)):
        for L in ((1,),(5,1),(1,3,1)):
            M=pm(pi,pc(L))
            for base in range(q):
                def xi(P):
                    out=0
                    for j,c in enumerate(P):out=add[out][mul[c][(base+5*j)%q]]
                    return out
                weights=[K.pow(xi((0,)*(3*j)+M),q//3) for j in range(2)]
                for a,b in product(range(q),repeat=2):
                    ck(K.tr[xi(pm(M,pc((a,b))))]==K.tr[add[mul[a][weights[0]]][mul[b][weights[1]]]],'trace-linear cubic twist')
    primes=[(a,1) for a in range(q)]
    primes+=[(a,b,1) for a,b in product(range(q),repeat=2) if all(add[add[a][mul[b][t]]][mul[t][t]] for t in range(q))][:6]
    for p in primes:
        p3=power(p,3);p2=power(p,2);p6=power(p,6)
        Xs=[tuple(x) for x in product(range(q),repeat=2)]
        Xs+=[pm(p2,(a,)) for a in range(q)]
        for x,y in product(Xs,repeat=2):
            u=pa(pc(x),(0,)+tuple(mul[2][c] for c in pc(y)))
            ck((not rem(u,p3))== (not rem(x,p) and not rem(y,p)), 'v>=3')
            ck((not rem(u,p6))== (not rem(x,p2) and not rem(y,p2)), 'v>=6')
    # Exact valuation densities locally for p=T and all j through 6.
    for j in range(1,7):
        boxes=list(product(range(q),repeat=(j+2)//3))
        hits=sum(not rem(pa(pc(x),(0,)+tuple(mul[2][c] for c in pc(y))),(0,)*j+(1,))
                 for x,y in product(boxes,repeat=2))
        ck(F(hits,len(boxes)**2)==F(1,q**((j+1)//3+(j+2)//3)),('local rho',j))

def prime_counts(q,K):
    out=[0]*(K+1)
    for j in range(1,K+1):
        a=q**j-sum(d*out[d] for d in range(1,j) if j%d==0)
        ck(a>=0 and a%j==0,'prime polynomial identity')
        out[j]=a//j
    return out

def fixed_pow(a,b,j,scale):
    lo,hi=scale*a//b,(scale*a+b-1)//b
    x=y=scale
    while j:
        if j&1:x,y=x*lo//scale,(y*hi+scale-1)//scale
        lo,hi=lo*lo//scale,(hi*hi+scale-1)//scale
        j//=2
    return x,y

def aqs():
    expected=((546493703116,655792443739),(876406059506,888749806823),
        (961589406380,962961145904),(987501882250,987654298036),
        (995867838289,995884773376))
    K=30; s=10**200
    for q,ex in zip((3,9,27,81,243),expected):
        for skip,floor in enumerate(ex):
            l=u=s
            for j,n in enumerate(prime_counts(q,K)[1:],1):
                den=q**j*(q**j-1)
                a,b=fixed_pow(den-1,den,n-(skip and j==1),s)
                l,u=l*a//s,(u*b+s-1)//s
            tail=F(q,(K+1)*(q-1)*(q**(K+1)-1))
            ck(F(floor,10**12)<F(l,s)-tail<=F(u,s)<F(floor+1,10**12),'Euler interval')
            print('Aq',q,'T' if skip else '1',floor,floor+1,'/ 10^12')

def arith():
    lp=Path(r'E:\AI\fq-char3-two-point-chowla\python\verify_four_link_certificate.py')
    tree=ast.parse(lp.read_text(encoding='utf-8-sig'))
    nums=next(ast.literal_eval(node.value) for node in tree.body if isinstance(node,ast.Assign) and
              any(isinstance(target,ast.Name) and target.id=='NUM' for target in node.targets))
    ck(len(nums)==317,'LP table length')
    ck(sum(map(abs,nums[:214]))==6154444,'LP first coefficient mass')
    mass=F(sum(map(abs,nums[214:])),10**6); md=210*mass
    ck((mass,md)==(F(2681149,250000),F(56304129,25000)) and md<2500,'LP d mass')
    print('LP SHA256',sha256(lp.read_bytes()).hexdigest(),'M_d',md)
    ck(100*md*6/F(10**48)<F(69,10**6),'LP reserve positive')
    def exp_up(x,N=24):
        term=ss=F(1)
        for k in range(1,N+1):
            term*=x/k;ss+=term
        return ss+term*x/(N+1)/(1-x/(N+2))
    ck(exp_up(F(9,4))<10,'exp 9/4')
    ck(F(3,2)*F(1,3)/(1-F(1,3))==F(3,4),'Euler exponent')
    for q in (3,9,27,81,243):
        counts=prime_counts(q,12)
        s=F(0)
        for j,n in enumerate(counts[1:],1):
            b=F(1,q**j);a=b/(1-b);s+=n*a*b
            ck(1-b>=F(2,3) and a>=0,'local Euler coefficients')
            # If q^{-u} is replaced by a rational test point, all factors are exact.
            for w in (6,24,120):
                u=F(w,w+1); v=u**j
                ck(0<=a*b*(v-v*v)<=a*b and 1-v<=F(j,w),'local Rankin factors')
                ck((1-b*v)/(1-b)<=1+F(3,2)*b*j/w,'excluded Euler factor')
        ck(s+F(3,2)*F(1,q**12*(q-1))<=F(3,4),'global Euler sum with rigorous tail')
    # Upper Riemann sums split logarithm and reciprocal at their local extrema.
    a=F(1,6); b=1-2*a; num=4096; Ii=F(0)
    for i in range(num):
        x=a+(b-a)*i/num;y=x+(b-a)/num
        t=(5-6*x-1)/(5-6*x+1)
        L=2*sum(t**(2*j+1)/F(2*j+1) for j in range(16))
        L+=2*t**33/(33*(1-t*t))
        Ii+=-(-L*10**18//min(x*(1-x),y*(1-y)))
    Ii*= (b-a)/(3*num*10**18)
    v=a**4*(1-4*a)
    five=(1-5*a)**4/(24*120*v)
    ck(Ii+five<F(686,1000),'strict parity constant')
    print('odd upper rounded upward / 10^9:',-(-(Ii+five)*10**9//1),'I5 upper',five)

def gram():
    # H=span{1, chi_x, conjugate chi_x} on F3^2. Support fibre sizes (1,2,3).
    sizes=(1,2,3)
    # The unitary 3-DFT diagonalizes G: eigenvalues are these sizes /3.
    eig=[F(x,3) for x in sizes]
    coeff=[F(1,x) for x in eig]
    ck(min(eig)==F(1,3),'exact minimum Gram eigenvalue')
    def G(j,k):
        c=[F(0)]*3
        for x,d in enumerate(sizes):c[((k-j)*x)%3]+=F(d,9)
        return c[0]-c[2],c[1]-c[2]
    def wmul(a,b):
        x,y=a;z,t=b
        return x*z-y*t,x*t+y*z-y*t
    # v=G^{-1}e0, by exact cylindrical DFT
    v=[]
    for k in range(3):
        c=[F(0)]*3
        for x in range(3):c[(-k*x)%3]+=coeff[x]/3
        v.append((c[0]-c[2],c[1]-c[2]))
    for j in range(3):
        terms=[wmul(G(j,k),v[k]) for k in range(3)]
        ck(tuple(map(sum,zip(*terms)))==(int(j==0),0),'Gv=e0')
        c=[F(0)]*3
        for x,d in enumerate(sizes):c[(-j*x)%3]+=F(d,9)*coeff[x]
        ck((c[0]-c[2],c[1]-c[2])==(int(j==0),0),'g has required low coefficients')
    ck(sum(F(d,9)*coeff[x]**2 for x,d in enumerate(sizes))==v[0][0]==F(11,6),'minimum norm squared')
    ck((G(0,0)[0],G(0,0)[1])==(F(2,3),0),'Gram diagonal')
    # Forced residue x=0 makes 1-chi_x a nonzero ambient kernel.
    ck(F(1,3)*sum(norm([int(r==0)-int(r==x) for r in range(3)]) for x in range(3))==2,'scaled-box Gram kernel witness')

if __name__=='__main__':
    for n in (2,3,4,5):
        K=Field(n)
        phases(K,n<=3)
        if n==2:poly(K)
    aqs()
    arith()
    gram()
    ns=perf_counter_ns()-start
    print(f'checks={checks} failures=0 elapsed={ns//10**9}.{ns%10**9:09d}s')
    print('script SHA256',sha256(Path(__file__).read_bytes()).hexdigest())
