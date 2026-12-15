"""S261: stdlib-only exact replay. Coefficients in feature order, /10^6."""
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations, product
from math import factorial, prod
from pathlib import Path
from time import perf_counter

CLOCK = perf_counter()
CHECKS = 0
def ck(test, label):
    global CHECKS
    if not test:
        raise AssertionError(label)
    CHECKS += 1

NUM = (
    -10,0,0,0,-8502,-3736,-2753,5354,12236,20366,14581,0,2781,15777,18293,18623,
    19131,0,14110,20354,20106,9744,8726,15925,11065,15050,19282,-4270,-9529,-7602,-4481,0,
    -5985,16647,21659,14315,20799,-2645,26993,12163,9746,19482,25945,35541,36598,-7545,-6852,-3040,
    0,-402,33990,12057,31589,46488,48354,45730,2222,-3856,-16155,25547,46442,55644,52975,50639,
    6524,-18816,49220,47145,52700,50021,-18244,40914,51791,-15009,-11514,40293,-9245,-11713,-12427,-13547,
    -12833,-9368,-5632,-3086,0,0,-16416,22699,29765,10334,-8259,15336,10115,30379,51190,56998,
    52140,-3851,-2821,-9145,-437,20359,55916,79391,76830,74144,15064,-22760,51047,84298,87475,84845,
    82844,-30055,81601,83804,87136,-34298,84538,-26756,-22036,53426,-27698,-26928,-25225,-23813,-19081,-11907,
    -5511,0,-12849,4400,46224,94579,99606,99721,99307,-32561,90989,114098,115736,116144,-45986,119298,
    116948,-41971,-34657,-27155,49991,-42349,-37257,-30305,-23051,-15374,-7957,0,-41039,112936,125901,123671,
    -42576,120220,-34617,-28425,-22159,53653,-33865,-24923,-18397,-12169,-6325,0,-22443,-10462,-21647,-17646,
    56931,-20025,-14657,-9771,-4886,0,0,-15500,-15334,58620,-12842,-8562,-4281,0,0,0,
    58748,-8562,-4281,0,0,58876,-4281,-69547,118008,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,102066,81340,113913,0,11549,14139,
    72143,58774,104208,92950,65978,0,49718,89775,142657,139278,108379,21419,-7070,114265,208828,141145,
    38116,82924,238484,98221,111166,126568,126568,124343,50448,-77985,-52787,-40433,-25178,0,0,137216,
    198926,266654,221557,77585,41637,255372,359735,195886,117271,259689,178342,239902,227882,239902,68699,-58630,
    -41156,-25336,0,62492,320116,304000,172206,277878,298894,300847,301823,129585,-13422,-2498,0,213086,
    254884,244674,245195,245195,72690,18225,0,134956,74333,187927,196875,24371,0,0,135432,172504,
    0,0,0,172504,0,0,0,0,0,0,-3792,0,0,
)
DEN = 10**6
EDGE = tuple(270 + 69*i for i in range(9)) + tuple(891 + 67*i for i in range(28))
LO, HI = EDGE[:-1], EDGE[1:]

def bags(cap, endpoint, limit, start=0):
    yield ()
    if limit:
        for j in range(start, len(endpoint)):
            if endpoint[j] > cap:
                break
            for t in bags(cap-endpoint[j], endpoint, limit-1, j):
                yield (j,)+t

def abounds(a,b):
    x=F(b-a,b+a)
    l=2*sum(x**(2*k+1)/ (2*k+1) for k in range(8))
    return l, l+2*x**17/(17*(1-x*x))

def certificate():
    sub=tuple(t for t in bags(1782, LO, 4) if sum(HI[j] for j in t)<=1782)
    rs=tuple(t for t in sub if sum(HI[j] for j in t)<=1512)
    ck(len(sub)+len(rs)==len(NUM)==317,"table length")
    co=dict(zip(sub,NUM[:len(sub)]))
    cr=dict(zip(rs,NUM[len(sub):]))
    ntypes=nends=0
    maxgap=-10**8
    for t in bags(2700,LO,10):
        totlo, tothi=sum(LO[j] for j in t),sum(HI[j] for j in t)
        typ=int(bool(t) and t[-1]<9)
        ct=Counter(j for k in range(min(4,len(t))+1) for j in combinations(t,k))
        u=sum(m*co.get(j,0) for j,m in ct.items())
        v=sum(m*cr.get(j,0) for j,m in ct.items())
        ntypes+=1
        ends=(max(0,2700-tothi),2700-totlo)
        for ep in set(ends):
            # Integral arithmetic, with common denominator DEN*2700.
            gap=(u-typ*DEN)*2700+v*ep
            ck(gap<=0,("lower certificate",t,ep,gap))
            maxgap=max(maxgap,gap)
            nends+=1
    ck((ntypes,nends)==(3882,7762),"endpoint count")
    BD=tuple(abounds(l,h) for l,h in zip(LO,HI))
    l=u=F(0)
    for terms,flag in ((co,F(1)),(cr,F(1,10))):
        for t,num in terms.items():
            scale=F(num,DEN)*flag/prod(factorial(k) for k in Counter(t).values())
            low=scale*prod(BD[j][0] for j in t)
            high=scale*prod(BD[j][1] for j in t)
            l+=min(low,high); u+=max(low,high)
    ck(F(769,10**6)<l<=u<F(771,10**6),"positive rational main term")
    print(f"ring4 types={ntypes} endpoints={nends} max_gap={F(maxgap,DEN*2700)} main_interval=(769,771)/1000000")

P3=[3**j for j in range(100)]
def dig(a): 
    while a:
        yield a%3
        a//=3
def deg(a):
    return next((i-1 for i,v in enumerate(P3) if a<v),99)
def add(a,b):
    ans=i=0
    while a or b:
        ans+=((a%3+b%3)%3)*P3[i]
        a//=3; b//=3; i+=1
    return ans
def mul(a,b):
    ans=0
    for j,c in enumerate(dig(b)):
        if c:
            ac=a if c==1 else add(a,a)
            ans=add(ans,ac*P3[j])
    return ans
def cube(a): return sum(c*P3[3*j] for j,c in enumerate(dig(a)))
def neg(a): return add(a,a)
def der(a): return sum(((j*c)%3)*P3[j-1] for j,c in enumerate(dig(a)) if j)
def rem(a,b):
    k=deg(b); btop=b//P3[k]
    while a>=P3[k]:
        j=deg(a); c=(a//P3[j])*btop%3
        a=add(a,(neg(b) if c==1 else b)*P3[j-k])
    return a
def pw(a,k):
    b=1
    for _ in range(k): b=mul(a,b)
    return b
def kl(k): return ((k-1+2)//3,(k+2)//3)
def local_power():
    for q in (3,4,10):
        d=deg(q)
        for k in range(2,13):
            b,a=kl(k)
            mod=pw(q,k)
            cols=[rem(P3[3*j+i],mod) for i in (0,1) for j in range(a*d)]
            piv={}
            for x in cols:
                while x:
                    k0=deg(x)
                    if k0 not in piv:
                        piv[k0]=x
                        break
                    x=add(x,neg(piv[k0]) if x//P3[k0]==piv[k0]//P3[k0] else piv[k0])
            ck(len(piv)==(a+b)*d,(q,k,"rank"))
            ck(5*(a+b)>=3*k and 2*a<=k,(q,k,"power costs"))
    for m in range(2,6):
        V0=P3[3*m]; Q3=cube(4)
        box=[add(V0,mul(Q3,add(cube(x),neg(3*cube(y))))) for x,y in product(range(3**(m-1)),repeat=2)]
        ck(len(set(box))==len(box)==3**(2*m-2),"ray box")
        ck(all(deg(u)==3*m and rem(u,4)==rem(V0,4) for u in box),"fixed ray")
        ck(sum(rem(u,V0)==0 for u in box)==1,"all-k counterexample")
        ck(F(1,len(box))>F(1,3**(2*m)),"false literal bound")
    # T-1, exponent four: coupled compatible residue classes.
    Q=5
    hit=[]
    for x,y in product(range(9),repeat=2):
        u=add(cube(x),neg(3*cube(y)))
        if not rem(u,pw(Q,4)): hit.append((x,y))
    ck(len(hit)==3 and len({x for x,y in hit})==len({y for x,y in hit})==3,"nonrectangular residue condition")

def axis_and_fourier():
    for n in (4,5,6,7):
        r=next(i for i in (2,3) if (i+n)%3)
        for h in (1,3,4,27):
            g=(0,2,2,0)[(1,3,4,27).index(h)]
            axes=range(3**r)
            shifts={der(mul(a,h)) for a in axes}
            s=r-max(0,(r-g+2)//3)
            ck(len(shifts)==3**s,("derivative-axis dimension",n,r,h))
            for a in axes:
                shift=der(mul(a+P3[r],h))
                top=der(P3[n+r])
                ck(deg(add(top,shift))==n+r-1,"common leading degree")
    for q in (3,4,5,10):
        for y in range(9):
            for x in range(9):
                U=add(cube(x),neg(3*cube(y)))
                ck(der(U)==neg(cube(y)),"derivative")
                ck((rem(U,pw(q,2))==0)==(rem(x,q)==rem(y,q)==0),"repeat gcd")
    def energy(vals,k):
        a,b,c=(sum(vals[j] for j in range(3) if k*j%3==i) for i in range(3))
        return F(a*a+b*b+c*c-a*b-a*c-b*c,9)
    f1=((0,3,0),(1,1,1),(2,0,1))
    for mask in range(1,512):
        f0=[[(mask>>(3*c+i))&1 for i in range(3)] for c in range(3)]
        alpha=F(mask.bit_count(),9)
        Z=[F(sum(f0[c][i]*f1[c][(i+w)%3] for c,i in product(range(3),repeat=2)),9) for w in range(3)]
        mean=sum(Z)/3
        E=[sum(energy(f1[c],k) for c in range(3))/3 for k in range(3)]
        a=[F(sum(f1[c]),3) for c in range(3)]
        ck((mean-alpha)**2<=alpha*sum((v-1)**2 for v in a)/3,"bias")
        ck(sum((x-mean)**2 for x in Z)/3<=alpha*max(E[1:]),"variance")
        corr=[F(sum(f1[c][i]*f1[c][(i+w)%3] for c,i in product(range(3),repeat=2)),9) for w in range(3)]
        ck(E[0]==sum(corr)/3 and E[1]==(2*corr[0]-corr[1]-corr[2])/6,"autocorrelation")
def ledgers():
    # Constants are deliberately slack and do not depend on C except through delta.
    for C in (*range(1,500),1000,10000):
        delta=F(1,10**30*(C+1))
        r=H=eta=delta/100
        a=F(1,3)-2*r/3-3*H
        b=2*a-eta
        D=2*delta+7*r/3+6*H+eta
        K=2*(1+r)/3
        z=(F(1,3)-D-F(1,10000))/2
        ck(F(33,100)*(1+r)<a and F(1,3)-delta<a and 4*(F(1,3)-2*delta)>1+r,"plant and row0")
        ck(b<2*a and a-b/2==eta/2,"BW one giant")
        ck(1+r-(F(1,3)-2*delta)-b==D,"residual W")
        ck(D<3*delta and z>F(1,7) and F(1,3)-delta+D+2*z<K-2*H,"Selberg support")
        ck(F(1,7)**-1*2*3*3**30*9*(C+1)*3*delta<F(7,10000)/4,"bad weight small")
    for N in range(3,1000):
        ck(any((N+j)%3 for j in (0,1)),"two axes")
    # A plant above the bin level would invalidate the short-W inference.
    bad=(F(3330,10000),F(3340,10000),F(1665,10000),F(1665,10000))
    ck(sum(bad)==1 and 2*F(3329,10000)<sum(bad[:2]) and min(bad[2:])>F(1,100),"upper plant warning")
if __name__=="__main__":
    certificate()
    local_power()
    axis_and_fourier()
    ledgers()
    print(f"{CHECKS} checks, 0 failures; {perf_counter()-CLOCK:.6f} s")
    print("SHA-256",sha256(Path(__file__).read_bytes()).hexdigest())
