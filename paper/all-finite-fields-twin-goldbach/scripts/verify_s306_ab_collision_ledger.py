import ast
import hashlib
import sys
from fractions import Fraction as F
from pathlib import Path
from time import perf_counter_ns

def trim(a):
    while a and not a[-1]:
        a = a[:-1]
    return a

def add(a,b,q):
    return trim(tuple(((a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0))%q for i in range(max(len(a),len(b)))))

def neg(a,q):
    return tuple(-x%q for x in a)

def mul(a,b,q):
    if not a or not b:
        return ()
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j]=(c[i+j]+x*y)%q
    return trim(tuple(c))

def mod(a,b,q):
    inv=pow(b[-1],-1,q)
    while len(a)>=len(b):
        a=add(a,(0,)*(len(a)-len(b))+tuple(-a[-1]*inv*x%q for x in b),q)
    return a

def power(a,k,b,q):
    c=(1,)
    while k:
        if k&1:
            c=mod(mul(c,a,q),b,q)
        a=mod(mul(a,a,q),b,q)
        k//=2
    return c

def polys(q,d):
    from itertools import product
    return [a+(1,) for a in product(range(q), repeat=d)]

def prefix(a,b,i,q):
    d=len(b)-1
    x=[]
    for j in range(1,i+1):
        k=d-j
        t=a[k] if 0<=k<len(a) else 0
        x.append((t-sum(x[l-1]*b[k+l] for l in range(1,j) if 0<=k+l<len(b)))%q)
    return tuple(x)

def arithmetic(q,reverse):
    z,u,d,c=2,3,2,3
    prime=[a for a in polys(q,2) if all(mod(a,(j,1),q) for j in range(q))]
    p1,p2=prime[:2]
    p3=(0,1)
    p4=next(a for a in polys(q,3) if all(mod(a,(j,1),q) for j in range(q)))
    q0=mul(p3,p4,q)
    i=2*d+z-u
    ex=(q**2-1)*(q-1)*(q**3-1)
    data=[]
    for p in (p1,p2):
        Q=mul(p,q0,q)
        row=[]
        for C in polys(q,c)[::(-1 if reverse else 1)]:
            if not all(mod(C,v,q) for v in (p,p3,p4)):
                continue
            r=power(C,ex-1,Q,q)
            assert mod(mul(C,r,q),Q,q)==(1,)
            row.append((C,r,prefix(r,Q,i,q)))
        data.append(row)
    count=hits=0
    for C,r,x in data[0]:
        for Cp,rp,y in data[1]:
            A=add(mul(r,p2,q),neg(mul(rp,p1,q),q),q)
            assert (x==y)==(len(A)<=u+z)
            count+=1
            if x!=y:
                continue
            assert mod(add(mul(A,C,q),neg(p2,q),q),p1,q)==()
            assert mod(add(mul(A,Cp,q),p1,q),p2,q)==()
            delta=add(mul(p2,Cp,q),neg(mul(p1,C,q),q),q)
            determinant=add(mul(mul(A,C,q),Cp,q),neg(delta,q),q)
            assert determinant and not mod(determinant,q0,q)
            count+=3
            hits+=1
    assert hits
    return count+sum(map(len,data))+1,hits

def geometry(reverse):
    V=((F(7,18),F(4,9)),(F(15,38),F(33,76)),(F(3,7),F(3,7)))
    (u,v),(x,y),(r,s)=V
    assert abs((x-u)*(s-v)-(r-u)*(y-v))*F(1,2)==F(1,6384)
    checks=1
    k=500
    for i in range(k)[::(-1 if reverse else 1)]:
        u=F(i,k)
        for j in range(i,k+1):
            v=F(j,k)
            if not (v<=F(4,9) and u>=F(7,18) and 14*u+8*v>9 and u+6*v>3):
                continue
            m,R,t,beta=1-u,1-v,1-u-v,(u+v)*F(1,3)
            lo,hi=2*t+R-m,(m+R-3*t)*F(1,2)
            assert 3*t<m and lo<m*F(1,2)<hi and m-beta<hi
            assert m*F(1,2)>m-R
            for a in (m*F(1,2),m-beta):
                need=a+4*t-m
                cap=min(4*t,2*(a+t)-max(R,3*a+t-R))
                assert need<cap and m-a<R
                checks+=1
            checks+=1
    return checks

def main():
    start=perf_counter_ns()
    source=Path(__file__).read_bytes()
    for node in ast.walk(ast.parse(source)):
        assert not isinstance(node,ast.Div)
        assert not (isinstance(node,ast.Constant) and isinstance(node.value,(float,complex)))
    rev='--reverse' in sys.argv
    out={q:arithmetic(q,rev) for q in ((5,3) if rev else (3,5))}
    geo=geometry(rev)
    print("CRT:",sorted(out.items()),"ledger:",geo,"checks:",sum(v[0] for v in out.values())+geo,"failures: 0")
    print("sha256:",hashlib.sha256(source).hexdigest(),"elapsed_ms:",(perf_counter_ns()-start)//10**6)

if __name__=='__main__':
    main()
