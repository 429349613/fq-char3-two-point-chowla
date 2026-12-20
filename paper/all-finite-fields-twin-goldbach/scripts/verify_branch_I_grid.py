"""Reproduce Table 2 in the revised manuscript with integer upper sums."""
from fractions import Fraction as F
from functools import cache
from sys import argv
from hashlib import sha256
import json
N, C, U = 7200, 10**7, 10**23
# Each pair is (C c_1, C c_2); first before, then after excision.
params = {
 5: ((3783270,1427848),(3768155,1416483)),
 7: ((3812190,1449204),(3781749,1426217)),
 11: ((3830571,1462596),(3799537,1439105)),
 13: ((3834010,1465027),(3805041,1443174)),
 17: ((3837766,1467682),(3811354,1447817)),
 19: ((3839018,1468567),(3812915,1448917)),
 23: ((3840702,1469758),(3815014,1450395)),
}
def order(items):
    return reversed(items) if '--reverse' in argv else items
def ceil(a,b):
    assert b>0 and a>=0
    return (a+b-1)//b
def density(i,d):
    # Upper bound for rho_+(t;d/N) on [i/N,(i+1)/N] divided by N.
    if i+1<=2*d or 125*d>=71*i:
        return 1,i
    return 71,125*d
def run(p,post):
    a,b=params[p][post]
    @cache
    def g(k):
        # Step weight C*g at the midpoint of horizontal grid interval k.
        t=F(2*k+1,2*N)
        if 8*(k+1)>=3*N:
            return 0
        top=min(4*t-1,(3-2*t)/5)
        if post: top=min(top,max((9-14*t)/8,(3-t)/6))
        m=max(F(365,1000),(top+t+(1-2*t)/p)/2)
        return (C*t*m-a*(t+m)+b)//(m-F(1,3))
    count=total=0
    for j in order(range(N//3,19*N//40)):
        for i in order(range(max(j,(N+(p-2)*j)//p-1),min(19*N//40,4*(j+1)-N+1,(3*N-2*j)//5+1))):
            if p*(i+1)<N+(p-2)*j: continue
            if post and 14*j+8*i>9*N and j+6*i>3*N: continue
            A,B=N-2*(j+1),N-2*(i+1)
            assert 6*B>A and 2*A<3*j and 4*A<3*(N-i-1)
            n1,d1=density(i,A)
            n2,d2=density(j,B)
            gi,gj=g(i),g(j)
            # Sum of the four absolute corner values times C*N^2.
            corners=sum(abs(C*x*y-a*N*(x+y)+b*N*N-N*gi*(y-N//3)-N*gj*(x-N//3)) for x in (i,i+1) for y in (j,j+1))
            total+=ceil(U*6*71*n1*n2*corners,125*A*A*d1*d2*C*(1+(i==j)))
            count+=1
    return [count,total,ceil(total*10**9,U)]
if __name__=='__main__':
    result={p:[run(p,i) for i in [0,1]] for p in order(list(params))}
    t=json.dumps(result,sort_keys=True)
    print(t)
    print(sha256(t.encode()).hexdigest())
