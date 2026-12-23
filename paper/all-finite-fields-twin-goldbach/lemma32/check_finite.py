"""Exact checks of the Cauchy exponents and the selected-density scale."""
from itertools import product
def bound_check():
    count=0
    for j in [1200,1201,1439,1440,1919,2400,9999,24000,100000]:
        r=j//240
        for digs in range(min(60,r)+1):
            for delta in range(3):
                d=18000*j+delta
                a=(d-digs)//3
                z=d//3+j
                w=d-z
                assert 2*a-w-j+2*digs-16*r<=-14*r
                assert (-j-18*r)+1<=-j-16*r
                assert 2*r-1699*r<=-j-18*r
                assert w+j>=2*a and digs<=r
                count+=1
    for r in range(4,6000):
        assert r*r<=2**r
    print('PASS',count,'digit, floor and exponent cases, and all r from 4 through 5999')
def check_mask():
    # Cubic congruence and a high coefficient of a product with a monic factor.
    # Coordinate order is increasing. Work over the prime field of order three.
    q=3
    def restricted(u):return u[:3],u[-2]
    def monics(d):return (a+(1,) for a in product(range(q),repeat=d))
    def prod(a,b):
        c=[0]*(len(a)+len(b)-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b):c[i+j]=(c[i+j]+x*y)%q
        return tuple(c)
    seen={}
    for f in monics(5):
        for v in monics(5):
            key=(restricted(f),restricted(v))
            s=restricted(prod(f,v))
            assert seen.setdefault(key,s)==s
    print('PASS',q**10,'products with bottom modulus T cubed and a fixed top digit')
bound_check()
check_mask()
