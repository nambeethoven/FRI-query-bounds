from fractions import Fraction as Fr
import math
R=[(512,127,Fr(3829,10**9),255,65036,130584,5684068561),(256,63,Fr(39,10**4),128,64,130,5635),(128,31,Fr(39,5000),64,32,66,1453)]
def ceil(x): return -((-x.numerator)//x.denominator)
for n,D,eta,A,m,mu,h in R:
    rho=Fr(D,n); s=math.sqrt(D/n)
    lo=Fr(math.floor(s*10**10),10**10); hi=lo+Fr(1,10**10)
    assert lo*lo<rho<hi*hi
    # A: A-1 < (s+eta)n <= A  for all s in (lo,hi)
    okA = (lo+eta)*n > A-1 and (hi+eta)*n <= A
    okm = lo/(2*eta) > m-1 and hi/(2*eta) <= m
    t=m+Fr(1,2)
    okmu = t/hi > mu and t/lo <= mu+1          # ceil(t/s) = mu+1
    xh=t*t/(3*rho); okh = ceil(xh)==h+1
    th=Fr(n-D,A-D)
    E=(2*mu-1)*h+th*(h+mu+4*D*mu*h)+(n-D-1)*mu
    print(n, lo, hi, okA, okm, okmu, okh, ceil(E), E)
