from jbase import *
from fractions import Fraction as Fr
ETA = [Fr(3829,10**9), Fr(39,10**4), Fr(78,10**4)]
a = Fr(1017,2048)
tot = 0; rows=[]
for (N,k),eta,M in zip(ROUNDS, ETA, thresholds(a)):
    D=k-1; s=sqrt(mpf(D)/N); e=mpf(eta.numerator)/eta.denominator
    A,E,info = johnson_count(N,D,e)
    x_m = s/(2*e); x_mu = (info['m']+mpf(1)/2)/s; x_h=(info['m']+mpf(1)/2)**2/(3*mpf(D)/N)
    Ec = math.ceil(E)
    rows.append((N,D,eta,A,M,info,Ec,float(x_m),float(x_mu),float(x_h), float((s+e)*N)))
    tot += Ec
for r in rows: print(r)
print("total", tot, float(log(mpf(tot),2)), "fold/|K|", float(log(mpf(tot)/K,2)))
q=mpf(a.numerator)/a.denominator
for l in (126,127): v=mpf(tot)/K+q**l; print(l, float(log(v,2)), v < mpf(2)**-128)
# ours at optimized theta
ao=Fr(3809,8192); C=sum(B for _,B in OURS); qo=mpf(ao.numerator)/ao.denominator
for l in (115,116,117): v=mpf(C)/K+qo**l; print("ours",l,float(log(v,2)), v<mpf(2)**-128)
v=mpf(C)/K+(mpf(239)/512)**117; print("ours 273/512 l=117", float(log(v,2)))
