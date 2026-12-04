# Johnson baseline vs our witnesses for 3-fold FRI on RS[1024,256], K = F_{p^3}.
# Python feasibility only. Definitions mirror ArkLib e9bcc82 Johnson/FiniteBounds.lean.
from mpmath import mp, mpf, sqrt, ceil, log
from fractions import Fraction as Fr
import math
mp.dps = 80
p = 2**64 - 2**32 + 1; K = p**3
ROUNDS = [(512,128),(256,64),(128,32)]          # (N, k); D = k-1
OURS = [(239, 968363869378722615),(120, 18131151965624),(60, 264359890920)]

def nceil(x): return int(ceil(x))
def johnson_count(n, D, eta):
    rho = mpf(D)/n; s = sqrt(rho)
    m = max(nceil(s/(2*eta)), 3); t = m + mpf(1)/2
    mu = nceil(t/s) - 1; h = nceil(t**2/(3*rho)) - 1
    A = nceil((s+eta)*n)
    th = mpf(n-D)/(A-D) if A > D else mpf(0)
    E = (max(2*mu-1,0))*h + th*(h+mu+4*D*mu*h) + max(n-D-1,0)*mu
    return A, E, dict(m=m, mu=mu, h=h)

def thresholds(a):      # a = 1 - theta (Fraction); M_i = ceil(N_i * a)
    return [math.ceil(N*a) for N,_ in ROUNDS]

def lmin(a, fold):      # least l with fold/|K| + a^l < 2^-128
    target = mpf(2)**-128; f = mpf(fold)/K
    if f >= target: return None
    l = 1
    q = mpf(a.numerator)/a.denominator
    while f + q**l >= target: l += 1
    return l

def johnson_fold(a, shrink=mpf('0.999999')):
    tot = mpf(0); info=[]
    for (N,k),M in zip(ROUNDS, thresholds(a)):
        D = k-1; s = sqrt(mpf(D)/N)
        eta = (mpf(M)/N - s)*shrink       # largest slack keeping ceil((s+eta)N) <= M
        if eta <= 0: return None, None
        A,E,_ = johnson_count(N,D,eta)
        assert A <= M
        tot += E; info.append((N,M,float(eta),A,float(log(E,2))))
    return tot, info

def ours_fold(a):
    M = thresholds(a)
    if any(A > Mi for (A,_),Mi in zip(OURS,M)): return None
    return sum(B for _,B in OURS)

if __name__ == "__main__":
    # scan a = 1 - theta over a fine dyadic grid in [0.46, 0.52]
    best = {}
    for num in range(int(0.46*8192), int(0.52*8192)):
        a = Fr(num, 8192)
        for name, fn in (("ours", ours_fold), ("johnson", lambda a: johnson_fold(a)[0])):
            f = fn(a)
            if f is None: continue
            l = lmin(a, f)
            if l is None: continue
            if name not in best or l < best[name][0]: best[name] = (l, a, f)
    for name,(l,a,f) in best.items():
        print(name, "l =", l, "at 1-theta =", a, float(a), "fold log2/|K| =", float(log(mpf(f)/K,2)),
              "M =", thresholds(a))
    for a in (Fr(239,512), Fr(1017,2048), Fr(1,2)+Fr(1,8192)):
        f,info = johnson_fold(a); print("johnson at", a, "M", thresholds(a), info,
            "fold", None if f is None else float(log(f/K,2)), "l", None if f is None else lmin(a,f))
