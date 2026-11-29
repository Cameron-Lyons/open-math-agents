"""Lower and upper rational bounds for the half-Mellin second moment of E_34."""
from fractions import Fraction as F
from math import isqrt
scale, grid, limit, height = 10**15, 8, 128, 512

def scale_interval(lo, hi):
    return (lo * scale).__floor__(), (hi * scale).__ceil__()

def negative_exp(t):
    """Alternating Taylor bounds for exp(-t/8), raised to the eighth power."""
    z = t/8
    assert 0 <= z <= 1
    term = upper = F(1)
    for j in range(1,21):
        term *= -z/j
        upper += term
    return scale_interval((upper-term*z/21)**8, upper**8)

def log_unit(v):
    """Bounds for log(v) using the series for twice atanh((v-1)/(v+1))."""
    assert 1 <= v <= 2
    z = (v-1)/(v+1)
    p = z
    lower = F(0)
    for j in range(20):
        lower += 2*p/(2*j+1)
        p *= z*z
    return lower, lower + 2*p/(41*(1-z*z))

def log_bounds(j, log_two):
    power = (j//grid).bit_length()-1
    a,b = log_unit(F(j,grid*2**power))
    return scale_interval(power*log_two[0]+a,power*log_two[1]+b)

def ceildiv(x, y):
    return -(-x // y)

def coefficients(m):
    a = [0] + [1]*m
    for p in range(2,m+1):
        if any(p % j == 0 for j in range(2,isqrt(p)+1)):
            continue
        if p in (2,17):
            for j in range(p,m+1,p):
                a[j] = 0
            continue
        trace = 0
        for x in range(p):
            t = pow((x**3-1156*x) % p, (p-1)//2,p)
            trace -= 0 if t == 0 else 1 if t == 1 else -1
        pk, last, curr = p, 1, trace
        while pk <= m:
            for k in range(1,m//pk+1):
                if k % p:
                    a[pk*k] *= curr
            pk,last,curr = pk*p,curr,trace*curr-p*last
    return a

def bounds():
    log_two = log_unit(F(2))
    logs = [log_bounds(j,log_two) for j in range(grid,grid*height+1)]
    low,high = 0,0
    for n,a in enumerate(coefficients(limit)):
        if not a:
            continue
        # 0.0461 < 2*pi/136 < 0.0463 by 3.14 < pi < 22/7.
        v_low,v_high = F(461*n,10000), F(463*n,10000)
        el,eu = negative_exp(v_high)[0],negative_exp(v_low)[1]
        rl,ru = negative_exp(v_high/grid)[0],negative_exp(v_low/grid)[1]
        for (ll,_),(_,lu) in zip(logs, logs[1:]):
            el = el*rl//scale
            lo,hi = el*ll**2, eu*lu**2
            low += min(a*lo,a*hi)
            high += max(a*lo,a*hi)
            eu = ceildiv(eu*ru,scale)
    return F(low,grid*scale**3),F(high,grid*scale**3)

if __name__ == '__main__':
    lo,hi = bounds()
    # |a_n| <= d(n)*sqrt(n) <= 2n. With lambda > 1/22 and log y <= y-1,
    # the integral over y>=1 for n>128 is bounded by a geometric tail.
    # exp(-(129/22)) < 1/32 and 1/(1-exp(-1/22)) <= 23.
    tail_n = F(4*22**3*23, (limit+1)**2 * 32)
    # y>=512: sum 2n exp(-ny/22) <= 8 exp(-y/22); log(y)^2 <= y^2.
    # exp(-512/22) < (3/8)^23, since e > 8/3.
    tail_y = 8*F(3,8)**23*(22*height**2+2*22**2*height+2*22**3)
    print('finite rectangle bounds', float(lo),float(hi))
    print('absolute tail bounds',float(tail_n),float(tail_y))
    print('full moment enclosed by integers', (lo-tail_n-tail_y).__floor__(),(hi+tail_n+tail_y).__ceil__())
    assert 133 < lo-tail_n-tail_y and hi+tail_n+tail_y < 144
