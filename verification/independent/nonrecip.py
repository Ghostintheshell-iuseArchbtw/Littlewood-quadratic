"""Check: the witnesses M^Q of Theorem 1.1 also give Littlewood for the non-reciprocal pair
(sqrt D1, sqrt D2): predicted |M^Q| ||M^Q a|| ||M^Q b|| = q^{2 - Q*Lambda(M)}."""
import numpy as np
from checks import field_for, data, h_sieve, g_from_h
from laurent import inv_sqrt_series, kappa, P_seq, ppow, radicand


def sqrt_series(F, c1, c0, N):
    """z(u) = (1 + c1 u + c0 u^2)^(1/2) = (1 + c1 u + c0 u^2) * y(u)."""
    y = inv_sqrt_series(F, c1, c0, N)
    z = [0] * (N + 1)
    for n in range(N + 1):
        s = y[n]
        if n >= 1: s = F.add[s, F.mul[c1, y[n - 1]]]
        if n >= 2: s = F.add[s, F.mul[c0, y[n - 2]]]
        z[n] = int(s)
    return z


def frac_exp(F, M, z):
    """M * t * sum z_j t^{-j}: coefficient of t^{-m} is sum_i M_i z_{i+1+m}; return degree of fractional part."""
    m = 1
    while True:
        s = 0
        for i, a in enumerate(M):
            if a:
                s = F.add[s, F.mul[a, z[i + 1 + m]]]
        if s:
            return -m
        m += 1


for q, Q in ((3, 9), (5, 5), (7, 7), (9, 9), (11, 11)):
    F = field_for(q); ok = 0
    for A in range(1, q):
        for B in range(1, q):
            d, T, W, R = data(F, A, B)
            if R == 0:
                continue
            h = h_sieve(F, T, 3000); g = g_from_h(F, W, h, 3000)
            n = int(np.nonzero(g[2:] == 0)[0][0]) + 2
            if n > 40:
                continue
            M = P_seq(F, A, n)[n]
            ya = inv_sqrt_series(F, 0, A, 2 * n + 10)
            c1, c0 = radicand(F, 1, B)
            yb = inv_sqrt_series(F, c1, c0, 2 * n + 10)
            L = kappa(F, M, ya) + kappa(F, M, yb) - n
            MQ = ppow(F, M, Q)
            prec = len(MQ) + Q * (n + 4) + 10
            za = sqrt_series(F, 0, A, prec); zb = sqrt_series(F, c1, c0, prec)
            expo = (len(MQ) - 1) + frac_exp(F, MQ, za) + frac_exp(F, MQ, zb)
            assert expo == 2 - Q * L, (q, A, B, n, L, expo)
            ok += 1
    print(f'F_{q}, Q={Q}: |M^Q| ||M^Q sqrtD1|| ||M^Q sqrtD2|| = q^(2-Q*Lambda) confirmed on {ok} pairs')
