"""Check the key step of the suggested corollary: for a witness M (Lambda>=1, both kappas>=1) and any
polynomials R1,R2, the multiplier N = M^Q gives ||M^Q R alpha|| = q^{deg R + 1 - Q kappa_alpha(M)} once negative."""
import random
import numpy as np
from checks import field_for, data, h_sieve, g_from_h
from laurent import inv_sqrt_series, kappa, P_seq, ppow, radicand, trim
from nonrecip import sqrt_series, frac_exp
random.seed(7)
for q, Q in ((5, 5), (5, 25), (7, 7), (9, 9)):
    F = field_for(q); cnt = 0
    for _ in range(12):
        A, B = random.randrange(1, q), random.randrange(1, q)
        d, T, W, R = data(F, A, B)
        if R == 0: continue
        h = h_sieve(F, T, 3000); g = g_from_h(F, W, h, 3000)
        n = int(np.nonzero(g[2:] == 0)[0][0]) + 2
        if n > 12: continue
        M = P_seq(F, A, n)[n]
        c1, c0 = radicand(F, 1, B)
        ka = kappa(F, M, inv_sqrt_series(F, 0, A, 3 * n)); kb = kappa(F, M, inv_sqrt_series(F, c1, c0, 3 * n))
        MQ = ppow(F, M, Q)
        for _ in range(3):
            R1 = trim([random.randrange(q) for _ in range(random.randrange(1, 4))] + [1])
            R2 = trim([random.randrange(q) for _ in range(random.randrange(1, 4))] + [1])
            prec = len(MQ) + len(R1) + len(R2) + Q * (n + 4) + 10
            fa = frac_exp(F, F.pmul(MQ, R1), sqrt_series(F, 0, A, prec))
            fb = frac_exp(F, F.pmul(MQ, R2), sqrt_series(F, c1, c0, prec))
            ea, eb = len(R1) - 1 + 1 - Q * ka, len(R2) - 1 + 1 - Q * kb
            if ea < 0 and eb < 0:
                assert (fa, fb) == (ea, eb), (q, A, B, n, fa, ea, fb, eb)
                cnt += 1
    print(f'F_{q}, Q={Q}: ||M^Q R sqrtD|| exponent = deg R + 1 - Q*kappa confirmed in {cnt} random (R1,R2) cases')
