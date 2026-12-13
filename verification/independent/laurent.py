"""Direct Laurent-series check of Section 7 (Theorem 1.1), independent of the Cartier machinery.
kappa_gamma(M) computed from the actual expansion of M / sqrt(t^2 + c1 t + c0) in F((1/t))."""
import random
import numpy as np
from gf import GF
from checks import field_for, data, h_sieve, g_from_h


def inv_sqrt_series(F, c1, c0, N):
    """y(u) = (1 + c1 u + c0 u^2)^(-1/2), y(0)=1, coefficients y_0..y_N (direct algorithm)."""
    # w = 1/(1 + c1 u + c0 u^2)
    w = [1] + [0] * N
    for n in range(1, N + 1):
        s = F.mul[c1, w[n - 1]]
        if n >= 2:
            s = F.add[s, F.mul[c0, w[n - 2]]]
        w[n] = int(F.neg[s])
    y = [1] + [0] * N
    inv2 = int(F.inv[F.c(2)])
    for n in range(1, N + 1):
        s = 0
        for i in range(1, n):
            s = F.add[s, F.mul[y[i], y[n - i]]]
        y[n] = int(F.mul[F.sub[w[n], s], inv2])
    return y


def kappa(F, M, y):
    """M polynomial (low-first). M/gamma = M * t^{-1} * sum y_j t^{-j}. Fractional coefficient of
    t^{-m} is sum_i M_i y_{i+m-1}. kappa = (least m>=1 with nonzero coeff) - 1."""
    deg = len(M) - 1
    m = 1
    while True:
        s = 0
        for i, a in enumerate(M):
            if a:
                s = F.add[s, F.mul[a, y[i + m - 1]]]
        if s:
            return m - 1
        m += 1
        if deg + m >= len(y):
            raise RuntimeError('increase precision')


def P_seq(F, A, nmax):
    P = [[1], [0, 1]]
    for n in range(1, nmax):
        nxt = F.padd(F.pscale(F.c(2), [0] + P[n]), F.pscale(A, P[n - 1]))
        P.append(nxt)
    return P


def trim(f):
    while len(f) > 1 and f[-1] == 0:
        f = f[:-1]
    return f


def ppow(F, f, e):
    r = [1]
    while e:
        if e & 1:
            r = F.pmul(r, f)
        f = F.pmul(f, f); e >>= 1
    return r


def radicand(F, a, A):
    # (t-a)^2 + A = t^2 - 2a t + a^2 + A
    return int(F.neg[F.mul[F.c(2), a]]), int(F.add[F.mul[a, a], A])


def main():
    random.seed(1)
    report = []
    for q in (3, 5, 7, 9, 11, 13, 25, 27):
        F = field_for(q); p = F.p
        # (i) generating-function identity [x^n] g = 2 l_B(P_n) and kappa_alpha(P_n) = n, normalised centres 0,1
        pairs = [(A, B) for A in range(1, q) for B in range(1, q)]
        random.shuffle(pairs)
        checked = 0
        for A, B in pairs[:12]:
            d, T, W, R = data(F, A, B)
            N = 60
            h = h_sieve(F, T, N); g = g_from_h(F, W, h, N)
            ya = inv_sqrt_series(F, 0, A, 2 * N + 10)
            c1, c0 = radicand(F, 1, B)
            yb = inv_sqrt_series(F, c1, c0, 2 * N + 10)
            P = P_seq(F, A, N)
            for n in range(1, N):
                lB = 0
                for i, a in enumerate(P[n]):
                    lB = F.add[lB, F.mul[a, yb[i]]]
                assert g[n] == F.mul[F.c(2), lB], (q, A, B, n)
                assert kappa(F, P[n], ya) == n
            checked += 1
        # (ii) witnesses: for every coprime pair, P_n at min zero index has Lambda(P_n) >= 1 (direct)
        wit = 0; Lmax = 0
        for A, B in pairs:
            d, T, W, R = data(F, A, B)
            if R == 0:
                continue
            N = 2000
            while True:
                h = h_sieve(F, T, N); g = g_from_h(F, W, h, N)
                z = np.nonzero(g[2:] == 0)[0]
                if len(z):
                    break
                N *= 4
            n = int(z[0]) + 2
            if n > 400:
                continue  # keep the direct Laurent computation light
            P = P_seq(F, A, n)
            ya = inv_sqrt_series(F, 0, A, 2 * n + 10)
            c1, c0 = radicand(F, 1, B)
            yb = inv_sqrt_series(F, c1, c0, 2 * n + 10)
            ka, kb = kappa(F, P[n], ya), kappa(F, P[n], yb)
            L = ka + kb - n
            assert ka == n and kb >= 1 and L >= 1, (q, A, B, n, ka, kb)
            Lmax = max(Lmax, L); wit += 1
        report.append(f'F_{q}: generating-function identity + kappa_alpha(P_n)=n checked on {checked} pairs (n<60); '
                      f'direct Lambda(P_n)>=1 confirmed for {wit} coprime pairs (max Lambda seen {Lmax})')
    # (iii) Frobenius amplification, exact: Lambda(M^Q) = Q Lambda(M), small cases
    for q, Qs in ((3, (3, 9)), (5, (5,)), (7, (7,)), (9, (9,))):
        F = field_for(q)
        for A, B in [(1, 1), (1, 2), (2, 2)] if q > 3 else [(1, 1), (2, 1)]:
            d, T, W, R = data(F, A, B)
            if R == 0:
                continue
            h = h_sieve(F, T, 2000); g = g_from_h(F, W, h, 2000)
            n = int(np.nonzero(g[2:] == 0)[0][0]) + 2
            M = P_seq(F, A, n)[n]
            for Q in Qs:
                MQ = ppow(F, M, Q)
                prec = len(MQ) + Q * (n + 5) + 20
                ya = inv_sqrt_series(F, 0, A, prec)
                c1, c0 = radicand(F, 1, B)
                yb = inv_sqrt_series(F, c1, c0, prec)
                L1 = kappa(F, M, ya) + kappa(F, M, yb) - n
                LQ = kappa(F, MQ, ya) + kappa(F, MQ, yb) - (len(MQ) - 1)
                assert LQ == Q * L1, (q, A, B, Q, L1, LQ)
                report.append(f'Frobenius: F_{q} A={A} B={B} n={n}: Lambda(M)={L1}, Lambda(M^{Q})={LQ}')
    # (iv) common-root case (Section 7.3) and equal centres (7.4), with general centres a,b
    for q in (3, 5, 7, 9, 11, 13):
        F = field_for(q); p = F.p
        cnt = 0
        for a in range(q):
            for b in range(q):
                for A in range(1, q):
                    for B in range(1, q):
                        ca, ka_ = radicand(F, a, A); cb, kb_ = radicand(F, b, B)
                        if a == b:
                            M = [int(F.neg[a]), 1]  # t - a
                            ya = inv_sqrt_series(F, ca, ka_, 10); yb = inv_sqrt_series(F, cb, kb_, 10)
                            L = kappa(F, M, ya) + kappa(F, M, yb) - 1
                            assert L == 1
                            cnt += 1
                            continue
                        # common root?  difference of radicands is linear
                        lin1 = F.sub[ca, cb]; lin0 = F.sub[ka_, kb_]
                        c = int(F.mul[F.neg[lin0], F.inv[lin1]])
                        val = F.add[F.add[F.mul[c, c], F.mul[ca, c]], ka_]
                        if val != 0:
                            continue
                        Q = q if q > 3 else 9
                        M = ppow(F, [int(F.neg[c]), 1], (Q + 1) // 2)
                        prec = len(M) + Q + 10
                        ya = inv_sqrt_series(F, ca, ka_, prec); yb = inv_sqrt_series(F, cb, kb_, prec)
                        L = kappa(F, M, ya) + kappa(F, M, yb) - (len(M) - 1)
                        assert L == (Q - 3) // 2, (q, a, b, A, B, L)
                        cnt += 1
        report.append(f'F_{q}: common-root and equal-centre witnesses verified directly in original coordinates: {cnt} cases')
    # (v) affine normalisation: distinct arbitrary centres, coprime; witness z -> (t-a)/c
    for q in (5, 7, 9):
        F = field_for(q); cnt = 0
        for a, b, A, B in [(random.randrange(q), random.randrange(q), random.randrange(1, q), random.randrange(1, q)) for _ in range(40)]:
            if a == b:
                continue
            c = int(F.sub[b, a]); ci2 = int(F.inv[F.mul[c, c]])
            An, Bn = int(F.mul[A, ci2]), int(F.mul[B, ci2])
            d, T, W, R = data(F, An, Bn)
            if R == 0:
                continue
            h = h_sieve(F, T, 4000); g = g_from_h(F, W, h, 4000)
            n = int(np.nonzero(g[2:] == 0)[0][0]) + 2
            Pz = P_seq(F, An, n)[n]
            # substitute z = (t - a)/c : Pz(z) -> polynomial in t
            lin = [int(F.mul[F.neg[a], F.inv[c]]), int(F.inv[c])]
            Mt = [0]
            powz = [1]
            for coef in Pz:
                Mt = F.padd(Mt, F.pscale(coef, powz))
                powz = F.pmul(powz, lin)
            Mt = trim(Mt)
            ca, ka_ = radicand(F, a, A); cb, kb_ = radicand(F, b, B)
            ya = inv_sqrt_series(F, ca, ka_, 2 * n + 10); yb = inv_sqrt_series(F, cb, kb_, 2 * n + 10)
            L = kappa(F, Mt, ya) + kappa(F, Mt, yb) - (len(Mt) - 1)
            assert L >= 1
            cnt += 1
        report.append(f'F_{q}: affine normalisation with arbitrary distinct centres verified on {cnt} random cases')
    print('\n'.join(report))


if __name__ == '__main__':
    main()
