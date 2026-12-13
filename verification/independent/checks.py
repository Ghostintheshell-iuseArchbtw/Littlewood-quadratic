"""Independent numerical audit of Theorem 1.2 and the Section 3-5 obstruction.
Own field arithmetic (gf.py), own series algorithms. Usage: python3 checks.py q1 q2 ..."""
import sys, time
from collections import deque
import numpy as np
from gf import GF


def field_for(q):
    for p in (3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47):
        e, t = 0, 1
        while t < q:
            t *= p; e += 1
        if t == q:
            return GF(p, e)
    raise ValueError(q)


def data(F, A, B):
    p = F.p
    c = F.c
    d = [1, c(-4), int(F.add[F.sub[c(4), F.mul[c(2), A]], F.mul[c(4), B]]), int(F.mul[c(4), A]), int(F.mul[A, A])]
    T = [1]
    for _ in range((p - 1) // 2):
        T = F.pmul(T, d)
    W = F.pmul([1, 0, A], T)
    R = int(F.add[F.add[1, F.mul[c(2), F.add[A, B]]], F.mul[F.sub[A, B], F.sub[A, B]]])
    return d, T, W, R


def h_direct(F, d, N):
    """h = Delta^{-1/2}, constant term 1, by inverse + square root recursion (no Cartier)."""
    # u = 1/Delta
    u = [1] + [0] * N
    for n in range(1, N + 1):
        s = 0
        for j in range(1, 5):
            if n - j >= 0:
                s = F.add[s, F.mul[d[j], u[n - j]]]
        u[n] = int(F.neg[s])
    h = [1] + [0] * N
    inv2 = int(F.inv[F.c(2)])
    for n in range(1, N + 1):
        s = 0
        for i in range(1, n):
            s = F.add[s, F.mul[h[i], h[n - i]]]
        h[n] = int(F.mul[F.sub[u[n], s], inv2])
    return h


def h_sieve(F, T, N):
    """h_m = T_r * h_K^p + T_{p+r} * h_{K-1}^p, m = K p + r (from h = T h^p)."""
    p = F.p
    Tp = np.zeros(3 * p, dtype=np.int64)
    Tp[:len(T)] = T
    h = np.zeros(N + 1, dtype=np.int64)
    h[0] = 1
    lo = 1
    while lo <= N:
        hi = min(N, max(lo * p, p) - 1) if lo > 1 else min(N, p - 1)
        m = np.arange(lo, hi + 1)
        K, r = m // p, m % p
        a = F.mul[Tp[r], F.frob[h[K]]]
        hk1 = np.where(K >= 1, h[np.maximum(K - 1, 0)], 0)
        b = F.mul[Tp[p + r], F.frob[hk1]]
        h[lo:hi + 1] = F.add[a, b]
        lo = hi + 1
    return h


def g_from_h(F, W, h, N):
    p = F.p
    Wp = np.zeros(3 * p + 1, dtype=np.int64)
    Wp[:len(W)] = W
    n = np.arange(0, N + 1)
    K, r = n // p, n % p
    fh = F.frob[h]
    def fh_at(k):
        return np.where(k >= 0, fh[np.maximum(k, 0)], 0)
    g = F.add[F.add[F.mul[Wp[r], fh_at(K)], F.mul[Wp[r + p], fh_at(K - 1)]], F.mul[Wp[r + 2 * p], fh_at(K - 2)]]
    return g


def bfs_witness(F, T, A):
    """Own implementation of the projective Cartier search. Returns digit word."""
    p = F.p
    def Tc(i):
        return T[i] if 0 <= i < len(T) else 0
    def apply(r, a, b):  # sigma^{-1}( M_r (a,b) ), M_r=[v_r | v_{r-1}], v_j=(T_j,T_{p+j})
        x = F.add[F.mul[Tc(r), a], F.mul[Tc(r - 1), b]]
        y = F.add[F.mul[Tc(p + r), a], F.mul[Tc(p + r - 1), b]]
        return int(F.frobinv[x]), int(F.frobinv[y])
    seen = {}
    dq = deque()
    for r in range(1, p):
        # C_r((1+Ax^2) T): coefficients W_r, W_{p+r}
        x = F.add[Tc(r), F.mul[A, Tc(r - 2)]]
        y = F.add[Tc(p + r), F.mul[A, Tc(p + r - 2)]]
        a, b = int(F.frobinv[x]), int(F.frobinv[y])
        if a == 0:
            return (r,)
        s = int(F.mul[b, F.inv[a]])
        if s not in seen:
            seen[s] = (r,); dq.append(s)
    while dq:
        s = dq.popleft()
        for r in range(p):
            a, b = apply(r, 1, s)
            if a == 0:
                return seen[s] + (r,)
            t = int(F.mul[b, F.inv[a]])
            if t not in seen:
                seen[t] = seen[s] + (r,); dq.append(t)
    return None


def matrices(F, T):
    p = F.p
    def Tc(i):
        return T[i] if 0 <= i < len(T) else 0
    Ms = []
    for r in range(p):
        Ms.append(((Tc(r), Tc(r - 1)), (Tc(p + r), Tc(p + r - 1))))
    return Ms


def det(F, M):
    (a, b), (c, d) = M
    return int(F.sub[F.mul[a, d], F.mul[b, c]])


def obstruction_slopes(F, T, Ms, A):
    """For 1<=r<p: solve v_r = a_r v_{r-1} + b_r v_{r-2}; return list of (a_r, b_r)."""
    p = F.p
    def Tc(i):
        return T[i] if 0 <= i < len(T) else 0
    out = []
    for r in range(1, p):
        # M_{r-1} = [v_{r-1} | v_{r-2}] ; solve M_{r-1} (a,b) = v_r
        (m11, m12), (m21, m22) = Ms[r - 1]
        D = det(F, Ms[r - 1])
        Di = int(F.inv[D])
        x, y = Tc(r), Tc(p + r)
        a = int(F.mul[Di, F.sub[F.mul[m22, x], F.mul[m12, y]]])
        b = int(F.mul[Di, F.sub[F.mul[m11, y], F.mul[m21, x]]])
        out.append((a, b))
    return out


def run(q, Ncap=200000, direct_checks=25):
    F = field_for(q)
    p = F.p
    t0 = time.time()
    stats = dict(pairs=0, coprime=0, allinv=0, singular=0, H0=0, obstruction_consistent=0,
                 minzero_max=0, bfs_ok=0, bfs_n_max=0, R0_pairs=0, R0_with_zero=0, minzeros=[])
    worst = None
    dchecks = 0
    for A in range(1, q):
        for B in range(1, q):
            stats['pairs'] += 1
            d, T, W, R = data(F, A, B)
            if R == 0:
                stats['R0_pairs'] += 1
                h = h_sieve(F, T, 2000)
                g = g_from_h(F, W, h, 2000)
                if np.any(g[2:] == 0):
                    stats['R0_with_zero'] += 1
                continue
            stats['coprime'] += 1
            N = 2000
            while True:
                h = h_sieve(F, T, N)
                g = g_from_h(F, W, h, N)
                assert g[0] == 1 and g[1] == F.c(2)
                z = np.nonzero(g[2:] == 0)[0]
                if len(z) or N >= Ncap:
                    break
                N *= 4
            if dchecks < direct_checks:
                hd = h_direct(F, d, 150)
                assert list(map(int, h[:151])) == hd, (q, A, B)
                dchecks += 1
            mz = int(z[0]) + 2 if len(z) else None
            stats['minzeros'].append(mz)
            if mz is None:
                print(f'  !! no zero below {N} for A={A},B={B}')
            elif mz > stats['minzero_max']:
                stats['minzero_max'] = mz; worst = (A, B, mz)
            # BFS certificate (own) and check against the sieve
            digits = bfs_witness(F, T, A)
            assert digits is not None
            n = sum(r * p ** i for i, r in enumerate(digits))
            assert 2 <= n < p ** (q + 1)
            if n <= N:
                assert g[n] == 0, (q, A, B, digits, n)
            else:
                hh = h_sieve(F, T, n)
                gg = g_from_h(F, W, hh, n)
                assert gg[n] == 0
            stats['bfs_ok'] += 1
            stats['bfs_n_max'] = max(stats['bfs_n_max'], n)
            # rank structure and obstruction
            Ms = matrices(F, T)
            dets = [det(F, M) for M in Ms]
            if T[p - 1] == 0:
                stats['H0'] += 1
            if all(dets):
                stats['allinv'] += 1
                ab = obstruction_slopes(F, T, Ms, A)
                # b_r != 0 always (invertible M_r)
                assert all(b != 0 for a, b in ab)
                cand = []
                degenerate = False
                for a, b in ab:
                    bA = int(F.add[b, A])
                    if a == 0 or bA == 0:
                        degenerate = True
                        break
                    cand.append(int(F.mul[bA, F.inv[a]]))
                # The paper: under the trap hypothesis, no degeneracy and all s_r equal.
                # Since R != 0 that hypothesis must fail: so degenerate or not all equal.
                if degenerate or len(set(cand)) > 1:
                    stats['obstruction_consistent'] += 1
                elif p == 3:
                    # Section 5 adds: F_2 must fix s.  F_2(s) = sigma^{-1}(slope of M_2 (1,s)).
                    s = cand[0]
                    (m11, m12), (m21, m22) = Ms[2]
                    x = int(F.add[m11, F.mul[m12, s]]); y = int(F.add[m21, F.mul[m22, s]])
                    fixed = x != 0 and int(F.frobinv[F.mul[y, F.inv[x]]]) == s
                    if not fixed:
                        stats['obstruction_consistent'] += 1
                        stats['p3_needed_F2'] = stats.get('p3_needed_F2', 0) + 1
                    else:
                        print(f'  !! p=3 obstruction survives: A={A} B={B} s={s}')
                else:
                    print(f'  !! common second fixed point found: A={A} B={B} s={cand[0]}')
            else:
                stats['singular'] += 1
                assert any(dets), 'all digits singular'  # Lemma 2.4
    mz = [m for m in stats.pop('minzeros') if m is not None]
    hist = {}
    for m in mz:
        hist[m] = hist.get(m, 0) + 1
    print(f"F_{q}: coprime pairs={stats['coprime']} (R=0 pairs={stats['R0_pairs']}, of which with a zero in g[2..2000]={stats['R0_with_zero']}); "
          f"all-digits-invertible={stats['allinv']}, some-singular={stats['singular']}, T_(p-1)=0 cases={stats['H0']}; "
          f"obstruction excluded in {stats['obstruction_consistent']}/{stats['allinv']}; BFS certs ok={stats['bfs_ok']} (max n={stats['bfs_n_max']}); "
          f"p3 F2-step used={stats.get("p3_needed_F2",0)}; min zero index: max={stats["minzero_max"]} at {worst}, median={sorted(mz)[len(mz)//2] if mz else None}; {time.time()-t0:.1f}s", flush=True)
    return stats


if __name__ == '__main__':
    for q in map(int, sys.argv[1:]):
        run(q)
