"""Section 8.1 example and a probe of the non-reciprocal pair (sqrt D1, sqrt D2)."""
import numpy as np
from checks import field_for, data, h_sieve, g_from_h

# --- 8.1: A=1, B=2 over F_9 ---
F = field_for(9)
d, T, W, R = data(F, 1, 2)
print('8.1: Delta coeffs', d, 'R =', R)
N = 200000
h = h_sieve(F, T, N)
g = g_from_h(F, W, h, N)
print('8.1: [x^4](1+x^2)h =', int(g[4]), '; first zero index of g:', int(np.nonzero(g[2:] == 0)[0][0]) + 2)
F3 = set(range(3))  # prime-field elements are encoded 0,1,2
for s in range(9):
    if s in F3:
        continue
    ser = F.add[h[1:], F.mul[s, h[:-1]]]  # coefficients n>=1 of (1+sx)h
    print(f'8.1: s={s}: zeros of (1+sx)h up to {N}:', int(np.sum(ser == 0)))

# --- probe: sqrt(Delta) = Delta*h zero coefficients at index >= 3  <=> Littlewood witness S_n for (alpha, beta)
print()
for q in (3, 5, 7, 9, 11, 13, 17, 19, 23, 25, 27, 49):
    F = field_for(q)
    worst, none = 0, []
    for A in range(1, q):
        for B in range(1, q):
            d, T, W, R = data(F, A, B)
            if R == 0:
                continue
            N = 3000
            h = h_sieve(F, T, N)
            k = np.zeros(N + 1, dtype=np.int64)
            for j in range(5):
                k[j:] = F.add[k[j:], F.mul[d[j], h[:N + 1 - j]]]
            z = np.nonzero(k[3:] == 0)[0]
            if len(z):
                worst = max(worst, int(z[0]) + 3)
            else:
                none.append((A, B))
    print(f'F_{q}: sqrt(Delta) has a zero coefficient at index>=3 (below 3000) for all coprime pairs except {len(none)}; max first zero {worst}' + (f'; e.g. {none[:4]}' if none else ''))
