"""Independent finite-field toolkit (own implementation, not the archive's).
Elements of F_q, q = p^e, are integers 0..q-1 encoding coefficient vectors
base p (lowest degree first). Arithmetic via full add/mul tables (numpy)."""
import itertools
import numpy as np


def _polymulmod(a, b, mod, p):
    e = len(mod)
    c = [0] * (2 * e - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                c[i + j] = (c[i + j] + x * y) % p
    # reduce by monic x^e + sum mod[j] x^j
    for i in range(2 * e - 2, e - 1, -1):
        if c[i]:
            for j in range(e):
                c[i - e + j] = (c[i - e + j] - c[i] * mod[j]) % p
            c[i] = 0
    return c[:e]


def find_primitive_modulus(p, e):
    """Smallest (lexicographic, from the top) monic degree-e polynomial whose
    root generates F_{p^e}^x. Returns low-degree-first coefficient list."""
    q = p ** e
    if e == 1:
        for g in range(2, p) if p > 2 else [1]:
            if all(pow(g, (p - 1) // r, p) != 1 for r in _prime_factors(p - 1)):
                return [(-g) % p]  # x - g, root g
        return [p - 1]
    for coeffs in itertools.product(range(p), repeat=e):
        mod = list(coeffs)
        if mod[0] == 0:
            continue
        # order of x must be q-1
        x = [0, 1] + [0] * (e - 2)
        ok = True
        for r in _prime_factors(q - 1):
            if _polypow(x, (q - 1) // r, mod, p) == [1] + [0] * (e - 1):
                ok = False
                break
        if ok and _polypow(x, q - 1, mod, p) == [1] + [0] * (e - 1):
            return mod
    raise ValueError


def _polypow(a, n, mod, p):
    e = len(mod)
    r = [1] + [0] * (e - 1)
    while n:
        if n & 1:
            r = _polymulmod(r, a, mod, p)
        a = _polymulmod(a, a, mod, p)
        n >>= 1
    return r


def _prime_factors(n):
    out, d = [], 2
    while d * d <= n:
        if n % d == 0:
            out.append(d)
            while n % d == 0:
                n //= d
        d += 1
    if n > 1:
        out.append(n)
    return out


class GF:
    def __init__(self, p, e=1):
        self.p, self.e, self.q = p, e, p ** e
        q = self.q
        self.mod = find_primitive_modulus(p, e)
        vec = np.array([[(a // p ** i) % p for i in range(e)] for a in range(q)], dtype=np.int64)
        w = p ** np.arange(e)
        self.add = ((vec[:, None, :] + vec[None, :, :]) % p) @ w
        self.neg = ((-vec) % p) @ w
        self.sub = self.add[:, self.neg]
        # exp/log tables from primitive element
        if e == 1:
            g = (-self.mod[0]) % p
            expt = [1]
            for _ in range(q - 2):
                expt.append(expt[-1] * g % p)
        else:
            x = [0, 1] + [0] * (e - 2)
            cur = [1] + [0] * (e - 1)
            expt = []
            for _ in range(q - 1):
                expt.append(sum(c * p ** i for i, c in enumerate(cur)))
                cur = _polymulmod(cur, x, self.mod, p)
        assert len(set(expt)) == q - 1
        log = np.zeros(q, dtype=np.int64)
        for i, a in enumerate(expt):
            log[a] = i
        expt = np.array(expt, dtype=np.int64)
        mul = np.zeros((q, q), dtype=np.int64)
        nz = np.arange(1, q)
        mul[1:, 1:] = expt[(log[nz][:, None] + log[nz][None, :]) % (q - 1)]
        self.mul = mul
        self.inv = np.zeros(q, dtype=np.int64)
        self.inv[1:] = expt[(-log[nz]) % (q - 1)]
        self.frob = np.array([self.pow(a, p) for a in range(q)], dtype=np.int64)
        self.frobinv = np.zeros(q, dtype=np.int64)
        self.frobinv[self.frob] = np.arange(q)
        # sanity: field axioms on a sample
        assert all(self.mul[a, self.inv[a]] == 1 for a in range(1, q))
        assert len(set(self.frob.tolist())) == q
        self.one = 1
        self.elem = {}  # integer constants embedding

    def c(self, n):
        """image of integer n in prime field"""
        return n % self.p  # prime-field elements encode as 0..p-1

    def pow(self, a, n):
        r = 1
        while n:
            if n & 1:
                r = int(self.mul[r, a]) if isinstance(r, int) else r
            a = int(self.mul[a, a])
            n >>= 1
        return r

    # polynomial helpers (lists of ints, low degree first)
    def padd(self, f, g):
        n = max(len(f), len(g))
        f = f + [0] * (n - len(f)); g = g + [0] * (n - len(g))
        return [int(self.add[a, b]) for a, b in zip(f, g)]

    def pmul(self, f, g):
        out = [0] * (len(f) + len(g) - 1)
        for i, a in enumerate(f):
            if a:
                for j, b in enumerate(g):
                    if b:
                        out[i + j] = int(self.add[out[i + j], self.mul[a, b]])
        return out

    def pscale(self, c, f):
        return [int(self.mul[c, a]) for a in f]
