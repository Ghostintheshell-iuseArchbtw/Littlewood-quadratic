"""Symbolic checks over F_p[A,B] (own derivation, not the archive checker):
 (8) reciprocity of T and W, (9) digit-matrix conjugation, V-recurrence claims, (17)-(19), (20)-(21)."""
import sympy as S

A, B, s, l, x = S.symbols('A B s l x')


def P(expr, p, *gens):
    return S.Poly(S.expand(expr), *(gens or (A, B)), modulus=p)


def coeffs_T(p):
    D = (1 - 2 * x - A * x ** 2) ** 2 + 4 * B * x ** 2
    T = S.Poly(S.expand(D ** ((p - 1) // 2)), x)
    c = [S.expand(T.coeff_monomial(x ** i)) for i in range(2 * p - 1)]
    W = S.Poly(S.expand((1 + A * x ** 2) * D ** ((p - 1) // 2)), x)
    w = [S.expand(W.coeff_monomial(x ** i)) for i in range(2 * p + 1)]
    return c, w


for p in (3, 5, 7, 11, 13):
    Tc, Wc = coeffs_T(p)
    t = lambda i: Tc[i] if 0 <= i <= 2 * p - 2 else 0
    w = lambda i: Wc[i] if 0 <= i <= 2 * p else 0
    # (8): T_{2p-2-i} (-A)^i = A^{p-1} T_i ; W_{2p-i} (-A)^i = A^p W_i
    for i in range(0, 2 * p - 1):
        assert P(t(2 * p - 2 - i) * (-A) ** i - A ** (p - 1) * t(i), p).is_zero
    for i in range(0, 2 * p + 1):
        assert P(w(2 * p - i) * (-A) ** i - A ** p * w(i), p).is_zero
    # (9): (-A)^{r+1} M_{p-1-r} = J^{(p)} M_r J
    J = S.Matrix([[0, 1], [-A, 0]]); Jp = S.Matrix([[0, 1], [-A ** p, 0]])
    M = lambda r: S.Matrix([[t(r), t(r - 1)], [t(p + r), t(p + r - 1)]])
    for r in range(p):
        D9 = (-A) ** (r + 1) * M(p - 1 - r) - Jp * M(r) * J
        assert all(P(e, p).is_zero for e in D9), (p, r)
    # T_1 = 2, low coefficients as displayed (p >= 5)
    if p >= 5:
        assert P(t(1) - 2, p).is_zero and P(t(2) - (A - 2 * B + 4), p).is_zero and P(t(3) - 4 * (A - 3 * B + 2), p).is_zero
        # V_r = (T_{p+r} - T_p T_r)/T_{p-1}: check V_2 = 3 V_1 - A and 3 V_3 = formula(V_1) with s := (V_1 + A)/2,
        # as identities in F_p(A,B) (multiply through by H = T_{p-1}).
        H, U = t(p - 1), t(p)
        Vn = lambda r: t(p + r) - U * t(r)  # = H * V_r
        V1n = Vn(1)
        sH = (V1n + A * H) / 2  # = H * s
        assert P(Vn(2) - (3 * V1n - A * H), p).is_zero
        # 3 V_3 = -5A^2 + 8AB + 8As - 32A - 16Bs + 44s  (times H)
        rhs = (-5 * A ** 2 + 8 * A * B - 32 * A) * H + (8 * A - 16 * B + 44) * sH
        assert P(3 * Vn(3) - rhs, p).is_zero
    print(f'p={p}: (8) reciprocity, (9) conjugation' + (', T_1..T_3, V_2, V_3 recurrences' if p >= 5 else '') + ' verified over F_p[A,B]')

# (17)-(19) over Z with the displayed T, V (generic s)
T = [1, 2, A - 2 * B + 4, 4 * (A - 3 * B + 2)]
V = [0, -A + 2 * s, -4 * A + 6 * s, (-5 * A ** 2 + 8 * A * B + 8 * A * s - 32 * A - 16 * B * s + 44 * s) / 3]
E = lambda r: (T[r] + A * T[r - 2]) * (V[r - 1] + s * V[r - 2]) - (T[r - 1] + s * T[r - 2]) * (V[r] + A * V[r - 2])
f = A ** 2 - A * B - 4 * A * s - 2 * A + 2 * B * s + 3 * s ** 2 + 2 * s
k = -A ** 2 - 2 * A * s ** 2 + B * s ** 2 + 2 * s ** 3 + s ** 2
assert S.expand(E(2) + 2 * f) == 0
assert S.expand(3 * E(3) - 8 * ((A - 2 * B + 2 * s - 2) * f - 3 * k)) == 0
assert S.expand(s ** 2 * f + (A - 2 * s) * k + (A - s) ** 2 * (A + s ** 2)) == 0
assert S.expand(f.subs(A, s) - s * B) == 0 and S.expand(k.subs(A, -s ** 2) - s ** 2 * (B + (s + 1) ** 2)) == 0
print('(17),(18),(19) and the two case reductions verified over Z[A,B,s]')

# Section 5, p = 3, with d = 1 + A + B, lambda = (2-A)/d, s = A(lambda-1)
d = S.Symbol('d')
lhs20 = (l - 1) ** 2 * (2 - A + 2 * A * l * (l - 1)) - l
assert P(lhs20 + (l + 1) ** 2 * (A * (l ** 2 + l + 1) + 1), 3, A, l).is_zero
# derive (20) from s^2 (d + 2 s) = A^2 directly:
expr = S.together(((A * (l - 1)) ** 2 * ((2 - A) / l + 2 * A * (l - 1)) - A ** 2) * l / A ** 2)
num = S.numer(expr)
assert P(num - lhs20, 3, A, l).is_zero
R = 1 + 2 * (A + B) + (A - B) ** 2
Rd = R.subs(B, d - 1 - A)
assert P(Rd - (A ** 2 - A * d + A + d ** 2), 3, A, d).is_zero
R_l = S.together(l ** 2 * (A ** 2 - A * d + A + d ** 2).subs(d, (2 - A) / l))
assert P(S.numer(R_l) - S.denom(R_l) * (A + 1) * (A * (l ** 2 + l + 1) + 1), 3, A, l).is_zero
# raw digit matrices in characteristic 3 and a_1, b_1
Tc, _ = coeffs_T(3)
t3 = lambda i: Tc[i] if 0 <= i <= 4 else 0
M0 = S.Matrix([[t3(0), t3(-1)], [t3(3), t3(2)]]); M1 = S.Matrix([[t3(1), t3(0)], [t3(4), t3(3)]]); M2 = S.Matrix([[t3(2), t3(1)], [t3(5), t3(4)]])
dd = 1 + A + B
for Mx, My in ((M0, [[1, 0], [A, dd]]), (M1, [[2, 1], [A ** 2, A]]), (M2, [[dd, 2], [0, A ** 2]])):
    assert all(P(Mx[i, j] - My[i][j], 3).is_zero for i in range(2) for j in range(2))
print('(20),(21), the derivation of (20) from s^2(d+2s)=A^2, and the char-3 digit matrices verified mod 3')
