#!/usr/bin/env python3
"""Regression checks for the consolidated sections; not proofs of universal claims."""
from pathlib import Path
import re
from sympy import Poly, Matrix, symbols, Rational, expand

t, A, B = symbols('t A B')

def dickson_basis(n, param, centre):
    out = [Poly(1,t), Poly(t-centre,t)]
    while len(out) <= n:
        out.append(Poly(2*(t-centre)*out[-1].as_expr()+param*out[-2].as_expr(),t))
    return out[:n+1]

def low_rows(n, count, param, centre):
    basis = dickson_basis(n, param, centre)
    rows = [[] for _ in range(count)]
    for j in range(n+1):
        R = Poly(t**j,t)
        coords = [0]*(n+1)
        for k in range(n,-1,-1):
            coords[k] = expand(R.nth(k)/basis[k].LC())
            R -= basis[k]*coords[k]
        assert R.is_zero
        for i in range(count): rows[i].append(coords[i])
    return rows

# Directly check the degeneration of the low-coordinate matrix.  The closed
# formula at (0,0) has a denominator which is a power of two; its absolute
# numerator is one (the underlying two Taylor-jet maps are unimodular).
count = 0
for a in range(1,7):
    for b in range(1,7):
        n=a+b-1
        J=Matrix(low_rows(n,a,0,0)+low_rows(n,b,0,1))
        d=J.det()
        assert d != 0 and abs(d.p)==1 and d.q & (d.q-1)==0, (a,b,d)
        count+=1
# Also verify that specializing generic triangular transforms commutes with
# forming the low-coordinate matrix, for a representative range.
for a,b in [(1,1),(1,3),(2,2),(3,2),(3,3)]:
    n=a+b-1
    J=Matrix(low_rows(n,a,A,0)+low_rows(n,b,B,1))
    assert J.subs({A:0,B:0})==Matrix(low_rows(n,a,0,0)+low_rows(n,b,0,1))
print(f'Dickson-coordinate determinant: {count} nonzero specializations; 5 generic-matrix specialization checks passed.')

# Test residuals by exact finite-field polynomial arithmetic.  In every
# test the degrees of the fractional parts are determined by rationalization
# once the residual score is negative and leading terms match.
checks=0
for p in (3,5,7):
    P=lambda f: Poly(f,t,modulus=p)
    for Q in (p,p*p):
        # Shared square: include a nonmonic leading coefficient.
        S=P(2*t**5+t); hs=[P(t**2+1),P(t+1)]
        for H in hs:
            D=S**2+H; N=S**Q; W=D**((Q+1)//2)
            R=W**2-D*N**2
            assert R==D*H**Q
            assert int(W.LC()-N.LC()*S.LC())%p==0
            assert R.degree()-N.degree()-S.degree()==S.degree()+Q*(H.degree()-S.degree())
            checks+=1
        # Common factor: explicit degree-two and higher-degree examples.
        for S,hs in [(P(2*t),[P(1),P(2)]),(P(t**5),[P(t),P(t+1)])]:
            for H in hs:
                D=S*(S+H); N=S**((Q-1)//2); W=(S+H)**((Q+1)//2)
                R=W**2-D*N**2
                assert R==(S+H)*H**Q
                assert int(W.LC()-N.LC()*S.LC())%p==0
                assert R.degree()-N.degree()-S.degree()==Q*H.degree()-(Q-1)*S.degree()//2
                checks+=1
        # Different square parts and a monic common numerator multiple.
        U=[P(2*t**4),P(t**4+t**3)]; H=[P(1),P(2)]
        C=U[0].lcm(U[1]); N=C**Q
        for u,h in zip(U,H):
            D=u**2+h; W=C.exquo(u)**Q*D**((Q+1)//2)
            R=W**2-D*N**2
            assert R==D*C.exquo(u)**(2*Q)*h**Q
            assert int(W.LC()-N.LC()*u.LC())%p==0
            assert R.degree()-N.degree()-u.degree()==u.degree()+Q*(C.degree()-2*u.degree()+h.degree())
            checks+=1
print(f'Higher-degree exact residual and leading-term checks: {checks} passed.')

log=(Path(__file__).parent/'independent'/'independent_audit_log.txt').read_text()
counts=[int(x) for x in re.findall(r'coprime pairs=(\d+)',log)]
assert len(counts)==23 and sum(counts)==135279
print('Independent saved audit: 23 fields; 135279 coprime pairs (log total, not a rerun).')
