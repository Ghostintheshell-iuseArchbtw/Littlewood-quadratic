#!/usr/bin/env python3
"""Exact symbolic checks of the polynomial identities in the quartic escape proof.
Requires SymPy. This is an algebraic identity checker, not a Lean proof of the
whole argument or a finite-field census.
"""
import sympy as S
A,B,s,x,l,d=S.symbols('A B s x l d')
D=(1-2*x-A*x*x)**2+4*B*x*x
assert S.expand(A*A*x**4*D.subs(x,-1/(A*x))-D)==0
D2=4-2*A+4*B
T=[S.Integer(1),S.Integer(2),A-2*B+4,4*(A-3*B+2)]
V=[S.Integer(0),-A+2*s,-4*A+6*s,(-5*A*A+8*A*B+8*A*s-32*A-16*B*s+44*s)/3]
coef=[1,-4,D2,4*A,A*A]
for r in range(1,4):
    assert S.expand(sum((2*r-j)*coef[j]*(T[r-j] if r-j>=0 else 0) for j in range(min(4,r)+1)))==0
for r in (2,3):
    assert S.expand(sum((2*r-j)*coef[j]*(V[r-j] if r-j>=0 else (1 if r-j==-1 else 0)) for j in range(5)))==0
f=A*A-A*B-4*A*s-2*A+2*B*s+3*s*s+2*s
h=-A*A-2*A*s*s+B*s*s+2*s**3+s*s

def E(r):
    return (T[r]+A*T[r-2])*(V[r-1]+s*V[r-2])-(T[r-1]+s*T[r-2])*(V[r]+A*V[r-2])
assert S.expand(E(2)+2*f)==0
assert S.expand(3*E(3)-8*((A-2*B+2*s-2)*f-3*h))==0
assert S.expand(s*s*f+(A-2*s)*h+(A-s)**2*(A+s*s))==0
assert S.expand(f.subs(A,s)-s*B)==0
assert S.expand(h.subs(A,-s*s)-s*s*(B+(s+1)**2))==0

def mod3_zero(expr):
    return S.Poly(S.expand(expr),A,B,s,l,d,modulus=3).is_zero
R=1+2*(A+B)+(A-B)**2
assert mod3_zero(R.subs(B,d-1-A)-(A*A-A*d+A+d*d))
# Substitute d=(2-A)/l and clear denominators.
Rlambda=S.cancel(l*l*(A*A-A*d+A+d*d).subs(d,(2-A)/l))
assert mod3_zero(Rlambda-(A+1)*(A*(l*l+l+1)+1))
assert mod3_zero((l-1)**2*(2-A+2*A*l*(l-1))-l+(l+1)**2*(A*(l*l+l+1)+1))
print('All reciprocal, recurrence, determinant, elimination and characteristic-3 identities verified exactly.')
