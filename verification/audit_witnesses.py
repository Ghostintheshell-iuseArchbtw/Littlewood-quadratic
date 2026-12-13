#!/usr/bin/env python3
"""Independent finite-field implementation of Cartier BFS and certificate replay.
The finite census is a regression test, not a premise of the proof.
Requires SymPy only for checking irreducibility of the field moduli.
"""
from collections import deque
from sympy import Poly, symbols

class Field:
    def __init__(self,p,mod):
        self.p=p; k=len(mod); self.q=q=p**k
        x=symbols('x')
        assert Poly(x**k+sum(c*x**i for i,c in enumerate(mod)),x,modulus=p).is_irreducible
        vec=[[a//p**i%p for i in range(k)] for a in range(q)]
        def enc(v): return sum((a%p)*p**i for i,a in enumerate(v))
        def mul(a,b):
            c=[0]*(2*k-1)
            for i in range(k):
                for j in range(k): c[i+j]+=vec[a][i]*vec[b][j]
            for i in range(2*k-2,k-1,-1):
                for j in range(k): c[i-k+j]-=c[i]*mod[j]
            return enc(c[:k])
        self.add=[[enc([a+b for a,b in zip(u,v)]) for v in vec] for u in vec]
        self.mul=[[mul(a,b) for b in range(q)] for a in range(q)]
        self.neg=[enc([-a for a in u]) for u in vec]
        self.inv=[None]+[next(b for b in range(1,q) if self.mul[a][b]==1) for a in range(1,q)]
        self.root=[self.power(a,q//p) for a in range(q)]
    def power(self,a,n):
        b=1
        while n:
            if n&1: b=self.mul[b][a]
            a=self.mul[a][a]; n//=2
        return b
    def conv(self,f,g):
        out=[0]*(len(f)+len(g)-1)
        for i,a in enumerate(f):
            for j,b in enumerate(g): out[i+j]=self.add[out[i+j]][self.mul[a][b]]
        return out
    def direct(self,D,A,n):
        add,mul,neg=self.add,self.mul,self.neg
        h=[1]; hh=[1]; inv2=self.inv[2]
        for j in range(1,n+1):
            s=0; c=0
            for i in range(1,j): s=add[s][mul[h[i]][h[j-i]]]
            for i in range(1,min(j,4)+1): c=add[c][mul[D[i]][hh[j-i]]]
            v=mul[neg[add[s][c]]][inv2]
            h.append(v); hh.append(add[s][add[v][v]])
        return add[h[n]][mul[A][h[n-2]]]
    def witness(self,A,B):
        p,q=self.p,self.q; add,mul,neg,root=self.add,self.mul,self.neg,self.root
        D=self.conv([1,neg[2],neg[A]],[1,neg[2],neg[A]])
        D[2]=add[D[2]][mul[4%p][B]]
        T=[1]
        for _ in range((p-1)//2): T=self.conv(T,D)
        def coeff(i): return T[i] if 0<=i<len(T) else 0
        def v(i): return (coeff(i),coeff(p+i))
        def section(poly,r): return [root[a] for a in self.conv(poly,T)[r::p]]
        def slope(c,d): return mul[d][self.inv[c]] if c else None
        todo=deque(); seen=set(); result=None
        for r in range(1,p):
            u,w=v(r),v(r-2)
            c,d=[root[add[a][mul[A][b]]] for a,b in zip(u,w)]
            s=slope(c,d)
            if s is None: result=(r,); break
            if s not in seen: seen.add(s); todo.append((s,(r,)))
        while result is None and todo:
            s,path=todo.popleft()
            for r in range(p):
                u,w=v(r),v(r-1)
                c,d=[root[add[a][mul[s][b]]] for a,b in zip(u,w)]
                t=slope(c,d)
                if t is None: result=path+(r,); break
                if t not in seen: seen.add(t); todo.append((t,path+(r,)))
        assert result is not None
        n=sum(r*p**i for i,r in enumerate(result))
        assert 2<=n<p**(q+1)
        # Replay the certificate on polynomial states, without projectivization.
        poly=[1,0,A]
        for r in result: poly=section(poly,r)
        assert not poly or poly[0]==0
        # Independent coefficient check using D*h^2=1, for modest indices.
        direct=n<=100
        if direct: assert self.direct(D,A,n)==0
        return n,len(result),direct

def main():
    total=direct_total=0
    for p,mod in [(3,[0]),(5,[0]),(7,[0]),(3,[1,0]),(11,[0]),(13,[0]),(5,[2,0]),(3,[1,2,0]),(7,[1,0])]:
        F=Field(p,mod); q=F.q; add,mul,neg=F.add,F.mul,F.neg
        count=direct=depth=largest=0
        for A in range(1,q):
            for B in range(1,q):
                diff=add[A][neg[B]]
                R=add[add[1][mul[2][add[A][B]]]][mul[diff][diff]]
                if not R: continue
                n,d,checked=F.witness(A,B)
                count+=1; direct+=checked; depth=max(depth,d); largest=max(largest,n)
        total+=count; direct_total+=direct
        print(f'F_{q}: {count} successful certificates, {direct} direct series checks, max digits={depth}, max witness index={largest}',flush=True)
    print(f'TOTAL: {total} certificates, {direct_total} independent direct series checks; no failures.')
if __name__=='__main__': main()
