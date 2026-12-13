# Independent Python transcription of the Lean queue semantics, not a Lean execution.
from collections import deque, Counter
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from audit_witnesses import Field
fields=[(3,[0]),(5,[0]),(7,[0]),(3,[1,0]),(11,[0]),(13,[0]),(5,[2,0]),(3,[1,2,0]),(7,[1,0])]
all_stats=Counter()
for p,mod in fields:
 F=Field(p,mod); q=F.q; add,mul,neg,root,inv=F.add,F.mul,F.neg,F.root,F.inv
 stats=Counter()
 for A in range(1,q):
  for B in range(1,q):
   diff=add[A][neg[B]]; R=add[add[1][mul[2][add[A][B]]]][mul[diff][diff]]
   if not R:continue
   d=next(d for d in range(1,len(mod)+1) if len(mod)%d==0 and F.power(A,p**d)==A and F.power(B,p**d)==B)
   q0=p**d
   D=F.conv([1,neg[2],neg[A]],[1,neg[2],neg[A]]);D[2]=add[D[2]][mul[4%p][B]]
   T=[1]
   for _ in range((p-1)//2):T=F.conv(T,D)
   def tc(i):return T[i] if 0<=i<len(T) else 0
   def slope(x,y):return mul[y][inv[x]] if x else None
   def first(r):return slope(root[add[tc(r)][mul[A][tc(r-2)]]],root[add[tc(p+r)][mul[A][tc(p+r-2)]]])
   def step(s,r):return slope(root[add[tc(r)][mul[s][tc(r-1)]]],root[add[tc(p+r)][mul[s][tc(p+r-1)]]])
   sections=[(r,first(r)) for r in range(1,p)]
   checks=0; seen=set(); duplicated=0
   immediate=next((r for r,s in sections if s is None),None)
   if immediate is not None:
    word=(immediate,);stats['immediate']+=1
   else:
    # Mirrors escapeSearchInitial, escapeSearchAdvance and the fixed fuel.
    starts=[s for r,s in sections if s is not None]
    queue=deque((s,s,()) for s in starts)
    fuel=len(starts)+q0*p+1
    for _ in range(fuel):
     if not queue or queue[0][0] is None:break
     current,origin,path=queue.popleft()
     assert F.power(current,q0)==current
     if current in seen:duplicated+=1;continue
     seen.add(current)
     for r in range(p):queue.append((step(current,r),origin,path+(r,)))
     checks+=p
    assert queue and queue[0][0] is None
    _,origin,path=queue[0]
    word=(next(r for r,s in sections if s==origin),)+path
    assert len(path)<=q0 and checks==len(seen)*p
   n=sum(r*p**i for i,r in enumerate(word))
   assert 2<=n<p**(q0+1) and checks<=q0*p
   # Replay unnormalized Cartier sections; verify no proper prefix succeeds.
   poly=[1,0,A]
   for i,r in enumerate(word):
    poly=[root[a] for a in F.conv(poly,T)[r::p]]
    constant=poly[0] if poly else 0
    assert (constant==0)==(i==len(word)-1)
   if n<=100:
    assert F.direct(D,A,n)==0;stats['direct']+=1
   stats['pairs']+=1;stats['proper_subfield']+=q0<q;stats['dup_dequeues']+=duplicated
   stats['max_checks']=max(stats['max_checks'],checks);stats['max_digits']=max(stats['max_digits'],len(word))
 print('F_'+str(q),dict(stats))
 for k,v in stats.items():
  if k.startswith('max_'):all_stats[k]=max(all_stats[k],v)
  else:all_stats[k]+=v
print('TOTAL',dict(all_stats))
