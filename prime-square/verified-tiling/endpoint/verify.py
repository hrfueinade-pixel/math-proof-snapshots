"""Exact verifier of two infinite polynomial-weight certificates; standard library only."""
import json
from pathlib import Path
from collections import Counter
from fractions import Fraction
from itertools import product

# (d,k,m0), triangular symmetric entries (constant, slope in t=m-m0).
CERTS=[
 (2,3,4,[(256,2055),(2304,906),(1408,1672),(-2112,-44),(256,44),(-6080,-5399),(256,1289),(8768,5782),(-4032,-5782),(10688,7977),(1984,5782),(-10624,-5782),(-16192,44),(4672,-44),(6848,44)],(448,3432,0,0)),
 (3,5,6,[(-96,9),(912,617),(-174,71),(-408,-283),(1068,1002),(-1086,168),(-18,-168),(-2430,-2004),(678,524),(990,555),(-2430,-2004),(1878,-586),(600,586),(138,-2),(-642,-345),(1380,1002),(-774,418),(-642,-418),(-720,-210),(990,555),(-462,418),(-330,-418),(-1728,-1307),(318,-586),(600,586),(6,-168),(162,168),(-330,-168)],(78,0,0,0))]
def multiply(a,b):
 out=[0,0,0,0]
 for i,x in enumerate(a):
  for j,y in enumerate(b):
   assert i+j<4 or x*y==0
   if i+j<4:out[i+j]+=x*y
 return out
def add(a,b):return [x+y for x,y in zip(a,b)]
def verify(d,k,m0,vals,wanted):
 K=k+2
 keys=[(a,b) for a in range(K) for b in range(a,K)]
 assert len(keys)==len(vals)
 W=dict(zip(keys,vals))
 def w(a,b):return W[tuple(sorted((a,b)))]
 # Board coordinate counts, affine in t=m-m0 >= 0.
 C=[(2,0)]*k+[(m0+1-2*((k+1)//2),1),(m0-2*(k//2),1)]
 assert all(a>0 and b>=0 for a,b in C)
 typ=lambda i:i if i<k else k+i%2
 adj=[(i,i+1) for i in range(k-1)]+[(k-1,typ(k)),(k,k+1)]
 adj=adj+[(b,a) for a,b in adj]
 B=[0]*4
 for a,b in product(range(K),repeat=2):
  B=add(B,multiply(multiply(C[a],C[b]),w(a,b)))
 assert tuple(B)==tuple(wanted),(B,wanted)
 assert B[0]>0 and all(x>=0 for x in B)
 count=0;strict=0
 for dx in range(d+1):
  M=[list(c) for c in C]
  for i in range(dx):M[typ(i)][0]-=1
  for i in range(d-dx):M[typ(i)][0]-=1
  N=Counter(typ(i) for i in range(dx,dx+d))
  assert all(c[0]>=0 for c in M)
  for a,b in adj:
   S=[0]*4
   for i in range(K):
    S=add(S,multiply(M[i],w(i,a)))
    S=add(S,multiply((N[i],),w(i,b)))
   assert all(x<=0 for x in S),(d,dx,a,b,S)
   if any(S):strict+=1
   count+=1
 # Independent direct cell enumeration at representative sizes checks the geometry encoding.
 samples=0
 for m in [m0,m0+1,m0+2,m0+5,m0+12,m0+25]:
  n=2*m+1;t=m-m0
  def category(x):return typ(min(x,n-1-x))
  def cell(x,y):
   a,b=w(category(x),category(y));return a+b*t
  assert sum(cell(x,y) for x in range(n) for y in range(n))==sum(c*t**i for i,c in enumerate(B))
  for dx,y,sign in product(range(d+1),range(n),(-1,1)):
   if not 0<=y+sign<n:continue
   S=sum(cell(x,y) for x in range(dx,dx+n-d))+sum(cell(x,y+sign) for x in range(dx,dx+d))
   assert S<=0,(d,n,dx,y,sign,S)
   samples+=1
 print(f'd={d}, odd n>={2*m0+1}: {count} symbolic placement types ({strict} nonzero), board sum coefficients {B}; {samples} direct placements checked')

def orbit(n,P):
 return {tuple(sorted(((n-1-x if a else x),(n-1-y if b else y)) for x,y in ((v,u) if k else (u,v) for u,v in P))) for k,a,b in product(range(2),repeat=3)}
def verify_fractional():
 cases=json.loads((Path(__file__).parent/'fractional-examples.json').read_text())
 for case in cases:
  n,d=case['n'],case['d'];cov=Counter()
  S=[(i,0) for i in range(n-d)]+[(i,1) for i in range(d)]
  def norm(p):
   a=min(x for x,y in p);b=min(y for x,y in p)
   return tuple(sorted((x-a,y-b) for x,y in p))
  shapes={norm(p) for p in orbit(n,S)}
  seen=set()
  for wt,coords in case['orbits']:
   wt=Fraction(wt);p=tuple(map(tuple,coords))
   assert wt>0 and len(set(p))==n and norm(p) in shapes
   o=orbit(n,p);assert not seen.intersection(o);seen.update(o)
   for q in o:
    for xy in q:
     assert all(0<=v<n for v in xy)
     cov[xy]+=wt
  assert len(cov)==n*n and all(v==1 for v in cov.values())
  print(f'n={n}, d={d}: exact positive fractional cover using {len(seen)} distinct placements')

if __name__=='__main__':
 for c in CERTS:verify(*c)
 verify_fractional()
