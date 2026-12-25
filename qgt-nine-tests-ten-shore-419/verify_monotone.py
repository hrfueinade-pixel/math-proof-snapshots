"""Independent check of the complete cached-claim reduction.
Every discarded state must have a strictly smaller contained claim at the
same test budget, under deletion of one entire rectangle, row or column.
Induction on nonnegative pair count then reduces all claims to the minima.
The script does not assert the minima false; that is the separate replay.
"""
from collections import defaultdict
from pathlib import Path
import sys
claims=Path(sys.argv[1] if len(sys.argv)>1 else 'claims-final-complete.qcache')
minimal=Path(sys.argv[2] if len(sys.argv)>2 else 'minimal-complete.qcache')
def load(path):
 d=defaultdict(set);b=path.read_bytes();assert len(b)%17==0
 for i in range(0,len(b),17):
  r=b[i];k=int.from_bytes(b[i+1:i+17],'little');assert 4<=r<=7 and k
  assert k not in d[r];d[r].add(k)
 return d
def decode(k):
 v=[]
 while k:v.append(k&4095);k>>=12
 assert v==sorted(v) and len(v)<=10 and all(1<=z>>8<=z&255 for z in v) and sum(z>>8 for z in v)<=10
 return v
def enc(v):
 k=0
 for z in sorted(v,reverse=True):k=(k<<12)|z
 return k
C=load(claims);M=load(minimal)
for r in sorted(C):
 assert M[r]<=C[r]
 for k in C[r]:
  v=decode(k)
  if k in M[r]:continue
  match=False
  for i,z in enumerate(v):
   a,w=z>>8,z&255;rest=v[:i]+v[i+1:]
   for x,y in [(0,0),(a-1,w),(a,w-1)]:
    t=rest+([256*min(x,y)+max(x,y)] if x*y else [])
    if t and enc(t) in C[r]:
     assert sum((z>>8)*(z&255) for z in t)<sum((z>>8)*(z&255) for z in v)
     match=True;break
   if match:break
  assert match,(r,k)
 print('PASS',r,len(C[r]),len(M[r]),flush=True)
