"""Independent explicit replay of all positive capacities used in crossing arguments."""
import sys
from pathlib import Path
from collections import defaultdict
if not __debug__:raise RuntimeError('Use Python without -O')
moves={}
for line in Path(sys.argv[1] if len(sys.argv)>1 else 'table.moves').read_text().splitlines():
 r,n,*z=map(int,line.split())
 assert len(z)==4*n
 pairs=list(zip(z[::2],z[1::2]))
 moves[r,tuple(pairs[:n])]=pairs[n:]
def replay(E,r):
 if len(E)<=1:return len(E)
 assert r>0
 byrow=defaultdict(set)
 for a,b in E:byrow[a].add(b)
 groups=defaultdict(list)
 for a,bs in byrow.items():groups[tuple(sorted(bs))].append(a)
 blocks=[]
 for b,rows in groups.items():
  a=tuple(sorted(rows))
  if len(a)>len(b):a,b=b,a
  blocks.append((len(a),len(b),a,b))
 blocks.sort(reverse=True)
 T=set()
 for (i,j,a,b),(u,v) in zip(blocks,moves[r,tuple(p[:2] for p in blocks)]):
  assert 0<=u<=i and 0<=v<=j
  T.update(a[:u]+b[:v])
 ch=[[],[],[]]
 for a,b in E:ch[(a in T)+(b in T)].append((a,b))
 return sum(replay(c,r-1) for c in ch)
total=0
for r,ws in enumerate([[3],[7,5,4],[15,12,10,9,7],[31,27,24,22,19,17,15,14],[63,58,54,50,46,42,38,36],[127,121,116,109,104,97,91,87]],2):
 for h,w in enumerate(ws,2):
  assert replay([(a,b) for a in range(h) for b in range(h,h+w)],r)==h*w
  total+=h*w
print('Verified all 33 nontrivial rectangle witnesses through seven tests:',total,'pairs')
