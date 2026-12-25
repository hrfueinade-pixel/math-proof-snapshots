"""Independent structural audit of the 420 root, using candidate negative
states as *unverified obligations*, not trusted facts. Validates coverage
and records a small subset of r=7 claims needed for the next replay stage.
"""
from pathlib import Path
import itertools,collections,math,json
import numpy as np
root=Path(__file__).resolve().parent
U7=[0,128,127,121,116,109,104,97,91,87,82]
U8=[0,256,255,248,242,231,225,214,206,198,189]
W=420
raw={(h,x) for h in range(6) for x in range(W+1)
     if all(a==0 or w<=U8[a] for a,w in [(h,x),(h,W-x),(10-h,x),(10-h,W-x)])}
expected={(h,x) for h in (3,4,5) for x in range(W-U8[10-h],U8[10-h]+1)}
assert raw==expected and len(raw)==83
print('ROOT OPENINGS',len(raw),'before complement symmetry')
def canon(B):return tuple(sorted((min(h,w),max(h,w)) for h,w in B if h*w))
def basic(B):
 B=canon(B)
 if any(w>U7[h] for h,w in B):return False
 for i,(h,w) in enumerate(B):
  for c,d in B[:i]:
   if min(w,U7[c])+min(d,U7[h])>U8[h+c]:return False
 widths=sorted([w for h,w in B for _ in range(h)],reverse=True)
 return all(sum(widths[:j])<=sum(math.comb(7,k)*min(j,2**k) for k in range(8)) for j in range(1,len(widths)+1))
claims=set()
b=(root/'claims-final-complete.qcache').read_bytes();assert len(b)%17==0
for i in range(0,len(b),17):
 if b[i]!=7:continue
 k=int.from_bytes(b[i+1:i+17],'little');v=[]
 while k:
  t=k&4095;v.append((t>>8,t&255));k>>=12
 claims.add(canon(v))
groups=collections.defaultdict(list)
for B in sorted(claims):groups[tuple(h for h,w in B)].append(tuple(w for h,w in B))
arr={h:np.array(v,dtype=np.uint16) for h,v in groups.items()}
cache={}
def obligation(B):
 B=canon(B)
 if B in cache:return cache[B]
 if B in claims:cache[B]=B;return B
 for n in range(2,len(B)+1):
  for C in itertools.combinations(B,n):
   h=tuple(a for a,w in C);w=tuple(w for a,w in C)
   if h in arr:
    ix=np.flatnonzero(np.all(arr[h]<=w,axis=1))
    if len(ix):
     q=tuple(zip(h,map(int,arr[h][ix[0]])));cache[B]=q;return q
 # More general componentwise subrectangle embedding for smaller heights.
 for q in claims:
  if len(q)>len(B) or sum(a for a,w in q)>sum(a for a,w in B):continue
  def emb(i,used):
   if i==len(q):return True
   a,w=q[i]
   return any(not (used>>j&1) and a<=c and w<=d and emb(i+1,used|1<<j) for j,(c,d) in enumerate(B))
  if emb(0,0):cache[B]=q;return q
 cache[B]=None;return None
count=collections.Counter();needed=set();missing=[]
for h in (3,4,5):
 for x in range(W-U8[10-h],U8[10-h]+1):
  if h==5 and x<W//2:continue
  H=10-h;J=h;X=x;Y=W-x;rootcounts=collections.Counter()
  for a in range(H//2+1):
   for b in range(max(0,X-U7[H-a]),min(X,U7[H-a])+1):
    for c in range(J+1):
     for d in range(max(0,Y-U7[max(c,J-c)]),min(Y,U7[max(c,J-c)])+1):
      A=[(H-a,X-b),(J-c,Y-d)];B=[(H-a,b),(a,X-b),(J-c,d),(c,Y-d)];C=[(a,b),(c,d)]
      if any(not basic(Q) for Q in (A,B,C)):rootcounts['basic']+=1;continue
      q=next((v for Q in (A,C,B) if (v:=obligation(Q)) is not None),None)
      if q is None:rootcounts['missing']+=1;missing.append([h,x,a,b,c,d,canon(A),canon(B),canon(C)])
      else:rootcounts['obligation']+=1;needed.add(q)
  print(h,x,dict(rootcounts),flush=True);count.update(rootcounts)
print('TOTAL',dict(count),'unique r7 obligations',len(needed),'missing',len(missing),flush=True)
assert not missing
(root/'root-obligations.json').write_text(json.dumps(sorted(needed)))
(root/'root-missing.json').write_text(json.dumps(missing))
