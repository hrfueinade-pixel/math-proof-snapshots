import sys,json
from collections import defaultdict
w=int(sys.argv[1])
moves={}
with open(sys.argv[2]) as f:
 width,h,x=map(int,next(f).split());assert width==w
 for line in f:
  r,n,*pieces=map(int,line.split())
  assert len(pieces)==4*n
  pairs=list(zip(pieces[::2],pieces[1::2]))
  moves[r,tuple(pairs[:n])]=pairs[n:]
pools={}
F=set(range(h))|set(range(9+w-x,9+w))
def build(p,E):
 if len(E)<=1:return
 if p=='':T=F
 else:
  d=defaultdict(list)
  for a,b in E:d[a].append(b)
  groups=defaultdict(list)
  for a,b in d.items():groups[tuple(sorted(b))].append(a)
  blocks=[]
  for b,a in groups.items():
   a=tuple(sorted(a))
   if len(a)>len(b):a,b=b,a
   blocks.append((len(a),len(b),a,b))
  blocks.sort(reverse=True)
  s=tuple((i,j) for i,j,a,b in blocks)
  T=set()
  for (i,j,a,b),(u,v) in zip(blocks,moves[9-len(p),s]):
   assert 0<=u<=i and 0<=v<=j
   T.update(a[:u]+b[:v])
 pools[p]=sorted(T)
 for k in range(3):build(p+str(k),[(a,b) for a,b in E if (a in T)+(b in T)==k])
build('',[(a,b) for a in range(9) for b in range(9,w+9)])
with open('strategy%d.json'%w,'w') as f:json.dump(pools,f,separators=(',',':'))
