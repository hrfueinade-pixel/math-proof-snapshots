import sys,json,itertools,collections
from pathlib import Path
path=Path(sys.argv[1]);lines=path.read_text().splitlines();W,J,X=map(int,lines[0].split());H=11-J
moves={}
for l in lines[1:]:
 z=list(map(int,l.split()))
 r,n=z[:2];assert len(z)==2+4*n
 shape=tuple(zip(z[2:2+2*n:2],z[3:2+2*n:2]));cuts=tuple(zip(z[2+2*n::2],z[3+2*n::2]));assert (r,shape) not in moves;moves[(r,shape)]=cuts
R=list(range(11));C=list(range(11,11+W));T={'':R[H:]+C[:X]}
def canon(S):
 S=[(a,b)if len(a)<=len(b)else(b,a)for a,b in S if a and b]
 return sorted(S,key=lambda q:(len(q[0]),len(q[1])),reverse=True)
depths=collections.Counter();witness={}
def visit(p,S,r):
 S=canon(S);size=sum(len(a)*len(b)for a,b in S)
 if size<=1:
  if size==1:
   a,b=S[0];assert len(a)==len(b)==1
   witness[p]=tuple(sorted((a[0],b[0])));depths[len(p)]+=1
  return
 assert r>0,(p,S)
 shape=tuple((len(a),len(b))for a,b in S)
 cuts=moves[(r,shape)];A=[];B=[];C=[];pool=[]
 for (a,b),(x,y)in zip(S,cuts):
  assert 0<=x<=len(a)and 0<=y<=len(b)
  pool+=a[:x]+b[:y]
  A.append((a[x:],b[y:]));B.extend([(a[x:],b[:y]),(a[:x],b[y:])]);C.append((a[:x],b[:y]))
 T[p]=pool
 for k,Q in enumerate([A,B,C]):visit(p+str(k),Q,r-1)
visit('0',[(R[:H],C[X:])],8)
visit('1',[(R[:H],C[:X]),(R[H:],C[X:])],8)
visit('2',[(R[H:],C[:X])],8)
seen=set()
for i,j in itertools.product(R,C):
 p=''
 while p in T:
  pool=set(T[p]);p+=str(int(i in pool)+int(j in pool));assert len(p)<=9
 assert witness[p]==(i,j),(i,j,p)
 assert p not in seen;seen.add(p)
assert len(seen)==11*W
print('PASS',W,len(seen),'pairs',dict(sorted(depths.items())),'labelled tests',len(T))
json.dump(T,open(f'strategy11x{W}.json','w'),separators=(',',':'))
