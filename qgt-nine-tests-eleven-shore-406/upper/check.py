import itertools,collections,math,sys
from pathlib import Path
W=int(sys.argv[1]);N=11
U7=[0,128,127,121,116,109,104,97,91,87,82,77]
U8=[0,256,255,248,242,231,225,214,206,198,189,182]
P=[sum(math.comb(7,k)*min(j,2**k) for k in range(8)) for j in range(12)]
def canon(B):return tuple(sorted((min(h,w),max(h,w))for h,w in B if h*w))
def basic(s):
 if any(w>U7[h] for h,w in s):return False
 for i,(h,w)in enumerate(s):
  for c,d in s[:i]:
   if min(w,U7[c])+min(d,U7[h])>U8[h+c]:return False
 widths=sorted([w for h,w in s for _ in range(h)],reverse=True)
 t=0
 for j,w in enumerate(widths,1):
  t+=w
  if t>P[j]:return False
 return True
claims=set()
b=Path('claims419.qcache').read_bytes();assert len(b)%17==0
for i in range(0,len(b),17):
 if b[i]!=7:continue
 k=int.from_bytes(b[i+1:i+17],'little');q=[]
 while k:
  z=k&4095;q.append((z>>8,z&255));k>>=12
 claims.add(canon(q))
assert len(claims)==17454
def load(fn):
 d={}
 for l in open(fn):
  k,q=l.strip().split(' : ');k=tuple(map(int,k.split()));q=canon([tuple(map(int,x.split(',')))for x in q.split()])
  assert k not in d;d[k]=q
 return d
cert=load(f'witness-11-{W}.txt');miss=load(f'missing-11-{W}.txt')
assert not set(cert)&set(miss)
assert all(q in claims for q in cert.values())
def emb(q,s):
 def f(i,used):
  if i==len(q):return True
  a,b=q[i]
  return any(not (used>>j&1)and a<=c and b<=d and f(i+1,used|1<<j)for j,(c,d)in enumerate(s))
 return f(0,0)
found=collections.Counter()
raw=[(h,x)for h in range(6)for x in range(W+1)if all(not a or w<=U8[a]for a,w in [(h,x),(h,W-x),(N-h,x),(N-h,W-x)])]
assert all(h in (3,4,5)for h,x in raw)
seen=set()
for h,x in raw:
 H=N-h;y=W-x
 for a in range(H//2+1):
  for b in range(max(0,x-U7[H-a]),min(x,U7[H-a])+1):
   for c in range(h+1):
    for d in range(max(0,y-U7[max(c,h-c)]),min(y,U7[max(c,h-c)])+1):
     A=canon([(H-a,x-b),(h-c,y-d)]);B=canon([(H-a,b),(a,x-b),(h-c,d),(c,y-d)]);C=canon([(a,b),(c,d)]);k=(h,x,a,b,c,d)
     if not all(basic(S)for S in [A,B,C]):
      assert k not in cert and k not in miss
      found['basic']+=1;continue
     if k in cert:
      assert any(emb(cert[k],S)for S in [A,B,C]),(k,cert[k]);found['inherited']+=1
     else:
      assert k in miss and miss[k]==B,(k,B);found['residual']+=1
     seen.add(k)
assert seen==set(cert)|set(miss)

ids={}
for l in open(f'all{W}.log'):
 i,v,*_=map(int,l.split());assert i not in ids and v==0;ids[i]=v
assert set(ids)==set(range(len(miss)))
unknown=set()
lines=Path(f'batch-{W}.in').read_text().splitlines()
assert len(lines)==len(miss)
for i,(l,q)in enumerate(zip(lines,miss.values())):
 j,k,*z=map(int,l.split());assert j==i and k==len(q) and canon(list(zip(z[::2],z[1::2])))==q
print('PASS root openings',len(raw),dict(found),'unresolved residuals',len(unknown))

assert len(raw)==72 and found==dict(basic=772517,inherited=6278,residual=25907)
print('PASS excluded',W)
