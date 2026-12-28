import collections
lines=open('missing-11-407.txt').readlines()
Q=collections.defaultdict(dict)
with open('batch-407.in','w')as f:
 for i,l in enumerate(lines):
  s=l.split(':')[1].split()
  print(i,len(s),*(z.replace(',',' ')for z in s),file=f)
lines=open('batch-407.in').readlines()
for i,l in enumerate(lines):
 j,n,*x=map(int,l.split());assert i==j
 h=tuple(x[::2]);y=tuple(x[1::2])
 Q[h][y]=j
use=set();cov={}
for h,d in Q.items():
 small={}
 for y,j in sorted(d.items(),key=lambda t:sum(t[0])):
  for z,k in small.items():
   if all(a<=b for a,b in zip(z,y)):break
  else:small[y]=j;use.add(j);k=j
  cov[h,y]=k
 print(h,len(d),len(small),flush=True)
assert len(use)==15141
with open('min-407.in','w')as f:
 for i in sorted(use):f.write(lines[i])
with open('map-407.in','w')as f:
 for i,l in enumerate(lines):
  j,n,*x=map(int,l.split())
  print(i,cov[tuple(x[::2]),tuple(x[1::2])],file=f)
