from pathlib import Path
import sys
r,jobs=map(int,sys.argv[1:3])
b=Path('minimal-complete.qcache').read_bytes();count=sum(b[i]==r for i in range(0,len(b),17))
seen=set()
for i in range(jobs):
 p=Path(f'replay/r{r}-{i}.results')
 for l in p.read_text().splitlines():
  k,ok=map(int,l.split());assert ok==0 and 0<=k<count and k%jobs==i and k not in seen
  seen.add(k)
assert seen==set(range(count))
print('COMPLETE level',r,count,'proved minima')
