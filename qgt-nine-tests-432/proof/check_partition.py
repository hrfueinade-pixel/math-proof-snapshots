import sys,json
from pathlib import Path
from collections import Counter
w=int(sys.argv[1])
d=json.loads(Path(__file__).with_name(f'strategy{w}.json').read_text())
hist=Counter()
def check(h,E):
 if h not in d:
  if len(E)>1:raise ValueError((h,E[:2]))
  hist[len(h)]+=len(E)
  return
 if len(h)>=9:raise ValueError(h)
 pool=d.pop(h)
 if len(set(pool))!=len(pool) or not set(pool)<=set(range(w+9)):raise ValueError(pool)
 mask=sum(1<<i for i in pool)
 ch=[[],[],[]]
 for e in E:ch[(mask&e).bit_count()].append(e)
 for i,c in enumerate(ch):check(h+str(i),c)
check('',[(1<<a)|(1<<b) for a in range(9) for b in range(9,w+9)])
if d or sum(hist.values())!=9*w:raise ValueError('coverage')
print(w,sum(hist.values()),dict(hist))
