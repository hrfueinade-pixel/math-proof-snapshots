"""Standalone verification. Uses only the labelled test pools and the Python standard library."""
import sys
w=int(sys.argv[1])
import json
from collections import Counter
from pathlib import Path
if not __debug__:raise RuntimeError("Run without -O")
data=json.loads(Path(__file__).with_name('strategy%d.json'%w).read_text())
pools={}
for history,items in data.items():
 assert len(history)<9 and set(history)<=set('012')
 assert all(type(x)==int and 0<=x<9+w for x in items)
 assert len(set(items))==len(items)
 pools[history]=set(items)
answers={}
visited=set()
for row in range(9):
 for col in range(9,9+w):
  h=''
  while h in pools:
   visited.add(h)
   pool=pools[h]
   h+=str(int(row in pool)+int(col in pool))
  assert len(h)<=9 and h not in answers,(row,col,h,answers.get(h))
  answers[h]=(row,col)
assert len(answers)==9*w and visited==set(pools)
print('Verified',len(answers),'distinct terminal histories,',len(pools),'pools')
print('Pairs by test count',sorted(Counter(map(len,answers)).items()))
