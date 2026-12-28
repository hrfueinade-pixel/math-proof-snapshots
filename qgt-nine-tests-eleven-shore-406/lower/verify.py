"""Independent verifier for the 11 by 406 strategy. No solver tables required."""
from collections import Counter
from itertools import product
from pathlib import Path
import json,sys
def require(condition,reason):
    if not condition: raise ValueError(reason)
def unique(pairs):
    d=dict(pairs)
    require(len(d)==len(pairs),'duplicate history in strategy')
    return d
file=Path(sys.argv[1] if len(sys.argv)>1 else 'strategy11x406.json')
tests=json.loads(file.read_text(),object_pairs_hook=unique)
require(type(tests)==dict,'expected a mapping from answer histories to tests')
for p,t in list(tests.items()):
    require(len(p)<9 and all(x in '012' for x in p),('invalid history',p))
    require(type(t)==list and all(type(x)==int and 0<=x<417 for x in t),('invalid test',p))
    require(len(t)==len(set(t)),('duplicate item',p))
    tests[p]=set(t)
used=set()
leaves={}
for i,j in product(range(11),range(11,417)):
    p=''
    while p in tests:
        used.add(p)
        p+=str((i in tests[p])+(j in tests[p]))
    require(len(p)<=9,('excess depth',p))
    require(p not in leaves,('collision',p,leaves.get(p),(i,j)))
    leaves[p]=(i,j)
require(used==tests.keys(),'unreachable tests')
require(len(leaves)==4466,'incomplete coverage')
print('PASS 4466 pairs,',len(used),'tests in tree, maximum depth',max(map(len,leaves)))
print('Leaf depths',dict(sorted(Counter(map(len,leaves)).items())))
if len(sys.argv)>2:
    Path(sys.argv[2]).write_text(json.dumps(leaves,sort_keys=True,separators=(',',':')))
