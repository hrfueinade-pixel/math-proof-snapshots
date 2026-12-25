"""Generate a concrete Lean tree from the verified labelled strategy.
The Lean proof independently checks the full tree, not this translator.
Adapted from the user's nine-item / 432 strategy checker.
"""
import json,pathlib
root=pathlib.Path(__file__).resolve().parent
rows,cols,budget=10,419,9
data=json.loads((root/'strategy419.json').read_text())
seen=set();defs=[]
def tree(h,pairs):
 if h not in data:
  assert len(pairs)<=1
  i,j=pairs[0] if pairs else (0,0)
  return f'(.stop {i} {j})'
 seen.add(h);pool=data[h]
 assert len(h)<budget and len(pool)==len(set(pool)) and all(0<=x<rows+cols for x in pool)
 mask=sum(1<<x for x in pool);pool=set(pool)
 children=[[],[],[]]
 for i,j in pairs:children[(i in pool)+(rows+j in pool)].append((i,j))
 parts=[tree(h+str(d),v) for d,v in enumerate(children)]
 result=f'(.ask {mask} '+' '.join(parts)+')'
 if len(h)%3==0:
  name='node'+h if h else 'winning'
  defs.append(f'def {name} : Tree := {result}');return name
 return result
tree('',[(i,j) for i in range(rows) for j in range(cols)])
assert seen==data.keys()
print('import Checker\nnamespace QGT\nset_option maxRecDepth 20000\nset_option maxHeartbeats 0')
print('\n'.join(defs))
print('''
theorem verified419 : check 10 419 9 winning = true := by decide +kernel
theorem identifies419 : Identifies 10 419 9 winning :=
  check_sound verified419
theorem lower419 : ∃ tree, Identifies 10 419 9 tree :=
  ⟨winning, identifies419⟩
#print axioms verified419
#print axioms identifies419
#print axioms lower419
end QGT
''')
