"""Translate pools to Lean. The output, including each leaf guess, is checked by Lean."""
import json, pathlib,sys
root=pathlib.Path(__file__).resolve().parent
data=json.loads((root/'strategy432.json').read_text())
seen=set()
defs=[]
def tree(h,pairs):
    if h not in data:
        assert len(pairs)<=1
        i,j=pairs[0] if pairs else (0,0)
        return f'(.stop {i} {j})'
    seen.add(h)
    pool=data[h]
    assert len(h)<9 and len(pool)==len(set(pool)) and all(0<=x<441 for x in pool)
    mask=sum(1<<x for x in pool)
    childs=[[],[],[]]
    for i,j in pairs:
        childs[(i in pool)+(9+j in pool)].append((i,j))
    parts=[tree(h+str(d),p) for d,p in enumerate(childs)]
    result=f'(.ask {mask} '+ ' '.join(parts)+')'
    if len(h)%3==0:
        name='node'+h if h else 'winning'
        defs.append(f'def {name} : Tree := {result}')
        return name
    return result
tree('',[(i,j) for i in range(9) for j in range(432)])
assert seen==data.keys()
print('''import Checker
namespace QGT
set_option maxRecDepth 20000
set_option maxHeartbeats 0
''')
print('\n'.join(defs))
print('''
theorem verified432 : check 9 432 9 winning = true := by decide +kernel

theorem identifies432 : Identifies 9 432 9 winning :=
  check_sound verified432

theorem lower432 : ∃ tree, Identifies 9 432 9 tree :=
  ⟨winning, identifies432⟩

#print axioms verified432
#print axioms identifies432
#print axioms lower432
end QGT''')
