from math import comb
rows=[tuple(map(int,l.split())) for l in open('primitive-census.txt')]
assert len(rows)==len(set(rows))==13155
u='1001110110010111010011101010011101011100101011100101110100110111001'
v='0111010100111011010011011100101011101010011101100101101110010101110'
d=[int(a)-int(b) for a,b in zip(u,v)]
key=tuple(sum((0 if x==0 else 1 if x==1 else 2)*3**j for j,x in enumerate(d[r::4])) for r in [0,2,1,3])
assert key in set(rows)
for row in rows:
 d=[0]*67
 for r,c in zip([0,2,1,3],row):
  for pos in range(r,67,4):
   d[pos]=(0,1,-1)[c%3];c//=3
  assert c==0
 assert d[0]==1 and all(sum(d[i]*comb(i,k) for i in range(k,67))==0 for k in range(8))
print('all 13155 distinct normalized masks independently validated; known collision present')
