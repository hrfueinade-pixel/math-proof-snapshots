from pathlib import Path
from fractions import Fraction
from math import comb
from random import Random
import ast
base=Path(".")
def q(j):
 u,v=comb(j,2),comb(j,3)
 return ((6+16*j-32*u+128*v)%256,(8+36*j-96*u)%256,(3+6*j-8*u+32*v)%64)
def key(j):return q(j)[0]//2,(j+4*comb(j,2))%8
def ch(x,k):
 v=Fraction(1)
 for j in range(k):v=v*(x-j)/(j+1)
 return v
def projection(s,j):
 z=2*j+s%2+Fraction(1 if s>=2 else -1,2)
 t=[-2048*ch(z,i) for i in range(8)]
 assert all(x.denominator==1 for x in t)
 t=list(map(int,t))
 d=[sum(t[k]*comb(k,i)*(-1)**(k-i) for k in range(i,8))for i in range(0,8,2)]
 # additive integer lifts of J before taking remainder
 def weight(i):
  U,V=comb(i,2),comb(i,3)
  return 6+16*i-32*U+128*V,8+36*i-96*U,3+6*i-8*U+32*V
 f=[sum(x*weight(i)[k] for i,x in enumerate(d))%(2048*m)for k,m in enumerate((256,256,64))]
 return [x%2048 for x in t[1:]],f
def cpp(x):return str(x).replace('[','{').replace(']','}').replace('(','{').replace(')','}')
def table(tag,x):Path(tag+'.inc').write_text(cpp(x))
Q=ast.literal_eval(next(l for l in (base/'ReferencePruning.lean').read_text().splitlines() if l.startswith('def Q :')).split(':=')[1])
assert all(q(j)==tuple(Q[j][2:]) and key(j)==key(j+8) for j in range(17))
for j in range(17):
 for s in range(4):
  a,b=projection(s,j)
# verify all shifted generators (x-1)^8 x^j, 0<=j<=58
for j in range(59):
 d=[0]*67
 for k in range(9): d[j+k]=(-1)**k*comb(8,k)
 H=[]
 for r in range(4):
  x=d[r::4];m=[sum(a*comb(i,k) for i,a in enumerate(x)) for k in range(4)]
  S,T,U,V=m
  raw=[3*S+8*T-16*U+64*V,4*S+18*T-48*U,3*S+6*T-8*U+32*V]
  assert raw[0]%8==raw[1]%8==raw[2]%16==0
  a,b,e=raw[0]//8%16,raw[1]//8%16,raw[2]//16%4
  assert (T+4*U)%8==4*a%8
  H.append((a,b,e))
 for p in range(2):
  a,b,e=H[p+2]
  assert H[p]==(a,(a+b+4*e)%16,(b+e)%4)
  assert H[p][0]==int(j%2==p)
print('All 59 generators, periodicity and 17 old label rows agree.')
table('labs',[list(q(i)) for i in range(17)])
table('residue',[list(key(i)) for i in range(17)])
for k,tag in enumerate(('labels','forecast')):
 Path(tag+'.inc').write_text(cpp([[projection(s,j)[k]for j in range(17)]for s in range(4)])[1:-1])
rng=Random(63)
w=[rng.getrandbits(64)for _ in range(8)]
Path('hashweights.inc').write_text('{'+','.join(str(sum(a*comb(j,k)for k,a in enumerate(w))%2**64)+'ULL'for j in range(67))+'}')
