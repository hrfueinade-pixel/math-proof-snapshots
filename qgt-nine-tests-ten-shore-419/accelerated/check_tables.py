"""Check completeness and uniqueness of every lookup-table group."""
from collections import defaultdict
U=[[0,1,1,1,1,1,1,1,1,1,1],[0,2,2,2,2,2,2,2,2,2,2],[0,4,3,2,1,0,0,0,0,0,0],[0,8,7,5,4,3,2,2,1,0,0],[0,16,15,12,10,9,7,6,5,5,4],[0,32,31,27,24,22,19,17,15,14,12],[0,64,63,58,54,50,46,42,38,36,33]]
P={}
for l in open('paircaps-dec25.tsv'):
 r,a,c,b,d=map(int,l.split());k=r,a,c,b
 assert k not in P and 3<=r<=6 and 1<=a<10 and 1<=c<=10-a and 1<=b<=U[r][a] and 0<=d<=U[r][c]
 P[k]=d
assert set(P)=={(r,a,c,b) for r in range(3,7)for a in range(1,10)for c in range(1,11-a)for b in range(1,U[r][a]+1)}
T=defaultdict(set)
for l in open('triplecaps-verified-dec25.tsv'):
 r,a,c,e,b,d,g=map(int,l.split());k=r,a,c,e
 assert 4<=r<=6 and 1<=a<=c<=e and a+c+e<=10 and 1<=b<=U[r][a] and 1<=d<=U[r][c] and 0<=g<=U[r][e]
 assert (b,d) not in T[k];T[k].add((b,d))
for (r,a,c,e),S in T.items():
 assert S=={(b,d)for b in range(1,U[r][a]+1)for d in range(1,U[r][c]+1)}
print('PASS',len(P),'pair entries and',sum(map(len,T.values())),'triple entries')
