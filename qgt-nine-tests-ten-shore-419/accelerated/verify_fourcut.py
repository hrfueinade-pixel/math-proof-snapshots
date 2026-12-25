import ast,json,collections
U=[[0,1,0,0,0,0,0,0,0,0,0],[0,2,1,0,0,0,0,0,0,0,0],[0,4,3,2,1,0,0,0,0,0,0],[0,8,7,5,4,3,2,2,1,0,0],[0,16,15,12,10,9,7,6,5,5,4],[0,32,31,27,24,22,19,17,15,14,12],[0,64,63,58,54,50,46,42,38,36,33],[0,128,127,121,116,109,104,97,91,87,82],[0,256,255,248,242,231,225,214,206,198,189]]
def canon(B):return tuple(sorted((min(a,b),max(a,b)) for a,b in B if a*b))
S=collections.defaultdict(set)
for w in [414,416,417,418]:
 T={h:set(t) for h,t in json.load(open(f'strategy{w}.json')).items()}; paths=collections.defaultdict(list)
 for a in range(10):
  for b in range(10,10+w):
   h='';paths[h].append((a,b))
   while h in T:
    h+=str((a in T[h])+(b in T[h]));assert len(h)<=9;paths[h].append((a,b))
 for h,E in paths.items():
  if h not in T:assert len(E)==1
  d=collections.defaultdict(set)
  for a,b in E:d[a].add(b)
  G=collections.Counter(tuple(sorted(b)) for b in d.values());used=set()
  for cs in G:assert not used.intersection(cs);used.update(cs)
  if len(G)==2:S[9-len(h)].add(canon([(cnt,len(cs)) for cs,cnt in G.items()]))
C=json.load(open('fourcut_cert.json'));D=json.load(open('fourcut_bad.json'));seen=set()
for key,e in C.items():
 r,B=ast.literal_eval(key);p=e['state'];assert canon(p)==B;assert len(p)==4
 (a,x),(b,y),(c,z),(d,w)=p;m=a+b+c+d;n=x+y+z+w
 assert e['m']==m and e['n']==n==U[r+2][m]+1
 assert x+y<=U[r+1][c+d] and z+w<=U[r+1][a+b]
 A=e['other0'];C2=e['other2'];assert canon(A) in S[r] and canon(C2) in S[r]
 assert A[0][0]==a and A[1][0]==c and y<=A[0][1] and w<=A[1][1]
 assert C2[0][0]==b and C2[1][0]==d and x<=C2[0][1] and z<=C2[1][1]
 seen.add((r,B))
assert seen=={(int(r),tuple(map(tuple,B))) for r,P in D.items() for B in P}
print('PASS',len(seen),'independently checked forbidden quadruples')
