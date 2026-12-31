import csv,collections,hashlib
rows=list(csv.DictReader(open('routes.csv')))
a=collections.defaultdict(lambda:[0,0])
for line in open('reference.tsv'):
 k,i,n,b,*w=line.rstrip('\n').split('\t')
 a[int(k)][0]+=int(n)
 a[int(k)][1]+=sum(len(t.split(',')) if t else 0 for t in w)
z={int(r['own'])*1024+int(r['opp']):[int(r['even'])+int(r['odd']),int(r['matched'])] for r in rows}
assert a==z and len(z)==len(rows)==1375
assert all(int(r['own'])//64==int(r['opp'])//64==int(r['c']) for r in rows)
digest=hashlib.sha256(b''.join(sorted(open('primitive-census.txt','rb')))).hexdigest()
assert digest=='e31debd45129318ba54824b7e5cdf06898354ac8bbcc0f295fd62c7f43192dd5'
print('matched all',len(z),'groups by number of records and matches')
print('normalized sorted rows',digest)
print('records',sum(r[0] for r in a.values()),'matches',sum(r[1] for r in a.values()))
with open('branches.csv','w') as f:
 w=csv.writer(f);w.writerow(['branch','groups','records','matches'])
 for c in range(16):
  v=[m for k,m in z.items() if k>>16==c]
  w.writerow([c,len(v),sum(m[0] for m in v),sum(m[1] for m in v)])
print('four largest share',sum(z[k][0] for k in z if k>>16 in (0,4,8,12))/88939100)
