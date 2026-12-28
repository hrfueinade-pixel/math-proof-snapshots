def read(name):
 out={}
 for line in open(name):
  i,k,*z=map(int,line.split())
  assert len(z)==k*2 and i not in out
  out[i]=tuple(zip(z[::2],z[1::2]))
 return out
full=read('batch-407.in');small=read('min-407.in')
assert all(full[i]==v for i,v in small.items())
assert len(full)==25907 and len(small)==15141
keys={}
for l in open('map-407.in'):
 i,j=map(int,l.split());assert i not in keys and len(full[i])==len(small[j])
 assert all(h==H and w>=W for (h,w),(H,W) in zip(full[i],small[j]))
 keys[i]=j
assert set(keys)==set(full) and set(keys.values())==set(small)
done=set()
for j in range(5):
 ids=[]
 for l in open(f'min407.{j}.out'):
  i,v,*p=map(int,l.split())
  assert len(p)==6 and i in small and v==0 and i not in done
  done.add(i);ids.append(i)
 assert ids==[i for k,i in enumerate(small) if k*5//len(small)==j]
assert done==set(small)
with open('all407.log','w')as out:
 for i,j in keys.items():print(i,0,j,file=out)
print('PASS representatives',len(done),'mixed children',len(keys))
