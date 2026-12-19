"""Exact verification of the three integer spectral certificates."""
import argparse
from pathlib import Path
EXPECT = {14:(108,3000004,1000008),15:(1400,10000000003,3333333349),16:(1954,9999999998,3333333360)}
def check(n,direct=False):
    N=1<<n
    w={}
    for token in Path(__file__).with_name(f'weights{n}.txt').read_text().split():
        d,m=map(int,token.split(':'))
        assert 0<d<N and m>0 and d not in w
        for a in range(1,n+1):
            for b in range(a,n-a+1):
                assert d & ((1<<(a-1))|(1<<(b-1))|(1<<(a+b-1)))
        w[d]=m
    t=[w.get(i,0) for i in range(N)]
    h=1
    while h<N:
        for j in range(0,N,2*h):
            for i in range(j,j+h):
                a,b=t[i],t[i+h]
                t[i],t[i+h]=a+b,a-b
        h*=2
    if direct:
        p=[1-2*(i.bit_count()&1) for i in range(N)]
        assert t==[sum(p[s&d]*v for d,v in w.items()) for s in range(N)]
    W=sum(w.values());K=-min(t)
    assert t[0]==W and (len(w),W,K)==EXPECT[n]
    assert N*K < (N//4+1)*(W+K)
    assert N*K//(W+K)==N//4
    print(f'n={n}: {len(w)} shifts W={W} K={K} bound={N//4} PASS')
if __name__=='__main__':
    if not __debug__: raise RuntimeError('Do not disable assertions')
    p=argparse.ArgumentParser();p.add_argument('--direct',action='store_true');p.add_argument('n',type=int,nargs='*',default=[14,15,16])
    a=p.parse_args()
    for n in a.n: check(n,a.direct)
