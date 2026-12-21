from math import gcd, lcm

T = (86,89,95,96,110,111,113,114)
protected = [(1,t) for t in (87,89,96,111,114)] + [(3,31),(6,17),(6,19)]
moves = [(1,89,1,88,0),(1,111,3,37,3),(3,38,3,37,0),
         (1,88,1,87,0),(1,114,2,57,2),(2,57,6,19,3),
         (6,19,6,18,0),(1,87,3,29,3),(3,30,3,29,0),
         (3,31,3,30,0),(3,32,3,31,0),(6,18,6,17,0),
         (1,96,2,48,2),(2,48,6,16,3),(6,17,6,16,0)]
families = ((2,3),(2,3,9),(2,3,8,9,11,13,17),(2,3,25,27,35),
            (2,3,17,19,23,29,31),(2,3,11,121))
easy = ((2,),(3,),(5,7),(2,5,7,8),(2,3,4,5),(2,3,6,7))
checks = 0
def legal(n, D):
    return tuple(d for d in D if n%d == 0)
def crt(a, b, L, s):
    return a % L + L*((b-a%L)*pow(L,-1,s)%s) if s > 1 else a%L
for D in families:
    L = lcm(*D)
    M = next(M for M in range(15_000)
             if all(legal(3780*M//f+k,D)==legal(3780*M//f+k,(2,3))
                    for f,k in protected)
             and all(not legal(7560*M+2*k+1,D) for k in T))
    for s in range(1,38):
        if gcd(s,L) != 1: continue
        for r in range(s):
            A = crt(105*M*s, r*pow(72,-1,s) if s>1 else 0, L, s)+2*s*L
            x = lambda f,k: 36*A//f+k*s
            for f,k in protected:
                assert legal(x(f,k),D)==legal(3780*M//f+k,(2,3))
            for f,k,g,j,d in moves:
                assert x(f,k)==d*x(g,j) if d else x(f,k)==x(g,j)+s
            for k in T:
                assert (2*x(1,k)+s)%s==r and not legal(2*x(1,k)+s,D)
            checks += 1
for D in easy:
    L = lcm(*D)
    d,a = next((d,a) for d in D for a in range(L)
               if all(not legal(x,D) for x in (a+1,d*a+1,d*(a+1)+1)))
    for s in range(1,38):
        if gcd(s,L) != 1: continue
        for r in range(s):
            n = crt(s*a,r*pow(d,-1,s) if s>1 else 0,L,s)+2*s*L
            assert not any(legal(x,D) for x in (n+s,d*n+s,d*(n+s)+s))
            assert (d*n+s)%s==(d*(n+s)+s)%s==r
            checks += 1
print(f"Replayed protected moves and reset residues on {checks} class/stride/divisor-set inputs.")
