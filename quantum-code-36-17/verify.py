#!/usr/bin/env python3
"""Exact, dependency-free certificate check for binary [[36,17,6]]."""
from itertools import combinations, product
from pathlib import Path

N, K = 36, 17
MASK = (1 << N) - 1
PAULI = {"I": (0, 0), "X": (1, 0), "Y": (1, 1), "Z": (0, 1)}

def require(condition, reason):
    if not condition:
        raise ValueError(reason)

def encode(s):
    require(len(s) == N and set(s) <= PAULI.keys(), "bad Pauli string")
    return sum((PAULI[c][0] << i) | (PAULI[c][1] << (N + i))
               for i, c in enumerate(s))

def symp(a, b):
    return ((((a >> N) & b) ^ ((b >> N) & a)) & MASK).bit_count() & 1

def reduce_word(v, pivots):
    for p in sorted(pivots, reverse=True):
        if v >> p & 1:
            v ^= pivots[p]
    return v

def weight(v):
    return ((v & MASK) | (v >> N)).bit_count()

def main():
    lines = Path(__file__).with_name("stabilizers.txt").read_text().splitlines()
    require(len(lines) == N-K, "wrong number of checks")
    gens = [encode(line) for line in lines]
    pivots = {}
    for g in gens:
        v = reduce_word(g, pivots)
        require(v != 0, "dependent generators")
        pivots[v.bit_length()-1] = v
    require(all(not symp(a,b) for a,b in combinations(gens,2)),
            "anticommuting generators")

    def syndrome(v):
        return sum(symp(v,g) << j for j,g in enumerate(gens))

    single = [[syndrome(1 << i), syndrome(1 << (N+i)),
               syndrome((1 << i) | (1 << (N+i)))] for i in range(N)]
    # Exactly one representative per error on zero, one or two distinct sites.
    seen = {0}
    for w in (1,2):
        for sites in combinations(range(N),w):
            for labels in product(range(3), repeat=w):
                s = 0
                for i,l in zip(sites,labels):
                    s ^= single[i][l]
                require(s not in seen, "collision between weight <=2 errors")
                seen.add(s)
    require(len(seen) == 5779, "wrong low-weight enumeration size")
    # Every weight-five error splits into a triple and a pair. Weight four
    # is already covered by the previous step; weight three by zero vs triple.
    triples = 0
    for i,j,k in combinations(range(N),3):
        for a,b,c in product(range(3), repeat=3):
            require((single[i][a] ^ single[j][b] ^ single[k][c]) not in seen,
                    "zero syndrome from an error of weight <=5")
            triples += 1
    require(triples == 192780, "wrong triple enumeration size")
    # Upper bound: explicit logical operator not in the stabilizer.
    logical = encode(Path(__file__).with_name("logical-weight6.txt").read_text().strip())
    require(weight(logical)==6 and syndrome(logical)==0
            and reduce_word(logical,pivots)!=0, "invalid weight-six logical operator")
    print(f"PASS: {len(pivots)} independent commuting stabilizers; "
          f"{len(seen)} distinct low-weight syndromes; {triples} triple tests; "
          "distance exactly 6 (pure), [[36,17,6]].")

if __name__ == "__main__":
    main()
