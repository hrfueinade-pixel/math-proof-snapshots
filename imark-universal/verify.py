"""Replay a fixed outcome contradiction and its arithmetic avoidance, no search."""

from math import gcd, prod

BASE = 3780
TARGETS = (86, 89, 95, 96, 110, 111, 113, 114)
# Status P=True, N=False; point (d,k) represents BASE*M/d+k.
# A cause None means all children N. A P cause is adjacent and forces N.
# An N cause is a parent whose other children are already N.
STEPS = (
    ((1,88), True, (1,89)),
    ((3,37), True, (1,111)),
    ((3,38), False, (3,37)),
    ((1,87), False, (1,88)),
    ((2,57), True, (1,114)),
    ((6,19), False, (2,57)),
    ((6,18), True, (6,19)),
    ((3,29), True, (1,87)),
    ((3,30), False, (3,29)),
    ((3,31), True, None),
    ((3,32), False, (3,31)),
    ((6,17), False, (6,18)),
    ((2,48), True, (1,96)),
    ((6,16), False, (2,48)),
    ((6,17), True, None),
)

def moves(pos):
    d,k=pos
    assert k > 0 and BASE % (6*d) == 0
    return {(d,k-1)} | {(d*q,k//q) for q in (2,3) if k%q==0}

def replay():
    known = {(1,t):False for t in TARGETS}
    protected = set()
    for i, (p,v,cause) in enumerate(STEPS):
        if cause is None:
            assert v and all(known.get(child) is False for child in moves(p))
            protected.add((BASE//p[0],p[1]))
        elif known[cause]:
            assert not v and (p in moves(cause) or cause in moves(p))
        else:
            assert v and p in moves(cause)
            assert all(known.get(child) is False for child in moves(cause)-{p})
            protected.add((BASE//cause[0],cause[1]))
        if p in known:
            assert v != known[p] and i == len(STEPS)-1
            break
        known[p] = v
    else:
        raise AssertionError("Missing final contradiction")
    assert all(gcd(2*t+1,6)==1 for t in TARGETS)
    protected |= {(2*BASE, 2*t+1) for t in TARGETS}
    assert len(protected)==16
    for c,k in protected:
        assert (c % 2 == 0 and k % 2 == 1) or (c % 4 == 0 and (c+k) % 8 != 0)
        for q in (5,7,9):
            assert c%q==0 and k%q
        assert k%11 and (c*2+k)%13
    # For p>=17 each form excludes at most one M modulo p:
    # all c divide 2*BASE, which has no prime factor p>=17.
    assert all((2*BASE)%c==0 for c,k in protected)
    assert prod((2**3,3**3,5,7))==2*BASE
    print("All 15 inferences and 16 protected forms verified.")
    print(sorted(protected))

if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    replay()
