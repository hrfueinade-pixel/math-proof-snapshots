"""Exact i-Mark({2},{2,3}) nimber in polylogarithmic arithmetic work."""
from functools import cache
import argparse

C = 36

def mex(values):
    present = set(values)
    x = 0
    while x in present:
        x += 1
    return x

def naive(n):
    values = [0]
    for p in range(1, n+1):
        children = [values[p-2]] if p >= 2 else []
        children.extend(values[p//d] for d in (2,3) if p%d == 0)
        values.append(mex(children))
    return values

@cache
def suffix(m):
    """Exact values at max(0,m-C) through m."""
    start = max(0, m-C)
    lo = max(0, m-2*C)
    if lo == 0:
        return tuple(naive(m)[start:])
    guesses = [0, 0]
    for x in range(lo+2, m+1):
        children = [guesses[-2]]
        for d in (2,3):
            if x % d == 0:
                child_end = m//d
                child = x//d
                idx = child-max(0,child_end-C)
                assert idx >= 0
                children.append(suffix(child_end)[idx])
        guesses.append(mex(children))
    return tuple(guesses[start-lo:])

def grundy(n):
    if n < 0:
        raise ValueError("The heap size must be nonnegative")
    return suffix(n)[-1]

def check():
    end = 20000
    g = naive(end)
    for n,v in enumerate(g):
        if grundy(n) != v:
            raise AssertionError((n,v,grundy(n)))
    suffix.cache_clear()
    print(f"Exact solver matches direct recurrence for positions 0 through {end}.")

if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("heaps", type=int, nargs="*")
    p.add_argument("--check", action="store_true")
    args = p.parse_args()
    if args.check:
        check()
    for h in args.heaps:
        print(f"{h}: {grundy(h)}")
