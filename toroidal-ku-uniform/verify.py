"""Finite checks of the uniform construction. Run with python3 -B -S verify.py."""
from collections import Counter


def marks(m):
    if m == 1:
        return {(x, y) for x in range(3) for y in range(3) if (x, y) != (0, 0)}
    k = 3*m
    points = {(x, (2*x + t) % k)
              for x in range(k)
              for t in ((-1, 2) if x < m else (0, 1))}
    return points | {(k-1, 0), (m, 2*m-1)}


def check(m):
    k = 3*m
    points = marks(m)
    assert len(points) == 2*k + 2
    assert all(0 <= x < k and 0 <= y < k for x, y in points)
    for a, b in [(1, 0), (0, 1), (1, 1), (-1, 1)]:
        count = Counter((a*x+b*y) % k for x, y in points)
        assert all(count[i] >= 2 for i in range(k))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    for m in range(1, 251):
        check(m)
    print("All multiples of three from 3 through 750 passed.")
