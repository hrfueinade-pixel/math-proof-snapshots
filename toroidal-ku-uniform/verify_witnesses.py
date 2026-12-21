"""Check the explicit per-line witness formulas used by Uniform.lean.

Finite diagnostic only. Run with python3 -B -S verify_witnesses.py.
"""
from verify import marks


def check(m):
    k = 3*m
    marked = marks(m)

    def first(x):
        return x, (2*x - int(x < m)) % k

    def second(x):
        return x, (2*x + 1 + int(x < m)) % k

    extra0 = (k-1, 0)
    extra1 = (m, 2*m-1)

    def column_preimage(z):
        if z == 0:
            return extra0
        if z == 2*m-1:
            return extra1
        if z < 2*m:
            return first((z+1)//2) if z % 2 else second((z-2)//2)
        return second(z//2) if z % 2 else first(z//2)

    def reverse_diagonal(i):
        w = (-i) % k
        if w < m-1:
            a = first(w+1)
        elif w == m-1:
            a = extra1
        else:
            a = first(w)
        if w == 0:
            b = second(k-1)
        elif w == 1:
            b = extra0
        elif w <= m+1:
            b = second(w-2)
        else:
            b = second(w-1)
        return a, b

    for i in range(k):
        j, t = divmod(i, 3)
        if t == 0:
            plus = (first(m+j), first(2*m+j))
        elif t == 1:
            plus = (second(m+j), second(2*m+j))
        else:
            plus = (first((j+1)%m), second(j))
        for (a,b),f in (
            ((first(i), second(i)), lambda x,y: x),
            ((column_preimage(i), column_preimage(i+k)), lambda x,y: y),
            (plus, lambda x,y: x+y),
            (reverse_diagonal(i), lambda x,y: x-y),
        ):
            assert a != b and a in marked and b in marked, (m, i, a, b)
            assert f(*a) % k == i and f(*b) % k == i, (m, i, a, b)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    for m in range(2,251):
        check(m)
    print("Distinct, in-range witnesses in every family checked through k=750.")
