"""Independent integer check of both exhibited length-67 binary 8-deck collisions.

This checks existence only, NOT the exhaustive classification.
"""
from collections import Counter
from itertools import product

U = "1001110110010111010011101010011101011100101011100101110100110111001"
V = "0111010100111011010011011100101011101010011101100101101110010101110"


def complement(w):
    return w.translate(str.maketrans("01", "10"))


def eight_deck(w):
    counts = [Counter() for _ in range(9)]
    counts[0][""] = 1
    for b in w:
        for k in range(8, 0, -1):
            for p, n in counts[k - 1].items():
                counts[k][p + b] += n
    return tuple(counts[8]["".join(p)] for p in product("01", repeat=8))


def main():
    from math import comb
    words = (U, V, complement(U), complement(V))
    assert all(len(w) == 67 and set(w) <= {"0", "1"} for w in words)
    assert len(set(words)) == 4
    decks = [eight_deck(w) for w in words]
    assert all(sum(d) == comb(67, 8) for d in decks)
    assert decks[0] == decks[1] and decks[2] == decks[3]
    assert decks[0] != decks[2]
    print("PASS: both displayed collision pairs, all 256 deck counts per word.")
    print("Scope: existence only; uniqueness requires the full formal proof.")


if __name__ == "__main__":
    main()
