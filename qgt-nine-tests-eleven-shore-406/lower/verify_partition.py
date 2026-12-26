"""Independent recursive partition of the labelled candidate pairs."""
import json
from collections import Counter
from pathlib import Path

def unique(pairs):
    d = dict(pairs)
    assert len(d) == len(pairs)
    return d

for folder in (Path(__file__).parent, Path(__file__).parent / "alternative"):
    strategy = json.loads((folder / "strategy11x406.json").read_text(), object_pairs_hook=unique)
    decoder = json.loads((folder / "decode.json").read_text(), object_pairs_hook=unique)
    seen = set()
    def check(history, pairs):
        if history not in strategy:
            assert len(pairs) == 1 and decoder[history] == list(pairs[0])
            assert len(history) <= 9
            return Counter({len(history): 1})
        pool = strategy[history]
        assert len(history) < 9 and all(type(i) is int and 0 <= i <= 416 for i in pool)
        assert len(pool) == len(set(pool))
        seen.add(history)
        selected = set(pool)
        buckets = [[], [], []]
        for i, j in pairs:
            buckets[int(i in selected) + int(j in selected)].append((i, j))
        counts = Counter()
        for answer, bucket in enumerate(buckets):
            if bucket:
                counts.update(check(history + str(answer), bucket))
        return counts
    depths = check("", [(i, j) for i in range(11) for j in range(11, 417)])
    assert sum(depths.values()) == len(decoder) == 4466 and seen == strategy.keys()
    print(folder.name, "PASS", sum(depths.values()), "pairs; depths:", dict(sorted(depths.items())))
