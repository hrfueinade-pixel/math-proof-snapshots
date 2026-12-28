# Binary 8-deck collisions at length 67

**Draft snapshot — complete mathematical theorem checked locally in Lean; full public replay bundle pending.**

For a binary word `w` of length 67 and a word `p` of length eight, let `D_w(p)` count increasing sequences of eight positions of `w` spelling `p` (gaps are allowed). Let `c(w)` be bitwise complement. Define

```
u = 1001110110010111010011101010011101011100101011100101110100110111001
v = 0111010100111011010011011100101011101010011101100101101110010101110
```

**Theorem.** If `x` and `y` are distinct length-67 binary words with equal 8-decks, then the unordered pair is either `{u,v}` or `{c(u),c(v)}`. Both pairs are indeed collisions.

The [original Left to Solve problem P-0063](https://lefttosolve.com/p/are-there-exactly-two-binary-8-deck-collisions-at-length-67-p-0063) cites [prior computational work by the proposer](https://github.com/mrt150683-lgtm/math/tree/main/binary-word-reconstruction). The two examples were known before this project. Our contribution is the exhaustive, locally kernel-checked classification; we make no claim of priority, independent discovery of the examples, or peer review.

## Proof architecture and verification status

The completed local development proceeds by an exact reduction to primitive signed difference masks, an exhaustive factored census, a global bound on possible matching masks, and a completion/exclusion argument:

1. Prove coverage of the relevant source catalogue using validated distinct factor classes and exact weighted cardinalities. The checked catalogue covers 619,967 rectangles and 88,939,100 shared records over 1,375 parent groups.
2. Check the collision/rank bound of 13,155 using the same certified source catalogue. A bounded projection is used only to find possible matches; its extra matches are explicitly excluded, not assumed impossible.
3. Check 13,155 distinct primitive candidate masks. The completion certificates exclude 13,154 of them (13,069 ordinary, 78 high, and seven hard cases); the remaining mask yields exactly the two pairs stated above.
4. Join the exhaustive bound, completion certificates, and exact target. The final theorem `OMA.S_are_there_exactly_two_binary_8_deck_collisions_at_length_67_p_0063.exact_main` was checked on December 27, 2026 with Lean 4.33.1, trust level zero, and only `propext`, `Classical.choice`, and `Quot.sound`.

See the [final theorem source excerpt](evidence/RootBody.lean.txt), [recorded axiom report](evidence/FinalRootMixed.log), and [replay notes and archive manifest](REPLAY.md). These are evidence from the local modular proof, **not a standalone proof or a fresh full replay from this repository**.

## Quick independent check

```sh
python3 verify_known_pairs.py
```

The script independently computes all 256 pattern counts for the two pairs and checks their length and distinctness. It verifies the exhibited collisions only; it does not certify exhaustiveness.

## Scope and release boundary

The complete local source, numeric certificates and logs are retained, but the large full replay bundle is not yet included in this draft. A reviewer cannot reconstruct the entire classification from these files alone. The public release should not be marked reproducible until those exact sources and certificates are available and audited from a fresh checkout. The modular local verification exceeds the single-file checker restrictions on Left to Solve. No Left to Solve proof submission or acceptance is claimed here.

AI-assisted research. The mathematical result is stated with its exact scope, prior work acknowledged, and submission/reproduction limitations visible.
