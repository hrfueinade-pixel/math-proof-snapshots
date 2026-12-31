# P-0063 common-residue test

## Result

[Common.lean](Common.lean) proves the common-residue condition in Lean 4.33.1 with standard axioms. The numerical rerun reproduces the known numerical census, with no reduction in record count or number of shared groups. Every one of the 1,375 groups agrees in both volume and match count with the recovered workspace's route_marks.tsv. Four branches carry 95.48% of the records. The c=0 branch alone contains 22,220,401 records. Its largest group (0,0) contains 2,223,489 records and has 931 exact masks. The complete numerical census has 13,155 distinct normalized masks satisfying eight moment equations. This experiment does not classify completions, prove H1 or replay the archived proof.

## Reproduction

Use Python 3, GCC with C++17 and a 64-bit Linux machine. Run in a fresh copy of this directory. All input tables are generated locally by build.py. It uses ReferencePruning.lean only to compare the new coefficients with previously recorded ones. The C++ program adapts the earlier local census.cpp join, retains duplicate contributions, generates factors by two 8-trit lookups and one additional digit, and verifies each candidate against all eight moments. Its 64-bit comparison is necessary for matching. Every candidate that matches is checked exactly. The saved reference.tsv is the previous workspace route_marks.tsv. The digest comparison in compare.py uses the sorted-output digest recorded in the earlier workspace README.

    python3 build.py
    g++ -O3 -std=c++17 trial.cpp -o trial
    ./trial
    python3 verify.py
    python3 compare.py

## Lean checks

Lean 4.33.1 on Linux. Use the matching Mathlib v4.33.1 environment for Common.lean. Direct.lean and Control.lean require Lean only. Run each separately. The final command is the resource stress test.

    lake env lean -j1 -M7000 Common.lean
    lean -j1 -M7000 Control.lean
    lean -j1 -M7000 Direct.lean

Common.lean adapts the linear congruence proof from LinearPruning.lean. Its statement concerns all bounded signed masks with the eight binomial moments zero. The quarter sums in its statement use the eight-periodic weights directly. It establishes a necessary condition. Control.lean checks a known positive 0/0 match and a repeated-key multiplicity case. Direct.lean is a numerical cost probe. It uses the actual 0/0 quarter weights, performs two stages of matching and attempts a packed sort and count, without importing previous proof modules or supplying expanded lists. The full probe did not finish. Its generated weight constants and implementation are not themselves connected by a formal proof to the deck theorem. No passing official-checker claim is made.

Local time and RSS measurements are in the logs. The wrapper restricted the Lean processes to one thread, -M7000 and an external stop at 7,000,000 KiB RSS or 1,800 seconds. Direct.lean crossed the external RSS threshold after about 130 seconds. This is a local stop, not a server rejection. Some tests ran concurrently, so wall-clock timings are approximate. class.log records a separate run of LegalClassCountHeavyProbe.lean against already compiled private helper modules for quarter counts only. Those dependencies are outside this package. Local workspace prefixes have been removed from the logs. A preliminary 5 MB literal-input experiment was stopped to prioritize Direct.lean and supplies no timing or acceptance evidence.

## Files

branches.csv gives branch totals. routes.csv gives group-level counts. primitive-census.txt stores little-endian ternary quarter codes in order 0,2,1,3 with trits 0,1,2 representing 0,+1,-1. compare.log includes the SHA-256 of the sorted lines. The hash is a reproducibility check only.
