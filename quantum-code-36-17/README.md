# Binary stabilizer code [[36,17,6]]

## Statement and scope

There exists a binary quantum stabilizer code with 36 physical qubits, 17 encoded logical qubits, and minimum distance **exactly six**. This is a finite, exact computer-assisted certificate, not a Lean formalization.

The [Grassl table entry for (36,17)](https://www.codetables.de/QECC/QECC.php?k=17&n=36&q=4) lists lower and upper bounds 5 and 7 (the construction was dated 2006-04-07 when consulted on 2026-12-29). The witness below establishes a lower bound of six for this parameter cell. This snapshot establishes the construction, not worldwide priority. It does **not** solve the separate [Left to Solve (36,18,6) target](https://lefttosolve.com/cs/p/qcode-36-18), nor exclude distance seven.

## Certificate

- [stabilizers.txt](stabilizers.txt): 19 strings of length 36 over I, X, Y, Z; each has positive generator sign.
- [logical-weight6.txt](logical-weight6.txt): an explicit weight-six commuting Pauli that is not in the stabilizer.
- [verify.py](verify.py): independent standard-library exact checker.

The first 18 rows are simultaneous cyclic shifts of a seed on two groups of 18 qubits. An additional commuting row detects all remaining weight-five errors of that 18-generator candidate. The rank increases by one, so the final construction encodes 17, not 18, logical qubits.

## Why the check proves the statement

Represent a binary Pauli by a vector (x,z) in F2^(72), ignoring phase. Its weight is the number of sites where either component is nonzero. The symplectic pairing is x·z' + z·x' modulo two. The verifier checks that the 19 generator vectors are independent and pairwise symplectically orthogonal. They therefore define a stabilizer of rank 19; choosing positive generator signs gives a consistent joint eigenspace of dimension 2^(36−19).

The syndrome of a Pauli lists its pairings with all 19 generators. The verifier enumerates the zero error, every single-site Pauli, and every two-site Pauli: 1 + 36·3 + C(36,2)·9 = 5,779 syndromes. It checks that all are distinct. Every error of weight at most four is a product of two disjoint errors of weight at most two, so any nonzero such error has nonzero syndrome.

Next the verifier enumerates all C(36,3)·27 = 192,780 three-site errors. It confirms that none has a syndrome in the previous set. A weight-five error splits into a weight-three and a weight-two error, so it cannot have zero syndrome. It follows that there is no nonidentity commuting Pauli of weight below six, including stabilizer elements. This proves the lower bound with purity. Finally, the explicit weight-six logical operator is checked to have zero syndrome and not belong to the stabilizer span, proving the matching upper bound for this particular code.

## Replay

From the repository root, run:

```sh
python3 quantum-code-36-17/verify.py
```

Python 3.10+; no packages, network, randomness, or floating-point arithmetic. The trust boundary is the stabilizer formalism and the executable integer verifier, not Lean. The same construction was separately checked by independent syndrome enumeration.

This AI-assisted research snapshot records a reproducible result; it has not been peer reviewed.
