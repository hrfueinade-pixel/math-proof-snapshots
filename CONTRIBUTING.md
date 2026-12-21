# Review and release standards

The goal is an auditable collection of mathematical arguments, not a count of claimed solutions.

## Reviewing a result

1. Read the precise theorem statement and original source before evaluating novelty.
2. Confirm hypotheses, quantifiers, boundary cases, and whether the result is a special case.
3. Reproduce the relevant verification commands from a clean checkout.
4. Report exactly what was established: full Lean formalization, native-computation certificate, computer-assisted proof, checked ingredients, or written proof.
5. Request correction if the statement, verification, or attribution is inaccurate.

For a correction, include the contribution path, commit, statement or command, and the reason it fails. A minimal counterexample or failing check is especially useful.

## Releasing a contribution

- Give each contribution a clear title, mathematical statement, link to the original problem, and explicit limitations.
- Include the written proof, verifier or Lean source, pinned environment, reproducibility commands, and trust boundary. Preserve necessary certificates and unique evidence.
- Distinguish new mathematical claims from independent verification of published results. Disclose AI assistance and do not assert priority or peer review.
- Check all local links and remove irrelevant working artifacts, personal details, credentials, and private paths.
- Run the relevant checks on a fresh copy. Record the command, version, scope, and result.
- Update the root index and reproduction guide in the same change. Use a reviewable pull request rather than mixing unfinished research into the public snapshot.

Review the existing collection regularly, and publish only when a result has a meaningful and reproducible scope. Never require a new mathematical claim just to meet a publishing schedule.
