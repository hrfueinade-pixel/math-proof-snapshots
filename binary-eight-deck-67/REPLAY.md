# Verification and replay plan

This snapshot records the completed local proof and includes a source-only replay bundle. Compiled caches and private cache references are omitted. The [manifest](replay/manifest.json) specifies each compressed archive and part. Reconstruct and verify them using `python3 binary-eight-deck-67/replay/reconstruct.py --output p0063-replay` from the repository root, or use `--verify-only` for an integrity check without extraction.

## Original private archive provenance

| Original archive | Bytes | SHA-256 |
|---|---:|---|
| `P0063-Step1-covered.zip` | 38,021,647 | `36a5d00a98cdfdd83a91385273678bdf0d47ea902241fd58a569623a578d37cb` |
| `P0063-Step2-count-certified.zip` | 1,766,833 | `a85bee05ce8a8e51630b3f22f975a4b4376cf522ac631ae1af2413e1a502e83b` |
| `P0063-complete-local-proof.zip` | 128,699,948 | `b1a7ce4a2dcc6bc7e2b762896b08efa75de2f8535ac08f0ad53b626edd7cf5a7` |

The coverage archive includes the source replay loop and original registry, class metadata and key-group inputs. The count archive includes the page-wise proof commands and generators for the count certificates. The root archive includes the completion/exclusion data, root proof source, and recorded verification evidence. Compiled objects are build caches, not substitutes for independent proof checking.

## Pinned environment

- Lean 4.33.1 Linux, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`.
- Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`.
- Python 3 with NumPy; C++20 compiler; Bash.
- Roughly 10 GB memory, with ample disk for modular artifacts.

For full source replay, reconstruct the bundle into one fresh directory using the command above. Install the pinned Lean toolchain as `lean-4.33.1-linux` and Mathlib checkout as `mathlib4` beside `union`, `root`, and `global-pilot`. Follow `union/STEP1.md`, then `union/README-Step2.md`, then `root/COMPLETE-LOCAL.md`. The local verification used generated numerical certificates, checked by Lean's kernel, not a trust assumption that the external programs are correct. The final mixed-import runner loaded compiled dependencies at trust level zero before elaborating the ordinary theorem. Loading used IO; the theorem's recorded axiom report contains only Lean's standard axioms. This is not a one-file Left to Solve certificate.

The original logs show the completed modular checks and the exact final theorem, but the quick check does not reproduce them. The included source-only archives were reconstructed successfully, their overall and per-part SHA-256 values and ZIP CRCs checked, and the included source and Geometry manifests passed in the reconstructed directory. The source-only public package has not yet been run through a full fresh Lean replay end-to-end. Do not confuse the archive checks with mathematical verification.
