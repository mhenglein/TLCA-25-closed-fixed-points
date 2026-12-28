# Replay the selector and delayed family

28 December 2026 · [Proof](late.md) · [Controls](late-limits.md) · [Review](../../reviews/moves28/late.md)

Base `2d6fe3160a8816a06a16f183d0a870122a509a89`, parent `c118e3d88f28e567cf6bbd616486c4141af0f37b`, formal tree `8f4d48b91f4da5365a2565f2001fdf5f5ab30ab7`. Lean 4.33.1 at `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, Python 3.12.5. No random seed, time limit or third-party search is used.

From a checkout containing these files run

```sh
export LEAN_NUM_THREADS=1
python3.12 -IB experiments/moves28/delaychecks.py --build
python3.12 -B -m unittest discover -s tests -v
python3.12 -B scripts/check.py
```

For just the combined theorem after building, run

```sh
python3.12 -IB experiments/moves28/delaychecks.py --extract Contrast12 |
  (cd formal && lake env lean -DwarningAsError=true -j1 --stdin)
```

The [runner](../../experiments/moves28/delaychecks.py) builds on the previous [Diag14 input](diagonal-replay.md). Apply the [base edits](../../results/moves28/late/base.json) to get Alpha5. This makes the reference a parameter and the classifier literal. Append the body of [TwoLook](TwoLook.md) starting at its namespace, then the [final fragment](Contrast12.md). Other inputs use [line edits](../../results/moves28/late/trials.json). Each edit is a half-open zero-based interval of the original lines and replacement lines. Apply in reverse order. Extract any complete source with `--extract NAME`, using the [manifest](../../results/moves28/late/checksums.tsv).

Of 29 distinct inputs, 14 require success with strict stdin, compilation to a fresh temporary object and leanchecker replay. The remaining 15 require the recorded diagnostic and a nonzero exit. These include four unused-section-variable passes, proof or elaboration errors, an extra end, four early projection attempts and a type probe naming the wrong namespace. Failed proof attempts carry no negative mathematical conclusion. The manifest hashes both the full inputs and the transcripts. An empty transcript or one with trailing whitespace uses JSON string encoding.

The five [archives](../../results/moves28/late) retain independent evidence as per-file records of lines including endings and hashes. Private absolute scratch prefixes in command notes have been removed. The Surjection input is Alpha5 with the numeral proof appended. TwoLook equals the independent first input. Through is the final projection test. The four saved early Through sources lack a four-line comment in the original working version, so the manifest records fresh strict diagnostics with the line numbers of these preserved inputs. Original logs remain in the archive. Control appends the pending-head checks to Contrast7. Scope and ConfigInput append the explicit declaration and shared-parameter checks to Contrast12. InspectFail is the initial Contrast9 probe before its namespace repair, InspectFull the expanded corrected probe under Contrast12. The earlier unpaired scope dump is historical only.

For E001–E003 and the repository gate run `python3.12 -B scripts/reproduce.py --output /path/to/new/directory` from a clean committed checkout with a new directory. This is separate from the Lean replay. No full-library formal gate is claimed.
