# Fixed states and shared programs

27 December 2026 · [R27 plan](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/140#issuecomment-8130906165) · [#149](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-8130908497) · [#150](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8130908919) · base `2d6fe3160a8816a06a16f183d0a870122a509a89`

**TLCA 25 is open.** The count in [the problem](../../research/problem.md) includes the complete closed state modulo β, even when two states give the same visible answers.

| Object | Result | Evidence |
| --- | --- | --- |
| The two literal pairs from Paired spectrum | The [parallel S26-2040 result](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8131266246) reports infinitely many unreadable fixed pairs whenever a closed operator fixes the two intended pairs. | Separate ordinary argument conditional on the cited list and marking properties. See [comparison](comparison.md). |
| States storing two programs | At every fixed state the two observations must come from one reader. Two visible answer pairs, exactly one fixed class over one pair and countably many over the other. Unreadable observations occur at every finite image depth. | [Construction](construction.md) and [Lean](Returns.md). Readability and infinitude are structural. The two-answer count uses the earlier paired-spectrum theorem. |
| Codes identifying all default readers | The induced function on the code image fixes exactly two classes. For the proposed packed classifier, any closed implementation would also fix infinitely many terms outside the code image. | [Quotient and obstruction](codes.md) and [Lean](Quotient.md). Infinitude for the literal packed outputs uses the ordinary guarded-change argument. |
| Encodings hiding the answers | A closed decoder need not exist. A path through applications with inert operators can still force infinitude. | [Hidden answers](hidden.md) and [Lean](Blocked.md). |
| The complete-history argument of [#195](https://github.com/mhenglein/TLCA-25-closed-fixed-points/pull/195) | Two independent conditional passes, an explicit compiler argument and a new check on transferring finite membership derivations. The whole history theorem remains an ordinary argument. | [Audit response](history.md), [Lean](Web.md) and [reviews](../../reviews/readings27/README.md). |

The next test is an encoding of the default readers with the same exact β kernel but with the decision exposed outside the protected pack. First try to produce a common extended descendant of the two code outputs while ruling out a pure β join. Without that difference the current obstruction survives. Even a successful separation would still need a closed implementation and control of every fixed class outside the codes.

## Replay

From the repository root with Python 3.12.5 and Lean 4.33.1 run

```sh
LEAN_NUM_THREADS=4 python3.12 -IB experiments/readings27/replay.py --build
python3.12 -IB experiments/readings27/replay.py --extract Returns
```

[Replay script](../../experiments/readings27/replay.py) · [checksums](../../results/readings27/checksums.tsv) · [transcripts](../../results/readings27)

The second command prints one Lean input. The first replays all 12 deterministic runs. Eight Lean runs compiled with warnings treated as errors and passed kernel replay. They include earlier snapshots of the four final inputs. One Python control produced nine literal joins. Three archived attempts must reproduce their diagnostic, and supply no proof evidence. The two failed Lean attempts are ReaderFirst (a missed unfolding before rewriting) and Path (ambiguous Zero and a reused branch name). The first Python attempt made 128 consecutive choices inside the reader before applying the outer operator. The log records the exact sequence compactly. The replay verifies every step of that sequence and omits the machine-specific traceback. It also trims spaces on empty lines in Path's diagnostics.

The earlier Lean inputs are reconstructed from the four final fenced sources by removing later lemmas and restoring the named changes. Each reconstruction is checked against the exact SHA-256 of the original stdin bytes. Use `--extract` with any Lean name in the manifest. The registry baseline runs separately via `scripts/reproduce.py`. No library changes, new publication or canonical status update are part of this work.
