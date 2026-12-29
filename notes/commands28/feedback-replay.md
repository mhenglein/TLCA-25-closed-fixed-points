# Feedback tests and evidence

28 December 2026 · [Question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8145657473) · [Plan](tail-plan.md) · [First result of J28](README.md) · [Independent checks](../../reviews/commands28/feedback.md)

[The feedback equation](feedback.md) makes the first component read the second. Its fixed classes project injectively to the old solutions at a single marker k. When one is missing, any proposed continuation through it fails at parameters indexed by all closed β-classes. The corresponding pairs start disjoint paths that never repeat. [The retention proof](permanent.md) further forces a missed solution to retain a reduct of every inert closed term beyond a threshold depending on that term. Every β-equivalent spelling must generate every exact closed term and cannot be recurrent. This still gives no example of a loss and leaves [Q001](../../research/questions/Q001.md) open.

## Reproduction

Base main `2d6fe3160a8816a06a16f183d0a870122a509a89`, input `38fba75c1f58c2c8c27ff543663bd6fcf12c954a` on draft #196. Lean 4.33.1 and Python 3.12.5. Run from the repository root.

```sh
LEAN_NUM_THREADS=3 python3.12 -IB experiments/commands28/feedback.py --build
python3.12 -IB experiments/commands28/feedback.py --extract Rays
python3.12 -IB experiments/commands28/feedback.py --extract Lasting
```

[Replay](../../experiments/commands28/feedback.py) · [Manifest](../../results/commands28/feedback/checksums.tsv) · [Transcripts](../../results/commands28/feedback)

The first command checks source and output hashes and applies warnings as errors on stdin. The four final inputs are also compiled separately and replayed with leanchecker. Each of the other positive runs is included in one of these. The extractions print the exact source, including the shared definitions. No random seed, bounded search or time estimate enters the argument.

| Inputs | Test |
| --- | --- |
| Projection, Shape | [Projection and marker equation](Shape.md). The first seven checks precede the K control. Projection reconstructs those declarations and matches the original seven-line output. |
| Extra | [Diagonal check](Diagonal.md). The input has no axiom printout and stdout is empty. The exact assumption on the diagonal is material. |
| Flight, Moving, Compl, Rays | [Parameters and paths](Parameters.md), appended after [Power](Power.md) and Shape. First the construction, then arbitrary tags, disjoint bad sets and the path argument. |
| Guarded, Lasting | [Permanent subterms](Lasting.md). Guarded has the editing argument. Lasting adds the universal generator, recurrence and feedback implications. |

Three archived failures are checked by their nonzero exit and exact diagnostics. AllTags held the endpoint fixed over a recursive call to a smaller endpoint. Moving binds it locally. Roots used an extra constructor parameter in two patterns and an induction hypothesis fixed at the old target. Guarded corrects both. Forever omitted the generalized argument in the induction and used Spectrum.fixedCongr without importing it. Lasting uses direct congruence and transitivity. Any sorryAx in diagnostics is error recovery. It is rejected in every successful check.
