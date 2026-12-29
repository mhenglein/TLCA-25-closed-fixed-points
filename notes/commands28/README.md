# How much can one fixed-point test change?

28 December 2026 · J28 · [Research question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8145136721) · [Plan](plan.md) · [Prior list](../descent28/two.md)

**One old fixed class always survives.** More precisely, every old class has its own new representatives. A positive test leaves exactly one. A missed test gives infinitely many. A single marker chosen before the test and operator makes this work simultaneously for all commands. We can therefore impose the full collision law of the two-command proposal without strengthening the existence question in [C027](../../research/claims/C027.md). This does not produce the two initial rows. [TLCA 25](../../research/problem.md) stays open.

| Question | Result | Evidence |
| --- | --- | --- |
| Can missing a single value still give a finite row? | No for this lift, even if everything else passes. | [Proof](universal.md), [Lean](Power.md), [review](../../reviews/commands28/power.md) |
| Does the joint equality impose an extra assumption? | The enhanced and original two-command existence statements are equivalent. | [Proof](two.md), [Lean](Power.md) |
| Can a finite Boolean tag dispatch to the two rows? | Its hypotheses are inconsistent. | [Attack](../../reviews/commands28/rigid.md), [Lean](Obs.md) |
| Does every assignment force a merger? | Unknown after five attempts. A proof of fixedness alone gives no wrong label. | [Independent attacks](../../reviews/commands28/README.md) |

The implication to the full problem still needs a finite example with more than one class, or a proof excluding every such example. An exclusion of just the two-command criterion would leave that question open. A different construction could allow the first coordinate to read the second. The proof of survival would then need a new argument.

## Reproduction

From the repository root, using the toolchain of the pinned parent `985df09ef2076c06ef981e93a3d441f71cff5f11` with these files added, run

```sh
LEAN_NUM_THREADS=4 python3.12 -IB experiments/commands28/replay.py --build
python3.12 -IB experiments/commands28/replay.py --extract Power
python3.12 -IB experiments/commands28/replay.py --extract Bits
python3.12 -IB experiments/descent28/controls.py
```

[Replay](../../experiments/commands28/replay.py) checks the source and transcript hashes against the [manifest](../../results/commands28/checksums.tsv), checks stdin with warnings as errors, compiles each successful input in a temporary directory, and runs leanchecker. No random choices or search bound. The original Tagged check had no axiom printout. Bits includes it and prints the relevant dependencies. The six expected failures are preserved as diagnostics only. Trial shadows a variable and uses an ambiguous name. Rich keeps the ambiguity. Universal leaves variables unused. TryTwo gives two meanings for Listed. WitnessLinter rejects an unused variable. Tags fails to unfold definitions before ruling out equality. Any sorryAx in a failed transcript belongs to Lean's error recovery. No successful run may contain it. In failed diagnostics the marker `<two spaces>` encodes two spaces immediately before a newline. The final control command repeats the earlier finite checks recorded by the independent reviewer.
