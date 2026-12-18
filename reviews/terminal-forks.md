# Review of the terminal fork estimate

18 December 2026 · [Proof](../notes/terminal-forks.md) · [Question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7845732972) · base `133d695f44dfe430bea2c8e798d6d8b62962316c` on `codex/tlca-25-20261214`

**Status.** Ordinary proof of the additive bound for a single reduction with the tagged terminal. The application assumes the earlier coverage, early descent, shared-prefix and threshold arguments for this particular operator. The stream example tests a proposed extension with an unfiltered instruction. [TLCA 25](../research/problem.md) remains open.

## Adversarial checks

* An independent reviewer of the full written §§1–4 confirmed that the two colour arguments can be composed at the level of positions. The second projection leaves a specific bracket inherited at U. On forgetting those colours its position still has the predecessor given by the first projection. A new bracket supplied in an arbitrary common suffix would be outside that conclusion.
* A separate reviewer checked the height calculation and reuse across all words. An initial attempt counting exact words overlooked the changing Q root. A fixed profile suffices. A larger entry in v than in the current marker is possible at index two, so the proof discards indices zero through two. A suggested sharper bound requiring additional initial cases is unused.
* The checker of marked generations required keeping the actual histories on each half even for contractions under a waiting binder. The proof works with those histories. This gives no restriction on unrelated occurrences of the same literal self-application.
* Independent review of §§5–6 confirmed the early wrapper projection and the indexing at the last p. The review corrected my nonsharp N+k+1 in (4) to N+k+2 and prompted the explicit early alternative. The size estimate counts nodes in the **one actual reduct** reached on that side. An unfiltered read with a large deferred result defeats a reset to its initially short program.

## Reproduction

From the repository root with Python 3.12.4 and then the pinned Lean 4.33.1 toolchain on PATH, one thread

```sh
python3.12 -B experiments/terminal-forks/replay.py
cd formal
python3.12 -B ../experiments/terminal-forks/replay.py --stdin | lake env lean --stdin
```

The [script](../experiments/terminal-forks/replay.py) reuses the [compiled small body](../experiments/meeting-prefix/trace.py), [bound-variable positions](../experiments/gate-intervals/trace.py) and [two substitutions](../experiments/regular-separation/probe.py). It checks 12,441 β steps by both de Bruijn indices and fresh names. In the two duplications the overlapping contractions mark cells 0,1,2, with cell 0 shared. For the seven successive openings, the three initial profiles give these marker sequences and constant tag prefix lengths from step three (zero based).

| Initial words | Heights | Prefix length |
| --- | --- | --- |
| empty | 1,2,3,4,5,6,7 | 9 |
| large v | 2,3,4,401,402,403,404 | 22 |
| mixed | 24,25,26,27,28,29,30 | 27 |

The simulation retains top-level heights with the indicated activation tokens. Q root lengths increase at every step. The body decoded is λe x a.a e (a x). This is a finite test of the two traversals and recursive call, without the full list or a self-referential printer.

The Lean question was whether an arbitrary number of words with the profile properties in §3 satisfies the charge bound, even with accidental copies of earlier heights. Index zero in Profile means activation three. The tail starts at the distinguished bracket, padded at the right by zeros. The prior function at a positive argument reads that many positions to the left of the bracket. The stride is one plus the top-level length of v. The hypotheses explicitly require strict increase, tails smaller than their marker, the gap bounded below the first retained marker, and the recurrence after one stride. A finite run uses the infinite extension by canonical openings. See describes a contiguous factor covering a marker at a given offset. The charge proof uses the s sites numbered from zero and one spare value s.

Lean stdin PASS. TerminalFork.locate and TerminalFork.reuse print propext and Quot.sound. TerminalFork.charge prints propext, Classical.choice and Quot.sound. This checks the abstract counting argument only. The hypotheses about the actual syntax, residuals and displayed terminal still have ordinary proofs.

SHA-256 for script and Python stdout respectively

```
d45ba4f4b5f77b043c775d06eeb007daceebbb4015dab858708454dea9a79554
50fdc995caeeb26638dff9bf2787b1a414d65a406eb1647faf9301230994f452
```

**Next test.** Can an authorization program prevent the accumulation in §6 when every emitted term must itself have an accepted trial? Requiring a long computation before the final program is available does not alone bound the size of its later reducts.
