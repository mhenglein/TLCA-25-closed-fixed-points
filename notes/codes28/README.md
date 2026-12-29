# Collapsing duplicate readers and covering all outputs

28 December 2026 · E28 · [#150](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8143342651) · [plan](plan.md) · [Q001](../../research/questions/Q001.md) · [reviews](../../reviews/codes28/README.md)

**TLCA 25 is open.** Can we keep two fixed codes, collapse the other fixed readers into one of them, and exclude all fixed terms outside those codes? The new [waiting-list construction](wait.md) puts **every** output inside the image of the encoder. It still identifies all default fixed readers. What remains is to separate the two intended codes and exclude additional fixed codes. The earlier exact-kernel count cannot be transferred to this new list.

Let T x = λf.f (x (λv.f v)). Let C encode readers and let H update codes by H(C x) = C(T x). Equality is pure β. A is Curry, B is the default representative Y₁. Count all closed fixed classes of H, including divergent terms.

| Question | Outcome | Evidence |
| --- | --- | --- |
| Could we decode just the two fixed codes and ignore every other input? | For the original kernel, any single closed decoder correct at both forces infinitely many extra fixed points outside the image. Even the special fibre alone suffices for the infinitude argument when its readers reach Curry and both returns work. | [Argument](fixed.md) and [Lean proof](Anchor.md) |
| Could we rebuild on demand from an input that is not fixed? | Under the thin-kernel assumptions, success at one particular code forces the recovery program to be constant on codes, even with arbitrarily many update steps. | [Rigid input](rigid.md) and [Lean proof](Probe.md) |
| Could we restrict that demand to inputs outside the image? | A simultaneous waiting argument produces omitted inputs blocking all programs satisfying the stated periodic calibration. It also gives an inside-image version on complete histories. It produces no extra fixed points. | [Ordinary argument and audit response](escape.md) |
| What if codes are supplied by a search on each spelling instead? | The revised list covers every output and allows additional identifications. Every reader representing a fixed code must have a complete backward T-history in that same fibre. Also H³ x = H³ y implies H² x = H² y. | [Construction, assumptions and unresolved count](wait.md), [syntax checks](Shape.md) and [path proof](Depth.md) |
| Can a finite Boolean test substitute for the encoder? | The direct selector has infinitely many extra fixed terms. This is a control with a different operator. | [Selector attempt](selector.md) and [review](../../reviews/codes28/README.md) |

The two positive coverage statements refer to different constructions. The original kernel controls the fixed classes **inside** its image. The new list controls what happens **outside** its image. The tagged control in [the final section](wait.md#control-with-a-retained-final-argument) proves the new kernel really can have infinitely many extra identifications. None of the particular failed waits there represents a fixed code.

## Next discriminating test

Trace one comparison between the special code and a competing code through the actual list with waits. The relation in [the kernel calculation](wait.md#accounting-for-the-additional-identifications) explains a comparison using another one a step earlier. For a fixed reader it can cite the very same pair. A valid descent would need to decrease a measure on the actual finite proof, including the case where two waits meet before either exposes its return. A collapse of the special and default codes would disqualify this pair.

## Reproduction

Input revision [aff6b76](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/aff6b76ead6323c2684cc765618916a9ebcca511) on top of main [2d6fe31](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/2d6fe3160a8816a06a16f183d0a870122a509a89). All additions are in the four codes28 directories. Python 3.12.5 and Lean 4.33.1. From the repository root run

```sh
LEAN_NUM_THREADS=4 python3.12 -IB experiments/codes28/replay.py --build
python3.12 -IB experiments/codes28/replay.py --extract Anchor
```

[Replay script](../../experiments/codes28/replay.py) · [source and transcript hashes](../../results/codes28/checksums.tsv) · [transcripts](../../results/codes28)

The first command checks thirteen outcomes. Six Lean inputs compile with warnings as errors, report their axioms and pass kernel replay. They include two intermediate versions as well as four final files. Five deliberately failed inputs reproduce their diagnostics. Size missed a reflexive inequality, Field used incorrect field notation, Offset omitted an unfolding before arithmetic rewriting, Binders left constructor types implicit, and Unused failed a linter. They supply no evidence for the theorems. The second command extracts any one named Lean input. The manifest verifies the exact bytes reconstructed for each historical step.

The two Python controls are deterministic. [Macro](../../experiments/codes28/macro.py) retains the agent's abbreviated five-case selector test. [Controls](../../experiments/codes28/controls.py) separately checks thirteen literal probe displays and fifteen selector joins with a 192-step ceiling per arm, using [the existing reducer](../../experiments/route-c/beta.py). A path is a word of child indices, with r for the root. No search cutoff establishes a negative result. No test computes the full list, decides conversion, or verifies a total count for it.
