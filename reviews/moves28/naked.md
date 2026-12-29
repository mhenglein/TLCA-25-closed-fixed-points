# Review of the whole-input test

29 December 2026 · [Proof](../../notes/moves28/naked.md) · [Replay](../../notes/moves28/naked-replay.md)

The [first audit](../../results/moves28/naked/BareProbe-archive.json) challenged erasure, cancellation of applications and the move from closed tests to open identity. Its follow-up verifies `Cold.pulls`, the restricted cancellation and the ordered argument from `aligned` to `identity`. These objections would invalidate a proof with the relevant hypotheses removed.

The [second audit](../../results/moves28/naked/Static-archive.json) checked the lifting across binders, the literal size test and the need for an equation linking p to the second program. Its remark that q(M) =β M already implies q(M) K cannot expose a lambda is correct but cannot be used to obtain that equation in the first place.

The parent checked that `recognize` itself needs only one rigid non-lambda input with its own image and one image equal to a lambda. It supplies the no-crossing argument missing from an appeal to two arbitrary probes. The review's concern about a bare inference applies to unrestricted inputs. At the specified probes this lemma is a proof. Separately, even a uniformly specified open p may vary with x. What `atOpen` uses is its equality to a fixed program in open syntax.

Verdict. Conditional identity and label agreement hold without a normality restriction. No arbitrary-operator interpolation or common-predecessor theorem is inferred.
