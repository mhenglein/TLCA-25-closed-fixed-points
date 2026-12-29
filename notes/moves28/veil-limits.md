# Which inferences survive the selector tests?

29 December 2026 · [Proof](veil.md) · [Review](../../reviews/moves28/veil.md) · [Replay](veil-replay.md)

## Two tests have different jobs

The first probe alone does not force any occurrence of f. The constant open term equal to point Ω passes it. The initial proposed control that the same constant passes the second probe was wrong. Ω (Ω x) and (Ω Ω) x are different expressions. The failed strict attempt is VTwo. The repaired VOne states only the one-probe fact. For a common fixed value the two arities would contradict rigidity.

The Ω substitution is not injective. f and the closed Ω become identical. VProbe2 records this collapse. The proof of `opens` instead lifts a reduction through the inert substitution and uses the second test to eliminate the alternative literal Ω. `streamStep` gives the open path and the two promises on the next argument. It does not assert that every term with these two properties is a selector on all closed inputs.

## The second packet field need not survive a change

Take a prefix that ignores the packet and returns the free variable applied to itself. It gives the same answer when the first field changes, for every second field. VPacket checks this control. Consequently the existence of a free-head path before and after the change supplies no comparison of the two second fields.

In [the actual proof](veil.md), the change is used only to contradict a test of the **whole prefix**. At a raw matching of two early states the original last arguments have an identical reduct. The labels are recovered from those original pairs by projection. In the late case the labels are recovered by descent, without using the new packet's last field.

## Exact endpoints matter

The lifting result does not identify all terms convertible after substitution. `mustPass` takes a weak-head path before substitution, a reduction after substitution and an exclusion of earlier matches for this endpoint. VProbe11 checks the specific compositions for the early and fully exposed cases. The late case needs head normalization, and normalizing the whole common reduct would invalidate the quoted size bound. `compareResidual` reduces the head alone.

## Scope of the construction

[The external choice rule](selector-limits.md) has two answers at a prescribed anchor. The present theorem chooses an anchor for each closed selector. It does not exclude matching an external rule on a single preselected collection of rows. Nor does it give a proof of the dichotomy for arbitrary F. [The next question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8169469301) is whether the universal claim can include every anchor. The present recursion would lose its label invariant on an arbitrary printed z.
