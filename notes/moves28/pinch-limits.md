# One label, two labels, all labels

29 December 2026 · [Proof](pinch.md) · [Reviews](../../reviews/moves28/pinch.md) · [Replay](pinch-replay.md)

For a fixed selector h and parameter z in the repeated construction, let E be the set of closed β-classes of labels x for which V(h,z,x) =β z. This is a question about an actual program family. E is distinct from the fixed set of F.

| Size of E | Status |
| --- | --- |
| Zero | [Selector-chosen anchors](nest.md) provide examples. |
| One specified class | [This construction](pinch.md) realizes it for every h and every desired class. |
| At least two | Would give a genuine collision in the designated supplier. Open at arbitrary parameters. |
| Every closed class | Necessary for any finite total for F. No example known here. |

The W34 argument is stronger than injectivity outside E. One single x outside E already forces the full count to be infinite. Even a parameter identifying many labels could therefore fail as a finite example.

## What fails in the reverse direction?

Fixing B_h,s and being selected there are separate assertions. The program g B_h,s is a fixed point because g is a selector. A different fixed point might never occur as this value for any g. Even arbitrary two-probe streams need not exhaust solutions of a fixed-point equation, as [the H example](nest.md) illustrates. That example is about H. It does not settle coverage for B.

Applying `finiteObstruction` starts with finiteness of the entire F fixed set. Merely knowing H_h z = z or even B_h,s z = z gives no such assumption. Similarly the hit equation for an old value does not make that value a literal raw input, as seen in the [size example](arc.md).

The [next test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8171140333) examines the head calculation of a representative without assuming it was supplied by a selector.
