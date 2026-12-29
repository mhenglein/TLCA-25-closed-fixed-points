# Review of the split reduction

29 December 2026 · [Proof](../../notes/moves28/split.md) · [Limits](../../notes/moves28/split-limits.md) · [Replay](../../notes/moves28/split-replay.md)

The [first review](../../results/moves28/split/Colors-archive.json) checked the two-variable result and the exact source hash. It separately questioned an argument assigning arbitrary signals to post-reduction occurrences of one input. These replacements could give a mixed old value. In particular `recolor` exhibits a term and its diagonal using actual reductions. It does not identify a mixed list with a single unmodified call.

The [second review](../../results/moves28/split/Split-archive.json) checked the two origins, the preservation of the prefix and the cancellation step. The initial counterexample to identifying the crossed expression with R x is valid for that stronger claim and already obeys both packet equations. The positive theorem allows the surviving variable to be y and keeps both trailing arguments dependent on both names. The example λk.k (x K) t correctly refutes the sufficiency of the projection combined with one packet value.

The parent compared both reductions with `Relay.OpenTest`. The open operator need only pass the packet test after substituting A(s) in order to exclude the wrong origin. Its exact run equation there supplies the subsequent calculation with two trailing arguments. `first` is a reduction in the open calculus. It does not use a selector or an ω-rule.

Verdict for Fork7 under its stated premises **PASS**. The [fresh-variable comparison](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8178606262) is a separate investigation.
