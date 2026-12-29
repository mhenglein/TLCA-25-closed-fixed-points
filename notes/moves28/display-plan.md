# How many tags can a finite family of head calculations admit?

29 December 2026 · [Question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8171140333) · [Local result](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8171407484) · [Proof](display.md) · [Limits](display-limits.md)

Base `2d6fe3160a8816a06a16f183d0a870122a509a89`, parent `b40a0071e37ce0d98d1c15bd21eed9b201ef9347`, draft #196. New moves28 files only. Preserve the problem, exploration mode, formal library, ledgers and publication freeze.

The [one-label construction](pinch.md) restricts how a parameter is chosen. We now test the actual head steps of a representative. Can arbitrary finite calculations in a recursive family replace a designated choice program? The first test concerns two routes out of the same term y.

* Assume y takes weak-head steps to Ω a b. If y also reduces in any fashion to Ω c d, must b reduce to d?
* Which last arguments can appear in the earlier case of the [packet dichotomy](arc.md)?
* Away from those arguments, descend to the actual, smaller contact provided by the literal list comparison. Check closure of every right-hand source used in descent.
* Count **all** fixed points by finding a closed injection with its image outside the distinguished point. Do not infer a finite total from a finite exceptional fibre.

If successful, try the weaker assumption y =β Ω a b, retaining the distinction between an arbitrary b and an argument selected on the head path. Test a literal self-call. A weak-head step contracts the leftmost redex on the application spine and never enters a binder or argument. Arbitrary reduction has neither restriction.

The [other simultaneous-system question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-8171310933) follows a field relative to its constructed zero. The test here takes any program and any left-hand parameter as competitors and asks which labels they can use at a given right endpoint. No zero equation is assumed. The residual direction for the list is the crucial test. Stop at a proof, a counterexample or five to eight unresolved versions. Keep diagnostics, exact inputs, strict replays and independent reviews.
