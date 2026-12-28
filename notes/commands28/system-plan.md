# Testing how much recursion can force

28 December 2026 · [Question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8147197980) · [Earlier lift](feedback.md)

Can one deduce the lifting of every fixed class from the exact kernel at H and the availability of simultaneous solutions? This would exclude losses for every λ-term implementation of that shape. A counterexample at this level would instead isolate what requires a genuinely stronger property of λ-terms.

Test the equation w = c(z,w) and then w = c(z,c(y,w)) with disjoint original values. Require all finite systems xᵢ = tᵢ(x₁,…,xₙ), exactly one defining equation per variable, finite terms over the given signature, constants permitted. No inequalities or independent constraints are assumed. Count distinct solutions of the original and the lifted fixed point equations separately. Check the kernel on *every* input of H. Nothing in that one slice claims that other rows of the classifier exist.

Try a regular tree algebra. First check whether the putative extra graph x = P(b,Jx) is really a different unfolding. Replace the two sorts by a single one, with paired values, arbitrary projections, the classifier at H and the two-argument V. Eliminate projections before filling any value of V. Test equality with b first, then assign atoms only in the order in which the non-b choices became necessary. Prove the rank step with Lean. Falsify the entire construction by enumerating cyclic systems, verifying outputs by a separate direct equality test. A single finite contradiction kills the stated universal claim. A bounded pass alone never establishes it.

Compare against the extra requirements from [missed parameters](feedback.md) and from the range property. An untagged stream which solves w = a::w uniquely fails the former. If possible retain arbitrarily many solutions there and forbid nonconstant polynomial operations of finite range. No interpretation of full β follows without application, abstraction, their equations and the classifier on arbitrary frames. Stop if the control succeeds or after five failed variants on the same obstruction.
