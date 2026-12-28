# J28 diagonal attack — first verdict (before focused tests)

28 December 2026, 09:07 UTC

Initial worktree at `0a6150eb4a42a319a9fdc12347564047fb71721c` with the S28 inputs subsequently checked at `985df09ef2076c06ef981e93a3d441f71cff5f11`. Base main `2d6fe3160a8816a06a16f183d0a870122a509a89`.

For every total computable assignment of finite proofs
`Q A v =β v` in the S28 two-command compiler, can a closed diagonal term with
a genuine proof force the assigned labels to identify `A` and `B`?

**Initial concern about circularity.** A term that asks the
assignment for its own proof and then returns the opposite row can diverge
before the proof exists. A simultaneous recursion theorem may produce a term
that branches on the assignment rule, but it does not by itself produce a
finite proof of the branch selected. The permanent certificates for `Q A A`
and `Q A B` make a fixed proof available only after choosing one of `A` or `B`,
and either permanent certificate has an evident intended label. I will try to turn this into
an explicit no-go for standard wait/self-application templates, then test
whether parameter recursion or proof templates avoid it.

This records the first blind verdict. The general question is open.
