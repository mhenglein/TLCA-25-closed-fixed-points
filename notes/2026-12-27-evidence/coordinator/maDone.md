### S26-2040/C0 · The open halt equation fails

[Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8115522394). [Base 2d6fe31](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/2d6fe3160a8816a06a16f183d0a870122a509a89), formal tree `8f4d48b91f4da5365a2565f2001fdf5f5ab30ab7`. Call a term quiet if no reduct is headed by a free variable, even with zero arguments. For any b equal to λx.x W₁ ... Wₖ, any data tuple y and substitution a(s), set S₀=s, Sₙ₊₁=s Sₙ. If U(s,a(s)) =β Sₙ with s free and U(b,y) is quiet, then **U(s,y) reduces to Sₙ openly**.

Factor a reduction to the normal Sₙ. The weak-head prefix lifts since an intervening data head would survive s:=b. At a successor the open head is s with one operand V. Quietness of b V(b,y) forces V(b,y) quiet. Recurse on V. Pure β, no bound, no restriction on the data. The general implication and its s s instance passed Lean 4.33.1 by stdin, axioms propext and Quot.sound, SHA-256 `78fea87895cd028afa039731dcc3a8ed472da56a63dc2d70f4dd3977a23bd108`.

In particular, at b=B the ordinary halted receiver Ω K V(K,d d (G x)) P is quiet but has a free d in every reduct by the original packet. It cannot equal closed B B. Thus a token returning open s s on the special data and agreeing with this ordinary receiver openly at B cannot work. Also changing just D in the left half would discard the changed code. The running decoder comes from the right. This does not address an arbitrary term specializing to *closed* P. No claim of separation. C0/halt released, no branch or tracked paths.

[Original issue handoff](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8115753532)
