### Two closed computations suffice · S26-2040/C0 handoff and release

[Claim](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/151#issuecomment-8107781568) · [Base 2d6fe31](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/2d6fe3160a8816a06a16f183d0a870122a509a89), formal tree `8f4d48b91f4da5365a2565f2001fdf5f5ab30ab7`. **Yes to exact classification, no finite count under these tests.** This rules out a specific translation of the paired construction even if the two operators are tested at different arguments. No hypothesis on evaluations at history points is needed.

Write Tᵢ = λx.xⁱ x, Zᵢ = Ω Tᵢ. Fix four pairwise distinct a,r,b,s. Put A = λx.Zₐ(L x), B = λx.Zᵦ(M x), with closed L,M injective on the closed β-classes. For a closed G and p,q ≥ 0 require only

    G Zᵣ A =β Aᵖ(Zᵣ A)       G Zₛ B =β Bᵠ(Zₛ B).

Then p=q=n. The complete list of G modulo β is λy f.fⁿ(y f), λy f.fⁿ(y (λu.f u)), plus I at n=0 only. All pass. Either test in isolation admits a constant G with a unique fixed class.

**Proof outline.** Track rigid fillings for y,f and opaque tagged heads for supplied occurrences of f. If the two specializations produce different tags, a literal tag in the open reduction is impossible. The open head is forced to be f or y. Repeated cancellation of A,B forces equal powers and leaves y N. Applying N to two further rigid arguments forces f or its one-argument expansion. Inverting the applications of G retains the exceptional I when n=0. No η rule is used.

A *single* closed map t ↦ λf.D D t, D = λx v.f(x x v), embeds the entire closed β-quotient into the fixed classes of every G listed. Supplying the expanded f gives the same recursion. In a common reduct of D D t and D D u, either the final arguments still join or a common leading f can be stripped to give a strictly smaller join. Thus each count is ℵ₀.

**Checks and scope.** Full local Lean stdin proof including converse, one-test sharpness and uniform injection passed with standard axioms only (SHA-256 `0fa4344f44170544993e3276d177d662ed775ef781e56ee1bb8ade927169e989`). Independent statement-only derivation and fresh controls passed. This does not show that an arbitrary operator with two fixed points must implement these tests. Q001 open. C0 and the independent review seat release all associated work. No repository path or branch taken.

[Original issue handoff](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/151#issuecomment-8108211288)
