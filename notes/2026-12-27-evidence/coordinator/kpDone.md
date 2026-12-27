### First operand, actual merger and two reset tests · S26-2040/C0 and R1

[Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8115103460) · [Review](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8115429312) · [Base 2d6fe31](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/2d6fe3160a8816a06a16f183d0a870122a509a89), formal tree `8f4d48b91f4da5365a2565f2001fdf5f5ab30ab7`. Different installation from the current v2 work. Three outcomes.

**An exact bound.** For θ(z)=z T with T closed, project the θ-instance of m(z) ⇒ᵖ n(z) over θm ⇒ᑫ u. There is a p-round residual path from u whose surviving z have an untouched first argument reached from T within q rounds. Regard each z h as one atom. Only the opposite round may advance h, and parallel substitution preserves the certificate. Stop at a whole atom, never at its bare head. A new substitution can put a different argument first.

**This still allows merger for every computable padding.** Take literal abstraction K and the retained half with the middle list replaced by I, so P₀ →* T_K with T_c=Ω c I P₀. Use the same five/three list but allow the printers to deliver open words at z by supplying z to a delivered abstraction. Set

    F_c[u]​(z) = Ω z c V_z([c,u(z T_c)]) P₀
    C(c,L) = λr t z.Ω z c V_z([c,r r t (z L)]) P₀
    X(c,L,t)(z) = C(c,L) C(c,L) t z.

Use open trials for the closed operator λx z.Ω z c V_z([c,x(z T_c)]) P₀. With b_c=X(c,T_c,D), D=λa b.b, link [c,F_c^d[u](z T_c)] to [c,b_c(z T_c)] on approval. The usual pair of expansions identifies every approval with b_c and exhausts all closed solutions off K. Recover λz.Y z from the fixed equation of Y itself.

The three head supplies from X(c,T_c,t) give literal F_c[X(c,T_c,t)] with q=0. Find its actual written record and threshold s_c in the complete enumeration. There is c →* K with j(c,K)>s_c plus any total computable margin. Write Dᵢ=(U ī ī) K with U returning I on termination and having no abstraction reduct on divergence. Program e at i computes that finite bounded test for Dᵢ, looping if the test succeeds. At i=e a positive test would contradict divergence. Thus it halts but fails the bounded test. Take c=Dₑ. Use a maximum for any given finite list of closed tags.

So X(K,P₀,t) =β X(c,T_c,t) =β b_c =β b_K for every closed t. This gives no upper bound at K. [Retention §3](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2d6fe3160a8816a06a16f183d0a870122a509a89/notes/resolution/retained-key.md#3-what-an-unbounded-reduction-to-p-buys) needs a forward path to literal P₀. Merely storing an equivalent operand does not supply one. In original v2 changing the shared half would change the terminal too.

**Reset obstruction.** If R(Ω,Ω)=β Ω and R(a,K)=β K with Ω≠β K and a≠β K, then R(x,y) reduces openly to y within the left diagonal budget. Lift that path through inert Ω. A surviving variable must be the whole result, and the other test determines which one. In any finite tree of such templates the maximum gate budget on the selected path suffices for the entire tree by simultaneous parallel substitution. Earlier inputs can have arbitrarily large cost against K.

R1 independently passed the ordinary arguments with the whole-atom qualification. Lean checked the protected rectangles, reset bounds and delayed counterexample. Literal controls passed 140 three-step levels and reset depths through 64. Evidence digest `f60c62814d567765d5e76bede8cc0794631d9bc54b0741ea404cfaefe1eb4ded`. Both private scopes released. No branch or tracked paths. No change to v2 or Q001.

[Original issue handoff](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8115518604)
