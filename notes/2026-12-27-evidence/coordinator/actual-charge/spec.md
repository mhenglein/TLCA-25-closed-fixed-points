# A single actual occurrence

27 December 2026. C0. [Claim](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8114616053) at 2d6fe3160a8816a06a16f183d0a870122a509a89. Local work only, no repo writes. [Prior marker test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8114428488). Exclude v2 call histories and the census. This is a question about coverage of one closed equation in pure beta, Q001 remains open.

## Test and falsifiers

Use the five/three list, projections and delivery in Heights §§2–4 with the reviewed T application. Borrow only those facts and the actual translation steps. Can one protect just one occurrence of an arbitrarily prescribed finite sequence of redexes in a real closed reduct, allowing even identical occurrences elsewhere to fire, and still have a finite list? Conversely, can recognition of only the redexes as submitted work? First try supplying a delayed copy of the marker next to the recursive input. Check interleavings under binders, direct guard shielding, batching and alternate spellings. Success needs a proof for every closed input, or decisive falsification of the proposed obstacle. Stop on either or after five inconclusive variants. Use Lean on the descent and independent syntax tests where useful. No inference of separation from an injection.

## Same equation

Fix an integer g≥1, use v^g x=v(v(…(v x)…)). Use literal closed insertion, fresh names, I=λs.s, D=λs t.t, δ=λx.x x, Ω=δ δ. Set

    f₀ = λf b k y z.f f b k (v^g U(k)) ((f f b next(k) y (b f b next(k))) z)
    b₀ = λf b k.(f f b next(k) (v^g W(k)) (b f b next(k))) (b f b k)
    Aᵢ(u,z) = f₀ f₀ b₀ kᵢ (v^g u) z             Gᵢ = b₀ f₀ b₀ kᵢ
    Jᵢ(x)= Aᵢ(x,Gᵢ)                           F(x) = Ω(λv.J₀(x))
    P = F(I)                  B = F(D)        S = λc t v w.v(c w c t v I)
    A = λw.P.

Use the actual kᵢ, next, U and W of the normal numerical installation. Thus, for example, the functions U,W are inlined on k, and delivery from their unreduced numerical iterates is included. Print one link per level in this order.

    U₀ ~ W₀       A S   ~ I
    U₁ ~ W₁       B     ~ D
    approvals     Nᵢ    ~ D      for checked closed xᵢ →* Nᵢ ←* F(xᵢ)
    otherwise     I     ~ I

No requirement to approve all witnesses. As usual the syntax and the two literal paths are checked. The rule actually installed must be effective, semantic hypotheses are tests of a rule. The program and its own words can use the same numerical fixed-program construction as Heights. All outputs below refer to these literal programs. The comparison of a front expansion and a back expansion gives F(l) =β F(r) for each displayed link l ~ r. It follows that P and B are fixed, and each approved xᵢ =β B. Coincidence is allowed.

## Arbitrary word of calls

Choose a nonempty finite word a₁,…,a_h of closed normal terms with at least four leading binders using the first two. Exclude the single-letter word (S). Repetitions are allowed, in particular any h≥2 copies of S. Use

    T₀(p) = p             Tⱼ₊₁(p) = (λw.Tⱼ(p)) aⱼ₊₁
    T(p) = T_h(p).

All w are unused. A marked occurrence is literally T(p), with p a reduct of P. There is no test substitution, no closure under arbitrary expansions, and no pattern search in another term. Protecting it means not firing any of the h indicated applications on the chosen occurrence. The p component may change arbitrarily. With duplication or erasure the protection may cease altogether from that step. This last allowance applies because the occurrence used in the proof never duplicates or disappears by work outside.

Test the following hypotheses separately.

1. For every approved xᵢ, every reduct u of xᵢ and every one marked occurrence in u, some path from u to a reduct of F(xᵢ) protects that occurrence. The path may depend on u and on the occurrence. No simultaneous obligation across occurrences. Claim under this condition that one closed map injects all closed beta classes into fixed classes avoiding P, B and every approval, even after respelling. Also test the weaker height condition in descent.md.
2. Instead approve every correct finite witness whose left path only fires locally permitted redexes, disallowing the h indicated calls in a displayed T(p) only at the time of contraction. For a decidable variant, disallow even a single selected redex with operand literally one of the letters. Claim that this full rule forces exactly one class. The exact T(p) semantic trigger may only be used as a comparison if no decision method is given. Test also the original single-letter S with the decidable variant.

With no assumption on approval selection, seek a necessary obstruction for any finite outcome, separately for every word with the same equation held fixed. Neither proposal tests a different list by varying the operand word.
