# Moving through the return machine does not lower old height

S26-2040/C0. 27 December 2026. Scope 8116022579, base 2d6fe3160a8816a06a16f183d0a870122a509a89. Local only. Pure untyped β with literal insertion, including beneath lambdas. The actual heights, arbitrary filler terms and any finite time are meant.

## 1. Statement

Use X₀,G,W of return-machines §§3-5. Take Xₙ = Gⁿ X₀ with the applications left in place. Use B and P=B B of heights §§2,5. Write A(h) for its family of readings with h old fields and literal bottom P, a(t) for the least attainable h or infinity. Attaining a reading always requires an actual finite forward reduction.

For any finite term C with a single free name, allowed to use that name any number of times, for every n and every h,

    C[Xₙ] →* some A(h)   implies   C[X₀] →* some A(h).

Consequently a(C[Xₙ]) is nondecreasing in n. In particular returning the actual P at a later machine state is impossible unless the initial one can already return P. There is **no hypothesis on the receiver** here. This includes a halt reached only after an undecidably long run. No reduction of X₀ to G X₀, or the reverse, is assumed.

For the literal driver of return-machines §6, write u=A' A' X₀ and c=D(C_initial) in that note's notation, with D the inserted key expression. The choice of this expression, its computation cost and the table are arbitrary. For c =β K, write e for the first printed height of heights §§5-6 on the actual installation. Then

    e infinite  implies a(u) infinite,
    e finite    implies a(u)>e, allowing infinity.

For an approved driver the exact formula is a(u)=e+1 with infinity+1=infinity. In particular **no such spelling, or forward reduct of it, can attain a minimizing input**, even via a different or longer submitted proof. This excludes the actual family that can make a first cheap key arbitrarily late. No claim for every term merely beta-equivalent to a machine spelling. Extending an exclusion to all trials is the open problem.

## 2. A one-way comparison

A redex L N, L an abstraction, is protected if no single substitution of closed terms for its external names can make L and N both beta-equal to B. Count names from surrounding binders among the external ones. This is a semantic property of a selected occurrence. No decision procedure for the general test is used.

A protected round is a parallel step selecting only protected redexes. This includes a redex at the root and work below it in the same round if each meets the condition in the source. Write X ≽ Y if X reaches a common reduct with Y by protected rounds on the X side. The Y side may perform **arbitrary** work.

Under renaming or substitution protection survives. Compose any putative closing witness with the substitution. Independent reductions in the two halves also preserve protection since they can be replayed after closing. Thus projecting protected work over ordinary work leaves only protected work. For a common outer root on both paths use the reductions of body and operand and parallel substitution into their common images. For an outer root on only one path, its residual, if the root is selected on the protected side, remains protected by the independent reductions just noted. When the ordinary path takes a root and duplicates or erases a protected step inside its argument, use substitution in the protected step. Induction on the parallel steps, then paths, gives the rectangle. This is the two-component specialization rectangle with both components B.

The relation ≽ is transitive by putting a rectangle at the middle source. It holds in any finite context, since a protected step can be taken simultaneously at all surviving copies. Since B is normal, no protected round can change the literal P. In a reading A(h+1) the outer field C[z] is an open reduct of F_K(z). The old occurrence persists once under its neutral wrapper with no redex crossing the insertion, by heights §§4-5 and the reviewed T application rule. Hence any protected round on the reading is work on the field exterior plus a protected round on the old argument. This is still an A(h+1) by induction. Splitting the work on the old argument does not require the exterior to be a protected open step. Beta-reduction of the exterior at a fresh name suffices. The isolated argument is closed.

It follows that X ≽ Y transports every A(h) reading of X to Y. Use the rectangle at X between the protected arm and the reading and finish the arbitrary arm from Y. In particular a(X) ≥ a(Y).

## 3. Checking the actual machine

Use the join G X₀ →* W ←* X₀ of return-machines §4. Only the path ρ from G X₀ needs protection. This matters because the opposite arm ℓ performs computations on open suffixes.

Here are tests that exclude a term from becoming B under **any** closing substitution. It is enough to have one open reduct matching one of the following shapes.

* Two initial lambdas.
* An abstraction whose bound name is unused.
* λr.r T₁ ... Tₙ with n different from five.
* That same spine of length five with the last operand independent of r.

These shapes cannot be reduced to the normal B. The last operand of B is literally r r. Capture-avoiding substitution cannot create an occurrence of r in a field independent of r. The tests include I, a constant function, a unary projection λz.z π, every selector still waiting for a nonempty suffix of its arguments and every ordinary tuple λh.h t₁ ... tₛ with its fields independent of h. For a partially supplied selector with exactly one binder left the result is either I or an abstraction constant in that binder. This also covers single-entry control tuples and projections at arity five.

To apply these tests, take the indicated paths in the source construction. Use a fresh h for the head of each tuple.

1. G applied to X₀ is protected by G starting with two binders. Projecting the chosen control entry uses only a projection, a tuple and the selector supplies. After projection each component λg.Tree(λw.g (Z_q(w))) reduces to two lambdas by unfolding Tree to its first Node. Thus supplying the desired handler is protected even when that handler depends on the surrounding free names.
2. On the root side under the component, reduce the projection on Z_q(w)=Tree(λv.Box(C_q(w,v))) at the empty word. Every Tree opening consists of J J and the handler supply to λh.Node(...). Both operators have two initial lambdas. The projection, tuple and selector supplies are covered above. The final handler accepts the empty word, and its body already has the Box binder. Do not execute C_q.
3. On the child side the redex (λr.g (S_u r)) Z_j(t) may have g free. Its **operand** has a tuple reduct by the two Tree supplies, which suffices. This gives S_u (Z_j(t)). For each letter of u use the same protected Tree openings, projections and selectors. To compose the handlers under the binder, start at λv.Box(C_j(t,v)). Each new handler is λv.h (a v) with preceding h of the same kind. By induction every such operator reduces to two lambdas through the Box. The composition supplies are therefore protected even at free suffixes. For empty u this needs no composition. This gives the literal required component of W.

These are all contractions on ρ. No control transition, use of a marker as operator or reduction hidden in a raw tape computation occurs on this arm. Thus G X₀ ≽ X₀. Context closure and transitivity give the first statement, and C[Gⁿ(·)] gives the consecutive inequalities. The same proof applies to any later Xₙ reached through identities of this form. It makes no claim for unrestricted joins of state terms.

## 4. Checking the first ordinary header

Use the driver A'=λd x.query(x) (λm z.F_{D(m)}(d d (G x))). Choose the precise path from u to the open display with old argument A' A' (G X₀) and the literal marker. Supply d and x. The first operator has two lambdas and the second operand X₀ is a tuple. The initial query projects X₀, supplies its chosen component and descends the Tree for the fixed input word. These projection, Tree and selector steps are protected as in §3. Every composition supply for a letter or the final word during that descent can also be protected by the **operand**, a Scott word constructor with the empty case and all letter branches. For a nonempty alphabet this starts with at least two lambdas. With an empty alphabet only I occurs. Choose ordinary weak-head steps on the concrete word, so the compositions apply the pending handlers to concrete words. The remaining projection reads the root of Z, as in §3. The Box supplied to the receiver is a tuple. The receiver takes m while it has two binders, then takes I as the argument for z. Neither the marker nor the written field is internally reduced on this path. This verifies

    u ≽ F_c(A' A' (G X₀)) ≽ F_c(u).

The second comparison uses §3 under the context F_c(A' A' (·)). Thus every reading of u at a given depth is also attainable at that depth by F_c(u).

Fix c =β K. If a(u) were finite and at most e, the lower field bound of heights §5 would give

    a(u) ≥ a(F_c(u)) ≥ 1 + min(e,a(u)) = 1 + a(u),

a contradiction. With e infinite this already proves the formula. When e is finite, vᵢ attaining it gives P =β b(K). If u =β P, the matching ceiling of heights §6 forces a(u)=e+1. For an approved u, membership follows from the installed link. For a general nonapproved fixed point that membership is not assumed. The same statements hold for forward reducts, using monotonicity and the ceiling when applicable. Thus neither the original nor a forward reduct can minimize e=1+minᵢ(Nᵢ+a(xᵢ)). A different spelling may still be lower by backward steps.

## 5. Checks and limits

Backward.lean reuses the parallel proof in the earlier two-component test. PaidMarker.machine gives transport through iterates in arbitrary contexts starting from an arbitrary path on one side and a protected one on the other. PaidMarker.exclude checks the exclusion at every finite reading under the field descent hypothesis up to that height. Exterior is exactly the protected-step decomposition used in §2. Normality means parallel rigidity of B. These are explicit hypotheses. The structural tests on machine terms, actual paths, packet theorem and ceiling are ordinary arguments.

audit.py imports the de Bruijn machine and its witness path generator from experiments/resolution/return_machine.py. It checks the exact ρ path and first query, with the supplied small receiver replacing the full listing program, and verifies both endpoints. It never uses the unprotected opposite path as a certificate of protection. The independent predicate reduces a candidate half through its leading binders and tests only the four sufficient shapes above. A five-argument half of the same syntactic form and a redex restoring it test for false acceptance. Arity-five tuples test the last-operand case. Fifteen deterministic instances covered 5,265 contracted occurrences, with repetitions across tests. The unbounded conclusion comes from the structural proof. No census or universal computation was run.

This rules out a particular possible source for a minimum. It does not show all fixed classes have protected spellings. The open question for this route is whether a protected left comparison can be required without losing coverage away from K.
