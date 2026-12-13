# Boxed fixed classes · 13 December 2026

[Issue 98](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/98). Route: freeze applications, prove reset and simulation, characterize the fixed image by reset, then try to separate or exclude tagged and canonical points. Test normal outsiders and pull observers back to the original problem.

**Result.** For each closed F, the fixed classes of the C003 function are exactly the fixed classes of D_F passing a single test X E =β I. This subset has the same cardinality as S(F). Every C002 tag and every decoded C012 candidate for D_F fails the test, even after arbitrary β-equivalent replacement of the program in the decoder. Infinitely many normal fixed classes also fail. The two-to-infinity question on this subset is equivalent to [Q001](../research/questions/Q001.md).

## Construction and proof

All terms are finite and pure. Use only β, with fresh bound names. Unless a free variable is indicated, inputs and programs are closed. Use I = λx.x, E = λu.I and B(z) = λs.s z. The latter is [C003](../research/claims/C003.md)'s pack. E is closed, normal and contains no η-redex. B(z) E → E z → I even for z = Ω, and B(z) I → I z → z.

Port of [Wrap](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/blob/294f5af050ea2ae89a810dd3f75feb0ab30ee15e/formal/FrontierResearch/DeedProbe/Wrap.lean) and its [compiler](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/blob/294f5af050ea2ae89a810dd3f75feb0ab30ee15e/formal/FrontierResearch/Compiler.lean). With fresh d, freeze leaves variables unchanged, commutes with abstraction and replaces each application M N by d (freeze M) (d (freeze N)). Delay h abstracts d over the frozen h. Induction gives delay h I →* h. All new applications have variable head. A frozen application ends in an application, so no abstraction over a frozen body forms an η-redex.

    W(h) = λp.p E (delay h) I p
    H_F  = λp.B(F (p I))
    D_F  = W(H_F)

W is a closed normal abstraction with neutral body headed by p, hence a deed. The final p cannot form an η-redex because p already heads the prefix. These are the only two uses of p in W. No restriction applies inside h. For example even freezing two applications duplicates d. [C024](../research/claims/C024.md) fails its input bound. The order-three and internal duplication restrictions of issue 80 are not assumed.

Write R(X) for X E =β I. On any such X, W(h) X =β I (delay h) I X =β h X. Thus D_F B(z) =β B(F z). An arbitrary closed observer h on boxes agrees there with the deed W(h). An observer g on payloads uses W(λp.g (p I)). Conversely substitute B(z) for the input to any deed. For tuples wrap the first argument of a curried observer, leaving the other arguments to ordinary application. No global equality of observers follows.

If X is fixed by D_F and R(X), then X =β B(F (X I)). Applying both sides to I gives X I =β F (X I), hence B(X I) =β X. Conversely any representative convertible to a box passes R. Congruence now gives mutually inverse class maps z ↦ B(z) and X ↦ X I. For [C003](../research/claims/C003.md), every fixed X is convertible to B(read X) with read X fixed by F, and every fixed payload packs to a fixed point. This proves equality of the two subsets in the same β quotient. Literal syntax is irrelevant: I B(z) is an application. Reset alone is weaker off the fixed set. For example λs.I passes but cannot join any box, since all box reducts retain the bound head applied to one argument.

For F = λx.I or λx.Ω the sole boxed fixed class is respectively B(I) or B(Ω). Ω denotes (λx.x x)(λx.x x). For F = I all boxes work and projection separates distinct normal payloads.

## Three exclusions checked in Lean

1. [C002](../research/claims/C002.md). Append E to its tagged loop. The Head.Mark invariant survives every parallel reduction with the rigid numeral tag. A common reduct with I would be I by rigidity. A marked abstraction has marked body, impossible for a lone variable.
2. [C012](../research/claims/C012.md). For **any** G, if one decoded sol(G,i) passes R, every G-fixed point passes R. Track the seed through application to E. The only reduct of I is I, which contains no seed. Recurrence.exactTransfer therefore permits cutting every surviving call at a common finite depth with an arbitrary boxed payload x. Tail.truncClosed identifies the decoded cut with G applied k+1 times to x. Thus this iterate applied to E gives I for every x. A fixed x gives R(x). For G =β W(h), the first exclusion contradicts this. This proof needs neither a collision nor distinctness of decoded terms.
3. Put Nᵢ = λa b c d.a wᵢ d for C002's distinct closed normal numerals. Then Nᵢ E →* λb c d.d, different from I. Consequently W(h) Nᵢ →* Nᵢ for every h. Normality and literal comparison separate all indices. The tempting variant λa b c d.d A B C d instead unfolds to a self-call with three extra arguments and gives no such proof.

## Which sequences help?

Let Tᵢ(G) be [C014](../research/claims/C014.md)'s padded candidate. Tᵢ(D_F) always misses. B(Tᵢ(F)) always hits. Separation of the second family is precisely separation before packing. Similarly the actual C003 encoded loops for F represent boxes of their decoded solutions. Applying C003 to D_F instead encodes the larger set one layer deeper.

* [C008](../research/claims/C008.md) applies on the payload side by composing each observer with packing. A varying observation with a recurrent or missing-subtree representative gives infinitely many boxed classes. The reset observer itself is constant there. On all D_F points it distinguishes N₀ from any box and yields normal results, even for constant F. This use proves only total infinitude.
* C012's two-probe condition on F suffices. On D_F, taking the reset test of a candidate is distinct from finding a left inverse. For constant F the deed already identifies B(I) and B(Ω), excluding a global left inverse.
* Starting C014 at B(Ω) gives D_Fⁿ B(Ω) =β B(Fⁿ Ω) by induction. Varying on these boxed ranges means varying on B(Fᵏ X) over all closed X at each k. Pull back the observer and retain the uniform threshold on payloads. Starting at Ω itself leaves Ω at the head with appended arguments by induction. It cannot reset by confluence. Testing that orbit does not test the boxed hypothesis.
* For [C022](../research/claims/C022.md)'s C, packing the canonical class and all reversed-loop escapes gives distinct boxed fixed classes of D_C, as does packing the further family of [A055](../research/approaches/A055.md). In contrast no canonical choice Y D_F is boxed, for any F. Here is an ordinary proof. With fresh f the open law Y f =β f (Y f) and confluence give a reduct f M with M =β Y f. [Weak head factorization](../formal/FrontierResearch/WeakHead.lean) exposes f M′ with M′ =β Y f, since below-head reduction preserves that spine. Repeat on M′ and each successor. Substitute D_F for f. Each finite weak head segment still runs under substitution and pending arguments. Contracting D_F at the exposed head adds E, delay H_F, I and the successor itself as arguments to that successor. This yields an infinite deterministic weak head path, even starting with E pending. Convergence to I would give a finite path to an abstraction by the same factorization, impossible. This uses the open law, not merely fixedness at D_F.
* [Issue 97](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/97) studies observers reaching specific C022 targets. Any such hypothesis on two boxed fixed points pulls back unchanged to F, and any payload observer can be implemented as above. No existence of such a map follows from wrapping.

**Question answered negatively below.** Can a collision of Tᵢ(F), Tⱼ(F) force all closed observers on two F-fixed points to agree modulo β, even when every varying observation has only nonrecurrent universal representatives? This would suffice by taking the identity. The argument above only transfers a seed-free result such as I. It gives no transfer for arbitrary representatives.

## Coverage

[Basic](../formal/FrontierResearch/DeedBox/Basic.lean) proves syntax, forcing, execution, simulation, reset characterization, quotient isomorphism and C002 exclusion. [Escape](../formal/FrontierResearch/DeedBox/Escape.lean) proves decoded exclusion and normal outsiders. [Controls](../formal/FrontierResearch/DeedBox/Controls.lean) compares C003, checks all constants and identity, and contrasts the padded families. Lean states β-conversion for execution. Directed calculations, canonical exclusion and applications of the observer criteria above are ordinary arguments. Run [the scoped check](../results/deed-box/check.sh) with sh from the root. No shared audit or registry edits.

## Follow-up on the original padded sequence

Plan: check A047 against the literal candidate and C025. Derive a one-seed restriction by converting both collision equations to the same index before cutting. Apply it to arbitrary varying observers, and test the converse with a constant observer.

**No.** The earlier question overlooked [A047 §4](../research/approaches/A047.md#4-make-the-entire-padded-sequence-agree). Its counterexample applies to these exact candidates. Even equality of **all** candidates does not imply agreement. Take the identity observer. The following argument adds a one-index restriction and shows why even simultaneous persistence cannot finish the proof.

### One collided index suffices

Write G = pad F U and Tᵢ = sol G i. A seed at i means the literal closed subtree Rᵢ = Vᵢ Vᵢ of the compiler for G. A term avoids it if every reduct can reduce further to a term containing no such subtree. Retention means there is a reduct all of whose reducts contain it. These conditions are classical negations. There is no claim about a particular occurrence surviving.

Suppose i ≠ j and Tᵢ =β Tⱼ. Let X be any F-fixed point and W any representative of H X. **If W avoids Rᵢ alone**, there is an n such that H(Fⁿ y) =β W for every closed y. This is stronger than constancy on fixed points.

Proof. By [axes](../formal/FrontierResearch/Probes.lean#L344), at some positive depth d a binary term v satisfies v(y,Tⱼ) =β Gᵈ y =β v(Tᵢ,y) for every closed y. Replace Tⱼ by Tᵢ by congruence **before** tracing the two computations. Both H(v(X,Tᵢ)) and H(v(Tᵢ,X)) are convertible to W. Now [uniformCut](../formal/FrontierResearch/Tail.lean#L141) applies with both index parameters equal to i. It has no distinctness premise. The same avoidance proof works twice and X is its own preimage at all depths. Hence for some m, H(v(Gᵐ y,Tᵢ)) =β W uniformly in y. Use the first axis again to obtain n = m+d, since G =β F. Interchanging indices gives the other test. The initial distinctness was essential only for obtaining the axes.

If H varies on the image of every iterate, W must therefore retain **each index that collides with any other index**. This applies in particular if H separates two fixed classes. For any finite list of such indices, join their retention witnesses by confluence. Every further reduct contains all the listed seeds together. For distinct indices these are disjoint redexes since the halves are normal and the tags differ. With infinitely many collided indices the number of redexes is thus eventually above each fixed bound in the directed set of reducts. No single finite reduct contains infinitely many seeds. This argument does not quantify over arbitrary noncofinal strategies.

### Exact counterexample and Lean boundary

Use [A047](../research/approaches/A047.md)'s classifier C with index program E. The three hypotheses of [Table](../formal/FrontierResearch/DeedBox/Collision.lean) are supplied as follows.

1. For **fresh a**, E a =β C(E a). Indeed E a reduces to T(w(a),q(P)) in A047 notation, with P literally (λz.C) U. The self-description computes q(P) from the fixed template numeral only. With w(a) untouched, unfolding that T gives P T and then C T. This proves the open law, without inferring it from all closed instances.
2. At the kth index, w(tₖ) reduces to the kth normal tag. Thus the first endpoint is convertible to Tₖ, using code for unreduced P throughout. This is exactly [candidate](../formal/FrontierResearch/FiniteIterates.lean#L165).
3. The second endpoint uses d tₖ reducing to t₀, hence is convertible to T₀.

The classifier equates the images of each linked pair. Since the candidates are fixed, Tₖ =β T₀. The open law supplies [C025](../research/claims/C025.md)'s uniform comparison bound by substitution in a single finite join. Its escape theorem gives infinitely many pairwise distinct fixed classes outside all literal endpoint classes, hence outside the entire candidate sequence. The identity distinguishes them. Nevertheless every finite batch of seeds persists in every representative of every varying observation on every fixed point, including the missed classes. Conversely a constant observer returning one such point also has this persistence, so persistence cannot certify variation either.

[Collision.lean](../formal/FrontierResearch/DeedBox/Collision.lean) checks the single-index theorem and finite batches unconditionally under the displayed collision and observation hypotheses. It proves collapse, separation outside the family, the combined obstruction and the constant control **given Table**. Construction of E and verification of Table above are ordinary proofs using A047, not a Lean existence theorem. The counterexample was already in the repository. It has infinitely many fixed classes and does not answer Q001.

**Next question.** In a hypothetical finite counterexample above one, all but finitely many indices collide by pigeonhole. Can one force a varying observer with some fixed output admitting reducts with bounded redex count cofinally? The batch theorem would rule this out under finiteness. A047 excludes deducing such an observer from two points and a collision alone.
