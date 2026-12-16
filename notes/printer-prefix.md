# Fixed points that no finite printer prefix can certify

16 December 2026 · [Question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7771461824) · [Construction](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7771639852) · [Cut](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7771753362) · [Review](../reviews/printer-prefix.md)

Can a list program certify the fixed points to collapse using only earlier instructions? The motivation is the circularity of running a [decision valid after separation](gate-intervals.md#5-a-decision-on-all-fixed-inputs) to decide which links to allow **before** separation.

There is a closed operator with these simultaneous properties.

* Every fixed class obtained by an open fixedness proof at **any finite cut of the program** is the same class S. There is at least one such proof. One can change the entire representation and the proof when looking for a cut.
* One closed program injects **all closed β-classes** into its fixed points outside S. Thus no member of the injection has an open representative at any finite cut, even though each has a finite ordinary proof of fixedness. This remains an injection with divergent tags.

More generally the injection outside the classes with such proofs works for **every** stream program in §2 whose earlier link ends are themselves fixed at every later open prefix. This is an obstruction to that particular induction on the printer. It makes no assertion of infinitude for the different [coupled candidate](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/17d16f16c92004b8d452559516f180c16d493237/notes/overnight-coupled-r2.md#94-forcing-the-entire-program-and-a-copy-of-the-fixed-point). [TLCA 25](../research/problem.md) remains open.

## 1. A list with an arbitrary stream

All terms are finite, with equality modulo β alone. In open equations keep all indicated variables free. Write ⟨b,c,d⟩ = λh.h b c d using a fresh h. Let K₀,K₁,K₂ be the three selectors, I = λv.v, and r⁺ = r K₂. Write rⱼ for r after j such projections, starting at r₀ = r.

Use [A123 §2](finite-without-return.md#2-normal-generators) with the stream itself as index. Inside the scope of a fresh a set

    f₀ = λf g r y z.f f g r (a (r K₀)) ((f f g r⁺ y (g f g r⁺)) z)
    g₀ = λf g r.(f f g r⁺ (a (r K₁)) (g f g r⁺)) (g f g r)
    H(r,M,U) = f₀ f₀ g₀ r (a M) U,    G(r) = g₀ f₀ g₀ r
    B(r,M) = H(r,M,G(r)),             Jᵣ(M) = λa.B(r,M).

A finished forest is H with any finite tail, either G or a forest applied to a tail. The complete blocks are

    H(r,M,U) →* H(r,r K₀,B(r⁺,M) U),     G(r) →* B(r⁺,r K₁) G(r).       (1)

For a *canonical* forest starting at s, each index at level j must equal sⱼ by β, independently at each position. The root has level zero. Each forest in a tail has level one higher than its parent. The tail G has the level of the parent. No test of level by comparing terms is needed, so coincident or divergent indices cause no problem.

Three facts will be used, including at an open stream s.

1. **Realization.** Jₛ(sⱼ K₀) = Jₛ(sⱼ K₁). At level j expand the empty tail at the first input and the front at the second to get the same expression. Lift the equality one level at a time by front expansion.
2. **Cofinality.** Every reduct of Jₛ(M) can be continued under its binder to a canonical forest. Its payloads are reducts of M or of sⱼ Kᵢ up to β, i = 0,1. Take successive full parallel developments, completing every old exterior block after each wave. The half generators are normal. In the old indices and payloads take the development too. Formula (1) with independently reduced indices gives the required forms. Each wave thus extends the full development. The parallel triangle overtakes any given finite reduction as in A123.
3. **Transport.** From any finished forest reducing to a finished forest, every old wrapper a M survives as an individual wrapper with payload a reduct of M. The root index of the target is convertible to the root index of the source. Here the source may have **arbitrary indices**, even inconsistent ones. Factor by weak head steps followed by the restricted suffix as in [A123](finite-without-return.md#reading-a-finished-forest). The five-argument spine forces whole blocks at the stage root. Each block moves the old front into a new child and leaves the old tail. The root index is repeated. The suffix reduces the operands separately. Every old application of a child forest to a tail persists since its operator has no abstraction reduct. Recurse on these children in the smaller target. A source G has no payload to track. This argument also works with names open under any earlier wrappers.

In particular if a term equal to Jₛ(M) reaches a binder over a finished forest, its root index must equal s. Every payload there is equal to M or to a listed end sⱼ Kᵢ. Indeed join and complete from the canonical side by 2, then use 3 on the other side. This is an individual occurrence assertion, stronger than equality of scores.

## 2. What the open tests certify

Take a computable sequence of closed λ-terms Wᵢ with Wᵢ(u) equal to a triple with last entry u, **openly**. Set

    Pⱼ,ₙ(t) = Wⱼ(Wⱼ₊₁(…Wₙ₋₁(t)…)),         Pₙ(t) = P₀,ₙ(t)

for 0 ≤ j ≤ n, using the identity for the empty composition. At cut n the stream is s = Pₙ(t). Its first n pairs are the earlier ends. Its remaining pairs are tⱼ K₀,tⱼ K₁ starting at j = 0.

Assume for every n that both earlier ends at each i < n are fixed for Jₛ with t free. This requirement concerns their instances in **this** stream s. It does not demand one fixed spelling independent of the tail.

Use Church numerals ī, and the inlined successor σ(n) = λu v.u (n u v). Choose G₀(n) normal on the variable n with G₀(ī) = Wᵢ. As in A123 use a program computing the code followed by a term interpreter. Guard each application recursively by inserting n I I as operator on its two translated children. Put

    H₀ = λh n.G₀(n) (h h σ(n)),        Tᵢ = H₀ H₀ ī.                     (2)

Choose the guarded syntax with G₀(n) variable-headed, adding an outer n I I if necessary. Thus H₀ is closed normal with two initial binders. We have Tᵢ = Wᵢ(Tᵢ₊₁). The final closed operator is λx.J_{T₀}(x).

Call a class **liftable** if for some n and term Y(t) with no other free variable

    Y(t) = J_{Pₙ(t)}(Y(t))      openly,         X = Y(Tₙ).                (3)

These are fixed classes by substitution. In particular every final listed end is liftable by taking the cut after it.

**Open obstruction.** At s = Pₙ(t) consider a term with an open proof of fixedness. In a reduct one may enter the payload of any wrapper in any finished forest under its initial binder. One may repeat with that payload keeping all local names free. No finite path, including the empty one, can end in a term reducing to a label with **closed root index**.

Indeed at every step the chosen term represents a fixed point at s, or a later end with rigid head t. This follows by the last paragraph of §1 and the earlier-end hypothesis. A rigid t cannot reach a binder. A fixed point requires root index equal to s, impossible for a closed index by applying n tail projections to get t. This argument does not require the terminal label's payload to be closed.

## 3. A finite reduction can be read with an open tail

Given a finite reduction from Y(Tₙ), mark just the application H₀ H₀ in the substituted Tₙ at every occurrence. Do not mark the numeral argument. Marked generation j starts at n. Its only internal contraction gives

    λv.G₀(v) ((H₀ H₀) σ(v)),

marking the new H₀ H₀ at j+1. All other steps transport whole marks by substitution. No unmarked syntactic coincidence creates a mark. For N greater than every generation used on the path, change generation j to Lⱼ with

    L_N = λv.t,             Lⱼ = λv.G₀(v) (Lⱼ₊₁ σ(v))       (j < N).

Every marked firing becomes literal identity on this reading. Every exterior step is still a β-step. This gives a reduction from Y(Lₙ n̄) with exactly the indicated changes at the endpoint. The start equals Y(P_{n,N}(t)), by descending induction on the numerals. If (3) holds, the start is fixed for J_{P_N(t)} openly. No equality of the markings of two arms of an arbitrary join is asserted.

## 4. Rebuilding the stream inside a different recursion

Use the same f₀,g₀ under the binder of a as in §1. Write 0̄ for the Church zero. The following is literal syntax, with the parentheses on q H₀ H₀ important.

    D = λd q k a.q f₀ f₀ g₀ (q H₀ H₀ 0̄) (a (d d q k))
                              (q g₀ f₀ g₀ (q H₀ H₀ 0̄))
    X(b) = D D I b.

D is closed normal. Three head contractions give a binder over the initial forest with leading I in the stage, tail and two indices. Clearing those identities gives exactly J_{T₀}(X(b)). Thus every closed tag gives a fixed point.

**No X(b) is liftable.** From any reduct of X(b) one can continue to a finite chain of finished forests, going through a wrapper in each, ending in a literal X(b′) for a reduct b′ of b. To see this, start with the empty chain. At each wave take the full development everywhere and complete the old blocks as in §1. At the last gate the full development contracts D D and develops b. Finish the above head computation and the inserted identities without touching the new gate. This extends the full development and lengthens the chain by one. The waves are cofinal by the same parallel triangle. Unlike a mere existence of old slots, this specifies the literal final call.

Suppose (3) gives X(b). Join and continue as just described. On the arm from Y(Tₙ) use §3. The changed positions in the chain are whole occurrences of H₀ H₀. None lies in the normal generators or crosses a wrapper, stage or tail boundary. In detail an application of the two closed halves cannot contain the free local a. The only applications passing out through its enclosing binder on the chosen chain are in the surrounding wrapper structure, with the preceding local name free. Within the terminal X(b′), the only redex outside b′ is D D, and D has four initial binders whereas H₀ has two. Consequently the open reading still reaches a chain of finished forests, possibly with arbitrary indices, ending in X(b″). The altered tag can contain t. The latter term still reaches a label with the **closed** index T₀, contradicting §2. In particular no listed end is equal to any X(b).

**Different tags.** If X(b) = X(c), then b = c. Here is the smaller-join argument including unfinished stages. Suppose otherwise and choose a common reduct of least node count. If it is an application then the last arguments are reducts of b and c respectively. Indeed up to the third head contraction the outermost argument stays pending, and from then on the root is a binder. This follows by exact head factorization. Thus the common reduct must expose the binder. Its body is a common reduct of two initial stages with the leading identities just described.

In this comparison the old wrapper on one side must have a payload join with the opposite input or a listed end at a proper subterm of the common reduct. Use the argument of [A139 §2](fixed-traces.md#2-two-positions-inside-one-output). For precision, each stage after any number of full blocks is

    f₀ f₀ g₀ r (a M) U

with the possible initial I at the very front. The leading I, if present, merely adds a preliminary head step with one extra operand. Until the wrapper is consumed, the immediate operator is an application with last argument a M, up to internal reductions. After consumption and before supplying U it is a binder. These shapes survive the inner suffix of exact head factorization. Against another application strip both last operator arguments and cancel the free a to get the payload join if that was the selected front. Otherwise follow the selected tail. Against another binder open the two binders at the same fresh name. Each body is the next stage with the previous wrapper in the first child and the new name in place of the final tail. Follow the wrapper in these smaller bodies if it was in front. An already selected tail always stays in the outside operand until the whole block finishes, at which point its selection moves with it.

In tails an application with a stage operator reduces separately in its two children. Its operator cannot meet one still able to reach a binder. Thus an opposing G must have finished its three head steps, and any leading identity, before this comparison. The new child on that side has a listed payload. A pending tail name cannot match the application. In each recursive comparison the new common term is a proper subterm, allowing fresh renaming under a binder. The initial indices with leading I are convertible to T₀ and all subsequent indices are the appropriate projections. No normalization of these indices or of the tag is used.

Since printed ends were excluded above, the smaller join must be between X(b) and X(c) themselves. This contradicts minimality. Congruence gives the converse, proving the injection.

## 5. Collapsing exactly the liftable part to a single class

Here is a computable sequence meeting all hypotheses with just one liftable class. Let S(s) be any uniform open choice for Jₛ, for example by self-application. Schedule all finite data consisting of j, a term Y(u) and a proposed finite conversion for the **first** equality of (3) at cut j. Schedule each at an i ≥ j. This needs only a computable enumeration with dummy stages.

At stage i the syntax of the earlier W's is available. Check the conversion at j with u free, including closure in all other variables. No check involves Tⱼ or a proposed closed representative. On a pass set

    Aᵢ(p) = Y(P_{j,i}(p)),         Cᵢ(p) = S(Pᵢ(p)).

On a failure set both to Cᵢ(p). Thus both are fixed for J_{Pᵢ(p)} openly. To make the whole **current** triple available to the tests use a fixed point with parameter t,

    Wᵢ(t) = Θ (λp.⟨Aᵢ(p),Cᵢ(p),t⟩).

Here Θ is any closed fixed point combinator with the law at a free input. This defines Wᵢ by ordinary finite syntax with t abstracted. Its last entry is t by β. The computation of its code uses only the earlier codes and a finite proof check. The actual installation of Θ, rather than using just the tail t as p, is essential.

Indeed at a later cut N > i substitute p = P_{i,N}(t). The triple at i then has first two entries Aᵢ(p), Cᵢ(p) by the fixed point equation, both fixed at P_N(t). This proves the earlier-end hypothesis. On installation p = Tᵢ, each successful test links Y(Tⱼ) to S(T₀), by §1 and fixedness. Conversely S(T₀) itself lifts at cut zero. Hence all and only the liftable classes together form that one class, and the injection of §4 lies wholly outside it. There is no assertion that the injection exhausts the other classes.

This construction faces a stronger obstruction than failure to lift a particular spelling. Even changing **every** fixed point proof and representation of X(b) cannot produce the requested open proof. The two uses of H₀ protected under q in D explain the failure. The finite tail changes running H₀ H₀ calls. It leaves a program that rebuilds such a call later from its separate halves.

**Changing the implementation.** Replace the separated halves H₀ in D by a free h. The resulting Dₕ Dₕ I b is openly fixed for J with stream h h 0̄. Specialization gives X(b) itself. Thus this broader test already sees the whole injection at cut zero. It cannot be added as a collapse rule while retaining the earlier-end hypothesis of §2. The next question is whether one can isolate just one protected solution using a different induction for these proofs.
