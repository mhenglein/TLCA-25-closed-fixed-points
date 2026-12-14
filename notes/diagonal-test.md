# Paired histories for a diagonal classifier

14 December 2026 · [A127](../research/approaches/A127.md) · [Issue 139](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/139#issuecomment-7704143672) · base `578ff7a7d135b590538887f32ee0fb06763d5d8e`

## Plan before formalizing

Use the [original closed β question](../research/problem.md) and the [test in A124 §6](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/f10dfbd149d55bdf483b864e946befb972b6a541/notes/two-coordinate.md). Seek a closed C with exactly the diagonal kernel and a ≠ b satisfying a = C a b and b = C b a. Also test whether one closed V can recover partners. Work with the literal [C021](../research/claims/C021.md) list implementation. No extra conversion rule or bound on all representatives is available.

First allow the two inputs to change at each depth. Require Xᵢ = C Xᵢ₊₁ Yᵢ₊₁ and Yᵢ = C Yᵢ₊₁ Xᵢ₊₁. Build literal programs with increasing initial delays. Stop adding diagonal pairs at any first proof X₀ = Y₀, while always including the diagonal of the common label. In a stopped list require an actual finite set of sources for comparisons with printed pairs. Merely knowing there are finitely many endpoint classes would leave a gap. Use [A047](../research/approaches/A047.md) to project a directed comparison from a delayed program to a cheaper comparison at the next depth. Test both a common endpoint with a diagonal and a direct comparison. Use the finite source bound only after a stop. Without a stop test for repetitions and collisions between histories.

Check the delayed calculation, exact list hypotheses and descent in Lean. Keep compilation, search and the existence of the self-referential programs separate unless checked. Seek independent readings of the stopping argument and the implications for actual fixed classes. In particular test whether a whole history can be replaced by a stationary pair.

## 1. What survives at every depth

Write = for β-conversion on closed finite terms, except for the explicit open test in §7. Write →* for forward reduction, also under binders. Let ⟨x,y⟩ = λs.s x y with a fresh s. There is a **single closed binary C** and a closed k with

    C x x = k
    C x y = C u v   iff   (x = u and y = v) or (x = y and u = v).      (1)

For that same C there is a computable family of closed terms Xⁿᵢ,Yⁿᵢ for n,i ≥ 0, satisfying

    Xⁿᵢ = C Xⁿᵢ₊₁ Yⁿᵢ₊₁,      Yⁿᵢ = C Yⁿᵢ₊₁ Xⁿᵢ₊₁.                    (2)

**All entries in both arrays together represent different classes**, and all differ from k. The two sides have different uniformity properties. The Y entries of each history have one open rule generating them. No instance of *any* open rule of the form in §7 gives even one X entry.

For T(x,y) = (C x y,C y x), the first steps in any row read

    (X₂,Y₂) ↦ (X₁,Y₁) ↦ (X₀,Y₀).

T preserves unequal pairs and is injective on them by (1). Continue forwards from index zero. No repetition can arise, since cancelling enough forward steps would give a repetition in the displayed half. The same argument excludes a meeting of two extended histories, even after interchanging both coordinates in one of them, since T commutes with interchange. Thus T has countably infinitely many disjoint orbits indexed by the integers off the diagonal. This is an assertion about pairs. Encoding T with the Church projections produces a closed unary operator with the same orbits on encoded pairs.

The target in [A124 §6](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/f10dfbd149d55bdf483b864e946befb972b6a541/notes/two-coordinate.md) is a **stationary** unequal pair for T. Such a pair would give a proper two-cycle of the different map (x,y) ↦ (y,C x y), which has just the stationary pair (k,k). None of (2) supplies that stationary pair.

[Family.histories](../formal/FrontierResearch/DiagonalTest/Family.lean) is the joint Lean implication from precise program and search hypotheses. The ordinary proofs below supply the programs. [Review and checks](../reviews/A127.md) distinguish these scopes.

## 2. What a printed pair must do

Use the literal [C021 list](../research/claims/C021.md) with parameters c. Write J(M) for its output abstraction with M already supplied, as in [LiteralReturn.Program](../formal/FrontierResearch/LiteralReturn/Program.lean). The closed application of its classifier to M contracts to J(M) in one step. Put C x y = J(⟨x,y⟩), using this literal representative inside comparisons. The closed binary map that applies the classifier to the pair represents this operation.

Take I = λx.x and let k be the **application** of the classifier to ⟨I,I⟩. At index r arrange that the two endpoints reduce to

    ⟨fᵣ,fᵣ⟩    and    ⟨I,I⟩.

In addition, if either endpoint reduces to any actual pair ⟨u,v⟩, then both u and v must be reducts of its specified source fᵣ or I. The two reductions may be different. This is [Prints](../formal/FrontierResearch/DiagonalTest/Steps.lean) for the set S of all sources. Every z in S satisfies C z z = k by realization of that link. Always include k itself in S. Section 5 constructs these particular endpoints.

Count parallel β rounds on one side. Each round contracts a selection of redexes from the start of the round, inner ones first, and may idle. Write x ≼ᵣ y when some common reduct can be reached from x in at most r rounds. There is no limit on the y side. The [rectangle argument](../formal/FrontierResearch/Directed/Budget.lean) gives

* x ≼ᵣ y and y ≼ₛ z imply x ≼ᵣ₊ₛ z.
* If x ≼ᵣ y and x →* u, then u ≼ᵣ y.

From C x y ≼ᵣ C u v the [directed projection](../formal/FrontierResearch/Directed/Project.lean#L145) supplies a comparison of ⟨x,y⟩ against ⟨u,v⟩ or a literal endpoint with the same left budget. Every reduct of the left pair is a pair, with the same budget available on each component. The source requirement above now gives

    (x ≼ᵣ u and y ≼ᵣ v)    or    (x ≼ᵣ z and y ≼ᵣ z for some z in S).   (3)

See [Steps.read](../formal/FrontierResearch/DiagonalTest/Steps.lean). In the second case the left output equals k. The proof does not combine two reductions from z at a claimed cost on the left. In particular C x y = C y x iff x = y, **even for a stopped list**. With every diagonal represented, (3) and realization give (1).

## 3. Paying for one descent

Suppress n. Write hᵢ > i for a computable sequence of delays. We use literal terms with two properties.

* Xᵢ is [Delay.point](../formal/FrontierResearch/Directed/Delay.lean) for hᵢ and a closed program Fᵢ. We require Fᵢ Xᵢ →* C Xᵢ₊₁ Yᵢ₊₁ with those actual representatives.
* Yᵢ ≼₅ C Yᵢ₊₁ Wᵢ with Wᵢ = Xᵢ₊₁. The first entry on the right must be the specified Yᵢ₊₁. The second may be a different program.

These imply (2). The delay consumes hᵢ rounds before any abstraction can be reached. In detail, the initial term is a chain of hᵢ applications to I, followed by two normal arguments. The head starts with hᵢ unused binders around a normal term. At each of these first stops, only the first spine redex can change anything. [Delay.spent and restart](../formal/FrontierResearch/Directed/Delay.lean#L146) leave a term reducing to Fᵢ Xᵢ.

Suppose Xᵢ ≼ᵣ Z and Z ≼ᵦ C U V. The common reduct is an abstraction. Deduct the compulsory rounds, then force the remaining left program to its specified output at no extra cost. For some r′,

    C Xᵢ₊₁ Yᵢ₊₁ ≼ᵣ′ C U V,            r′ + hᵢ ≤ r + b.                (4)

Apply (3). If Xᵢ differs from k, only Xᵢ₊₁ ≼ᵣ′ U is possible for the first entry. This also follows if Xᵢ₊₁ differs from Yᵢ₊₁. If U = V = k, the first entry compares to k or some source, hence to an element of S in either case. Whenever b < hᵢ this strictly decreases the left cost. See [Cost](../formal/FrontierResearch/DiagonalTest/Cost.lean).

## 4. Why a stop is impossible

Assume for now that S is finite as a set of **terms**. Suppose Xᵢ = Yᵢ. By (2) and the reversal test after (3), the two entries agree at every later position. Whenever Xⱼ = k at a later position, both entries there equal k and C k k = k propagates that value backwards to i.

If Xᵢ differs from k, no later X can be k. Choose j ≥ max(i,5). Start with any finite comparison Xⱼ ≼ᵣ Yⱼ, available by confluence. The second property in §3 with b = 5 and the first case of (4) give a strictly cheaper comparison with Yⱼ₊₁. Repeat. This is impossible, so Xᵢ = k. The argument applies at every later position as well. It handles a possible tail of equal entries that never occur on the list.

Now for each literal z in S equal to k, take one comparison z ≼ᵦ C k k. Take a common bound b over this finite selection. No procedure deciding which sources equal k is needed. Choose j ≥ max(i,b) and start with Xⱼ ≼ᵣ k. With a current comparison against z in S, its target necessarily equals k, so (4) gives a strictly cheaper comparison at the next position against another member of S. Again this cannot continue. Thus even **one** equality in a row is impossible on a finite active list. See [Stop.finiteStop](../formal/FrontierResearch/DiagonalTest/Stop.lean).

The proof does not assume the list stays finite when there is no equality. It needs finiteness only in the second descent after a reported hit.

## 5. Producing the programs

These are effective constructions of finite syntax. We give the ordinary code argument as the input to the Lean theorem. Nothing here reads the code of an arbitrary λ argument.

### A delay generator for fixed classifier parameters

First take arbitrary closed parameters c, even if their application may diverge. Use Church numerals t₀ for zero and tᵢ₊₁ = s tᵢ with s the closed successor. Keep these unreduced expressions in the syntax. The list indices in the next subsection are separate. Use the Turing fixed point combinator Θ = D D with D = λx y.y (x x y).

For row n take a program Gₙ to be specified. With G = Gₙ write

    R = Θ (λr t.classifier(c) ⟨r (s t), G (s t)⟩)
    Yᵢ = R tᵢ
    Fᵢ = λw.classifier(c) ⟨G tᵢ₊₁, Yᵢ₊₁⟩               (w unused)
    Xᵢ = Delay.point(h(n,i), Fᵢ).

Require G tᵢ →* Xᵢ for every i. This is [Build.Generates](../formal/FrontierResearch/DiagonalTest/Build.lean). Unfolding R takes two contractions for Θ, two for its body and one for the classifier, giving literally C Yᵢ₊₁ (G tᵢ₊₁). The last argument is convertible to Xᵢ₊₁. Its evaluation time is **not** charged to these five steps. Also Fᵢ Xᵢ reaches the required literal output by discarding w, generating Xᵢ₊₁ inside the pair and contracting the classifier. [Build.five, shortSide and openProgram](../formal/FrontierResearch/DiagonalTest/Build.lean#L34) check these assertions.

Here is a construction of Gₙ, uniform in c and n. Use an ordinary partial recursive program with index e on numbers n,i. From any proposed e write a closed λ program G(e,n) on Church numerals. It simulates that program on n and its input i. On receiving the code of a finite closed term A it returns A by **forward** reduction. For precision, have the arithmetic computation supply the normal tree representation q(A) = dataTerm(compile A) of [Factor](../formal/FrontierResearch/Factor.lean#L117). One can first return the Church numeral of the syntax code and then construct q(A) by a primitive recursive fold of the finite compiled tree. At a leaf use its variable for S, K or I, and at a node use the application variable on the two subtrees, beneath the four binders. The arithmetic and tree construction need only be β-correct on successful inputs. The result q(A) is normal, so confluence gives a forward reduction to it. Apply it to the four closed decoding constants of [Generator.decodeRed and compileRed](../formal/FrontierResearch/Generator.lean#L52) to reach A itself. This uses the usual effective representation of partial recursive functions on Church numerals. For example, one can iterate a machine step on an encoded configuration, branching on its halting bit with the unused branch under a binder. The fixed point for this loop unrolls once per step. Input normalization is available also for tᵢ.

Given e, the numerical program to be simulated does the following on n,i.

1. For each m < n and j ≤ 2i obtain the codes of Xᵐⱼ and Xᵐⱼ₊₁ by the proposed program e. Construct Yᵐⱼ₊₁ directly from G(e,m). Search for a finite forward reduction from Xᵐⱼ to the literal C Xᵐⱼ₊₁ Yᵐⱼ₊₁. Record its length bₘⱼ, which is also an upper bound in parallel rounds.
2. Take h(n,i) to be one more than the maximum of i and all recorded lengths. At n = 0 this is i+1.
3. With G = G(e,n) print the syntax code of Xᵢ in the display above. Only the *program* G is inserted at the next position. This step calls no further evaluation of e.

Fix deterministic search orders. The parameter theorem (s-m-n) specializes the program text with c and e by writing those finite constants into one fixed algorithm. This gives a total computable transformation on program indices, even though running the produced program might a priori diverge. Use [Kleene's recursion theorem with parameters](../sources/README.md#simultaneous-labels-and-retraction) to take an e computing the specified partial function. We need equality of computations, with no syntactic identification of two programs.

Induct on n, simultaneously for every i. At zero all syntax can be printed directly. When it has been printed for an entire row, the decoder property gives G(e,n) tᵢ →* Xᵢ at every index in that row. Thus §3 gives the forward reduction required by the searches of every higher row, using the already justified computation at j+1. All finitely many searches for the next n finish. This proves totality and the two requirements of §3 for all rows. It also proves [BudgetOrder](../formal/FrontierResearch/DiagonalTest/Family.lean), since h(n,i) strictly exceeds each bₘⱼ. The induction did not run any classifier search. Indeed the required reductions stop at its **literal abstraction**.

### The list and the stopping test

For each proposed list program, use the preceding total algorithm to enumerate the row terms. Dovetail searches for finite β-proofs of

    Bad  iff  Xⁿ₀ = Yⁿ₀ for some n.

For example, enumerate n and proof codes and check the finite steps with those exact endpoints. The search runs for unbounded time if there is no proof. Use only its **first r machine steps** at list index r.

Use the Church numeral zero as the initial list address, successor as the list step and the constant-zero map for the other end. Thus on both kinds of actual address the selector receives a term converting to a numeral. Choose a computable enumeration of closed syntax M₀,M₁,… covering all terms, and a closed decoder V whose application to a numeral of value r ≥ 2 gives Mᵣ₋₂ up to β. Use the decoder above or the [enumeration of A124](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/f10dfbd149d55bdf483b864e946befb972b6a541/notes/two-coordinate.md). Set

    f₀ = I,     f₁ = k,
    fᵣ = I       if r ≥ 2 and Bad has been reported in r steps,
    fᵣ = V tᵣ    otherwise, for r ≥ 2.

The expression V tᵣ includes the **literal** address. Always use I on the other end. To ensure the source property of §2, let E be the list enumerator

    Θ (λe t.(select t) B₀ B₁ B₂ t),

where select returns the three-way projection choosing the indicated case. B₀ is the constant function returning ⟨I,I⟩. B₁ ignores its argument and returns ⟨k(e),k(e)⟩, where k(e) is the application of the classifier with list enumerator e to ⟨I,I⟩. B₂ ignores its final argument too, returning ⟨V t,V t⟩ using the already bound t. At 0 choose B₀ and at 1 choose B₁. At r ≥ 2 choose B₀ for a report and B₂ otherwise. These are finite templates before binding e,t. The actual k uses E. The selector sees the same numeral zero also at an unreduced partner address. The choice of B₀ there makes its literal syntax independent of that address. Thus address one links the actual pair ⟨k,k⟩ to ⟨I,I⟩, giving C k k = k even after a stop.

With the three branches replaced by distinct variables, applying the projection selects the correct variable up to β. By [Dispatch.select](../formal/FrontierResearch/LiteralReturn/Dispatch.lean#L18) this gives a weak head path to the chosen branch after substitution. The three variables can use the first three of the 16 available indices in Dispatch.Builds. Any reduction to a pair must have consumed both the outer address and the last dummy argument. At either earlier stop the root is still an application. Hence [Dispatch.stops](../formal/FrontierResearch/LiteralReturn/Dispatch.lean#L72) gives an actual reduction from the selected pair. [List.source and prints](../formal/FrontierResearch/DiagonalTest/List.lean) then give the required common source for the two coordinates, including for arbitrary reductions under the unchosen binders.

Finally, the search must refer to **these actual list parameters**. Given a proposed numerical index p for the bit function, compile a call to p on r into select. Concretely take a fixed λ simulator for the universal partial recursive function on two Church numerals, insert the numeral for p and supply the address as the second argument. Use numeral tests to select one of the three projections on successful computations. The compilation never evaluates p. This fixes the syntax of E and hence c. Produce the numerical program searching for Bad using the preceding uniform construction for that c. Return an index for the function of r simulating this search for r machine steps and returning the report bit. This is a second total computable index transformation. Apply the recursion theorem to it. At the fixed point it returns exactly the indicated bit for every r, since the search simulation is bounded. The running time of p itself plays no role. Neither compiler executes its own search to write its syntax.

If Bad holds, take r₀ ≥ 2 by which it was detected. Then S is literally the range of the finite list I,f₀,…,fᵣ₀₋₁, including k and any earlier V tᵣ that were selected. Each source is linked to I. The row witnessing Bad contradicts §4. Thus the list continues, every closed term is represented, and (1) holds. No Xⁿᵢ can equal Yⁿᵢ since this would propagate backwards to depth zero by (3). If an entry equals k, its input pair has the same output as (I,I). By (1) both inputs are I or they agree with each other. Either case gives the excluded equality at the next position.

## 6. No two entries meet

First suppose a sequence of closed Uⱼ admits, for a fixed b and arbitrary closed Vⱼ,

    Uⱼ ≼ᵦ C Uⱼ₊₁ Vⱼ      at every j ≥ 0.                               (5)

No Xⁿᵢ equals any Uⱼ. Indeed equality would propagate to the next first entries by (1) and (2), since the generating pair for Xⁿᵢ is unequal. Move both indices ahead until the X index is at least b. Start with a finite comparison at the new position. At every step (4) and (3) strictly lower the left cost against the next U. This is [History.bounded](../formal/FrontierResearch/DiagonalTest/History.lean). In particular, use Uⱼ = Yᵐⱼ and Vⱼ = Gₘ tⱼ₊₁ in (5). The five-step rule applies with that exact call still in place. No X entry ever equals a Y entry in any row.

Even if the right costs bₜ vary, a first comparison Xⁿᵢ ≼ᵣ U₀ and the corresponding steps in (5) entail

    r + ∑_{t < m} bₜ   ≥   ∑_{t < m} (i+t+1)                           (6)

for all m. At each step add (4), retaining the cost of the next comparison on the left of that inequality, and cancel the intervening costs. We used only h(n,i+t) ≥ i+t+1. [History.cumulative](../formal/FrontierResearch/DiagonalTest/History.lean) retains the final cost too. This lower bound works for any representatives with the indicated steps.

If Xⁿᵢ = Xⁿⱼ with i < j, repeat the finite segment from i through j−1. Each step has the required equation, including the last one by the proposed equality. Take the maximum of the finitely many comparison costs. This gives (5), a contradiction. Equality of two Y entries in the same row would also identify the next X entries, by (1). This proves separation within each row.

Finally compare Xⁿᵢ and Xᵐⱼ for m < n. Equality would propagate forwards in the indices. After increasing both indices by j we have 2j ≤ 2(i+j), and the condition that the second index is at most twice the first is preserved by further simultaneous increases. At each such position the cost of exposing the older row's specified output is strictly less than the compulsory delay of the newer row by §5. Thus any comparison from the newer row to the older one gets strictly cheaper at each step. The same reduction from Y equality to X equality finishes the argument. See [Compare.disjoint](../formal/FrontierResearch/DiagonalTest/Compare.lean) and [Distinct](../formal/FrontierResearch/DiagonalTest/Distinct.lean).

There is a stronger limitation on using these entries in the stationary test. No displayed entry u solves even one equation u = C u v or u = C v u for **any** v. Its output has a unique preimage pair by (1) since u differs from k. Both coordinates of that pair belong to the next position in its row. Neither is u. In particular, choosing a partner by an arbitrary closed program cannot make these entries satisfy the forward equation of the two-coordinate test.

## 7. A restriction on reading the other entry

For any closed P,Q,s′ suppose there is a β-proof at a **free variable** z of

    P z = C (P (s′ z)) (Q z).                                          (7)

Use the classifier applied to the pair on the right. Its literal output is one further contraction away. A common reduct at the free variable supplies one fixed finite cost on the left. Substitute arbitrary closed t for z in every parallel step. This does not increase the count, since the substituted term can be left unchanged in that round. Add one for the contraction to the literal output. Iterating s′ on t now gives (5) for P at all the successive arguments. So **P t misses every X entry for every closed t**. See [Observer.misses](../formal/FrontierResearch/DiagonalTest/Observer.lean).

For comparison R of §5 satisfies (7) with the actual successor s and Q = λz.G(s z), by the very same unfolding at a free variable. It reaches all Y entries of that row. Also G reaches every X entry there. In particular, even though the equations

    G tᵢ = C (G (s tᵢ)) (R (s tᵢ))

hold at all these numerals, the open equation fails. For a proposed reader H from Y to X, take P = λz.H (R z). If (7) holds, even hitting **one** X entry is impossible. If H returns all partners with only the numeral equations, (6) still bounds the cost of those proofs. This does not eliminate every closed H. In particular, applying H to a fast expression has no demonstrated uniform bound for exposing a classifier output.

## 8. Limits and next question

A direct attempted comparison of two stationary terms can encounter a printed diagonal. The two reducts of its source need not coincide. Combining them can lose a size bound as in [A027](../research/approaches/A027.md#4-what-happens-at-an-upward-turn). Simply varying a hidden argument in a rigid outer application does not repair this problem. A change inside one copy of a printed pair need not be made in the other. The proof here uses an asymmetric delay exceeding the current depth and a finite source bound only after a positive report. Making both sides slow would lose the bounded step used to exclude the unlisted tail. Treating the decoder G tᵢ₊₁ as literally Xᵢ₊₁ in the five-step calculation would do the same.

Passing from (2) to constant rows would lose exactly the source of strict decrease. No trapping of T on a finite set has been shown. Neither a stationary unequal pair for this C nor its exclusion follows. Can any closed H, without an open equation, satisfy H Yⁿᵢ = Xⁿᵢ for all i on one of these rows? [Q001](../research/questions/Q001.md) remains open.
