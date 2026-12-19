# What a closed return can read from one label

14 December 2026 · [issue 129](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/129) · base `3d7898d446c78be64770440ad319c3235be94b56`

> **Update, 19 December 2026.** The [range obstruction](return-obstruction.md#5-applications-to-label-classifiers) rules out the correction of §2 for every exact classifier. This uses the two output programs obtained by the Ω test in that section. It leaves open the unrestricted count and does not exclude a reader alone.

## Plan before implementation

Work on [C016](../research/claims/C016.md) at n = 1 in [pure closed λβ](../research/problem.md). Take arbitrary exact classifiers. Can we reduce the laws to returning data from the first label alone? If that is impossible, what must a closed return do on a grid whose entries are genuine labels but whose ordered pairs need not be data?

1. Keep the first equation on data separate. Compare the original laws with returning on two exposed inputs and on one. Try to recover the reverse label by a fixed point of a row, including the case of extra fixed points. Test both directions of every reduction, with no restriction to normalizing arguments.
2. Form the grid from independent raw pairs. Test equalities between outputs in both orders. Include diagonal cells, cells sharing just one index, transposed cells and reversed input labels. Check how far [A077](../research/approaches/A077.md) and [A083](zero-return.md) allow the maps to vary. Separate a closed term supplying values everywhere from the distinct equations in [A088](scalar-return.md).
3. Seek either a contradiction in every case or a construction with the full kernel. Test distinctions on old classifiers and applications admitting extra fixed points outside the data. Count all fixed classes of any proposed solution. Keep [Q001](../research/questions/Q001.md) separate.
4. Formalize stable implications. Check hypotheses, statements, axioms and kernel replay using isolated outputs and one Lean worker. Record ordinary arguments separately. A bounded failure is UNKNOWN.

## 1. Result

**C016 at n = 1 stays open.** The return question splits into two operations on the same classifier. The first only has to read actual data. The second sees two exposed label candidates and has to correct them on all inputs. The second task alone would already give a two-class example for [Q001](../research/questions/Q001.md). It is unchanged if one replaces each label by the Church pair of that label with its reverse, any finite number of times.

For a fixed exact classifier with both laws, there are two possibilities.

* One closed term reverses every genuine label. In that case a single closed term can take **any** input to a genuine label, giving the reverse on every genuine label.
* No closed term reverses every genuine label. For any proposed solution there is an infinite list of source pairs. With k of them, the solution produces at least **2k² − k further disjoint proper cycles**, all outside the k source cycles. Every input used for those extra cycles is a slot with two genuine labels, outside the data. Also, on the tail of one sequence chosen before the classifier, each of two simple fixed-point searches has extra solutions outside the expected cycle.

The tests apply to arbitrary exact classifiers. Section 6 uses a specific list. For a particular exact classifier, a term reads the data and another reverses every label. That reversing term has countably infinitely many fixed classes outside the labels. Even changing it and all other operations cannot give a correction on exposed pairs for this classifier or any of its finite repackings.

### Setting

All terms supplied as inputs are finite, untyped and closed. Write = for β-conversion up to bound renaming. Use capture-free substitution and no η or ω-rule. Application associates left. A raw pair p = (a,b) has reverse p⁎ = (b,a). Put

    I = λx.x,   δ = λx.x x,   Ω = δ δ,   ⟨u,v⟩ = λs.s u v,
    K = λx y.x,    K′ = λx y.y,     π₁ t = t K,    π₂ t = t K′,
    W = λw a b z.z (w w b a),       T(x,y) = W W x y,     L = λx z.z x,
    c(p) = C ⟨a,b⟩,   Z(p) = T(c(p),c(p⁎)),   D = range Z,   S = range c.

The kernel E on raw pairs makes all diagonals one class. It joins (I,δ) and (δ,I) in a second class. It compares all remaining pairs coordinatewise by β. Assume c(p) = c(q) iff p E q. Hence the partner x⁎ of x = c(p) is well-defined as c(p⁎). For x in S let D(x) denote the corresponding member Z(p) of D. Put α = c(I,I), τ = c(I,δ). Exactly α,τ have x = x⁎. The term L exchanges the two entries of T. [Recovery](../formal/FrontierResearch/Slots.lean) says equality of slots implies equality of each entry. In particular L D(x) = D(x⁎). A proper cycle consists of two different data d,Ld. Unqualified operations are closed λ-terms.

## 2. Exposing the two inputs

Call M a **reader** if M Z(p) = c(p) for every p. Call a closed H a **correction** if its binary operation G(x,y) = H ⟨x,y⟩ satisfies

    G(x,y) ∈ D            for all closed x,y,
    G(x,x⁎) = D(x)         for all x in S.                              (1)

Here both entries are available directly. In particular the first line is tested at pairs with no label in either place. The [comparison in two separate theories](scalar-return.md#2-inputs-and-separate-proofs) only asks for individual witnesses. Here H must work uniformly in β.

**Equivalence.** The two C016 laws ask for U,V with U Z(p) = c(p) at every datum and, for each closed X, one q with U X = c(q) and V X = c(q⁎). Such U,V exist precisely if a reader and a correction exist for the same C.

* With the laws, put R X = T(U X,V X). It lands in D. On Z(p) the first label is correct and the second is forced by the kernel. Thus R fixes D. Use U as reader and take G(x,y) = R T(x,y). In an implementation H uses π₁,π₂ on its input.
* Conversely use R X = G(M X,M (L X)). It lands in D for every X. Both arguments are right on D. By [Projection.necessary](../formal/FrontierResearch/Projection.lean) this retraction supplies U,V. This step can change the reader. It does not require M X to be a label off D.

Given either construction L ∘ R has cube equal to itself pointwise. Every fixed class belongs to D, and the fixed classes are exactly T(α,α) and T(τ,τ). This includes off-image and unsolvable arguments in the initial quantifier.

### A second count without the reader

Write d(p) = ⟨c(p),c(p⁎)⟩. Given (1), the unary map X ↦ G(π₁ X,π₂ X) takes every input to D. By [Slots.uniform](../formal/FrontierResearch/Slots.lean), testing that map at Ω gives closed P,Q with output T(P X,Q X) on every X. Recovery gives

    (P X,Q X) = (c(q),c(q⁎)) for some common q at each X,
    (P d(p),Q d(p)) = (c(p),c(p⁎)) for every p.                       (2)

Conversely (2) gives (1) immediately by assembling a slot at the exposed pair. On exposed arguments write u(x,y) = P ⟨x,y⟩ and v(x,y) = Q ⟨x,y⟩.

Put F X = ⟨Q X,P X⟩. Its range is made of the pairs d(p), and F d(p) = d(p⁎). Therefore F³ X = F X for every X. If X = F X then X equals a d(p) with c(p) = c(p⁎). The only fixed classes are ⟨α,α⟩ and ⟨τ,τ⟩, and both work. This is a count on **all** closed inputs given (1) alone.

### One label and a change of classifier

A single-input version of (1) asks for J with J X ∈ D on every input and J x = D(x) on S. By the same Ω argument it supplies a term f satisfying

    f X ∈ S for every closed X,        f x = x⁎ for x in S.            (3)

Indeed take the second output. Conversely J X = T(f(f X),f X) works. Any such f has exactly α,τ fixed and satisfies f³ X = f X. Given (1), even **just** a term s with s x = x⁎ on S suffices. Use J X = G(X,s X). In the other direction J gives a correction ignoring its second input. Thus given (1) the issue for one label is exactly the existence of s.

Replace C by the closed classifier C⁺ whose label at p is d(p). It still has kernel E by pair projection and reversal invariance. Then

    (1) for C   ⇔   (3) for C⁺   ⇔   (1) for C⁺.                      (4)

For the first arrow use F above. Given (3) for C⁺, f² X is always a pair d(p), and f² fixes each of those pairs. Its two projections give (2) for C. For the second equivalence C⁺ has the explicit partner operation X ↦ ⟨π₂ X,π₁ X⟩. Apply the single-input argument to C⁺. This proves invariance under any finite iteration. In particular the original question is equivalent to a reader for C and (3) for C⁺, with C exact. We have not transferred a reader from C to C⁺.

## 3. Which equations on a grid are universal?

Here is the sampling fact used below. Take a finite list of binary observations on raw pairs. They must respect all equivalences on closed terms containing β and closed under application on either side. For example they can be built by closed terms on the four coordinates, so can use labels, T, G and L. There exist raw pairs pᵢ, for all natural i, with the following property simultaneously for every f,g on the list.

    f(pᵢ,pⱼ) = g(pₖ,pₗ)  implies  f(wᵢ,wⱼ) = g(wₖ,wₗ)
                                 for every assignment w of raw pairs.    (5)

Indices can repeat in any pattern. No assignment of different values at the same index is allowed.

**Proof.** For every f,g and every pattern of four positions in four variables whose identity fails, choose a tuple where it fails. There are only finitely many chosen β-inequalities. By [Equations.shield](../formal/FrontierResearch/Equations.lean) take a term z such that adding z = t, for any one closed t, preserves all those inequalities in the least such equivalence. Define pᵢ to be the two Church projections of π₁(π₂ⁱ z).

For any finite prescription w through index m take t to be the nested Church pairs with entries ⟨wᵢ.1,wᵢ.2⟩ for i from 0 to m and final tail z. In the extension each pᵢ becomes its required pair by [EquationStreams.prefixEq](../formal/FrontierResearch/EquationStreams.lean). If a comparison on the left of (5) held with a false identity, assign the chosen counterexample to the at most four distinct indices. The assumed equation forces the forbidden comparison in that extension. This proves (5). There is no requirement that the choices of failed tests be decidable. For a fixed z the sequence can be produced on syntax.

Use (5) for the following observations and their compositions with L, with x = c(p), y = c(q).

    D(x),      G(x,y),      G(x,y⁎),      G(y⁎,x).

The first observation ignores q. Write xᵢ = c(pᵢ). The D(xᵢ) are in disjoint proper cycles. Otherwise change two distinct indices to labels with different data, or use one label that differs from its partner to contradict a reversed comparison. Such labels exist, for example c(I,λx.x (x x)). No T(xᵢ,xⱼ) belongs to D, since that would require xⱼ = xᵢ⁎. The same exclusion holds for T(xᵢ,xⱼ⁎) and its transpose when i < j, since it would require xᵢ = xⱼ.

The sample can accommodate any preselected finite list of maps at once by adding their observations. The choice comes **after** those maps. Unlike the diagonal test of [A077](../research/approaches/A077.md), (5) is not claimed for arbitrary maps chosen after the sample.

## 4. Counting mixed outputs

Assume (1) and write Bᵢⱼ = G(xᵢ,xⱼ) on the sample from §3. We use that for some x in S,

    G(x,x) ≠ L G(x,x).                                                (6)

Indeed, otherwise every value there is T(α,α) or T(τ,τ). Both are attained by (1). Use the protection proof of (5) with the two anchors kept apart and one variable. Take x from its raw pair. In the extension assigning that variable the opposite anchor's raw pair, G(x,x) becomes that opposite datum, impossible. Equivalently, apply (5) to the diagonal observation and the two constant observations in a separate sample. The only use of the range part of (1) in this argument is at equal genuine labels.

### The ordinary square

No Bᵢⱼ equals L Bₖₗ, even at repeated indices. Otherwise specialize every index to the x of (6). Thus all outputs have proper cycles. Two distinct cells with equal outputs force one of the following global identities on all genuine labels.

    G(x,y) = D(x)                      or              G(x,y) = D(y⁎).   (7)

Here is the proof. By (5) we have an identity for every assignment of labels to the indices.

* If i ≠ j and i is absent from k,l, set every other index to y. Vary i between x and y⁎. The right side does not change. The second value on the left is G(y⁎,y) = D(y⁎). This proves the second identity. A missing j gives the first identity. Exchange the two cells to use the same argument on their other side.
* The only remaining cases are two diagonal cells or two orders of the same pair of distinct indices. Different diagonal cells would allow α,τ at the two positions and identify the fixed data. The two orders would give G(x,x⁎) = G(x⁎,x) on a proper cycle. Both are impossible.

Both identities at once are impossible at x = y with x ≠ x⁎. An identity in (7) gives exactly k different cycles in the k by k square, by §3. Otherwise the square gives k². For either identity, applying G(X,X) and possibly L gives a single-input J as in §2. This statement uses the range of G on **every** diagonal, including X outside S.

### Reverse just one input

For the stronger lower bound it suffices to assume neither of the following holds.

    G(x,x) = D(x) for all x in S,       G(x,x) = L D(x) for all x in S.     (8)

Either one gives J by the same construction. Hence failure of the single-input task implies failure of both identities. Under this failure Bᵢⱼ always avoids every source cycle. A comparison with D(xₖ) or its reverse would give one identity in (8) by setting all indices equal.

For every i < j include two further outputs

    E⁰ᵢⱼ = G(xᵢ,xⱼ⁎),             E¹ᵢⱼ = G(xⱼ⁎,xᵢ).                     (9)

These use two opposite orders of the same mixed input. The comparisons below use (5) and include both orientations of each output.

1. A comparison between B and E implies one identity in (8) by setting all indices equal. With this setting E⁰ becomes D(x) and E¹ becomes L D(x).
2. Suppose E equals any sampled binary observation at indices k,l. Both i and j must occur among k,l. If j is absent, set all indices to x and then change only j to x⁎. The observed side has not changed. The first E value was D(x) or L D(x). Its second value is G(x,x), violating the failure of (8). If i is absent, start with all indices equal to x⁎, then change only i to x. This proves the same claim. In particular no E can equal a source datum or its reverse, since that observation can use k = l.
3. Comparing two E cells now requires the same ordered indices i < j. Equality across the superscripts would identify opposite data by setting both to x with x ≠ x⁎. Equality to **either** reversed output, even with the same superscript, is impossible by setting i to x and j to x⁎ for the x of (6). Both cells then give G(x,x).

For k ≥ 1 these are k² + 2·binom(k,2) = **2k² − k** pairwise disjoint proper cycles outside the k source cycles. For k = 0 there are none. The proof gives a lower bound among all mixed inputs. It does not classify the coincidences that could remain after reversing both entries. For a C016 solution use R = λX.T(U X,V X) and G(x,y) = R T(x,y). The same cycles arise with L ∘ R acting on the outputs, since they are data. This bound counts proper two-cycles.

## 5. Why fixed-point search might return the wrong label

Keep (2). For x in S the equation y = v(x,y) has the intended solution x⁎. If this were its only solution for every label, a fixed-point combinator Y would give the closed partner operation

    t(x) = Y (λy.v(x,y)).

There is an obstruction to this argument in the case where no such operation exists. Fix a sequence wᵢ from [ZeroReturn.Sequence.sequence](../formal/FrontierResearch/ZeroReturn/Sequence.lean). Every positive unary test with a missing β-class fails on every sufficiently late term. Here a positive test in Lean has a finite certificate checked by the particular syntax operations of [Histories.Search](../formal/FrontierResearch/Histories.lean). Define

    bᵢ = c(π₁ wᵢ, π₂ wᵢ).

These labels need not be the xᵢ of §3. For any fixed term s the test s bᵢ = bᵢ⁎ is positive on wᵢ. If s fails at c(a,b), the entire class of ⟨a,b⟩ is missing. Consequently success at unboundedly many indices is equivalent to being a partner on all S. If there is no partner, any fixed finite list of proposals fails simultaneously on a tail. This time the sequence comes **before** all choices of C and maps. The cutoff can depend on them.

Choose the fixed term t above and put h(x) = u(x,t(x)). The two terms h(x),t(x) are partners even on inputs outside S, since v(x,t(x)) = t(x). Under failure of the partner task, both terms miss bᵢ⁎ at bᵢ for all sufficiently large i. They must also miss bᵢ, because if one were bᵢ the other would be bᵢ⁎. For x = bᵢ we therefore have at least two different fixed classes of the row y ↦ v(x,y).

* The intended y = x⁎ has u(x,y) = x.
* The extra y = t(x) has u(x,y) = h(x). Both y and its partner are outside {x,x⁎}.

At the second solution u(x,y) is a label z distinct from x, yet the corrected outputs at (x,y) and (z,y) agree. This shows why the square count needs the chosen inputs. It cannot hold for arbitrary lists of different labels. Apply the same proof to u′(x,y) = v(y,x), v′(x,y) = u(y,x). It gives the corresponding result for the column y ↦ u(y,x) with the same late x after increasing the cutoff. There is no claim of uniqueness of the extra solution or that its cycle must be proper.

## 6. Controls

### A closed partner and infinitely many outside fixed classes

Take the [combined classifier of A093](label-fibers.md#6-a-single-classifier-with-two-different-pairs-of-maps), with first pair M,N. In its notation J is the contracted list abstraction. Set eᵢ = λx.x(x(…x)) with i+1 copies of x. The first pair reads every T(x,y) whose first entry x is a label. Thus

    s X = N T(X,I) = J(⟨T(X,I),e₂⟩)

satisfies s x = x⁎ on S and has exactly α,τ fixed there. Taking M,N on the same inputs gives correct outputs on the entire grid of **any** genuine labels, always by the first identity in (7). This checks the projection case with actual terms on that restricted domain.

Here is the count of the other fixed classes of s. Let D = λv t.J(⟨T(v v t,I),e₂⟩) for this paragraph only. Put Yᵢ = D D eᵢ. Each Yᵢ unfolds to s Yᵢ. The [checked descent](../formal/FrontierResearch/MixedGrid/Extra.lean) uses the following facts.

* Before the two head contractions any endpoint still ends in eᵢ. Afterwards it reduces from the contracted J output. An exposed J is an abstraction, so the two cases cannot meet. Two pending sides need equal indices.
* A permitted first entry in the list is a literal label or an expression exposing two binders. A join of Yᵢ with such an entry is impossible. Two binders contradict the single binder followed by a body without any abstraction reduct. For a literal label, the [first edge](../formal/FrontierResearch/LabelFibers/Escapes.lean) from tag 2 to tag 0 requires a smaller join of T(Yᵢ,I) with a slot having a permitted first entry. Project the first entry at the join to get a strictly smaller counterexample. The size is the number of nodes of the same common reduct, not the length of either path.
* Comparing Yᵢ and Yⱼ at different indices therefore has two exposed sides. Their tag 2 payloads have different literal syntax because of the last eᵢ,eⱼ in Yᵢ,Yⱼ. The first edge either leads to a permitted entry, already excluded, or compares the two slot payloads at a smaller join. Projection gives the original comparison at a still smaller size. This is impossible.

Thus all Yᵢ are distinct and outside S. There are countably infinitely many fixed classes overall by finite syntax. This is a different operator from the slot swap of A093. For that swap the [earlier count](label-fibers.md#7-reversal-and-fixed-classes-on-all-closed-inputs) also gives countably infinitely many. The other pair in A093, which has the range law on all terms, collapses the equal-entry grid diagonal to the diagonal datum, even at τ. Its swap fixes just one class.

The [earlier obstruction](../formal/FrontierResearch/LabelFibers/Exclusion.lean) forbids every retraction on the original data. Since a reader exists there, (1) is impossible for that C. By (4) every finite repacking still has the exact kernel and a partner but admits neither (1), (3) nor the two C016 laws, even with new maps. No reader for a repacked classifier was assumed.

If exactness is dropped, the constant classifier c(p) = I admits the constant correction and single-input map with value T(I,I). The corresponding swap fixes one class. This checks where the distinct anchors enter.

### Checking the numerical bound in an abstract algebra

Here is an ordinary check on the inference from the grid and feedback equations alone. It has no λ-definability claim. Use two letters α,τ fixed by an involution and countably infinitely many different pairs of opposite letters. Add finite trees formed from an unordered pair of different existing elements with a sign + or −. The involution on a tree flips only the root sign. Define two binary operations u,v by

* if either input is α, return (α,α),
* otherwise if y = x⁎, return (x,y),
* otherwise return (t,t⁎) with t the positive tree on {x,y⁎}.

Use u,v separately as the two outputs. These rules agree with (2) at every genuine input pair. Neither operation can produce a fresh opposite letter unless it was already an input. Thus no expression from variables, constants and these operations computes the partner on every letter. Take a letter whose opposite never occurs among the constants. Even allowing a uniform choice of fixed points of expressions adds nothing here. To solve y = E(y), substitute α for y. If the variable occurs, absorption propagates α to the root. If absent, the expression is constant in y. This works also inside expressions with other free parameters. Each row at an ordinary letter fixes α as well as the intended opposite, as does the column.

Choose k letters, one from each of k different proper letter cycles. Include their partners and examine all ordered inputs from those 2k letters. The genuine graph gives the k original cycles. Every other cycle is indexed by the two-element subset {x,y⁎}. Equality of cycles is exactly equality of these subsets. Every such subset occurs. Hence the number of extra cycles is binom(2k,2) = 2k² − k, including 1 for k = 1. Thus these algebraic tests alone can be met with exactly the lower bound. This example supplies no classifier on raw λ-terms, application operation, slot reader or proof of feasibility in β.

## 7. Verification and remaining question

The [scoped Lean files](../formal/FrontierResearch/MixedGrid/) use the repository's finite syntax and β-conversion. The [main statements](../formal/FrontierResearch/MixedGrid/Main.lean) keep the actual pair U,V in the grid and feedback conclusions. The following distinctions matter.

| Files | Checked conclusions |
| --- | --- |
| [Graph](../formal/FrontierResearch/MixedGrid/Graph.lean), [Packing](../formal/FrontierResearch/MixedGrid/Packing.lean), [Count](../formal/FrontierResearch/MixedGrid/Count.lean) | The reader and correction criterion, splitting at Ω, (3) and (4), and both conditional all-input counts. |
| [Sample](../formal/FrontierResearch/MixedGrid/Sample.lean), [Cells](../formal/FrontierResearch/MixedGrid/Cells.lean), [Support](../formal/FrontierResearch/MixedGrid/Support.lean), [Grid](../formal/FrontierResearch/MixedGrid/Grid.lean) | (5) for any finite list respecting the specified equivalences, (6), the projection alternatives, the ordinary square and the source cycles. |
| [Cross](../formal/FrontierResearch/MixedGrid/Cross.lean), [Signed](../formal/FrontierResearch/MixedGrid/Signed.lean) | The indexed separation statements for (9), the off-data test and the disjunction with a single-input map. |
| [Tail](../formal/FrontierResearch/MixedGrid/Tail.lean), [Rows](../formal/FrontierResearch/MixedGrid/Rows.lean) | The positive test, finite list cutoff, explicit fixed-point term and both extra solutions for any sequence with the A083 universal property. [Such a sequence exists](../formal/FrontierResearch/ZeroReturn/Sequence.lean). |
| [Extra](../formal/FrontierResearch/MixedGrid/Extra.lean), [Controls](../formal/FrontierResearch/MixedGrid/Controls.lean) | The unary operation, fixed points, separation outside S, exclusion through all finite repackings and the constant control. The combined list assumes the stated tape, coverage, compatibility, total slot, row and wide-link hypotheses. |

The finite cardinal arithmetic on indexed families, the abstract algebra, the implementation supplying the A093 tape hypotheses and the upper count by finite syntax are ordinary arguments. The new results require no bounded search. Any bounded failure would be UNKNOWN.

The [Lean revision](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/e678ec1258d10203ddac460bcda4fbf673cbccde) passed a fresh isolated build with Lean 4.33.1, one worker and kernel replay for all 14 modules. The statement and axiom checks covered 121 theorems. Eight use no axioms, six only `propext`, 78 use `propext` and `Quot.sound`, and 29 also use `Classical.choice`. No other axiom appeared. From `formal/` in a clean clone run

```sh
set -e
export LEAN_NUM_THREADS=1
lake env lean --version
lake build +FrontierResearch.MixedGrid.Main
for unit in Graph Packing Count Sample Cells Support Grid Cross Signed Tail Extra Controls Rows Main
do
  mod="FrontierResearch.MixedGrid.$unit"
  lake env leanchecker "$mod"
  { printf 'import %s\n' "$mod"
    awk -v m="$mod" '/^theorem / {print "#check " m "." $2; print "#print axioms " m "." $2}' "FrontierResearch/MixedGrid/$unit.lean"
  } | lake env lean --stdin
  printf 'Verified %s\n' "$unit"
done
```

For the project checks run `python3.12 scripts/reproduce.py --output "$fresh_output_directory"` from the clean committed root with a new output path. The default reproduction and the Lean commands are separate checks. No shared audit or independent review is claimed.

**Remaining question.** Can any exact C with a data reader admit a closed map f taking every input to some d(p) and satisfying f d(p) = d(p⁎) for every p? By (4) this single map on ordinary Church pairs would suffice. The mixed-input count still allows new proper cycles. To deduce a partner from the row equation, one must still exclude or bypass its additional solutions. No impossibility for arbitrary classifiers or resolution of Q001 follows.
