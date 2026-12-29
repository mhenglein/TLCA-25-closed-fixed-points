# Arbitrary agreements with all nonempty words preserved

28 December 2026 · [Plan](letters-plan.md) · [Lean evidence](ListsPrescribe2.md) · [Root-active case](loop.md) · [Review](../../reviews/interior28/letters.md) · [Replay](letters-replay.md)

Use closed finite λ terms, with every equality understood as β. A zero is a term with no abstraction reduct. A Church pair ⟨x,y⟩ is λp.p x y with fresh p. Write L and R for its projections. Both fields cancel, with no restriction on the terms. A word acts with its last letter first.

## 1. Statement

There is **one** marker k and an embedding e(z) = ⟨z,k⟩. Each letter carries an arbitrary operator F, a program Q and a tag u. We supply a closed term H(F,Q,u) computed from the three. For *every nonempty finite word* H₁⋯Hₙ and *every closed x*,

    H₁(⋯(Hₙ x)) = x   iff   x = e(z) for some z with F₁(⋯(Fₙ z)) = z.

Projection L and e are inverse on these solution classes. In particular any attainable fixed count is attainable with the extra properties below. Repeating a word preserves all of its periods, including the least positive period. The same embedding identifies intersections of arbitrarily many such solution sets whenever at least one equation is imposed. The empty word by itself would fix everything.

* Each H is injective on the whole closed quotient iff its F is.
* No letter enters or leaves the image of e. Starting outside, two words of unequal lengths never meet. This includes length zero. If two nonempty words meet, their inputs to the outermost letters already agree, as do the respective Q-values described in §2.
* One may prescribe an equivalence Eₓ on tags depending on x, saturated under β in all three arguments. Given the positive test in §4 there is a Q, independent of F, with

      H(F,Q,u) x = H(F,Q,v) x   iff   x is in the image of e or Eₓ(u,v).

  In particular the second alternative is exact at **every zero**. For two distinct tags the agreement set there can be any β-saturated predicate with a positive search. This includes cases in which there is no test for the negative answer. No decision procedure is required.

These are simultaneous statements, with the embedding fixed before the choice of actions or comparisons. They concern actual closed terms. They do not imply all solutions to a given problem can be distinguished by observations chosen in advance.

## 2. One marker for all the words

Set b = ⟨Ω,I⟩, P(x,u) = ⟨I,⟨x,u⟩⟩. The packets are different from b because Ω ≠ I. For each arbitrary g put

    k_g = g b,      e_g(z) = ⟨z,k_g⟩,      c_g(x,u) = g P(x,u).
    x ↝g y    iff    y = ⟨w,c_g(x,u)⟩ for some w,u.

Let A(g,x) mean x is in the image of e_g **or** there is a nonempty finite ↝g walk from x to x. All terms and intermediate objects are allowed. The test only asks for positive statements. Take one list linking

    ⟨g,P(x,u)⟩   to   ⟨g,b⟩          whenever A(g,x).

All other rows are reflexive. By [C021](../../research/claims/C021.md), its classifier C identifies the elements of each displayed block, with β elsewhere. Indeed two blocks that intersect have equal first projections g, hence the same members by saturation of A. Within each block every packet is linked to its center. Outside the blocks β alone suffices. The exact equality relation is thus the union of β and these squares.

Use ordinary self-application to obtain G z = C ⟨G,z⟩. This ties a **term**, without a program for its own syntax. Now abbreviate g = G and k = G b. We have c_G(x,u)=k iff A(G,x). If a vertex belongs to a nonempty cycle, its predecessor there also belongs to one by rotation. The predecessor therefore sends the vertex into the image of e_G. Thus A(G,x) holds **exactly** on that image. No assumption about an enumeration of genuine solutions entered this implication.

Consequently any step preserves and reflects membership in the image. Off it, c_G(x,u) = c_G(y,v) requires x = y and u = v. Put

    H(F,Q,u) x = ⟨F(L x), c_G(x,Q ⟨x,u⟩)⟩.

It acts on e(z) by e(F z). A fixed point of a nonempty word is on a closed walk, so is in the image. Project to see the assertion in §1. To compare two outputs outside the image cancel their second fields. This recovers the inputs and the two Q-values. Cancel repeatedly until either both words end or a nonempty path returns to the starting input outside the image, impossible. On the image ordinary projection gives the remaining assertion about injectivity.

## 3. The policy

A second list links ⟨x,u⟩ to ⟨x,v⟩ whenever Eₓ(u,v). To check extra equalities even through nonpairs, relate arbitrary m,n when

    L m = L n    and    E_(L m)(R m,R n).

This is an equivalence containing β and every row. The least-equivalence direction of C021 proves necessity. Every requested link is present, proving sufficiency. Its classifier Q has precisely the desired comparisons on pairs. In §1 off the image only the second fields can differ when comparing the same F at the same x. For an individual predicate S take Eₓ(u,v) to mean u=v or S(x). The negative answer to S is never used in constructing the list.

## 4. Which positive tests are used?

The exact Lean interface in [the combined input](ListsPrescribe2.md) is P28Print.Test. Data are arbitrary finite binary trees with leaf z, fork p, projections l,r with default z. Each tree also denotes a closed term by interpreting the leaf as ι and the fork as application. Every closed term has a representative in this language by compilation to SKI and then ι. For E require a [Build](../../formal/FrontierResearch/Data.lean) program f with

    E_(term(l d))(term(l(r d)),term(r(r d)))    iff    ∃w, f d w = z.

The last theorem prescribe uses the library's [Histories.Search](../../formal/FrontierResearch/Histories.lean) instead for S on the syntax of its argument. It compiles the necessary disjunction with β. Both interfaces are explicit. In ordinary computability language a c.e. predicate on the stated finite inputs can supply a finite accepting computation as witness. For example, serializing the tree by prefix traversal, taking one tape-machine transition on two lists and a state, and iterating for the length of a unary witness all use only constant leaves, projections, cases and structural recursion on trees. Halt states can be made absorbing. This last machine interpretation is ordinary reasoning. No Lean theorem about an arbitrary external code for a c.e. set is assumed in the two unconditional list constructions.

### Actual lists, including arbitrary lengths

The list state has one selector and an enumerated binary word. Successor resets the selector and advances the word. The partner map switches the selector without changing the word. The same interpreter returns the first or the second endpoint as requested. Enumerate a datum d and a witness w together. When the test fails the second endpoint repeats the first. No row waits forever. A successful witness for d gives a row because every finite tree is reached. The endpoint constructor applies the ι code of the closed pair combinator twice. Merely pairing trees would denote application and would lose the binder.

For A, test x against either e_g(y) or a computed walk endpoint. Store the path as a nested list of pairs (w,u) in reverse order. At a leaf return the initial x. At each fork decode the two fields of its first child and make one ↝g step from the endpoint computed on the second child. The test **constructs a fork** as the outer path in the second case. Thus malformed data still describe a nonempty walk there. Every actual walk appears up to β by induction, compiling each chosen field. One final β comparison using finite scripts tests equality to the initial x. In the first case it tests equality to the supplied e_g(y). The classifier program itself is a field in the enumeration, so there is no recursive use of a verifier for its own list.

The theorem names are P28Carrier.fixedWord, noOutsideRepeat, injIff, P28Print.dots, ok, policy, realize and prescribe. The first three use Good, obtained from the constructed list by fromPrinter. The same file provides the separate [loop list](loop.md). No reduction of an unknown fixed count to a newly solved case follows. In particular an arbitrary base with two solutions still contributes the unresolved question of how many other solutions it has.
