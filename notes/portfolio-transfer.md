# Finite common counts under ordinary application

18 December 2026 · [Question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7846781249) · [Representation](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7847253679) · [Words](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7847311097) · [Review and tests](../reviews/portfolio-transfer.md)

For each n ≥ 2 there are closed injections F,G in pure λβ and n distinct closed classes with the following properties. A word acts by composition, outermost letter first.

* **Every two noncommuting words have exactly those n common fixed classes**, among all closed terms. Even allowing different positive periods for the two words gives no more.
* **Every single nonempty word** admits a closed injection of all closed β-classes into its other fixed classes. There are also outside cycles of every positive length.
* There is one computably enumerable (c.e.) subalgebra D of ordinary closed β-classes on which every nonempty word has exactly the n fixed classes. Application in D is ordinary application. Both the operators and representatives of the internal combinators belong to D. Outside D the images of F and G are disjoint and stay outside D. In fact G X = F(F X) holds exactly on D.

Earlier [two-image](two-images.md) and [word](commuting-count.md) tests separated the joint question from the single equation. Here we can use an entire internal algebra with a finite fixed count, allowing arbitrary parenthesizations and internal programming. [Represented actions](represented-actions.md) used an external binary program for multiplication. We replace it with ordinary application. In the reverse direction, §§4–6 give obstructions even if a translation can change the application rule.

These are ordinary proofs with a [focused Lean check](../reviews/portfolio-transfer.md). All terms are finite, conversion is β alone, and all claims about closed inputs include divergent ones. [TLCA 25](../research/problem.md) is **open**.

## 1. Representing a binary operation

Start with a nonempty set M of names modulo c.e. equality and a total computable binary operation on the names, well defined on M. We use a total numbering by natural numbers, repetitions allowed. Write mn for the operation on M. No algebraic laws are required.

We will construct a computable injection m ↦ Eₘ into closed β-classes with

    Eₘ Eₙ = E(mn).

Here E(mn) means E at the product mn. Write D for the image. There is a larger set L, itself the image of a closed injection T on all closed inputs, with D ⊆ L. For all X ∈ L and arbitrary closed Y,

1. X Y belongs to L, and belongs to D exactly when both X,Y belong to D.
2. If X Y is outside D then its class determines X and Y uniquely among such factorizations with X in L.

Thus a word of left multiplications by members of D has D and its complement invariant in both directions. In (2) it is essential to specify the domain of the left operand. For instance I Z = Z holds everywhere.

### Literal syntax

Use a c.e. graph U ↦ m on closed terms, single-valued up to the given equality, onto M and saturated under β. Numerals for names and their β-equivalents suffice. With Church pairs ⟨p,q⟩ = λs.s p q, different closed normal tags a,c and J denoting **literal installation** under the list binder of [C021](../research/claims/C021.md), put

    A(U) = ⟨U,a⟩,             C(p,q) = ⟨⟨p,q⟩,c⟩,      d[U] = J(A(U)),
    W = λw p x.w w (J(C(p,x))),                     T(p) = W W p,
    E[U] = λx.T(J(C(d[U],x))).

All displayed binders are fresh. T is implemented by W W. Two root steps along the spine give

    T(p) →* λx.T(J(C(p,x))),        T(p) q = T(J(C(p,q))).             (1)

In particular E[U] is an actual abstraction reduct of T(d[U]), even at arbitrary U. The binder in E[U] is part of its specified spelling. Each T(p) exposes arbitrarily many binders. Use the following links, whenever U ↦ m, V ↦ n, Z ↦ l, with all such choices.

    A(U)          — A(Z)      if m = l,
    C(d[U],E[V]) — A(Z)      if mn = l.                               (2)

Use the [literal dispatch of A115 §1](represented-actions.md#literal-list). Here are the requirements on that implementation. Each endpoint starts as the enumerator on its address. At a free address the selector uses a finite menu of branches and a final address argument. For each actual address it selects its prescribed branch on fresh variables. Before contracting the selected branch with the last argument a pending application retains that address up to β. After that contraction there is the prescribed literal tag with decoder expressions **inside**, reducing or converting to the chosen raw inputs. This follows by exact weak head factorization as in [Dispatch](../formal/FrontierResearch/LiteralReturn/Dispatch.lean). Use an even and an odd address per level, all distinguishable, and A of a known valid name on both sides in default trials. Use all certified links. The branches required here are A with one decoder and C with two. In the latter expand d and E literally, using the enumerator parameter e at every installation, including in W. Supplying the fixed enumerator by Turing self-application reproduces this syntax. The finite branch texts do not require the code of a supplied λ-value. Validity is unchanged for the actual decoder expressions by β-saturation. Thus two pending endpoints with a common reduct have the same assignment in M. A pending endpoint is never the literal exposed tag.

### Strict cancellation at a specified join

For any p,q including open terms, if T(p),T(q) have a common reduct R, then p,q have a common reduct of **strictly smaller** size. Count every syntax node. Induct on |R|. At an application the last operands are reducts of p,q. Indeed before consuming p it remains the last operand, and after consuming it the root is a binder. At a binder, [weak head factorization](../formal/FrontierResearch/WeakHead.lean#L284) and (1) give a common reduct of

    T(J(C(p,x))),     T(J(C(q,x)))

in its body, x fresh. Apply induction there. In the resulting smaller join of J(C(p,x)) and J(C(q,x)), x occurs **once**. The [old wrapper calculation](fixed-portfolios.md#positions-in-an-unfinished-list) for these very generators carries the original payload once through any reduction, with only internal reductions there. No print or other program has x free. In C the occurrence is the second entry of the inner pair, with no boundary redex. Its position therefore exhibits an identical reduct of the first entries p,q as a proper subterm. This proves the strict assertion. It also gives injectivity by confluence. No infinite observation or η-conversion is used.

### Reflection and the complement

Link realization first gives E[U] = E[Z] at equal names and the multiplication law by (1) and (2). To see that no more names are equated, prove reflection for d[U],d[Z] at a common reduct R by induction on |R| for **all valid spellings**. C021 gives a path between A(U) and A(Z) using only those endpoints and actual print programs, with links and comparisons at joins smaller than R. Give each vertex its assignment in M. A link preserves it. To check comparisons, distinguish two stages.

* Pending programs match only at a common address, or both sides have exposed tags. The input vertices already have exposed tags.
* Exposed tags agree in kind. At A use saturation and single-valuedness. At C, the first pair of children d[U],d[U′] has a smaller join, and so does the pair E[V],E[V′]. For the latter start at T(d[V]),T(d[V′]) and use strict cancellation to get a smaller join of d[V],d[V′]. Induction on both comparisons and compatibility of multiplication give equal assignments.

This is the endpoint induction of [A115 §2](represented-actions.md#2-checking-all-comparisons), with the additional descent through T. It proves reflection for d, hence for E as well.

To compare T(p) Y with E[Z] or another T(q) Y′ use (1), strict cancellation and C021 starting at C(p,Y). A direct match with A is impossible. A comparison with a print program requires exposure of C(d[U],E[V]), giving p = d[U], Y = E[V]. A direct comparison with C(q,Y′) gives p = q and Y = Y′. Delete any initial reflexive edges. Only programs can take link edges. These alternatives prove both assertions about L and D.

One useful version takes M to be the closed term algebra modulo **any** c.e. equivalence Θ containing β compatible with application on both sides. Use all closed X ↦ [X] in the graph. Then P = λx.E[x] (expanding the template) gives

    P(X Y) = P X (P Y),         P X = P Y  iff  X Θ Y                   (2a)

for all closed X,Y. In particular Θ = β gives a proper injective endomorphism. This construction alone imposes no idempotence on P. It uses a numbering of terms, not a quotation function in the calculus.

## 2. Implicit solutions and all positive periods

Let w be any nonempty sequence of elements of M, acting on closed terms by successive left multiplication by their E images. To spell the product on X recursively use

    N_empty(X) = X,         N_mv(X) = T(J(C(d[Uₘ], N_v(X)))),

with fixed valid Uₘ. Thus N_w(X) = w(X) by (1). Let B_w(X) be the literal abstraction after exposing the outermost T in N_w(X). For an arbitrary closed update H, set

    R = λr t.B_w(r r (H t)),             X(t) = R R t.

This is a closed family with X(t) = w(X(H t)). We claim that for every closed t,u,

    X(t) ∉ D,          X(t) = X(u)  iff  Hᵏ t = Hᵏ u for some k ≥ 0.      (3)

**Exclusion.** Otherwise take a least join by size of some X(t) with some literal E[Z], Z valid. Its root is a binder, so factorization gives a reduct of B_w(X(H t)), hence of N_w(X(H t)). By §1 descend at the outer T on both sides, then extract the path from C at that letter to A. The first comparison to an exposed C print gives a strictly smaller join of the remaining word on X(H t) with an E[V] for a valid V. Repeat at each letter. This produces a smaller join of X(H t) with an actual E[V], impossible. Starting at the literal abstraction for E prevents an accidental comparison between t and an unevaluated name.

**Separation.** The reverse implication in (3) follows by unfolding. For the forward implication take a least join at a pair whose simultaneous iterates never agree. Pending applications have the final operands t,u up to forward reduction. So the join is a binder. Start from the two N expressions as above. At each letter a link through a C print would put the shorter suffix in D, which was just excluded by backward closure. Thus only a direct comparison remains. Its second children join at strictly smaller size. A zero-edge path between identical C tags already gives identical suffixes, so this case also has a smaller join at the suffix itself. Descent through the word gives a smaller join at H t,H u, again a contradiction. No uniform bound on reductions of t,u was used.

Taking H = I gives the claimed closed injection. For length r ≥ 1, use a Church pair of a selector on r entries and an arbitrary closed label. H rotates the selector cyclically and keeps the label. These bounded operations on selectors are ordinary λ-terms, for example supply the selector with the cyclically shifted list of selectors. By projection and (3) distinct selector or label classes give distinct X values. The equation before (3) makes w act by the inverse rotation. This gives disjoint r-cycles indexed by every closed β-class.

## 3. Exact count for words

Use the [two-coordinate algebra of Fixed guesses §6](fixed-portfolios.md#two-coordinates-give-an-enumerable-theory) for n names. Its elements are expressions with the distinguished letters, taken up to simultaneous equality in both interpretations. This is a c.e. presentation. We use the preceding result there that its distinguished operator f acts injectively, with exactly n periodic elements, all fixed. It has infinitely many elements since it contains the diagonal copy of closed β. It contains the internal composite g = λx.f(f x), meaning the expression interpreted at both coordinates. It differs from f, since equality would make the injective action of f idempotent and hence the identity. Let F = E at f and G = E at g. Internal combinators are the images of the diagonal combinators. They need only satisfy their laws on D.

Section 1 gives global injectivity of F and G. Their images outside D are disjoint since f ≠ g. Each word on D acts as the power with weight 1 per F and 2 per G. Thus G X = F(F X) exactly for X in D. Two distinct words of the same length in letters cannot agree on an input outside D. Cancel their common prefix by injectivity and compare their first different letters there.

If uv ≠ vu as literal words, a common fixed point of u,v would give equality at uv and vu. The equal-length test forces membership in D, where the answer is exactly the n names. The same proof works with uᵏ and vˡ for any k,l > 0, since commuting positive powers of nonempty words imply commuting words. Indeed commuting words are powers of one word by cancelling the shorter at the front of the longer and inducting on total length. Hence the infinite repetitions of u and v would agree. Shifting that sequence by either period shows uv and vu are the same prefix. Conversely if uv = vu there is a common word of which both are powers, so (3) supplies infinitely many common fixed classes. If a word is empty, use the other one or identity itself.

This word argument would also work for a much simpler numbered magma, for example a row with n fixed names and a successor on the rest, and a second row for its square. The simultaneous algebra gives the additional internal λ-calculus and the reverse test below. The obstruction to using these two particular words as true iterates of one map is already their failure to commute off D.

## 4. Translating in the other direction

Suppose a map p from closed β-classes into the simultaneous algebra sends one periodic class of a closed H to a **positive** name b (any index other than the default). Suppose one binary expression A, possibly using the designated letters, satisfies

    p(M N) = A(p(M),p(N))                                               (4)

throughout. No effectiveness, preservation of combinators or prescribed p(H) is required. Then

* H has an explicit infinite family of distinct closed fixed classes, or
* **there is a depth d after which p(Hᵉ Z) = b for all e ≥ d and all closed Z.**

In particular a map distinguishing any two periodic classes with one such hit proves infinitude. Even deep preimages at every finite depth of a differently mapped point suffice in place of the second periodic point.

**Proof.** Write f for the free operator letter. By [Fixed guesses §§2–4](fixed-portfolios.md#2-open-heads-and-the-raw-list), an expression denotes b exactly when it reduces by open β to fⁱ b for some i ≥ 0. For necessity its interpretations are periodic at both indices, the open classification applies, and only this exit can give b. The converse uses fixedness of b. The single simultaneous expression matters here.

If the [C012](../research/claims/C012.md) solutions are pairwise distinct use that family. Otherwise [the axes lemma](../formal/FrontierResearch/Probes.lean#L344) gives for every sufficiently large d a binary template v and centres U,V with

    v(Y,V) = Hᵈ Y = v(U,Y)            on every closed Y.                 (5)

Take d divisible by the period of X with p(X) = b. By (4) translate v to one binary expression D. For instance express v by applying its closed double abstraction to the two inputs and use (4) twice. Choose representatives U′,V′ of p(U),p(V). Then D(b,V′),D(U′,b) both reduce openly to chains ending in b.

In the first reduction mark only the b supplied as first input. Restore it to a fresh variable x. This lifts the reduction since a variable cannot create a redex. The marks can only survive at the last b since f and b differ. The result is fⁱ b or fⁱ x. The same alternatives hold with y on the second axis. If either target is unchanged, that axis yields b for every input. This gives the second conclusion at d by (5), and therefore at every greater depth by changing Y. If both have variable endpoints, specialize all designated letters to I. The same D now gives both projections on the respective axes, impossible by [noClosedAxes](../formal/FrontierResearch/Probes.lean#L182). The two lengths and the two centres need not coincide.

Only the **test for the value b** must translate along binary templates. More precisely use representatives r(Y) and require, for each v, an expression D such that p(v(Y,Z)) = b iff D(r(Y),r(Z)) reduces openly to an f-chain ending in b. It is enough to have arbitrarily large d with r(X) literally b and p(Hᵈ X) = b for some X depending on d. The same proof works verbatim. This is the version tested by Lean. For (4) one can always choose the literal representative at a hit.

**Inputs admitting a binder.** If (4) holds and p hits b at any X admitting an abstraction reduct, then p is constant. Use v(x,y) = λz.x(y z) with both centres I. On either axis this gives λz.Y z at Y, equal to X at X by its binder. The same two projections argument forces p(λz.Y z) = b everywhere. Taking Y an arbitrary constant function and using (4) on application to I gives a common p-value for every closed term.

### The literal theory

The same alternatives and binder test hold with the [literal quotient of Literal exits §4](literal-exits.md#4-a-theory-enumerated-by-finite-proofs) and any of its positive names b = Ω N. Here h = Ω K with K,N different closed normal tags. A representative denotes b exactly when it reduces to some hⁱ b in **ordinary** β by [the positive block description](literal-exits.md#5-a-block-obstruction-in-pure-β). In a reduction mark just the supplied b as before. It is a rigid zero. There can be no whole mark inside h or properly inside b, and no nontrivial suffix hʲ b can be a mark. Again one reaches the constant case or gets both

    D(x,V′) = hⁱ x,             D(U′,y) = hʲ y                         (6)

in open β. One cannot specialize the literal h to I.

Here is the direct exclusion of (6), even with unrelated **closed zero** operators at every link. Run weak head reduction on D(x,y) with both variables free. A binder would persist. Reaching x with arguments would persist at its own open axis, which is impossible. At positive length that axis is divergent and at length zero it must reduce to bare x. Reaching x alone would make the other result closed, impossible since its tail y persists. The same holds for y. So the run is infinite and enters neither variable. Its steps are therefore identical at both specializations. In particular both lengths are positive.

A run with target Z R, Z a closed zero, must have a first application at the root whose operand will remain pending forever. To see this take a join with Z R and factor the reduction by [weak head factorization](../formal/FrontierResearch/WeakHead.lean#L284). In the restricted suffix the root application reduces componentwise. Its operator must already admit no binder by confluence, and the operand is equal to R. Any earlier permanent root had the same operand up to β. Thus the two specializations have this permanent application at the same place on the exterior run. Taking its operand as a new open D shortens **both** chains. This is impossible by induction. Compare the preservation of a permanent slot in [Open stacks §4](open-stacks.md#allowed-readings).

For either algebra this defeats a proposed return respecting (4) if the return distinguishes named periodic values. In particular (2a) for the literal theory cannot be idempotent. Indeed P b would then be a binder in the positive block. More generally, a retraction choosing representatives there would make H X = P(h X) have exactly the named fixed classes by [the quotient argument](quotient-representatives.md#1-ordinary-syntax), and the ordinary quotient map would force infinitude. The obstruction does not supply such a map p for arbitrary H with two fixed points.

## 5. Why the representation uses unbounded binder depth

Here the target is the ordinary closed β-algebra. **Every nonconstant map preserving application and having a zero in its image is identity.** A zero has no abstraction reduct. More generally a nontrivial subset closed under application with internal K,S satisfying their laws on the subset and containing a zero is the whole algebra. Its K,S must be the ordinary ones.

First such a subset contains a term B admitting an abstraction reduct. In fact its K does, since for a zero Z an equality Z M = Z′ M′ with Z′ a zero cancels componentwise by confluence. If the internal K were a zero use two different final arguments in K X Y = X.

Let Z be any zero in the subset. Use two arguments

    U = Z Z,             V = Z B.

They are distinct zeros by last-operand cancellation. For an application tree w on variables, without constants or abstractions, suppose a λ-expression M agrees with w on the all-U input and the inputs switching just **one** position to V. Then M reduces openly to w.

To prove this, induct on w. Lift a join at all U to a reduction of M, restoring surviving marked inputs to their variables. Each mark is a zero and cannot supply a binder. Reductions inside it can be ignored, leaving independently reduced copies at the actual join. Also, whether a term with marked zero inputs can reach a binder is invariant on changing these zeros. A path to a binder replays in either direction by the same lifting. Every filled w is a zero with an application root and a zero operator, even at a leaf. Thus the restored reduct of M is either a variable or an application.

* If it is a variable, switching that variable to V rules out a compound w. The last operand on the w side is always a zero, while B admits a binder. For a leaf the same switch identifies which variable.
* If it is an application R S, the operator at the actual join has no binder reduct. Thus R at all U is a zero by confluence and so is R on every test. If w is a leaf, cancellation would require S to switch from Z to B, impossible by binder invariance. Otherwise cancel both children on all tests and apply induction. Variables absent in a child cause no problem since the tests still vary every input position separately.

Apply this to K x y = x and S x y z = x z (y z). It gives the open laws by reduction. The combinators themselves reduce to λx y.x and λx y z.x z (y z). Indeed along the head prefix consuming the supplied variables, if one stops short of consuming them all the last variable stays as the entire final operand. Neither target allows that. After each head consumption at a fresh variable one can perform the remaining reduction under the corresponding binder. Equivalently expose one binder by factorization and cancel the substitution of the fresh name, then repeat. There is no η step. Ordinary bracket abstraction with S and K represents every closed λ-term up to β. Hence the subset is all, and an application homomorphism giving its internal K,S fixes every closed class.

If a member has finite maximal binder depth, application to enough elements can yield a binder again by activating a head variable. The conclusion does apply immediately if the member is **unsolvable of finite order**, since after opening those binders the head divergence persists on substitution. In §1 all elements of L instead expose arbitrarily many binders.

## 6. Different application rules at the two coordinates

Even without one common expression as in (4), there is a separate rigidity test. Suppose e maps ordinary closed β-classes to ordinary closed β-classes with e(M N) = A(eM,eN) for a closed binary term A. Suppose e(H) = G where

    G = λu.Ω τ L(u)

for a closed tag τ and L injective on closed inputs. This is the form of an individual [operator of Fixed guesses](fixed-portfolios.md#1-the-printers-and-their-certificates), with the unary pack included in L. Suppose H X = X and require just two instances of correct action

    e(H Y) = G(eY)                 at Y = X, X X.                        (7)

**Then A z w = z w openly and e is identity.** Thus two separate encoders like this cannot interpret H by the different specified G's.

Put Q = eX. Then Q = G Q, a zero. At fixed second argument Q, varying the first argument among images of constant functions must yield both Q and G by their laws. The weak head computation of A z w on fresh variables must therefore expose z with k arguments. A binder, infinite run without a free head, or head w would each make one of these results impossible. The equation A G Q = Q excludes k = 0. For k ≥ 1 the result has k+1 operands after Ω. As Q has two, k = 1. These counts are exact by rigidity of Ω and permanence of the applications. Write A z w = z R(z,w).

Now Q′ = e(X X) has three operands after Ω. Injectivity of G and (7) give R(G,t) = t for t = Q,Q′. Use literally Q of the form Ω τ D. Lift a reduction of R(G,Q) to a common reduct with Q, marking the second input. No surviving mark can fit at Ω, inside it or at its one-argument prefix. If the root is unmarked, changing Q to Q′ still gives two operands after Ω, impossible. A mark at the root gives R(G,w) →* w openly.

Finally the weak head computation of R(z,w) must reach a variable. A z-head with positive arity gives a zero at z = G,w = I, impossible, and bare z cannot give the open w. So the head is w with no arguments. This proves the application law openly. The image contains G and Q, so §5 applies.

## Remaining problem

In (2a) one could try to impose P X Θ X by letting the enumerated theory depend on the program itself. The graph and realization would work formally, but **consistency and the fixed count in that theory must both be proved**. Section 4 defeats the literal rigid positive blocks. The reverse obstruction concerns a map out of the full closed algebra. A computable classification promised only on fixed inputs supplies no such map respecting binary templates. Can a theory admitting a return through these infinitely many binders separate two fixed classes without introducing others?
