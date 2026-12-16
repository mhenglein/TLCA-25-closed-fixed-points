# Two tests of a single power

16 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7755432425) · [First test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7755583068) · [Uniformity](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7755665248) · [Second test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7755817807) · [Review](../reviews/one-power.md)

Let G be any closed untyped λ-term. We count **all closed fixed classes of G** under [pure β](../research/problem.md). Write δ = λx.x x, Ω = δ δ, K = λx y.x and P = Ω K. For an arbitrary positive integer d the following are sufficient tests.

1. If Gᵈ Ω has a λI representative, G has one fixed class or infinitely many. The count is one exactly when Gᵈ is constant. This holds even when G has erasers.
2. Suppose T is an expression in one variable using arbitrary closed constants, pair exchange L and the binary constructor Z of [A104](two-images.md). Suppose the variable occurs. If Gᵈ agrees with T at **Ω and P**, G has infinitely many fixed classes. The two anchors in Z may use any two inequivalent closed tags.

Consequently if Gᵈ agrees with an expression on all closed inputs, the count is one if the variable is absent and infinite otherwise. A constant power maps every fixed class to itself, so it gives uniqueness immediately. For a constant expression, agreement just at two inputs is **not** a constancy test. The [previous power test](commuting-count.md#2-common-right-multiples) used two coprime exponents and allowed tuples. Here the operator is unary. Both proofs are ordinary. [Q001](../research/questions/Q001.md) remains open.

## 1. What every late iterate at a zero would have to contain

Say a term needs a free name if no reduct omits that name. Need is invariant under β by confluence. Call a closed H eligible for G when H(Gᵐ z) needs z at a fresh variable for every m ≥ 0. For instance the identity qualifies if G has two distinct fixed classes. A **zero** is a closed term with no abstraction reduct.

**Uniform assertion.** Suppose G has finitely many fixed classes. Prescribe any finite list of distinct normal closed terms eᵢ. There is an N ≥ 1 such that for **all** n ≥ N, all eligible H and all zeros V, H(Gⁿ V) has a reduct every further reduct of which contains each

    Pᵢ = Ω (λw.eᵢ),     w fresh.

Occurrences for different i are disjoint. This holds also at a free z in place of V and for every β-equivalent starting term. The threshold can be found by positive search under the promise. No bound on finite erasure depths and no backward orbit of V are assumed. The result concerns occurrence. [A137](finite-sections.md) and [the bounded-depth version](erasing-observations.md#3-one-finite-image-suffices-for-the-a137-obstruction) give stronger freedom to change fillings in their own domains.

**Proof.** Use the normal code Q of G with the [literal forward decoder](../formal/FrontierResearch/Directed/Delay.lean#L45). Write R(q) = q J S K I for decoding, using J of that file here only. Put

    D = λv q t.R(q) (v v q t),             W(p) = D D Q p.

D is normal. The three initial head contractions and decoding give W(p) →* G(W(p)). All W(p) for closed p therefore agree by the [finite range argument of A137](finite-sections.md#2-from-a-collision-to-an-argument-that-cannot-disappear), applied to λp.W(p). No equality with the parameter still free is inferred.

Let star be full development of the redexes present at the start of one parallel round. For an exterior E(z) put

    C₀(z) = E(z),          Cᵤ₊₁(z) = star(Cᵤ(z))[z := G z].

Cᵤ is a reduct of E(Gᵘ z), using E as a context. For p a free variable or any Pᵢ, the sequence Cᵤ(W(p)) is cofinal among reducts of E(W(p)). Indeed W(p) is syntactically an application. Full development therefore commutes with filling z, developing the filling too. In the filling it contracts D D and leaves p unchanged. Complete each surviving restart. Each advance thus extends one full development. The [parallel triangle argument](finite-without-return.md#cofinal-finite-forests) gives cofinality, even for reductions under binders. In particular H(W(x)) needs x for a fresh x and every eligible H. Take E(z) = H z. Every stage contains x, and reduction from an x-free endpoint could never restore it.

Take an extra distinct marker Pⱼ. Join the calls at all the selected markers and this extra one. With E(z) = z advance their joint endpoint to C_N(W(Pⱼ)) for N positive, using the j path. A finite successful diagram can be found by enumerating reductions and stages. This is done before choosing H. Track the other markers from their individual starting calls. Each is rigid, since the sole contraction within it restores Ω, and no marked copy can supply a binder. After putting any eligible H outside the endpoint, no reduction can lose all copies of any one tracked marker. Otherwise replacing this input marker by x throughout that history and skipping its internal steps loses x from H(W(x)).

All such copies lie in C_N outside the W(Pⱼ) sites. In D D Q Pⱼ the normal D and Q cannot contain the marker, D D does not have head δ and Pⱼ contains no other marker. A marker cannot contain the whole call either, by its proper subterms. Thus replacing all the W(Pⱼ) sites by z preserves collective need of each group in H(C_N(z)), since any erasure specializes back. Filling by an arbitrary zero V also preserves it. Replay all exterior reductions with z in place of descendants of V, which cannot supply a binder. Marked copies cannot move into V by substitution because V is closed. For n ≥ N apply this argument to the eligible context H(Gⁿ⁻ᴺ [ ]). This gives the required reduct from H(Gⁿ V). Confluence transfers the statement to any representative. ∎

**Consequences.** At arbitrarily large n even a single eligible Hₙ and zero Vₙ with a common finite bound on the number of disjoint redexes along cofinal reducts of Hₙ(Gⁿ Vₙ) would imply infinitely many fixed classes. The same follows from a λI representative at each such test. A λI-term uses every binder, reduction preserves that property and each marker contains a vacuous binder. The tests need not use the same Hₙ or Vₙ.

For the first test at the start of this note, join Gᵈ Ω to a λI representative and lift the path at the marked Ω to a free z. Ω is rigid. Replacing closed copies by z preserves use of all enclosing binders, so Gᵈ z has a λI representative B(z). Either z is absent, giving a constant power, or every iterate of B uses z even after reduction. Then the identity is eligible for G, since an erasure would persist to a multiple of d. The values Gᵏᵈ Ω all have λI representatives. Apply the uniform assertion. This extends [C017](../research/claims/C017.md) without claiming that G itself has a λI representative.

## 2. Reading a label with changed entries

Write ⟨x,y⟩ = λs.s x y, L = λu.u E and E = λx y.⟨y,x⟩. Fix the [actual A104 terms](two-images.md#1-the-two-maps) with any closed inequivalent initial tags. We use their literal classifier label J and anchors A,B. In particular

    Z(u,v) = ⟨J(⟨u,v⟩), J(⟨v,u⟩)⟩,
    A →* Z(A,A),        B →* Z(A,B),        A ≠β B.

Their separation is proved [independently of the equations](two-images.md#2-why-a-and-b-differ). The following description of individual labels also works with arbitrary closed A,B.

An obstacle to testing Gᵈ only on closed inputs is that different copies of A or B may change in different ways when we replay a reduction with an input variable. Here is the occurrence argument we use in place of applying [the budget projection](../formal/FrontierResearch/Directed/Project.lean) to a changed classifier.

### The syntax

Open the outside binder of J(⟨x,y⟩) with a fresh a. Use the [literal stage terms](../formal/FrontierResearch/Stages.lean#L62). In this paragraph F and R denote the two stage programs, independent of the initial pair t = ⟨A,B⟩. Their definitions, writing I for identity, are

    Y = (λv w.w (v v w)) (λv w.w (v v w))
    C = λf g r u v.f r (a (I r)) ((f (I r) u (g (I r))) v)
    D = λf g r.f (I r) (a (I (L r))) (g (I r)) (g r)
    f(g) = Y (λw.C w g)
    R = Y (λg.D (f(g)) g)
    F = f(R).

The open body is F t (a ⟨x,y⟩) (R t). The [stage calculation](../formal/FrontierResearch/InnerDelay/Carry.lean#L32) shows that its weak head path is infinite. One block replaces the front argument u of F r u v by a (I r) and replaces v by (F (I r) u (R (I r))) v. Thus J has a binder and no head normal form. This remains true with arbitrary x,y. Substituting for a preserves the infinite run.

Temporarily abstract the four data A,B,x,y individually to inert letters. Use different letters even for identical data. We will allow **each occurrence separately** in a reduct to be filled by an arbitrary closed term. They may subsequently reduce, be copied or disappear. The same rules hold with terms open just in an external parameter z, avoiding capture. The following three properties hold.

* All reductions outside the letters are reductions of the abstract syntax. The remainder is λI. All occurrences of a are applied to a pair or an expression printing a pair as specified below.
* The original raw argument a ⟨x,y⟩ survives in at least one place in **every** reduct, keeping the two children in order. From any such displayed place, after independent changes, its descendants contain the respective reducts of both new children.
* If all data are closed and an occurrence of a has a **closed** immediate operand, that operand comes from a raw pair or a printed entry. If the operand is already an abstraction it is a literal pair, with each child a reduct of an individual datum. This statement continues to hold after independent changes.

Here are details to justify the assertions, including contractions under pending binders. Give an index the abstract sort i and the argument a M sort U. In the control syntax use the types

    f : i → U → T → T → T,        g : i → T,

with i,U,T distinct base sorts, arrows associating to the right. An item f r u (g r) has type T → T. Each instance of Y at result type X is typed by giving its half the recursive type b = b → (X → X) → X. This use of types is just a substitution invariant on finite derivations. No normalization is being inferred.

Treat the following whole expressions as primitives with the indicated internal reductions. Use a bound index variable r or the initial pair of letters for χ.

1. Index arguments have sort i and form Iᵏ χ for k ≥ 0. Contracting any I there preserves this description.
2. A packet of sort U is the raw a ⟨x,y⟩, or a applied to a reduct of I (Iᵏ χ) or I (L (Iᵏ χ)). Keep that source when reducing internally. Each printed expression uses its index linearly. A variable index still occurs once in every reduct. A ground index uses each of its two letters just once. The first weak head binder at a ground index is the literal ordered or reversed pair by the [two paths](../formal/FrontierResearch/TwoImages/Terms.lean#L20). Every abstraction reduct goes through it by head factorization. Neither child ever acts as an operator, including on the way to a pair. In the exchange calculation the only applications to individual letters have a selector variable or the exchange abstraction as operator, possibly after its first argument.

These two descriptions are closed under substituting an index for a bound index variable. In a packet replay the old internal path with the new index substituted. With a ground index the argument is linear in its two letters, so the two resulting slots may always be filled independently. Substitution of any other control argument does not affect these interiors. To see that these are all the cases, type the displayed programs treating the index and packet expressions as units, with substitution also acting on their recorded free names. No control application has result sort i, since no function type used there returns i at its last arrow. Thus an actual argument substituted at i is always an index as described. A packet or index is never an operator in the control. Within an index the pair is only under identities. Within a printed packet a pair may meet E, which returns both children. Consequently steps at filled letters act internally and every other contraction projects to the described syntax, also after independent changes. All binders of the expanded syntax outside the letters are used. This holds initially by inspection and remains so under β. In particular no contraction there can delete the distinguished raw packet. It has no control variables free except a, which stays free in the open body, and is never itself an operator. This proves the assertions.

### A comparison with arbitrarily many later reductions

Write d(U,V) for the minimum number of [parallel rounds](../formal/FrontierResearch/Directed/Budget.lean) from U to a common reduct, with the V path unrestricted. Use it only for convertible terms. It obeys the triangle inequality by parallel diamonds. Advancing the left source by reduction costs nothing, and a common context preserves an upper bound, taking the maximum for several holes.

On both sides take reducts of the abstract label, fill letters independently, then compare the resulting terms. Pick one surviving raw pair on the left, now filled by U,V. If the left cost is m, there are comparisons at cost at most m from U and V to two of the **finitely many fillings on the right**. To prove this, open both binders at the same fresh name a and follow the selected packet on the left to any surviving copy in the join. Its two children have reduced in at most m rounds. This restriction of the budget holds because the packet only moves or copies as a whole in exterior substitutions. In one parallel round each surviving copy receives at most the one internal parallel round on each closed child. This includes nested exterior contractions.

At precisely this address the right occurrence of a must be native to the right control, since the fillings are closed. Its immediate operand is the same closed literal pair. Apply the third property, retaining the history of the right letters after the comparison began. Any eventual ground index has its two children from the finite list of right fillings even if its two letters changed independently before the comparison. This proves the bound. On an unchanged literal right label the alternatives are more precise. They are its actual ordered raw children or one of (A,B),(B,A). This argument does not assert that independently changed labels use a single list of links.

## 3. The open path from two tests

Push an exchange at Z through to its children by L Z(x,y) = Z(y,x). Fold ground expressions into closed constants. A variable at a leaf has form Lᵏ z for k ≥ 0. If this is the whole expression, Lᵏ Ω and Lᵏ P reduce to different rigid spines Ω Eᵏ and Ω K Eᵏ, writing the superscript for repeated right operands. The first is λI. Section 1 gives infinity.

Otherwise choose any path from the outer Z to a variable leaf, taking the first label and one of its raw children at each step. We make the following deductions from the two tests.

1. Gᵈ z is openly a Church pair with two abstraction fields.
2. In a fixed open representative T′(z) of this pair the selected path is still present. Each label along this path is as in §2, allowing independent new data at the letters. Its selected raw child continues the path. The leaf is literally z Eᵏ.

**Proof.** Join Gᵈ P to the test value, using the literal pair and the reduced leaf P Eᵏ. Mark P in the input. Until the join every marked copy is inert. Thus the common reduct, with these marked copies replaced by a fresh z, is an open representative T′(z). We inspect it also from the test side.

A Church pair survives literally except for reductions in its children. Both outer labels remain abstractions, and no input mark can cover a whole binder. Follow a surviving raw pair at each selected label by §2. Its chosen child comes from the specified subtree. At a label, every P mark must be inside an individual filling, inclusively. Indeed the exterior is λI so the unused binder of K has to come from a filling. If the K is properly inside a filling the whole mark is inside it. If K is an entire filling, the only exterior applications to such a letter inside a raw pair, index or printed operand have the operators listed in §2, none equal to Ω. No mark can straddle a Church pair boundary either, by its rigid selector head. This reasoning allows marks in **any** of the other data, including copies of A and B. The terminal P Eᵏ is rigid and the only possible mark there is the initial P.

If that P is unmarked, apply the second test to T′(Ω). Compare on the left down the selected path with the original T(Ω) on the right. At a pair project the first field, then apply the last assertion of §2. Either the right child continues the original path or the comparison now faces A or B. For a right anchor expose its displayed Z pair and continue, always retaining an anchor on the right. Thus the rigid leaf P Eᵏ would agree with Ω Eᵏ or with an anchor. The spines differ, and no anchor is a zero. This contradiction proves both deductions. ∎

## 4. Why the selector disappears

Here is an additional property of the actual J. For any context with finitely many closed labels J(Mᵢ) in designated places, if the term drops a free name s, it still drops s when those places are replaced by fresh variables xᵢ. Use the same classifier as §2. The Mᵢ need only be closed.

It is important to prove this. An unsolvable abstraction such as λa.Ω could erase s on application. Even in J, checking the printed pairs alone misses something. Put V = λp.p (λu v w.I) s. Every V ⟨m,n⟩ drops s. The recursive program also holds V r at an index r which is still bound, before any choice of pair.

**Proof by cofinal reduction.** Reduce each designated J to the form

    λa.(Y B) t u v,           B = λw r b c.w r (a r) Q.

Indeed in λw.C w R contract the applications of C and I r in the first packet. Q is the remaining argument, which can mention the binders. In the displayed state u = a Mᵢ and v = R t initially. Whatever the operands, developing every old redex gives, in the operator position, (λw.w (Y w)) B′ where B′ is the developed B. Finish the unfolding to B′ (Y B′), then apply to the three developed operands. The new state is

    (Y B′) t′ u′ v′

for some operands, since B′ still starts λw r b c.w r followed by two arguments. Under the outside binder its first such argument is still a r. After application to V, that position holds a development of V r. This position under B′, independent of the *current* index t′, is what we record.

Decorate the actual term, keeping a second reading. An unopened marked abstraction of this form reads xᵢ. A marked application that has consumed an operand is stored as the new state without the outer binder. It reads xᵢ applied to the recorded operand below. Ignore all other parts of this state in that reading. Its actual root is an application. The rest of the syntax is read by congruence.

Advance the whole decorated term in rounds extending full development. At an ordinary redex advance body and operand before substitution. Inside a state advance the recorded argument recursively, develop all ignored parts and finish the head calculation above. An unopened abstraction stays unopened with its renewed state under the binder. If it is the operator of an old redex, advance it under its binder and advance the actual operand V to V′. Consume the operand. The new state now records P = V′ r under B′ and the second reading uses the reading of V′. All binders are chosen fresh. These are extensions of full development, since when an old redex is contracted the extra reductions in body and operand can equally be made after substitution, including at all copies.

Here are precise rules for subsequent advances at the recorded P. They avoid an η step.

* While P = W r with r fresh for W, read the operand as the reading of W. If W is an application or a variable, advance W and keep this convention.
* If W is an ordinary abstraction, the next development contracts its application to r. For the resulting P′ read the operand henceforth as λr followed by the reading of P′. This is just the advanced abstraction up to renaming. Advance the recorded body recursively thereafter.
* If W itself is an unopened marked abstraction of label j, its reading was xⱼ. Keep xⱼ forever as the operand reading and develop the actual P without further records there.

These instructions are recursive on proper parts of the old syntax. Ignored material cannot move into the record. In the renewal calculation the new operator contains B′ whole, with its own binders intact. Substitution from outside preserves the record, acting also under its fresh r and on any recorded subterms. In particular a pending W may turn into a binder by substitution and the next round then uses the appropriate rule. Thus each advance gives a β-reduction, possibly empty, of the second reading. No free s in that reading lacks a free occurrence in the actual term, since the extra variable names xᵢ differ from s. Cofinality as in §1 now proves the assertion. If an s-free reduct exists, some advanced state is s-free and so is its reading. This argument works for nested applications of the marked terms. ∎

**Application to G.** Take Π = T(P), a pair of two literal labels. Then G Π =β Gᵈ(G P) is a pair by §3. By head normalization G ⟨x,y⟩ reaches λs.s U V with x,y free. Indeed the head computation reaching this display after filling x,y by the labels cannot have entered a label, which has no head normal form. The filled U,V each drop s by confluence with a genuine pair, as the rigid head s fixes the two argument positions. By the preceding assertion U,V drop s also before filling. We have proved openly

    G ⟨x,y⟩ =β ⟨g₁(x,y),g₂(x,y)⟩

with no s free in either gᵢ. Head exposure on its own would have left a gap here.

## 5. Charging two coordinates

Let g be the pair of expressions of §4. Fixed tuples for g correspond bijectively to G-fixed classes by pairing. Indeed a g-fixed tuple gives a fixed pair. Every G-fixed class is represented by a pair by §3, and a pair equality implies equality of both fields by confluence. Each field of a fixed tuple has an abstraction representative, again by §3.

By iteration and open pair cancellation, the two coordinates of gᵈ(x,y) agree openly with the two fields of T′(⟨x,y⟩). In the selected path reduce the terminal ⟨x,y⟩ Eᵏ to a literal pair with its two variables in the appropriate order. This is where it matters to have an actual pair **before** exchanging. In general L² z need not equal z.

**Samples.** Use the normal code Q of the closed term M = λx y.⟨g₁(x,y),g₂(x,y)⟩, decoding R as in §1. With selectors p₁ = K and p₂ = λx y.y, and h ≥ 0, put

    Dₕ = λv q s.R(q) (v Iʰ v q p₁) (v Iʰ v q p₂) s,
    Nₕ = Dₕ under h unused binders,
    Xₕⱼ = Nₕ Iʰ Nₕ Q pⱼ.

Here Iʰ means h operands. Each coordinate has a [forced initial delay](join-cost.md#2-the-forced-initial-steps). All components are normal, and until h nonidle rounds have been spent the only redex strips one unused binder. The resulting Sₕⱼ = Dₕ Nₕ Q pⱼ reduces to M Xₕ₁ Xₕ₂ pⱼ and hence to gⱼ(Xₕ). These are actual fixed tuples of g. Decoding and the two selections require no reduction of an Xₕⱼ.

**Suppose a tuple class occurs at unbounded h.** Fix representatives b₁,b₂ that are literal abstractions. In this paragraph write c for the directed cost of §2 to avoid confusion with the exponent d. At a matching h put

    m = maxⱼ c(Xₕⱼ,bⱼ).

Every join to bⱼ ends in an abstraction, so c(Sₕⱼ,bⱼ) ≤ m−h. Advance the left term to gⱼ(Xₕ) for free. Extend on the right to gⱼ(b) at fixed cost c(bⱼ,gⱼ(b)). By congruence through d−1 further iterations, for each coordinate

    c(gᵈⱼ(Xₕ),gᵈⱼ(b)) ≤ m−h+C

with C independent of h. Transfer this estimate to the literal fields of the template above by triangle, increasing C by a fixed amount. Indeed the finite joins proving the two open equalities specialize to joins with the same budgets. A separate equality only at each closed Xₕ would not justify this.

Compare the selected first field. By §2 the left selected child at Xₕ compares at the same budget to one of finitely many right fillings. Return to the corresponding selected child at b at bounded extra cost. In detail, that child at Xₕ is convertible to the same child at b by congruence. So any right filling actually reached is convertible to the chosen child at b. Take the maximum directed cost from all compatible right fillings to this one term, including zero in the maximum. Everything used to define that constant is fixed before h. Descend in this way, projecting the first field of the next pair at no cost. Paid constants add only along a fixed finite path. At the terminal pair project **both** coordinates. We obtain

    m ≤ m−h+C′

for one C′ independent of h. This is impossible for unbounded h. Hence every class occurs at bounded indices, so the pairs give infinitely many distinct closed G-fixed classes. Countability is automatic for finite syntax. ∎

## 6. Limits

The argument separates infinitely many classes without deciding which sample pairs agree. It does not assume a bound on comparisons between arbitrary representatives of a class. Arbitrary behavior away from the two tests is allowed. One hit alone gives no such result, since an operator constant at that value realizes it. Neither test provides a representation for general G. In particular an infinite list of unrelated entries need not give a finite set of right fillings in §5.

The selector argument uses the literal program, including the operator beneath its recursive binder. Can an analogous persistent copy of the argument be forced for an arbitrary hypothetical finite counterexample, even where no printed data are controlled?
