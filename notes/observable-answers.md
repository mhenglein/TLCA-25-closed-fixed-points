# When can a program return an encoded answer?

17 December 2026 · [Question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7797390416) · [Negative test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7797441929) · [Histories](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7797485884) · [Changing argument](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7797574254) · [Decoding](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7797626235) · [Uniformity correction](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7797671061) · [Checks](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7797848216) · [Review](../reviews/observable-answers.md)

All terms are finite and untyped, with β alone and no normality restrictions. Write S(F) for the closed fixed classes of F. A program realizes a table if one closed term takes each input to its prescribed output, with no requirements elsewhere.

[Depth observations §4](depth-observations.md#4-a-classifier-with-unprinted-inputs-at-both-layers) can implement **any finite table on distinct closed classes**, returning the answers inside two particular list constructors. Could a closed observer convert these into the two formats of [Recursive receivers §8](recursive-receivers.md#8-removing-one-full-iterate)? That would prove an infinitude result without needing a way of distinguishing the inputs by their head behavior.

**No.** Even labels of a single such list cannot give two different formats. We get a different test applicable to **every** operator, including ones that expose binders.

## 1. The test

For each closed G we construct a closed encoding C_G of a packet t with the exact equality rule

    C_G(t) = C_G(u)    iff    Gⁿ t = Gⁿ u for some n ≥ 0.             (1)

The same rule holds in the theories of §4. The two uses of n must be the same. For G = I = λx.x, even this injection has a restricted decoding law.

Suppose F has no closed injection of the closed β-quotient into S(F). This includes any hypothetical finite count. Take any nonempty **finite** set of inputs X in S(F), and assign arbitrary closed values t_X. Then

    X ↦ C_G(t_X) is realizable
      iff
    X ↦ Gⁿ t_X is realizable for one common n ≥ 0.                    (2)

The same holds on finite sets of periodic points, and on finite sets of labels from a single literal A123 list whether or not they have any connection with F. In particular with G = I we can discard the encoding entirely when asking for realizability. If (2) fails at a finite set of periodic points there is an explicit injection into the **fixed** classes. The result needs no given list of *all* solutions.

We prove the implications by reading a finite path ending at an actual pending call, where a new packet may be passed on every turn. We also give the version for infinite sets, a counterexample to a uniform bound there, and an operator with infinitely many fixed points invisible to the format test. These are ordinary proofs. We have no reduction of an arbitrary pair of fixed points to a violation of (2). [TLCA 25](../research/problem.md) remains open.

## 2. A path that can end at any depth

Use the [front calculation](recursive-receivers.md#projecting-to-the-copied-front). A square stands for arbitrary syntax in its local scope, independently at each site. All displayed binders are fresh. Use

    A = λf g i y w.f f □ □ □ □
    B = λf g i y w.f f □ □ (R □) □
    stage(R) = A B □ □ □ □.

The notation suppresses choices at the squares. The copied front B contains the **next** reading R. Enclosing binders are available in R. Choose a code P and packet r as follows.

    Δ       = λv q.q I v q
    P       = λe v q r.e A B □ □ □ □        with R in B equal to v v q U
    C(P,r)  = Δ Δ P r.

U is arbitrary and can depend on all nine local names. A **path** is a finite literal expression ending in C(P,r), or a stage(R) with R a path. Its depth counts stages, so C(P,r) alone has depth zero. A term passes if it has a reduct which is a path. We also use a restricted test where P is the particular normal Q of [Recursive receivers §2](recursive-receivers.md#2-a-solution-carrying-any-closed-parameter) and r must be a tag of one specified format there, with arbitrary contents. In this test allow the tag hole to use its local h in either λh.h □ or λh.h □ I. The actual W(t) as an encoding of closed values takes h fresh.

Here and below a stage's first operand means B. The four remaining operands are unrestricted. A stage repeats blocks of five head steps. After a complete block the operator and first operand are both copies of B. A call reaches a stage after seven head steps, using e = I, v = Δ, q = P and the given packet. These steps never require inspecting U or r. A stage or a call has no abstraction reduct, so the application R □ in a path cannot contract at its root.

### Reading a path

At each of its d stages open the copied front of the path, specializing its five local names to I. Do this from outside in. At the terminal read the program P and packet r with these specializations made. Also read a closed update on packets if the original term is closed. More precisely after specializing the earlier names put

    L = λs.U[I/e, Δ/v, P/q, s/r, I/f, I/g, I/i, I/y, I/w].

Only the **indicated occurrence** of U in P is used, and the surrounding r there denotes the packet binder. Keep other free parameters free. The answers at every depth n ≥ d are

    P,   L,   Lⁿ⁻ᵈ r.                                                (3)

We can additionally read a name for the program, namely the first of the four squares after A B in P with e,v,q,r all set to I. This name stays unchanged in (3). It may be chosen independently of the update. There is no presumption that reading syntax is a λ-definable operation.

**Refinements.** From a path a cofinal sequence of paths is obtained by full parallel developments with extra steps to finish started blocks, including exposure of the old terminal and removal of its leading identity. In a stage the development reduces the loose arguments, develops the two fronts internally and contracts A B. Completing the block forwards the developed B. In that front, R remains the operator of a permanent application. At a call the Δ Δ step starts, also developing inside P and the packet. Exposure produces a new stage with the new terminal in its copied front. U was in an argument position in a variable spine, so it was only developed internally before substitution. These instructions can be performed inside out. They extend full development, giving cofinality by triangle and diamond as in [§4 of the earlier proof](recursive-receivers.md#4-opening-a-return-at-w). They also work for the restricted test because the exposed Q copies the tag unchanged. Thus passing either test is β-invariant. Specializing external parameters preserves the tests.

**Agreement.** If a path reduces to another path, depth cannot decrease. Their answers (3) and the extra name agree by β at every depth where both are defined. Moreover any marks initially in squares, U or packet can only occur inside such positions in the final path. For a restricted terminal allow marks only in tag contents there.

Use [weak head factorization](../research/claims/C019.md) and induct on the size of the final path. To land at a terminal the path must start there and retain the initial head. The arity is three with exactly two binders at Δ. Every other arity-three stop from a call or stage has at least three binders. Only the program and packet can have changed. The fixed syntax of the program has variable heads under binders, hence these changes preserve the program shape and update up to β.

To land at a stage the head prefix must end at arity five. If the source is a stage, any number of complete blocks retain its first operand B. If the source is a terminal, first expose it, which advances the packet by one update after the specified specialization. All extra blocks retain that first operand. In the restricted suffix the two fronts and all four arguments reduce independently. Open the copied front. Apply induction to the smaller comparison at R, since the application there is permanent. This proves the depth and answer claims. In particular two paths reached from one term give the same answers at every sufficiently large common depth, by joining and finishing again.

For marks use the [OR rule](masked-returns.md#2-a-certificate-permitting-independent-fillings). The same head factorization can carry the marks. At a contraction transfer the redex and binder bits to the result root, and binder and variable bits to each substituted root. Internal steps can be moved past the contracted head step by reducing their residuals in the body and in every used copy of the argument. The endpoint bits agree by substitution and union of bits. More formally the indexed parallel proof of factorization keeps its costs on the erased terms. Its substitution square holds with root prefixes given by union, since prefixing an application prefixes just its contractum, and union commutes with the variable and binder transfers. This gives the same head prefix and restricted suffix proof on marked terms.

Along the complete blocks the required f positions and leading applications have no marks. Substitution of a marked operand can contribute only in the four loose arguments of the next stage. The copied front itself stays intact. At a terminal exposure the old code remains in q at the next call with the same allowed sites. Occurrences inserted in U are allowed as part of the new packet. In the restricted version only tag contents are marked at the terminal, with no changes to the prescribed code. At the suffix compare the copied front as before, inducting at R. Thus marks cannot enter the required syntax. This also explains why a test requiring the old **leading** front to stay the same would be problematic.

### An encoder

Choose P_G using G at the name position, I at every other square and U = G r with r the program's packet variable. Put C_G(t) = C(P_G,t). Here L = λs.G s. We only apply L to arguments, so no η step is used. By agreement, equality of two such calls implies the right side of (1).

A single exposure gives a fixed context D_G with

    C_G(t) = D_G[C_G(G t)].

In detail take the exposed stage with a hole at R in B. No other occurrence depends on the old packet since it was used only in U, the leading A is independent of it, and v v q in R has become Δ Δ P_G. The hole is under fresh binders. Equivalently use one closed term D_G applied to its argument. This also works uniformly with G an external parameter. Iteration proves the converse in (1). For any n a program K giving Gⁿ t_X on the stated inputs therefore realizes the encoded table by

    X ↦ D_Gⁿ (C_G(K X)).                                               (4)

## 3. Transfer from one collision

The [one-collision rule](depth-observations.md#1-one-open-test) uses a specific closed family of fixed points of F. To recall its hypotheses, use normal R,Q with R z Q = F z openly. With five dummy binders d and a stack t̄ of t,I,I,I,I put

    V(t) = λv d h.h (v v t̄ R Q),    N(s,t) = V(s) V(t),
    P₀(x) = λd h.h x,               Z(t) = N(t,t) t̄ R Q.

Z(t) = F(Z(t)) by unfolding. If the closed map λt.Z(t) is not an injection on closed classes, a single collision supplies a positive p with the following consequence for either path test. Write D₁ for the intersection of all finite power images of F on closed classes. If X is in Fᵖ(D₁) and H X passes, then

    H(Fᵏ z) passes at a fresh free z for some k.                       (5)

H is any closed program. One may also use a context with free parameters. Every point on a complete backward history belongs to Fᵖ(D₁). Such a history is a sequence X = X₀, X₁, … with F Xᵢ₊₁ = Xᵢ. The needed properties in addition to β-invariance and substitution are the following.

**Perpendicularity.** If T(a,y) and T(x,b) pass for fresh x,y and closed a,b, then T(x,y) passes. Apply the [mask union argument](masked-returns.md#2-a-certificate-permitting-independent-fillings) to T(a,b). Give a root bit to every inserted a and a different bit to every inserted b. Replacing a marked subtree by a fresh name amounts to testing with a hole. Any free hole head with any stack of operands in a successful literal path is inside an allowed position. Indeed the required heads are all binders, bound variables or the specified closed Δ. All loose positions are whole arguments. Hence remaining such heads can be filled independently without affecting success. The same applies to the restricted normal code, which is closed and leaves only the tag content free.

For each group separately replay the witness with that group as holes, leaving their interiors unchanged. Its bits finish only inside allowed positions. Join the two witnesses on the underlying term **with both sets of bits carried**, and finish again. The marked parallel diamond uses the same union and substitution laws as in §2. By agreement for marks, both groups now lie in allowed positions. As in the mask rule, work back along this common path with the union. A redex with unmarked binder outside a hole replays as usual. A marked binder puts a hole at the result root, corresponding before contraction to an inert hole head with its operand. A contraction inside a hole has no effect. The rule also permits renaming or sharing the surviving holes and supplying their local arguments. Thus masking both groups succeeds already on T(a,b), giving the assertion.

**Finite cut.** In a reduction from a context of N(s,t) to a path, track the recursive calls as in [Guarded observations §1](guarded-observations.md#1-reading-a-collision-twice). A call still pending at the witness has a redex with seven leading binders. Outside the loose positions the only redexes are at the five-binder front or at Δ Δ. In particular the program shape in the terminal contains no exterior redex. Every pending call is therefore inside a loose position. The same argument applies in the restricted syntax. Replacing a surviving call at generation j by P₀(Fᵏ⁻ʲ z), with k larger than all these generations, preserves the witness. At the initial sites this gives P₀(Fᵏ z) up to β. This is the required cut, including for different or open labels.

This proves (5). For example if H takes two points on complete histories to the two different W formats, (5) is impossible. The first restricted test would hold on the other history too. A path for the restricted test passes the general test with update preserving the packet, so agreement excludes the other format by cancellation in the tag. Thus the explicit Z gives an injection. No assumption on how many initial lambdas F or its outputs can expose is involved.

## 4. Which equations survive?

Let Θ be the λ-theory generated by β and any pairs of points on complete histories of closed operators F with the indicated collision. Require for each pair X,Y from F and each k some X′,Y′ with Fᵏ X′ = X, Fᵏ Y′ = Y and X′ Θ Y′. This includes identifying all fixed points, all periodic points, or all points on complete histories of any such F. One can use several F at once. All generating pairs are closed. Equality in Θ is a finite chain of β steps and replacements of such pairs in contexts, including under binders.

**Rule.** Passing is invariant throughout the chain. Moreover for any two path readings of Θ-equal terms the three answers (3) and the name agree in Θ at every sufficiently large common depth. To see this for a generating replacement in H, take k and a single open literal path witnessing (5). Fill its free input with X′ or Y′. Both results give paths of the **same depth**. Their programs, updates, packets and names are Θ-related separately. Indeed they are the corresponding open components after the two substitutions, including the specialization of the bound names to I. In particular the two occurrences of U defining the updates come from the same position of the same open code. No projection out of an arbitrary Θ-equality of abstractions is needed. These agreements persist by congruence on iteration. At any change of the chosen path for a fixed term, agreement in §2 gives the same statement by β alone. Take a maximum along the finite chain.

Consequently for closed G and arbitrary packets,

    C_G(t) Θ C_G(u)    iff    Gⁿ t Θ Gⁿ u for some n ≥ 0.             (6)

The reverse implication again uses (4). In fact the encoded programs can also differ. A comparison of C_G(t) and C_H(u) gives **G Θ H** by reading the name, and agreement of the two orbits at all sufficiently late common times. Conversely G Θ H and such a meeting suffice by congruence. This is why P_G stores a separate G. Passing from λs.G s to G by η would not be justified.


### Reading a table

For an arbitrary set of fixed points assume a closed H gives the encoded answers. At just **one** row the terminal itself witnesses success up to β. Use (5) for H, obtaining a path of depth d at H(Fᵏ z). Let K z denote its packet after specializing the local names to I. This is a finite expression in z, hence a closed program on z. At each fixed X the path now reads H X. Its update at X agrees by β with λs.G s by §2. Comparing with the literal call for the prescribed answer gives

    for every X there is j ≥ 0 with Gʲ(K X) = Gʲ⁺ᵈ t_X.               (7)

Conversely (7) suffices using (4) with d in place of n, by (1). On a finite set let m be the maximum j. Use λx.Gᵐ(K x) and n = m+d in (2). For finitely many periodic points choose a positive common period l, and fill z in (5) by Fʰ X where k+h is a multiple of l. This replaces K by λx.K(Fʰ x), with the same conclusion. On a complete history the corresponding assignment in (7) uses K on any k-th predecessor of X. For injective G no additional j is needed.

The common bound on j does not follow just from one common path on an infinite table. Section 6 gives a closed counterexample. On fixed inputs or those with a common period one can also use different G_X on different rows. In that case (5) realizes X ↦ G_X using the name, and (7) uses G_X throughout its row. Conversely if the names are realizable too, use (4) with that name. The constructions of C and D are ordinary abstractions over the operator. On arbitrary histories the readout of the name, like the packet, takes a k-th predecessor as input.

With the restricted test we can even recover the actual t_X in an assignment X ↦ W(t_X) on any set with a common period. The packet stays unchanged. At an actual row its tag content, with h opened, must equal the prescribed t_X, by agreement and cancellation. Specialize the extra h to I in the decoder.

## 5. Reading from a list without being given its payload

Use as inputs any labels X = J(u) from one literal A123 list with the [five-step syntax](recursive-receivers.md#1-follow-any-one-receiver). There is no collision assumption in this section. Even when J is injective, an argument using a program on u would not prove the existence of a program on X. We prove a simultaneous statement for **all** these X.

If H X passes at one label, the **terminal data** of a path for H X can be computed from X on all the labels using one and the same finite expression. More precisely use a skeleton whose loose positions can contain j and the local names. Outside the terminal, in the loose positions of stages only, allow a further parameter w for the private payload. The terminal program and packet have no w. With j = J(v) and w = v the expression represents H(J(v)) up to β. The statement holds also with the restricted terminal. In particular different labels cannot be converted to two different W formats by any one H.

### Keeping the whole input

Fix the label A = J(u) at the successful row. To a concrete term T attach a reading E(j), where E(A) = T up to β. Use the following inductive derivations with additional free names permitted.

* A variable has itself as reading. Application and abstraction combine readings, freshening binders.
* An arbitrary reduct of the literal A has reading j.
* An arbitrary reduct of the application A U has reading j E(j) if U has reading E(j).

In the last rule U need not be closed. The second rule always gives a literal binder with a root-active body. The last rule gives a root-active term, by the five-step calculation for **arbitrary** receivers. Substitution of a derived term for an ordinary free name preserves derivations with the corresponding substitution on readings. For the last rule use stability of reduction under substitution.

A forward reduct inherits a derivation with the same reading up to β, indeed the agreement of readings holds on every label. To verify one step, an internal change in either special rule is already allowed. At a structural contraction with structural binder use substitution. When the operator was derived by the second rule use the last rule, keeping the argument and its reading. A term from the last rule cannot supply a binder. This covers nested applications and arbitrary changes under a lambda. In particular start at H A with the indicated input read as j and reduce to a literal witnessing path.

### Following the path

Induct on its depth. At a terminal Δ Δ P r the whole term cannot come from the last rule. A reduct of A U at arity three with a head binder has at least three leading binders by the five-step calculation. Proper application prefixes before the packet reach binders, so they also cannot come from that rule. A head Δ cannot be an unapplied label. All the required normal pieces have structural derivations down to their loose positions. Indeed none is unsolvable, whereas both special rules give unsolvables. This gives the required terminal in j including its packet as an expression in j. For a prescribed normal Q and tag format the same argument includes the whole Q and the format up to the tag content.

At a stage with a structural derivation at the root, its proper application prefixes reach binders and its required front syntax again has to be structural. In the copied front the application R □ is permanent, so cannot itself use either special rule. Induct at R, retaining all the free local names.

There is one more possibility. A **whole stage** may have been derived as a reduct of A U. In that case its first operand B is a reduct of the literal f_U by exact head factorization. At every five-argument stop that first operand comes from the original receiver, since it is the operand copied at every turn. Give f_U the structural derivation obtained using the given derivation of U. Pass to its reduct B. Open B and follow R by induction as in the structural case. This gives a front expression in j,w agreeing with f_E(j), meaning f with receiver E(j), up to β on all labels.

Now at any label j = J(v), expand j E(j) by consuming the binder of that label. The result is a generic stage with first operand f_E(j), so this operand can be replaced by the front just constructed. The field argument here is E(j) w, using the permitted extra parameter at this stage. No occurrence of w is needed inside the terminal. This proves the assertion at one more stage.

The terminal reading and update (3) are consequently expressions of the **whole label** alone. This includes the contents of any fixed W format with h specialized to I as above. The very same use of agreement as in §4 gives (7) without any history hypothesis, and hence (2) for finite sets of labels. In particular the double labels from Depth observations fit, by taking their outer J.

## 6. An infinite fixed set with no conversion to the two formats

For this paragraph choose the ordinary list with every pair (I,I). Use fresh a as the binder of J. Consider either

    F₀ x = J(x)          or          F₁ x = Ω (J(x)),

where Ω = (λx.x x)(λx.x x). Both are injective by the [literal list kernel](finite-without-return.md#reading-a-finished-forest) and cancellation. Every fixed point of the first is a label and every fixed point of the second is a wrapped label. Consequently **no** observer gives two different W formats at any two fixed points of either map. For F₁ simply precompose that observer with λj.Ω j for the format test.

Nevertheless both admit closed injections into their fixed classes. Expand the indicated right side Fᵢ x literally as Aᵢ(x), inlining J as an abstraction with the single old payload x. Use

    V = λv r.Aᵢ(v v r),       X(t) = V V [t],       [t] = λh.h t.

The two head steps give Aᵢ(X(t)), so X(t) is fixed. If two such terms with inequivalent tags join, minimize the size of a common reduct. Pending stops retain the last operand [t] and have a binder-producing operator. They cannot meet an exposed binder or a permanent outer application. Two pending stops give equivalent tags. Thus the join is exposed. In the wrapped case cancel the Ω application. We have a common reduct of two literal J abstractions with their old fields a X(t) and a X(u).

In each reading mark that old field under the open a. It can be kept whole during reduction, with changes inside its closed operand. It cannot supply a binder. At least one copy must survive, since replacing the old operand by a free variable and losing all copies would contradict injectivity. Opposite marks cannot nest strictly since the payload is closed and the field uses the free a.

If all the opposite marks are disjoint, continue the common reduct to a finished forest of the first reading. Choose the standard waves, normalizing every print to I. Each side still contributes a surviving field, and disjoint marks can never merge. But in this forest exactly one field has a nonnormalizable operand. Indeed the old X(t) persists exactly once in these waves since complete blocks forward the field once. A copy inserted in its place cannot normalize since it is unsolvable, and every other occurrence with head the local a has a normal operand, including the prints in the generators. This contradicts the two disjoint marks. Thus already at the original common reduct two marks coincide. Inside them we obtain a strictly smaller join of X(t),X(u), a contradiction. This is the [marked box argument](growing-inputs.md#2-size-and-cancellation) with a single unprinted field.

### Failure of the infinite uniformity assertion

Take the inputs X(tₘ) for F₀ at all Church numerals tₘ. Prescribe tₘ itself at the m-th input, and let G be predecessor with zero absorbing. Then all the encoded answers are equal by (1), so one constant program works. For each n the table after n steps still includes both zero and one as normal answers. No program on these labels can do this. To see it, with the successful label read as j, carry its derivation of §5 to the normal result. Neither special rule can occur anywhere in a normal form. Thus the same normal result is obtained at every label. This disproves a common finite n for arbitrary infinite tables even on fixed points, when the labels themselves meet the hypothesis of §5. The criterion (7) permits the necessary unbounded j.

**What remains.** Agreement of the chosen observations can hold on an infinite fixed set. The hypothesis of (2) supplies a way to remove an encoding on a hypothetical finite one, even if it is not possible to choose a decoder by inspecting closed values in general. But the known finite classifier returns labels, which themselves always obey (2). It has not produced the violation needed to settle the unrestricted count.
