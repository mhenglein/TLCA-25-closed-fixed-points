# Exact closed terms in reductions from a fixed point

14 December 2026 · [A144](../research/approaches/A144.md) · [Initial plan](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/139#issuecomment-7712640894) · [Lean](../formal/FrontierResearch/LiteralCoverage/) · [Checks](../reviews/A144.md)

## 1. Why the direction of reduction matters

Suppose a list covers every closed term with no abstraction reduct up to β-conversion. Can it produce the exact redex (λx.x) I by **forward** reduction? A representative reducing only to I would be insufficient. We show that an effectively generated list with this coverage can produce every finite closed term exactly. There are two applications.

* For a list classifier constant on the diagonal, every tail of the list can produce every pair of reducts of any one term.
* In any finite counterexample to [Q001](../research/questions/Q001.md), every fixed class admits a single open expression m(z). From **any** representative V of that class, for each closed T,

      V →* Dⱼ(m)[T]       for all sufficiently large j.

  Here Dⱼ takes j complete developments. Every open reduct of m contains a whole recursive packet using z three times. In particular take T to be V itself. There is no η rule or normalization assumption. We also allow T to change with the row of a test.

Lean checks the results in §§2–5 with the explicit syntax hypotheses below. Sections 6–9 give ordinary extensions and two controls. None proves that two distinct fixed classes force infinitely many.

## 2. A test using four normal arguments

Use the [problem conventions](../research/problem.md). A zero is a closed term with no reduct λx.M. Write P for a predicate on the syntax of closed terms. In the formal results, [searchable](../formal/FrontierResearch/Histories.lean) means that some finite binary tree certificate is accepted by a [Build](../formal/FrontierResearch/Data.lean) verifier on the input syntax. Search need not decide failure. We use [A083](zero-return.md) in two forms.

1. If a searchable predicate misses an entire β-class, it misses a zero. See [avoidable and zeroMiss](../formal/FrontierResearch/ZeroReturn/Search.lean).
2. There is one sequence wᵢ of zeros such that each such predicate fails at all sufficiently late wᵢ. Their classes are distinct by the separation clause in [Universal](../formal/FrontierResearch/ZeroReturn/Sequence.lean) and congruence of its probe. The sequence need not be computable.

Put

    I = λx.x       K = λx y.x       S = λx y z.x z (y z)       J = λx y.x y
    B(R) = R J S K I.

The [normal code](../formal/FrontierResearch/OpenLabels/Wait.lean) q(T) is the data term for the compiled SKI tree of T. For all closed T,

    U =β q(T)   implies   U →* q(T)   and   B(U) →* T.              (1)

The first implication uses confluence and normality. The second uses the [forward decoder and compiler](../formal/FrontierResearch/Generator.lean). If R is a zero then B(R) is also a zero, and every reduct of B(R) is exactly B(U) for R →* U. Until an abstraction appears at the head no spine application can fire. The four arguments are normal.

**Coverage lemma.** Suppose P is searchable and for every zero R some reduct of B(R) satisfies P. Then every closed T has an ancestor satisfying P, meaning some V with P(V) and V →* T.

Indeed the test

    Hit(R)   iff   for some U, R →* U and P(B(U))

is searchable by a reduction script followed by the verifier for P. If T has no such ancestor, Hit misses the whole class of q(T) by (1). But a zero missed by Hit contradicts the hypothesis by the spine calculation. In particular, if P persists under reduction and some reduct of each zero satisfies P, then **every written term** satisfies P. See [Exact.ancestor and all](../formal/FrontierResearch/LiteralCoverage/Exact.lean).

It is enough to have hits at reducts of B(wᵢ) for unbounded i, by the second form of A083. For a family t(d) with a Build map for its syntax, put P(V) iff some t(d) reduces to V. The script for this predicate can include d. Coverage of the B(wᵢ) up to β at unbounded indices gives the required hits by confluence. Hence for every T there is a d with t(d) →* T. For instance if the range of a closed F covers every zero class then some F A reduces to T with A just an application tree over [ι = λx.x S K](../formal/FrontierResearch/Interpret.lean). See [Range](../formal/FrontierResearch/LiteralCoverage/Range.lean). Section 6 gives the ordinary argument for a computably enumerable family.

## 3. What a full diagonal forces

Use the literal [C021](../research/claims/C021.md) classifier with closed parameters c = (E,s,d,t₀). The two ends at k are E tₖ and E (d tₖ), with tₖ₊₁ = s tₖ. Put ⟨X,Y⟩ = λv.v X Y with v fresh. Write C X Y for the literal output abstraction on ⟨X,Y⟩. Assume just

    C X X =β C I I      for every closed X.                            (2)

Let P(Y) say that an actual end reduces to ⟨Y,Y⟩. Both endpoint forms have a [syntax verifier](../formal/FrontierResearch/LiteralCoverage/Diagonal.lean). This predicate persists under reduction.

For any zero X, use [directed projection](../formal/FrontierResearch/Directed/Project.lean) at (2). A reduct of ⟨X,X⟩ is reached either from ⟨I,I⟩ or from an end. The first case forces X =β I by taking the first projection, impossible because I is a normal abstraction. The second gives an end reducing to ⟨u,v⟩ with X →* u and X →* v. Reduce both components to one common Y. Now P(Y) holds. By §2, P holds for every closed X, including I.

The same proof works after removing a finite prefix. At X = B(wᵢ) each forbidden end can give the above comparison at **at most one i**. Otherwise the two boxes are convertible. Project the first coordinates and cancel all four arguments, possible since the wᵢ are zeros. This contradicts their separation. Thus for all sufficiently large i the original proof uses an allowed end. The remaining list starts at tₙ and needs no fresh diagonal assumption. Apply the sequence version of §2.

Consequently whenever X →* Y and X →* Z, for every n there is a k ≥ n with

    E tₖ →* ⟨Y,Z⟩     or     E (d tₖ) →* ⟨Y,Z⟩.                        (3)

Simply ask for ⟨X,X⟩ and reduce its coordinates separately. See [Tail.late](../formal/FrontierResearch/LiteralCoverage/Tail.lean).

If also [A127 Prints c S](../formal/FrontierResearch/DiagonalTest/Steps.lean) holds, each pair reached from an end has both components reached from one member of S. Thus (3) characterizes the pairs available, already on every tail. Asking for ⟨X,X⟩ shows that **every** X is a reduct of some member of S. No effectivity of S is assumed. See [Forks](../formal/FrontierResearch/LiteralCoverage/Forks.lean). This rules out excluding a fork by a choice of representatives. Equation (2) alone imposes no restriction here on what additional pairs occur.

## 4. Exact instances of one open term

Let m have at most one free name z. Write m[T] for capture-avoiding substitution for z. Only for the following hypothesis restrict T to zeros.

    m[X] =β W       for every zero X.                                  (4)

One complete development contracts all existing redexes, developing the parts of each redex before the outer contraction. D₀ is the identity. A parallel round may contract any such selection and may idle. If A reaches a in i parallel rounds then a →* Dᵢ(A). For one round this is the triangle property. In the induction step join the remaining rounds to the completion of the first by a parallel rectangle, then use induction starting from D₁(A). Hence every finite reduct of A reaches Dⱼ(A) for all sufficiently large j. See [Develop](../formal/FrontierResearch/LiteralCoverage/Develop.lean).

For X a zero,

    Dᵢ(m[X]) = Dᵢ(m)[Dᵢ(X)]                                           (5)

as syntax. In a single development an argument substituted for a variable can create a new head redex at an old application only if the inserted term is an abstraction. The substitution lifted under a binder still sends no variable to an abstraction. Structural induction gives the one-step identity, and each Dᵢ(X) is again a zero. See [Spine.pass](../formal/FrontierResearch/LiteralCoverage/Spine.lean) and [Window.inside](../formal/FrontierResearch/LiteralCoverage/Window.lean).

Fix any V =β W. Join m[X] to V. If the path from m[X] uses b rounds, the common endpoint reduces to Dᵦ(m[X]). Therefore some reduct Y of X satisfies

    P(Y)   iff   there is an a with m →* a and V →* a[Y].

Here the same Y works for **all** occurrences. The [open verifier](../formal/FrontierResearch/LiteralCoverage/Open.lean) runs a reduction script on λz.m, extracts the body, substitutes Y and checks exact syntax against a reduct of V. A reduct of the closure is again a closure of an open reduct, by inversion under the binder and transport back along renaming. No test for normality of the result is used. P persists under Y →* T by reducing each copy of Y to T. Apply §2 to P.

For each closed T we obtain a with V →* a[T]. Advancing a inside the substitution proves

    for every finite list of pairs (V,T) with V =β W,
    there is an i such that for all j ≥ i and all pairs on the list,
    V →* Dⱼ(m)[T].                                                      (6)

Take the maximum of the finitely many thresholds, or zero for the empty list. The same paths extend to any further **open** reduct of Dⱼ(m), followed by the indicated substitution in the endpoint. Different pairs can use different paths. This proves in particular m[T] =β W on all closed inputs. See [Menus](../formal/FrontierResearch/LiteralCoverage/Menus.lean).

**Moving the starting point.** One can choose b and r depending on the fixed zero X in (4) such that, simultaneously for all i,

    Dᵢ(W)  ⇒ʳ  Dᵦ₊ᵢ(m)[Dᵦ₊ᵢ(X)].                                     (7)

Indeed choose r for the path from W to Dᵦ(m[X]) above. A parallel step is preserved by complete development, using [separate and preserve](../formal/FrontierResearch/FastestPoint/Disjoint.lean). Apply i developments to that path, then (5). Consequently for j ≥ b+i, Dᵢ(W) reduces to Dⱼ(m)[Y] for some reduct Y of X. Advance just the open part. See [Window](../formal/FrontierResearch/LiteralCoverage/Window.lean).

**Changing the request.** In rows d let the two indices be i(d) and j(d), and let T(d) be a closed term. Assume j-i is unbounded above. In Lean d is a finite binary tree and the syntax of Dᵢ(W), λz.Dⱼ(m), and q(T(d)) is supplied by three Build maps. Then

    for some d, every V reached from W in at most i(d) parallel rounds
    satisfies V →* D_{j(d)}(m)[T(d)].                                    (8)

To see the diagonal step, look for a row d and U with R →* U and Dᵢ(W) →* Dⱼ(m)[B(U)]. If R =β q(T(d)) then (1) gives the desired row by reducing inside the substitution. Suppose no row works. The positive test on R with a proposed answer A consists of those two paths and a certificate of A =β q(T(d)). It then cannot hold with R =β A. Its answer can always be represented by an ι-tree. This is precisely [Avoid](../formal/FrontierResearch/ZeroReturn/Search.lean) for the existence of a positive answer. The resulting zero R with no answer contradicts (7) at X = B(R), using j-i ≥ b and peeling the four arguments off a reduct of B(R). Finally V →* Dᵢ(W). See [Moving.moving](../formal/FrontierResearch/LiteralCoverage/Moving.lean). The last reduction has no asserted cost bound. The conclusion is one row, not eventual success at all rows.

## 5. Application to the fixed classes

Suppose F has finitely many closed fixed classes and at least two. For each fixed X there is **one** m for W = X with (4), (6) and the following two properties.

* Every open reduct a of m contains a literal packet P(z), possibly under binders.
* Changing separate free occurrences of z in a to arbitrary closed terms always gives the class X.

With fresh binders, normal code Q = q(F), and the [decoder](../formal/FrontierResearch/FiniteSections/Tag.lean) R, put

    V(t) = λv r y.y (v v t R Q)       P(t) = V(t) V(t) t       S(t) = P(t) R Q.

In particular the packet P(t) is a proper part of the call S(t). The packet itself is not asserted to be a fixed point. For every finite set of representatives V of the class, (6) permits inserting each V literally as its own tag, all at one j. Each resulting term contains three disjoint copies of its V in one packet. More generally one can select any closed tag.

Here are the hypotheses used from [A137 §§1–3](finite-sections.md). Under finite count, all S(t) agree on closed t. For a varying observer H at a doubly deep point X, the [collision argument](../formal/FrontierResearch/FiniteSections/Live.lean) supplies a context G with m(z) = G(S(z)) needing z, that is, every reduct still has a free z. Every open reduct allows independent changes as above at W = H X. Varying means H after each finite power of F is nonconstant. Doubly deep means for each n some input in the intersection of all finite-power images reaches X after n iterations. Every fixed point qualifies. At two fixed classes use the identity observer.

The [guarded grammar](../formal/FrontierResearch/FiniteSections/Guard.lean) persists under reduction. Besides ordinary syntax without z it admits packets P(z), and discarded arguments (λu.b) z with u fresh for the guarded body b. In a guarded term either a whole packet occurs, or one can reduce away all free z by contracting discards. Induct on the grammar, including inside binders. In the discard case a packet in b still counts, and otherwise one fires the discard before continuing in b. Need rules out disappearance at every reduct. See [Packets](../formal/FrontierResearch/LiteralCoverage/Packets.lean). This step uses more than a count of free variables.

[Result.fixed, observed, stable and self](../formal/FrontierResearch/LiteralCoverage/Result.lean) combine these facts with (6). The observation version only needs finite count, variation and double depth. Failure at any fixed class in the nonunique case implies infinitely many. This extends the [C006](../research/claims/C006.md) subterm test by prescribing an entire open expression and permitting all the finite requests at the same depth. It gives no map recovering a tag from a closed class.

## 6. Choosing a side and choosing a row

The extensions in this section are ordinary proofs. We spell out how the programs see their own syntax. This also explains the effective scope of §2 without assuming a theorem about what Build can express.

**Waiting programs.** Use a fixed effective coding of finite de Bruijn syntax. Let num(n) be the literal standard numeral for n. For a fixed finite number L of requests form

    Rₛ = H num(code(H)) num(s)       (0 ≤ s < L).

Here code(H) is a natural number describing raw syntax, different from the normal SKI data q. Write H with two inputs h and s. Inside it, the syntax of every Rₜ is obtained by adjoining to the syntax coded by h the numeral for h and the numeral for t. This operation constructs data and runs no Rₜ. It is defined before H is supplied its own code. No operation quotes an arbitrary λ-term given as a value.

The body of H runs the same deterministic search at every s. At stage n it simulates the first n steps of a fixed enumerator and dovetailed certificate checks. Every finite success is eventually seen. Ties are broken by the same numerical order, independently of s. Only the final output uses s. Standard numeral and finite-tree operations suffice. For precision, a machine step operates on two lists for the tape and a finite state. Encode lists and states by their case selectors. A bounded simulation iterates the total step, keeping a first successful state unchanged. A successful branch builds the normal SKI data of the requested term by recursion on its finite code. This uses bracket abstraction on the syntax data, then the four bound constructors of q. Equivalently one can use a supplied total program returning those data.

For an unbounded wait use a head loop with a parameter n. A self-application of λu n.(test n) (answer n) (u u (succ n)), with ordinary boolean selectors, reaches the next fully supplied loop by weak head reduction on failure. Each bounded test terminates on these numeral arguments. No intermediate weak head state of a failed iteration is a bare abstraction, since the deterministic head steps continue to the next state. On endless failure the head computation is infinite. By [weak head factorization](../formal/FrontierResearch/WeakHead.lean#L284) a term with any abstraction reduct reaches an abstraction by this deterministic computation. Thus each waiting term in that case is a zero. On success it reduces to the selected normal code. Internal steps of a certificate may have taken a different path. Confluence and the **normality** in (1) are what make these paths usable.

**Enumerable families.** For any computably enumerable set of terms whose β-classes include those of all zeros, fix T. Search with one waiting term R for a member M and a U such that R →* U and M →* B(U). Return q(T) on success. On endless failure B(R) is a zero. Coverage, confluence and peeling supply the very certificate sought. Thus the search succeeds and M →* B(U) →* T by (1). More generally the coverage lemma for a computably enumerable predicate P follows by enumerating all V with P(V) and testing the existence of P(B(U)) as in §2.

**One fixed side.** Either the entries E tₖ alone satisfy (3) for every n and every fork, or the entries E (d tₖ) alone do, or both do. In fact partition the indexed ends into any fixed finite family of computably enumerable colours covering all of them. For each i take an indexed end printing ⟨B(wᵢ),B(wᵢ)⟩ using §3, and take one of its colours. One colour occurs for unbounded i. Deleting a finite prefix still leaves unbounded i in this same colour by the cancellation argument. For the two sides, the test for that colour beyond a given prefix has exactly the verifier of §3 with the choice of side fixed. Apply §2 to get every literal diagonal and then every fork.

For an arbitrary **finite** family of computably enumerable colours one can avoid any appeal to completeness of Build. If no colour works, choose for each colour a prefix and a missing literal diagonal T. Indeed printing the diagonal of X suffices for its entire fork. Hard-code this finite table of missing terms in the waiting program. Its existence needs no decision procedure for finding a missing term. The finitely many prefixes have a common upper bound N. Search with R for an end at k ≥ N with a colour and a reduction to ⟨B(R),B(R)⟩. On success return q(T) for the missing diagonal of that colour. The search succeeds by §3 applied to the actual B(R), even without a zero premise. Thus R →* q(T) and both components B(R) reduce to T by (1). This contradicts the chosen failure.

There is no advance choice of which side works for every classifier. Let tₖ represent ⟨true,num(k)⟩. On a pair p take s p = ⟨true,succ(snd p)⟩ and d p = ⟨false,snd p⟩, using Church booleans and numerals. Both addresses retain k. Let E branch on the first field, returning ⟨Aₖ,Aₖ⟩ or ⟨I,I⟩ respectively, where Aₖ lists the interpretations of all ι-trees. Classification joins each of these pairs of ends by the defining list edge, so (2) follows by coverage. The constant side can only print pairs convertible to ⟨I,I⟩. Interchanging the two dispatches interchanges the roles.

**Terms depending on the end.** Even for a fixed successful colour and any total computable target T(k,side), some end of this colour beyond any given prefix reduces to ⟨T(k,side),T(k,side)⟩ at its own k and side. Search as in the preceding paragraph within that colour, returning the code for the selected target. Success already follows from exact coverage, with R itself as the saved term. One can then contract any two chosen reductions of T independently.

**Simultaneous moving requests.** For each of finitely many s take mₛ,Wₛ as in (4). Let a computable sequence of rows d give indices i(d),j(d) with unbounded difference j-i and a closed term T(d,s) for each s. One row satisfies (8) simultaneously for all s. To see this, search with the Rₛ above for one d and a tuple of Uₛ with, for every s,

    Rₛ →* Uₛ       and       Dᵢ(Wₛ) →* Dⱼ(mₛ)[B(Uₛ)].

All syntax needed here is computable from the inputs and d. On success Rₛ returns q(T(d,s)). If the search never succeeded, every Rₛ would be a zero. Use (7) at B(Rₛ) for each s. Take j-i at least the largest of the finitely many bₛ. Peeling each resulting reduct of B(Rₛ) supplies Uₛ and gives a simultaneous certificate. This is impossible under failure. On success each Uₛ reduces to the corresponding **normal** code by confluence, giving (8) by substitution and completion of the first i rounds. The empty family needs no search.

The argument can start on any computable subsequence with unbounded gaps, in particular on every tail. Thus the successful rows even have unbounded gaps, by filtering for j-i ≥ n before each search. One can require arbitrarily long finite blocks of starting depths at a row for the **same** target per s. Take a computable finite nonempty list of pairs (i,j) in each row, with the minimum of j-i unbounded across rows. Test every pair, allowing separate U for each pair and s. The same bₛ works for all pairs and all their saved terms reduce to the same code. The proof relies on a fixed finite number of independently chosen targets per row. It supplies no uniform bound on bₛ for an unbounded number of different requests.

## 7. Copies that must survive

This section is an ordinary consequence of §5 and the [A137 grammar](finite-sections.md#3-changing-separate-occurrences). The point is to control an actual copy of a given closed term, even if it has redexes or starts with a binder.

Choose any finite directed graph. At vertex v put **any** written representative Xᵥ of one of the classes from §5. Repetitions and loops are allowed. Then for each vertex there is a reduction

    Xᵥ →* Cᵥ[Xᵤ₁,…,Xᵤₕ]                                               (9)

where u₁,…,uₕ are the targets of its outgoing edges, including repeated edges. The context has one disjoint hole per edge. Each hole is used once. The following statements refer to marking those holes along a specified reduction, without inferring their locations from the unmarked endpoint.

1. Each hole survives, possibly copied, through **every** further reduction. Each surviving content is a reduct of the term originally inserted there. No redex can use the root of such a content as an applied function across its boundary.
2. At any endpoint all surviving copies can be replaced separately by any closed terms and the whole expression still represents Xᵥ.

For no outgoing edges take Xᵥ itself. For one edge put T = Xᵤ₁. For two or more take

    T = Ω (λa.a Xᵤ₁ … Xᵤₕ),         Ω = (λx.x x)(λx.x x).

The tuple never receives an argument, since Ω has just its self-loop. Its body has a fresh variable head. Use (6) at the representative Xᵥ to reach a[T] for a = Dⱼ(m). Choose the open m constructed in §5, for which **every** open reduct is guarded and needs z.

Give the free occurrences in a distinct fresh names. At least one of those names must occur in every reduct of this renamed term. Otherwise choose a reduct erasing each name in turn and join the finitely many reducts. An erased free name cannot reappear. Identifying the names again gives a reduct of a without z, a contradiction. We need no rule identifying the chosen name by inspecting a packet.

Keep the contents at that single chosen name as the designated copy of T. The other names also have filling T but carry no designated edge. To obtain Cᵥ, cut out the h written terms at this copy only. These positions exist before doing any more reduction. In the one-edge case the whole chosen filling is the single hole.

**Lifting the paths.** Splitting occurrences need not preserve the guarded grammar. However, identifying all the new names with z takes each step of the split open reduction to a step from the original a. The resulting term is therefore a guarded reduct of m. In that grammar no free z occurs as the immediate function of an application. Inside a half it is an argument of v v, and the other uses are final arguments. A split name in function position would still be there after identification. Thus even an abstraction inserted at a name cannot fire across its boundary. A β-step in a filled term is either inside one filling or is the instance of an exterior step on the open term. An exterior step copies or drops whole fillings according to substitution. Since they are closed, shifting through a binder does not capture anything. This proves the lifting by induction, including when different copies have taken different internal paths. The chosen name still occurs at the end. Inside each copy of the tuple the only changes are reductions in its components or the self-loop. Hence at least one disjoint copy of every edge survives. Finally reassemble any changed tuples into closed fillings of the open reduct. Assign fresh names again to the separate surviving copies before applying independence from §5 to the identified term. This includes different choices for copies descended from the same name.

For a self-loop this gives a **single** protected copy of the starting representative itself. Iterating (9) inside designated copies realizes every finite unfolding of the graph. The same lifting argument applies first at the outer level and then inside each surviving copy. A copy inside such an expression need not itself be a fixed point of the outer operator when the vertices are observations. The assertion concerns occurrences inside proper contexts. It does not give reductions from one vertex to a different vertex by itself, or a return to a previous entire term.

**Remaining question.** Can two inequivalent fixed classes admit these reductions while also satisfying the [two equations at a free solution](open-fixed-equations.md)? The reductions alone supply neither a reader of a protected copy nor a proof that changing a tag produces a new fixed class.

## 8. A control for every attainable count

This is an ordinary construction. The test on the fixed classes **themselves**, even with packets for the actual operator and the protected copies of §7, is compatible with every attainable count. The test for varying observations has extra force.

Use the [single-occurrence context of A137 §5](finite-sections.md#5-ten-positions-and-arbitrary-closed-fillings), denoted here by L(x). It is constant on all closed inputs at a class K₀, and every reduct has exactly one free x. To recall the construction, use the literal output abstraction of C021. List all closed terms in one block by using positive numeral addresses k with the companion 2k and returning the term indexed by the exponent of 2 in k. The links along powers of two suffice. A marker in the initial input remains in the variable-headed payload under the classifier binder. The [slot calculation](axes.md#3-payload-slots-at-an-arbitrary-classifier-reduct) moves it once into a later item on each complete block and retains it once at both visible and pending stops. The parameters introduce no x.

We will only insert Ω A in this context. For A possibly open, every reduct of L(Ω A) has the form

    l(Ω A′)       with L(x) →* l(x), one free x in l, and A →* A′.       (10)

Use fresh binders. No reduct of Ω A is an abstraction, so each exterior step lifts to the open term. The unique occurrence in every open reduct means no two surviving copies have to be synchronized. The only head step internal to Ω is the self-loop. In particular if A needs a free variable then L(Ω A) still needs it.

Given any closed F, write fst for the first Church projection and take the closed operator

    G x = ⟨F(fst x), L(Ω x)⟩.

Here G is the abstraction of the displayed body in x. On closed inputs its second coordinate always represents K₀. The maps X ↦ ⟨X,K₀⟩ and fst induce inverse bijections on the closed fixed classes of F and G. In one direction use F X =β X. In the other use Y =β G Y to get fst Y =β F(fst Y) and then Y =β ⟨fst Y,K₀⟩. This checks arbitrary solutions, including those not written as pairs.

With x free, every Gⁿ x needs x. Induct from n = 0 and use (10) on the second projection. If a power were convertible to a closed term, so would its second projection be. Consequently the identity context is live at G in the sense of [Tag.needs](../formal/FrontierResearch/FiniteSections/Tag.lean). Thus S_G(z), the call of §5 compiled from **G**, needs z. This step requires no finiteness assumption.

For a fixed X of F put

    m(z) = ⟨X, L(Ω S_G(z))⟩.

Every reduct has an intact pair head. Its second coordinate has the form (10) with A′ a reduct of S_G(z). The guarded grammar for this call needs no collision. By need and the packet argument in §5, A′ contains a packet for G. Changing each free occurrence of z separately in A′ gives a closed A″. Now l(Ω A″) =β L(Ω A″) =β K₀ by substitution into the open path in (10). This proves independence even if different closed calls at G have different values. The whole m is guarded because its only occurrences of z start inside S_G(z). By (6) it satisfies [Result.Realizes](../formal/FrontierResearch/LiteralCoverage/Result.lean) for G at ⟨X,K₀⟩ and at every equivalent representative. Section 7 applies to all these classes together.

Take F = I. The observation fst varies on every power of G since it separates two fixed pairs. Yet it sends the fixed pair at I to I, which cannot have the property of §5. Indeed (6) with starting representative I would reach a term containing a packet, impossible for this normal form. Thus the simultaneous test at varying observers strictly adds a restriction. Can it fail somewhere for **every** operator with two distinct fixed classes, or can all such observations also have protected copies?

## 9. Even all varying observers on one operator

There is also a single closed operator C with **infinitely many fixed classes** for which the observation conclusion of §5 and the graph conclusion of §7 hold everywhere in their indicated ranges. This answers the question at the end of §8 for existence of such an operator. Both the implication from (11) and the construction are ordinary proofs. It does not give a finite count above one.

First isolate the condition

    S_F(t) =β S_F(u)        for all closed t,u.                        (11)

In the proof at §5, (11) can replace finite count. Here are both uses, including the case of a representative outside the image of the tagged calls.

1. Apply (11) at the normal tags e₀,e₁ to obtain the collision. For **any** doubly deep X, any varying H and W =β H X, [Live.atSolution](../formal/FrontierResearch/FiniteSections/Live.lean) gives a context G live through all powers with G(S_F(e₀)) =β W. Hence G(S_F(z)) needs z by [Tag.needs](../formal/FrontierResearch/FiniteSections/Tag.lean). This does not use X =β S_F(e₀).
2. Use [Refine.independent](../formal/FrontierResearch/FiniteSections/Refine.lean) with (11) for compatibility, comparing arbitrary separate fillings to the all-e₀ filling. The calculation in [A137 §3](finite-sections.md#3-changing-separate-occurrences) works for all closed fillings. The proof of the packaged lemma allNames invokes finiteness only to supply this compatibility. Guardedness and the presence of a packet at every open reduct now follow as before.

The rest of §§4–7 needs no count hypothesis. In particular, the expressions at distinct vertices in (9) can come from different observations, including observations of fixed points that **no** closed tag reaches.

**Construction with (11).** Modify the [A047 self-description](../research/approaches/A047.md#4-make-the-entire-padded-sequence-agree). Use C_E for the actual literal C021 classifier with generator E, Church numeral addresses starting at zero, successor s, and d constant at zero. Let A be a closed enumerator with A tₖ ranging over every closed β-class. One can return the ι-tree interpretation at k by primitive recursion on its finite binary tree. The variable a below is never evaluated to obtain a program code.

Write T(t,Q) for the syntax of S_F(t) in §5, leaving the normal data field Q as a parameter. Expand it before abstraction, with fresh binders throughout. On a numeral describing a closed B let g return

    q(C_{B num(code(B))}).

This finite syntax operation writes the application, inserts it as the generator of the fixed classifier template and compiles the resulting tree. On invalid descriptions use q(I). The normal-data construction of §6 gives a closed g. In this calculation the discarded padding used in A047 is absent. The compiled operator must be the classifier itself.

    B₀ = λb a.T(A a,g b)
    E  = B₀ num(code(B₀))
    C  = C_E.

The definition of g never uses B₀ as a constant. With a fresh, E a reduces to T(A a,q(C)) by computing on the fixed numeral. In T(A a,q(C)), unfolding the two identical halves supplies the recursive call unchanged to the decoder. Applying it to q(C) gives C on that recursive argument, without inspecting A a. Thus we have the open equation

    E a =β C (E a).

For every k, C identifies E tₖ and E (d tₖ) by [C021](../research/claims/C021.md). Both are fixed by the open equation and the second is convertible to E t₀. Therefore every E tₖ represents one class. At any closed t take k with A tₖ =β t. Then S_C(t) =β T(A tₖ,q(C)) =β E tₖ by congruence in the tag slots, proving (11).

Finally take as competitors precisely the literal ends. Substitute each actual address into one open join of E a and the output abstraction on E a. Parallel reduction respects substitution without charging any steps on the inserted term. This gives the common comparison bound of [C025](../research/claims/C025.md) with each end its own target input. Consequently infinitely many pairwise inequivalent fixed classes lie outside all end classes. They also miss all S_C(t).

This example prevents a proof of uniqueness from the exact-return properties alone, even if tested at every varying observation. It is compatible with the conjectured dichotomy. The proof of infinitude here uses the cost of a comparison **from a specific end**. Can any analogous bound be recovered from (11) for a wider class of operators, without assuming their lists contain just such uniform calls?
