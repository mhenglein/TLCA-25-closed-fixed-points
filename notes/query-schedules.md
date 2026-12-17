# What the pending arguments must contain

17 December 2026 · [Claim](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7803618066) · [Stack comparison](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7803904698) · [Review](../reviews/query-schedules.md) · [Checks](../experiments/query-schedules/trace.py)

Let F be closed in pure λβ. On a path in the weak head tree of C[Fⁿ z], with z fresh for C, stop at the first variable head z. Write the state as

    z W₁ … Wₗ.

Call this a query at depth n. As in [matched calls](matched-calls.md#1-the-test), a path uses deterministic weak head reduction, with descent under a displayed binder or into any chosen operand at a variable head. The W terms may contain z and previously opened names. They are the actual terms on the stack, before any further reduction.

**If queries at unbounded depths have strongly normalizing arguments, a closed term injects all closed β-classes into the fixed classes of F.** Here all arguments at each of those queries must be strongly normalizing, meaning there is no infinite β-reduction from any of them. An empty stack qualifies. Neither F nor the fixed points need normalize. The proof works more generally if the stack at unbounded depths avoids the particular pairs in §1.

For finite count something more specific must happen. For arbitrarily large finite lists of **distinct** closed fixed-point programs of one β-class, every sufficiently deep query must store all but one of the programs in its arguments. They occur as disjoint literal subterms after bounded parallel reduction of the arguments. The bound depends on the list alone. This is a condition on the ordinary open calculation, even if z will be filled by a divergent term.

It matters that one compares the entire stack. Section 4 shows that these calls must even execute on paths inside the arguments. In §§5–6 we build one finite F which meets **all** the earlier [simultaneous supply tests](matched-calls.md#1-the-test) at unbounded depths in arbitrary contexts. Nevertheless a single normal argument at selected queries proves the new injection for that F. These are ordinary proofs. [TLCA 25](../research/problem.md) remains open.

## 1. Complete closed calls

Use I = λv.v and a fresh i. Guard a term by the following transformation, with bound names fresh for i.

    [x]ᵢ = i x,     [λx.M]ᵢ = i (λx.[M]ᵢ),     [M N]ᵢ = i ([M]ᵢ [N]ᵢ).
    R = λi.[F]ᵢ,    P = λs w r q b t u v.u v.

Both R and P are closed and normal. For a label a put

    Dₐ = λx.x P a R I (x x),    Xₐ = Dₐ Dₐ,    O(a,b) = D_b P a R I.

The notation is capture-free even at open labels. Xₐ for **every** closed a is fixed, since

    Dₐ D_b → O(a,b) (D_b D_b),
    O(a,b) → P P b R I (P P) a R I →* R I → [F]ᵢ[I/i] →* F.

Write a **pair** for any Dᵤ Dᵥ using these literal P, R and I. Even with open labels there is an infinite reduction at a pair by repeatedly contracting the new pair, without touching the rest.

**Stack assertion.** Suppose k ≥ 2 pairwise β-inequivalent closed labels give β-equal X programs. Choose paths to one common reduct and a positive parallel budget c bounding each path. For every query with n > c, one simultaneous reduction of the W terms within c rounds leaves at least k−1 pairs at disjoint positions. With normal labels these include the literal X programs of all the labels except one. A parallel round can contract any selection of pre-existing redexes, inside first.

Thus if for every c there is a query with n > c and no pair obtainable in its arguments within c rounds, the closed map λa.Xₐ is injective on closed β-classes. This includes the strongly normalizing case. If the fixed count is finite, partition the infinitely many distinct normal labels by the class of Xₐ and take any k in an infinite part. No claim of inequivalence of the **programs** chosen in this last application is needed.

## 2. Returning to the open calculation

Mark only the chosen initial occurrence of Xₐ in C[Xₐ], and follow its descendants. If a context has several designated holes, mark them all. Give an initial pair generation zero. Copy a marked pair intact on substitution. Reduction inside either label leaves a marked pair with the updated labels. Its only other internal reduction is the pair contraction of §1, which creates the next pair with generation increased by one. Mark also the resulting operator O until it finishes its preliminary calculation. Labels of a marked pair stay closed and convertible to the initial label.

Here are details of this marking under **arbitrary** reductions. In O the only options before D_b takes P are to reduce the labels or take that step. Thereafter the outer P must consume its eight operands, with the inner P P also free to reduce to a normal projection. The two labels and the inner P P are ignored. The result uses the **last** R and I. The only overlap before delivery, apart from work in ignored operands, occurs at

    (λv.R v) I.

R v can already reduce to [F]ᵥ, which is normal with v free. Thus either way we arrive at [F]ᵢ[I/i], possibly through R I. Up to that release the entire pending operator is an application, with the necessary arguments present. No outside contraction can use a bare intermediate binder. At release forget the operator mark and retain marks only on the inserted identity applications I U. These can be reduced in any order, interleaved with ordinary steps. The marked identity itself is normal. All other reductions outside the indicated syntax are ordinary. This description is closed under copying and substitution.

Use the following translation into terms open in z.

* Read a marked pair of generation j ≤ n as Fⁿ⁻ʲ z, disregarding its labels.
* Read an unfinished marked operator as F.
* Omit each marked identity application, retaining the translation of its operand.
* Preserve other syntax.

Until a generation-n pair contracts, every parallel round translates to at most one parallel round. Pair contraction below n translates to equality, including the complete newly supplied F. Work in an unfinished operator translates to equality too, as release gives precisely F after the identity applications are omitted. These assertions also hold if some interior reductions are selected in the same round. For the ordinary case use compatibility of parallel reduction with simultaneous substitution. A selected identity wrapper simply retains the translated inner step. Freshness prevents capture of z.

On the actual head computation before generation n this translation only deletes preliminary steps. In detail, encountering a pair below n unfolds it at the head. The resulting pending operator reaches release in finitely many head steps with its external arguments untouched. The identity wrappers require a single step at a time. Between ordinary steps these operations cannot continue forever without a display or generation n. Each pair unfolding consumes one of the finitely many remaining levels along the head path, and without an ordinary substitution no further copies of the pending calls are made. A marked term can neither expose an intermediate binder nor enter an ignored label. A displayed binder or variable head corresponds to that same display under the translation, and we can follow the prescribed descent.

Consequently the open path to the first z gives on every filled side a prefix reaching a marked pair of generation n at the head, with exactly l trailing arguments whose translations are the W terms. Stop just after contracting this pair. No assumption is made on its continuation. The rank of that event is at least n. Both new halves are copies inserted at x and so inherit at least one plus the rank of the preceding pair contraction. This argument applies also in preparatory reductions with the same marks.

## 3. Comparing the whole stack

Project each of these prefixes through its chosen path to the common reduct inside C. We use the [head projection](matched-calls.md#3-what-matches-in-the-common-reduct). Recall the two properties needed here.

1. All events of rank at least c survive in order, in the same segments. At a matched event every record component, including every trailing operand, reduces to its image within c rounds. With the inherited ranks only contractions of rank below c occur on these component paths.
2. Markings of whole calls give the same tracking. For one parallel step a skipped marked contraction creates the indicated successor. At an unskipped marked contraction the comparison can reduce the labels but cannot change the pair structure. The two new copies on the first side use the old second half, reduced in both copies on the other side. This is precisely the residual substitution rule. The pending operator and identity steps commute as in §2. Thus the marks on a projected record can equivalently be obtained by running the projected trace from the separately marked common term.

We have k readings of one computation up to the same earlier displays, and prefixes of one last segment. Each selected final event survives as a marked pair contraction in its own reading. Their positions in that segment are distinct. Coincidence would identify literal halves, hence identify the labels modulo β. Stop in the common computation just **before the earliest** of these k events. In that reading, say a, the state is

    Dᵤ Dᵥ M₁ … Mₗ,         u =β v =β a.

Consider each other reading at this same instant. Some marked pair already present is an ancestor of its later event. Indeed trace that occurrence backwards through the intervening contractions, taking the parent whenever a new generation was made. An ancestor so obtained will be used at the head, possibly after copying.

These k−1 ancestors occur disjointly in the M terms, and survive translation in reading a. For normal labels this follows by direct syntax. The only redex of a pair is its root. Different pairs cannot coincide or nest. An unfinished operator in §2 contains no such pair. At its possible redex sites one sees Dₐ applied to P, P applied to P, the pending projections on their remaining operands, R v or R I, or the final binder applied to I. None gives two D halves. In particular a partial projection has a variable head with one argument under its remaining binders, or R applied to the final variable, or the normal guarded body. Its last operand is I in the last-binder case. A marked identity wrapper is not the pair either.

For arbitrary labels the only additional possible locations inside a pair or unfinished operator are **inside the labels**. Indeed proper applications in a half outside the label are normal with the tag treated as a variable. P, R and I are closed normal terms. The same inspection of pending operators applies, since a contracted projection that ignores a tag cannot make that tag the operator of a redex on its spine. No ancestor being traced can lie in such an ignored region. Under every later head step a label of a pending operator is discarded or remains ignored. In the second half of a pair it can also be copied to the two next halves, with the same restriction. It cannot reach the head in any finite continuation. This excludes nesting among the ancestors, and inside the active pair and pending operators in reading a. Conversely parts marked in reading a *inside* a different ancestor can change its labels upon translation. They cannot change the rest of either half. In that half outside the label there is no redex at which an administrative identity or another pair could begin. An unfinished operator there would itself contain a redex outside the label, or need a closed application on the bound x spine, which is impossible. Thus we retain a pair, possibly with altered open labels. No equality of those open labels to the old closed ones is used.

Finally translate in reading a the component paths from the l trailing arguments to the M terms. They never contract a generation-n pair by the inherited rank bound in step 1. Section 2 now gives a reduction **from the W terms** of at most c rounds, with all k−1 required occurrences in its output. This proves the stack assertion. It also explains the choice of a whole redex for X. With a separate decoder argument one would have to track occurrences in that argument as well as in the W terms.

## 4. An activation test inside the open arguments

The other pairs must do more than occur in some reduct. Explore each W by deterministic weak head reduction, descending under a displayed binder or into a chosen operand at any displayed variable, **including z**. Keep the final unfinished segment too. In particular one may count a contraction even if the rest of its segment diverges.

**Claim.** There are k−1 such events in these explorations with binder and first operand reducing within c rounds to the two halves of a pair. With normal labels these are D_b and D_b for each of the k−1 other labels b, so those events are distinct. Different events may require different paths. In general the two labels can be open. Filling z with Xₐ recovers the prescribed β-class b for each label, so the events are again distinct.

Indeed, let W′ be the simultaneous reduct in §3. Replace **one** of the specified pairs in W′ by a fresh variable v, obtaining a stack A. In the computation

    Xₐ A[z := Xₐ]

the weak head is v with some list of operands. First see this in the common state of §3 with that same pair replaced. Up to its first demand the deterministic trace is unchanged, except that copies carry v instead. The demand comes before or at the selected later event, without any intervening display. For comparison with the displayed expression, the active pair is β-equal to Xₐ. Every translated call of generation j filled back at z is Fⁿ⁻ʲ Xₐ, β-equal to the original marked call. Pending operators and identity applications likewise agree modulo β. Make these comparisons outside the replaced pair. Section 3 ensures that translation does not remove its position or change its enclosing syntax except for the indicated identity wrappers. Thus the expression has the same head by confluence and head factorization.

Consequently some path in an argument of A, with z still free, displays v as head. Otherwise replacing v by Ω = (λu.u u)(λu.u u) preserves its entire weak head tree. Every path up to a display without v as head runs identically, and an infinite head segment cannot look at v either. Equal open trees are preserved on substitution of Xₐ and application in the displayed expression by the [tree simulation](uniform-views.md#following-a-request). But then its head would still be the absent free variable v.

Replay that path on W′ with the pair restored. Before translation the chosen marked occurrence was closed. Translation inside its labels only changes closed marked calls and operators and erases identity wrappers. Thus z is the only possible free name of the new pair, unaffected by substitutions along the open path. Filling z with Xₐ restores both labels up to β as above. No earlier step in the path needs to inspect the restored subterm. At v's display the replay contracts the pair. By §3 this event pulls back to one on W with the stated component bounds. To pull back a finite prefix of an unfinished segment, notice that a finite comparison cannot hide an infinite sequence of skipped steps before a target event. For one parallel step the skipped contractions are a development of a finite selection of redexes, hence finite. Iterate this observation over the comparison. Equivalently one can use the [supply chain](open-acceleration.md#1-which-events-must-keep-supplying-other-events) to exclude an infinite suffix of bounded rank. One source event cannot serve two different b, since after filling it would have a binder convertible to two inequivalent D halves. Indeed the variable head of D under the binder permits cancellation in its arguments. This proves the claim.

In particular, if the argument explorations at unbounded n lack any such pair event for every budget c < n, we have the injection of §1. Divergent garbage in an argument need not matter. If all W have normal forms, the explorations in this test occur in their full normal-order normalizations. Normal order runs just these head segments first and then recurses under a binder or through the operands from left to right. Under a finite count those normalizations must activate arbitrarily many distinct operator classes as n increases, even if the resulting forms stay small. In particular their lengths cannot stay bounded. Merely counting pairs in material erased by a projection would miss this restriction.

## 5. A control with unbounded first queries

We test whether [matched calls §1](matched-calls.md#1-the-test) alone would have given the same exclusion. The answer is no, even requiring the **same** operator to meet every choice of the parameters at every context. In this section F denotes the following one operator. Use Church pairs ⟨a,d⟩ = λp.p a d. Define selectors by

    Q₀ = λa d.a,                   Qᵢ₊₁ = λa d.d Qᵢ.

F x is a stream of pairs. Its entry zero is I. Entry j ≥ 1 is

    Run(j, x Qⱼ₋₁).

Run performs the finite trials below and returns its second argument unchanged, with the exterior stack intact. It is essential to **hold** the selector in that second argument until after the trials. More explicitly use

    F = λx.⟨I, S 1 Q₀ x⟩,
    S j q x →* ⟨Run(j, x q), S (succ j) (λa d.d q) x⟩.

Here j is a Scott numeral or a term reducing to one. All recursive definitions in this construction use the usual self-application for forward unfolding. The right sides specify the literal bodies up to the displayed numeral operations and fresh names.

Consider any path in C[Fⁿ z] reaching z, with n ≥ 1. A copy of the outermost stream can only give access to its input through a positive entry. To see this, keep the indicated copy and its tails marked. A head demand reveals a pair with a fresh consumer, or immediately applies that consumer to the entire entry and tail. Neither case exposes a proper part of a field by itself. Substitutions into the consumer, including nonstandard selectors, thus carry whole fields. Opening a displayed binder still leaves a variable head with those same two operands. Entry zero is closed. Repetition proves the assertion up to the first positive entry actually entered on the way to z.

Entering entry j with exterior stack L runs its trials and continues at Fⁿ⁻¹ z applied to Qⱼ₋₁ and L. If n > 1, this selector reaches exactly the indicated entry of the next stream without a display. If j < n the process runs out at entry zero and may resume in the exterior stack. It did not reach the marked z. Therefore on the last such passage we must have j ≥ n. It runs in the **same segment** as the query, eventually giving z Qⱼ₋ₙ with L still pending. Hence the query arity is k = 1+|L|. These statements allow arbitrary discards, repetitions and earlier descents in C.

In particular C[−] = (−) Qₙ gives a query with the single normal operand Q₀ at every n ≥ 1. The literal selectors are built stepwise inside S by substitution. Thus §1 gives an injection into this F's fixed classes. There is no normal fixed point, since every fixed point exposes arbitrarily many successive pair tails. In fact the fixed streams agree on all their displayed entries. Entry zero is I and each positive entry reduces to the preceding entry of the fixed stream, hence to I.

### The trials

Enumerate all triples r consisting of m ≥ 1, b ≥ 2 and m closed normal terms 𝐚. For this triple take V and H as defined in [matched calls §1](matched-calls.md#1-the-test), and put

    D = λx s.s x,                Tᵣ = λs.V V 𝐚 I H I D s.

This local D is unrelated to the labelled halves of §1. Run(j,K) tries all pairs 0 ≤ r,q ≤ j before continuing with K. A trial with remaining continuation U is

    (Catalog (Sel r)) (Count q U).

Sel r computes the stream selector Qᵣ. Count has the following literal forward rules using a Scott case distinction, with y fresh.

    Count 0 U →* λy.U,             Count (succ q) U →* λy.y (Count q U).

The closed Catalog returns a program reducing to Tᵣ. For any trial, first consider delivery of the literal Tᵣ. The setup and dispatch in [matched calls §2](matched-calls.md#2-installing-repeated-uses) expose D applied to the next call. D gives that call to the counter. Each positive counter demands that same call once with the preceding counter. At zero the final call is discarded and the calculation continues in U. There are q+1 setups numbered 0 through q, each with one extra operand besides L. No exterior operand is consumed. For the actual decoded program the same return follows by head factorization with U a free variable. The prefix reaches U with no arguments of its own. Substitution then restores the actual continuation and L.

All this is finite syntax. For example with Scott zero λe s.e and successor of j given by λe s.s j, take a recursive iterator

    Walk j B K →* j (B 0 K) (λi.B (succ i) (Walk i B K)).

Use Walk j twice, with B abstracting first the row and then the counter index, each time passing on the remaining computation as the last operand. Thus each trial starts with a fresh occurrence of the **closed** Catalog, independent of the numeral computations. The right sides for Sel and Count use the same Scott cases as Walk, with Sel 0 returning Q₀ and Sel (succ i) returning λa d.d (Sel i).

## 6. Keeping the ranks uniform

It remains to justify that the trials meet the full test. Simply knowing the β-class of a decoded program would not bound its ranks. Use the sealed stream

    Catalog = J 0,       J r →* λs.s (Decode r) (J (succ r)).

Decode computes the syntax of Tᵣ from the enumerated triple and evaluates that code with a **forward** reduction to Tᵣ. For example encode a closed term by the normal application tree of its S,K,I translation as in [C003](../research/claims/C003.md). Compute the tree code by ordinary numeral recursion and feed it application and the three combinators. Bracket abstraction without an η rule gives the required direction. For a variable use I, for a constant subterm use K, and for an application use S. Applied to a fresh variable the translated abstraction reduces to the translated body with this variable supplied, and unfolding I, K or S under the new binder gives the abstraction itself. Induction from the innermost abstraction gives the literal target. No quotation of a run-time input is requested.

Fix r. At entry to the whole Catalog, its root may have any rank. Its interior is the fixed closed syntax with zero labels. In evaluating it alone to its first binder the arbitrary root contribution stays at the root, since an internal step cannot move it and a root step keeps it on the result root. Consuming the selector can send arbitrarily large labels to the selector and the whole result. It does not send them inside the entry or tail. Selection of a field or tail passes that term whole and may again raise its root. Thus after r selections the code delivered has bounded interior labels depending only on r. This argument also works with Sel r computed on demand. Its successive Scott tests use only the index until passing the fields or selecting the next tail. In particular no bound on the original rank of r as supplied by Walk is being assumed. Separating the fixed stream from the index computation matters here.

At the delivery of this closed program project the continuation through one fixed finite reduction of the delivered code to Tᵣ. The number of rounds and all labels internal to the resulting lambda are bounded in terms of r alone, say by M. The root can still have arbitrary rank. The continuation on the literal side can be pulled back to the actual trace by [head projection](open-acceleration.md#2-comparing-adjacent-layers). Every target event has a source event with the same arity and inherited rank and with components reducing to the target components in the stated budget. Edges between these events are the same. No survival threshold is needed in this direction. Here the trace up to the end of the trial may be compared with a fresh name for U and then replayed. A bare U is a display on both sides. Exterior arguments add the same number to the arities.

In the literal trial, consuming the outer s raises only the final application and the incoming counter. Inside the setup the two V halves start at ranks at most M. The next halves receive at most one further increase at each iteration. The controller handles a later call only as a whole, so any large label from the counter can affect its root, never the internal halves. Likewise the repeated h operand and the H inserted in each update receive only their setup increases. Thus the respective upper bounds on Sᵢ, Dᵢ and the uses installed at i are

    M+i,             M+i+m+2,             M+i+m+3.

For the lower bounds, each initial successor is supplied by every preceding S, the setup pops supply successively and the selected uses receive all and only the stipulated D tokens. The [multiplicity calculation](matched-calls.md#2-installing-repeated-uses) is unchanged. Pull back also the g pop after each D. As in [the stack argument](matched-calls.md#4-transfer-to-the-actual-open-iterate), the first drop in arity uses up the result token, so the selected uses supplied by a common D come from its operand and their binders agree literally.

Take c at least 1, M and r. In the last passage of §5 with n > c the trials include r with q = n. All the required groups occur after the indicated final donor, at exactly the prescribed arities since k = 1+|L|. The fixed projection bound gives the normal component bounds. This verifies the whole earlier test with c independent of j, n, k, context and path.

### What if every stack already contains all programs?

Make just one change in §5. Where S is initialized in F start it with

    Q₀* = (λg.Q₀) U

for U a closed stream enumerating **all** closed terms, using the same construction as Catalog but decoding an enumeration of all finite closed syntax. Leave the selectors in the trials unchanged. The calculations and rank bounds still hold since the new selector implements the same choice and does not run U. Each final selector on the open stack now contains Q₀* literally, including its U. For any finite list of programs this U has a reduct exhibiting each as a literal field, by exposing a sufficiently long finite prefix and decoding the indicated fields. This costs a bounded number of rounds depending only on the list. The simultaneous occurrence condition in §1 is therefore always met, even with this F's own programs and nonnormal labels.

Yet C[−] = (−) Qₙ gives just Q₀* at depth n. The only event in the argument exploration of §4 consumes λg.Q₀, a normal binder different from any D. So even here there is a closed injection. This example also explains why material that can be erased without a single use gives no protection.

**What remains.** Exponential reuse and even the simultaneous incidence requirements thus admit a fixed finite program with unbounded queries. That program fails the stack comparison already at one selector. The new test still permits arguments containing arbitrarily many independently activated recursive programs. Can one force a path avoiding these copies at unbounded query depth? This would address the uniform depth problem. Equal finite views at a single depth would still leave the original β-count question for classes indistinguishable by all such observations.
