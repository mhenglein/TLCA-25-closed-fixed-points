# Counting by an additional rule at Ω

18 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7840323461) · [First tests](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7840415284) · [Counting test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7840661875) · [Checks](../reviews/erased-operator.md)

Can an auxiliary theory count the solutions of one closed equation while the term itself implements the identifications? There is an effective counting theory even if **every answer must come from a genuine β-fixed point of the same literal operator**. There is a failure of transfer back to β. We give an obstruction even to observing the different answers in the theory and test an interpretation by erasing a list.

Everything uses finite untyped syntax up to bound renaming. We include divergent terms. These are ordinary proofs. The auxiliary theory has extra equations. For Ω itself the **pure β** count remains countably infinite. [TLCA 25](../research/problem.md) is **open**.

## 1. The count and the scope of the computation

Write I = λx.x, Ω = (λx.x x)(λx.x x), and Ωʲ u for j successive unary applications, including Ω⁰ u = u. Use **only β-reduction** in the following two tests.

* A term has infinite prefixes if for each j it reduces to some Ωʲ u.
* The label a(t) is k if t has a [display](rewired-proofs.md#1-the-test-and-the-obstruction) of arity k. Otherwise its label is ∗. A display is a reduction to Ωʲ(A B), for some j ≥ 0, where

      A = λd.Ω(d U₁ … Uₖ d),       B = λt₁ … tₖ d.Ω(d V₁ … Vₖ d).

  Each entry may use the enclosing variables. There is no demand on any entry. This test can be used even at nonperiodic inputs.

Fix representatives

    Bₖ = λt₁ … tₖ d.Ω(d I … I d),        Xₖ = Bₖ I … I Bₖ,
    D = λd t.Ω(d d t),                     X∗ = D D Ω,

with k copies of I each time. Each Xᵢ is genuinely β-fixed by Ω and has label i. At k = 0 this gives the self-application of λd.Ω(d d). For ∗ the pending last operand Ω cannot reach a binder and two head steps repeat under Ω. For uniqueness of arity, open a ready application A B and finish the k preliminary supplies to the next ready application. The last B persists up to reduction. Before completion the head still takes the remaining binder arguments and the operator is not a single abstraction. At a ready stop the right binder count is k+1. These facts and confluence give invariance in both directions, as in the [display proof](rewired-proofs.md#further-reduction). In particular every display gives infinite prefixes.

Let E be any computably enumerable equivalence on the labels ℕ ∪ {∗}. Optionally take any c.e. list of declarations (t,i) with t ordinary closed, **infinite prefixes** and a(t) E i. This is a promise, with no requirement of periodicity or of deciding the two tests on arbitrary inputs.

**Theorem.** There is a least theory containing β, the equations Xᵢ = Xⱼ for i E j and the declared equations t = Xᵢ, with the following rule for ordinary closed t and m ≥ 1,

    t = Ωᵐ t   in the theory      implies      t = X_{a(t)}   in the theory.     (1)

It is uniformly c.e. and has a confluent presentation on ordinary syntax. The same conclusions hold for the least such theory in which Ω also cancels on closed inputs. In each case

1. Xᵢ and Xⱼ agree precisely for i E j. The full periodic quotient at Ω consists of these classes and every one is fixed.
2. On any ordinary periodic input in the theory one can compute a label E-equivalent to the **β** label. A proof need not be supplied. In particular the discrete choice of E computes the actual arity including ∗ here.
3. More generally this computation works on inputs periodic in **any subtheory**. For example, it applies to a quotient by an arbitrary c.e. collection of equations between closed terms with infinite prefixes, furnished with a correct common label modulo E for each pair. Just declare both endpoints with that label.

A theory is an equivalence on terms compatible with the λ-operations and substitutions. Equation (1) is required even for newly periodic terms. It does not say that every term with infinite prefixes is assigned to a name. This distinction is essential below.

Take no declarations and choose E with n classes to give any desired positive finite count. The representatives are unchanged ordinary terms, unlike the inert names of [Literal exits](literal-exits.md#4-a-theory-enumerated-by-finite-proofs). Even the entire equivalence induced on this infinite sequence can be prescribed, subject just to the necessary c.e. condition. For two classes one can isolate k = 0 against all the others. In that case the entire preimage of the first class in ordinary syntax is the single β-class of X₀. Indeed a display there already gives β-equality, and anything equal to X₀ in the theory is periodic.

## 2. Extra steps and a marker argument

Use fresh inert constants bᵢ during the proof. A closed term means no free variables, so constants are allowed. Enlarge the domain of labels to include terms with a **finite exit**, a β-reduction to Ωʲ bᵢ. For these use label i. Length j and the terminal constant are unique by rigidity, and exits are disjoint from infinite prefixes. The other labelled terms are exactly those with infinite prefixes, with labels as in §1. A term neither exiting nor having infinite prefixes has a greatest prefix length. Call it unlabelled, with this length as depth. All labelled terms are zeros, meaning they have no abstraction reduct.

Replacing a labelled closed subterm by another of the same label modulo E preserves labelling and the label modulo E, or preserves being unlabelled and the depth. Here are details of this useful fact.

* Mark the subterm and replay all exterior β steps. A mark cannot supply a binder. In a prefix no mark fits inside Ω or equals Ω. A mark that covers a suffix makes the whole term labelled, with the label of that suffix. For displays this last assertion uses cancellation at each literal Ω application. For an unlabelled input a greatest prefix therefore replays. A new exit, longer prefix or infinite path of prefixes would replay back, or would have a surviving mark at a suffix, again impossible.
* In an exit all surviving marks, if any, are at a whole suffix. In a display they can also survive inside loose entries. Indeed the halves reach binders, their Ω applications involve the bound d, and the specified variable spines are open at d. Thus a display or exit keeps its label modulo E. The remaining case of infinite prefixes and no display follows by the prefix argument and the reverse replacement. If a replacement gives an exit or display in this case, a whole changed suffix must account for it and its label is E-equivalent to ∗.

In particular *contracting* a labelled term to its constant preserves having a finite exit when one exists. For a surviving mark on the exit path the suffix just gets shorter. An input with a display retains the very same arity, or acquires a finite exit. Here and below all replacements can be under binders, with closed marked subterms.

Use auxiliary steps c → bᵢ for a c.e. set of approvals (c,i), including the following. We define approvals by least finite derivations, adding one further test in §4.

* Approve the declarations, each Xᵢ at i, bᵢ at every E-equivalent label and Ω bᵢ at i.
* Keep an approval through one forward step, β or an approved contraction anywhere. Permit moving to an E-equivalent label. For the cancellative version only, strip one initial Ω in an approval.
* Require each derivation use only earlier derivations for the step proofs in it, including the tests in §4.

Soundness means the approved term is labelled, with the indicated label modulo E. The rules so far preserve soundness by the replacement argument. In particular adding or removing a literal Ω preserves labelling and reflects the label. The term *atom* below refers just to one of the constants bᵢ. No negative tests about membership in the generated relation are used. A mixed path uses β and approved contractions. Each use below will come with earlier sound approvals.

## 3. Two finite bounds for mixed comparisons

Write r(W) for the maximum number of operand edges on any syntax path in W. The first bound prevents confusing a long finite exit with a stream. The second detects the arity of a stream.

### Restoring constants

Given a mixed path from V to W, restore each b of W independently to a labelled closed term of the corresponding label modulo E, obtaining a **pure β** path from V. Start with the constants as themselves. Exterior β steps copy or erase annotations. At a collapse c → bᵢ put the entire currently restored c in the new annotation, using §2 for its label. This works for every subpath started afresh.

On a path where a price is needed, require one of these finite certificates for **each** collapse c → bᵢ.

* A proof i E ∗, at price zero.
* A β display of c, at price zero.
* A β exit of c of length j, at price j.

Such certificates exist for every sound approval, including the forward closure. If i is outside the class of ∗ it is impossible for c to have infinite prefixes with no display. The price of the path is the sum. An annotation of a label outside the class of ∗, if it has a finite exit, has length at most the price already spent. Indeed restoring inside a display can only leave annotations in loose entries, since a literal atom cannot itself display. An exit follows the same path up to the selected constant and adds at most that one annotation's previous length. This proves the bound inductively with copying allowed.

### An exit bound

Let m ≥ 1. Suppose there are mixed paths

    Z →* R ←* Ωᵐ Z,

the left one of price p. If Z has a finite exit of length k of a label outside the class of ∗, then

    k ≤ m r(R) + p.                                                      (2)

R itself has a finite exit by §2. Take one β path from R to Ωˢ bᵢ and replay it on both restorations. The terminal constant comes from a particular constant of R. Its two annotations must have finite exits, of lengths e₁,e₂ with

    s + e₁ = k,         s + e₂ = k+m,        e₁ ≤ p.

This follows by rigidity and the finite exits at both starting terms. The price bound uses that i is still outside the class of ∗. There is no price condition on the right.

For s ≤ m r(R) use [noncrossing](gate-intervals.md#1-noncrossing-without-a-normal-form). After reducing the two final annotations to their exits, strip the first m Ω's from the second path. They persist in its pure restoration. We now have two β paths from Z to its **same** literal exit. Join at a common additive labelling as in that lemma. Further steps in the exit are stutters inside Ω. Give width one to every operand edge on the chain to the terminal constant and zero to the rest. Restore the m stripped units on the second path for this calculation.

Project back to R with its independent annotations. All units inside the selected annotation stay inside it, since it is closed. The remaining widths, of sum s, project identically on the two copies of the path to the selected constant of R. This follows step by step by the common replay outside the annotations. At substitution the widths in the body to the inserted occurrence collect on the old operand edge and widths inside the copy stay inside. On the second path the first m units are literal single edges. Thus a shared interval wider than m would occur past those m edges and, after stripping them, cross its translate at the common labelled endpoint from Z. Noncrossing excludes this. There are at most r(R) intervals, proving (2). This argument allows free constant symbols since the two paths after restoration use β alone.

### The arity bound

Suppose given mixed paths

    t →* U,         t →* Ωᵐ U,         U →* Z ←* Ω²ᵐ U.                     (3)

Restore just the last comparison, giving pure paths U →* Z₁ and Ω²ᵐ U →* Z₂. Compute h ≥ 1 bounding the binder history sizes on the first **pure** path, with fresh preorder numbers at U, as in [the old operand argument](splitting-heads.md#getting-an-old-operand-edge). Set

    M = m · max { r(W) | U → W in at most 2h individual β steps }.

This is a finite computation. If U has a display and Z has no finite exit, U has a display of depth at most M.

First, Z has a display by §2 and hence so do both restorations. Their minimum depths agree with that at Z. A display from a restoration can be replayed with the constants unless some annotation survives on a whole suffix of its Ω chain. But such a suffix, including the whole ready terminal, would give a finite exit at Z on replay with the constant. Conversely a display at Z permits all the changes by the loose-entry argument.

Take a minimum display at U of depth d. Every display from Z₂ has depth at least d+2m, since the 2m initial Ω's persist and a ready term has an operator able to supply a binder. Thus the same bound holds from Z₁. Project the pure path U →* Z₁ over the chosen display. The projection has to open the terminal and, after all the preliminary supplies, open the next ready call. Otherwise completing supplies would give a display from Z₁ too early. The two binder histories used for the [bound at Ω](rewired-proofs.md#3-the-depth-bound) therefore have size at most h. The first is contracted at the opening. The right binder contributes to the first supply after it, or to the next opening at arity zero. Residual contractions keep the contracted binder word. By the old operand argument we get U →* W within 2h β steps and a display of depth d through W with the terminal operand edge traced intact back to W. These are exactly the hypotheses of that argument. Loose entries may contain constants.

Next restore the **first two** paths from t in (3), separately, to paths ending in U₁,Ωᵐ U₂ with U₁,U₂ obtained by filling constants of U. Replay the same display through W on both restorations. A constant in U can survive only in loose entries of this display. Thus the two paths to the right binder through W, including the intact operand edge, are unchanged. In particular this application edge cannot be inside a replaced constant.

Join by additive labelling from t and complete to ready after at least m further openings from the first display. Project back from the last right binder. Give width one to the first d+m Ω operands only. Opening a ready term takes the new right binder from the last occurrence of the bound variable in the old left body, supplied by the old right binder. Preliminary supplies keep that last operand. Thus the two intact operand edges carry m and zero respectively, and the d units above them project identically to W with an offset of m. As in [shifting the intervals](splitting-heads.md#shifting-the-intervals), a width greater than m would have to cross its translate. Hence d ≤ m r(W) ≤ M. The two replays after U differed only inside occurrences of closed annotations.

### A finite search on the promised inputs

On a term with infinite β prefixes one can test for a display through depth M by [the root and descent procedure](rewired-proofs.md#2-testing-the-next-call-without-deciding-divergence). That procedure states the fixedness promise. Here use infinite prefixes in place of fixedness throughout. The shape test only needs a reachable Ω application, and after removing one such layer the remainder has infinite prefixes by confluence. Supplying a binder to continue the test uses the actual substitutions giving that same remainder. A free inert constant cannot occur in a forced head position since it would persist after substitution. It may remain in the loose entries. The last whole contraction on the factored path to an Ω application gives an operand with infinite prefixes. Thus each recursion still has the promise. We will need completeness of a completed negative test only when U really has a display.

## 4. Closing the rules

For m ≥ 1 and closed t add either of these approvals.

1. A mixed conversion t = Ωᵐ t and a β display of t of arity k give label k.
2. Require (3) and the comparison of (2), with the same m and Z and with the left price p certified. Require a β prefix at Z of length **strictly greater** than m r(R)+p and a completed negative test through M at U. Give t label ∗.

These tests are c.e. on finite data, dovetailing searches where necessary. In rule 2 an unlabelled t is impossible by the first two paths of (3), since its finite depth is unchanged by sound steps but increases by m on prefixing. If t's label were outside the class of ∗, then every term in (3) would have a display or a finite exit outside that class. Z cannot have such an exit by (2). Thus U has a display, contradicting the arity bound. This proves soundness by induction on finite approval derivations. In particular nothing about the confluence or cancellation of an intermediate system was needed.

### Confluence and coverage

The extra steps are strongly confluent. Disjoint ones commute. For nested ones a contraction in the interior leaves the outer approval valid by forward closure. Two different labels at the same site are E-equivalent by soundness, so one constant can step to the other. The same interior argument takes care of β inside an approval. At an exterior β step the marked closed zero cannot supply the binder. Contract the surviving copies after β or take the same β step after the change. Thus peaks between the two relations commute with at most one β step on the extra side. Tiling finite rectangles gives commutation of their closures, hence confluence together with β. Closed left and right sides make the conversion compatible with substitution.

Suppose now t is periodic in the mixed theory. If it reaches any constant its label is accounted for. Otherwise take a join with Ωᵐ t. On the latter arm no whole prefix suffix can have collapsed, since then Ω bᵢ → bᵢ would give a constant reachable from t. Each initial Ω only stutters and admits no collapse. Thus (3)'s first two paths exist. U is periodic as well, and so is any Z obtained by joining U with Ω²ᵐ U. Join Z with Ωᵐ Z to get R. None of these terms can reach a constant. Each of t,U,Z has infinite β prefixes. Indeed finite depth contradicts periodicity by §2, and a β exit gives a constant by the rule on Ω bᵢ.

If t has a display, rule 1 applies. Otherwise U cannot have a display, since restoring its path from t and replaying such a display would give one at t. Thus rule 2 applies. All required charges can be obtained and the test terminates at U. Both outcomes contradict the absence of a path to a constant. This proves coverage even on terms with constants. Different labels modulo E remain distinct by §2. If stripping is included, a path Ω t →* bᵢ also gives t →* bⱼ for j E i, by considering the first root collapse. A join at Ω t and Ω u either uses such collapses or allows removal of that outer Ω. This proves cancellation.

### Back to ordinary syntax

Write V° for replacing every bᵢ by Xᵢ. This change preserves the label modulo E at labelled terms, turning exits into infinite prefixes. The theory restricted to ordinary terms contains the required equations and satisfies (1). Indeed t reaches a constant of its own label modulo E by coverage and each Xᵢ reaches bᵢ. Search for such a path at a promised ordinary input to obtain assertion 2 of §1. Arbitrary declarations with correct labels are allowed. Replacing each pair by two separate declarations with its common label gives assertion 3 by inclusion.

For leastness, take any ordinary theory satisfying the requirements, including cancellation only for the version with stripping. Induct on approvals to show c° = Xᵢ there. The two new rules use ordinary periodicity after replacing constants, because the path equations already hold by induction. In rule 2 use both paths from t to see periodicity. Apply (1) and the proved label information. The other rules use only the declared equations, the actual β fixedness of the representatives, congruence, and cancellation for stripping. Thus every path translates.

For an ordinary confluent presentation use β and u → Xᵢ whenever u is ordinary closed and **convertible** to bᵢ in the mixed theory. This condition is c.e. and sound by translation. Every translated mixed step is available since V° is convertible to V. Conversely a peak of ordinary paths gives a mixed conversion of the endpoints, hence a mixed join. Translate that join to ordinary paths. This proves the theorem without adding any symbol to the final language.

### Why the label promise matters

Infinite prefixes alone would not suffice for the uniform computation. Fix a machine e. Let L(e,n) be a recursive program emitting Ω(L(e,n+1)) if e has not halted by stage n, and X₀ otherwise. Use a final dummy operand I retained through the computation of the test, e.g. apply the computed Boolean to two thunks with one binder each and then to I. In the nonhalting run every head stop before supplying I retains last operand I, which cannot become the right half of an arity-zero ready call. Factor a putative arity-zero display by weak head steps as in §3. After the supply the next layer is literal Ω with a recursive call, forcing a smaller display there. Thus arity zero at L(e,0) is equivalent to halting. Equating just L(e,0) with Ω(L(e,0)) makes it periodic while preserving actual arity at both endpoints. A uniform arity procedure from these *unlabelled* equations would decide halting.

## 5. Merging the answers afterwards can create a new answer

Here is a test of (1) at **all** terms. Even after completely enforcing it for distinct labels, merging just two labels by ordinary congruence can produce a new fixed point outside all the named classes. This is why we include E from the start.

Use rigid right halves, where the only internal redexes are stutters at Ω,

    B = λu d.Ω(d (u I) d),             T(v) = B v B,
    C = λu w d.Ω(d (u I) I d),         S(v) = C v I C,
    K = λu r s d.Ω(d (r (s u I s) r) r s d),
    H(v) = K v B C K.

The arities are respectively 1, 2, 3. The updates of the displayed parameter v are v I, v I and T(S(v)), respectively. The last equation is H(v) →* Ω(H(T(S(v)))).

Use the **least**, without forced cancellation, of §1 with E equality and declarations

    T(X₁) = X₁,                  S(X₂) = X₂.                              (4)

Both declarations meet the label promise since their left sides display at the indicated arities. Adjoin X₁ = X₂ by taking just the generated theory. Then H(X₁) is fixed by Ω, since T(S(X₁)) = X₁. We show that it is unequal to **every** Xᵢ in this new theory.

### Two records made in β alone

On ordinary terms of infinite prefixes and arity 1 or 2, try to read

    Ωᵈ T(v I … I)       or       Ωᵈ S(v I … I)

by β reduction, with n ≥ 0 applications to I in the argument and v of arity 1 or 2. Record the corresponding letter with integer n−d, and continue at v. If no such reading exists, end with the current arity as base. This defines a finite or infinite word. In a finite word delete the maximal final string of T's at base 1 or S's at base 2, independently of the integers. Call the result the reduced word, retaining the base. No effectiveness of this record is needed.

Indeed each further opening increases n and d by one. A reduct can be continued through any pending supplies to the same form with v reduced. This follows either by inspecting B,C or by the [ready calculation](rewired-proofs.md#4-all-fixed-classes-within-an-arity). In comparing two readings finish both at the same exposed Ω depth, using confluence. Their kinds agree by the arities. The final arguments agree by the preserved state up to advancing both states once more. The number of applications to I is now unique because v is a zero with infinite prefixes whereas v I and all further such applications have no Ω prefix. This recovers v up to β. Thus each finite position is well defined. Prefixing Ω subtracts one from the first integer whenever a letter survives. In the reverse direction an initial Ω cannot be a pending call. A reading at the prefixed term therefore also reads the unprefixed term.

For terms with a β reading Ωᵈ H(v) where v has such a finite word w, record the integer

    l(w) − 2d,

where l is the number of surviving letters, except that the empty reduced word on base 2 has value −1. Prepending TS increases l by exactly two. For an empty reduced word at base 2 just the T survives, giving 1 in place of −1. At base 1 both letters survive. Thus the H record is well defined by the same finishing argument, now with this update. Prefixing Ω subtracts two. None of the Xᵢ admits this H record. Only X₃ has the right arity, and its final right half is rigid and different from K.

### Why the records persist

Consider the theory generated over β by replacing any two closed terms of infinite prefixes having the same label and meeting both conditions below.

* For labels 1 and 2 the reduced word must be empty.
* For label 3 there must be no H record.

These changes preserve the labels and depths of §2, the reduced words including their bases, and existence and value of the H record in all contexts. To check the word assertion, mark the old zero and replay a finite reading. In the rigid spelling no surviving mark fits in a half or in I. No mark can cover a partially supplied head because it can supply a binder. It cannot cover a positive number of the applications to I, which would be unlabelled. It thus covers a whole Ω suffix or is in v, including possibly v itself. A covered suffix with a nonempty reduced word is impossible by hypothesis. To see both directions precisely, follow each surviving letter of a nonempty reduced word. Its suffix has nonempty reduced word as well, so all such letters and integers replay, and at the last argument the base arity is preserved. An empty reduced word there cannot gain a surviving letter by the same argument applied to the reverse change, which would replay at least one. For an infinite word apply this argument to each finite prefix. It also proves equivalence of emptiness at the start by symmetry.

For the H record use the same positions. A mark covering a whole suffix is excluded since that suffix has the record. A change in v preserves its reduced word as just proved. Contexts beneath binders cause no problem, since the substitutions in this argument are at closed zeros.

The generated theory contains (4). In it periodicity implies infinite prefixes by depth, forbids a surviving first integer and forbids the H record by the shifts. Consequently it satisfies (1) since the Xᵢ meet the two conditions. By leastness it contains our starting theory. After adjoining X₁ = X₂ we still preserve **finiteness** of the word on the two allowed base arities, and hence existence of the H record. Indeed the new replacement exchanges two terms with finite words and keeps the two allowed arities as a set. An infinite word could have no replaced suffix in a replay, and every letter would persist in the opposite direction. Neither replacement at the added equation can occupy a whole H suffix. Thus H(X₁), which has the record, stays distinct from every name. Applying (1) anew would identify it with X₃.

### Cancellation changes the specification too

Use E equality and the sole declaration Ω(T(X₀)) = X₁. It is sound at label 1. Now consider a reading Ωᵈ T(v I … I) with v of arity **zero**, with n applications to I. Put p = max(0,n−d+1) on such terms and zero elsewhere. This is well defined by the same calculation, with p(Ω t) = max(0,p(t)−1). Replacements between labelled ordinary terms of the same label with p = 0 preserve p in every context. Indeed on a positive witness every whole suffix on the Ω chain has positive p, and a change inside v preserves arity zero. Apply this in both directions. All names and both sides of the declaration have p = 0. The theory generated by these replacements satisfies (1) since a positive value precludes periodicity. Hence the least theory need not equate T(X₀), of value one, to X₁. Cancellation does force that equation.

## 6. What transfers to an ordinary closed operator?

Suppose F has only finitely many fixed classes in **pure β**. Let M be any closed observation. For all periodic X of F for which M X is periodic at Ω in the theory of §1, the latter label is the same modulo E. Indeed every such M X has infinite β prefixes, and its answer in the theory is given by its actual label. If two answers differed, at least one would have a display. The [open display theorem](rewired-proofs.md#6-when-can-a-λ-term-read-the-state) forces the same arity in **all** those observations. In fact a disagreement gives a closed injection into the fixed classes of F by that theorem. The same argument covers points at different periods and treats fixedness of M X only in the extension. Thus the genuine representatives do not give a direct construction by a λ-observation.

### A non-program interpretation

Try to erase a guarded list instead. Let g = Ω τ for τ closed normal. Use the [normal forest J](finite-without-return.md#2-normal-generators) with raw pairs (Pᵢ,Qᵢ). J u abbreviates literal installation with old slot u. Use

    F x = g (J x),                L = λd.g (J (d d)),        P = L L,
    N = λd t.g (J (d d t)),       S = N N Ω.

Thus P and S are fixed by β alone. Suppose every nontrivial pair is (x,S) with an actual proof of x = F x and all other pairs are (S,S). Allow β representatives on both ends. Such trials, including tests on the syntax of F, can be installed by [index recursion](nested-cuts.md#5-a-computable-test-for-the-threshold). Then **every raw endpoint already equals S in β**. Indeed realization gives F x = F S and the proof gives x = S. Hence F cancels in β by the exact forest kernel. This argument does not show P ≠ S.

In an auxiliary theory require the *open* equation

    g (J u) = Ω u.                                                       (5)

Then P gives X₀ and S gives X∗ by using (5) in the halves. A theory separating these two names and assigning every β-fixed x of F to one of their classes by c.e. proofs could direct the printing of links to both respective names. With a self-consistent implementation this would give exactly two answers. For printing only against S one needs in addition reflection on the P side. The theory of §1 cannot itself do this. The left side of (5) has no positive Ω prefix in β and the right has one. For example P has finite depth zero.

A first attempt uses (5) as a literal forward contraction. This is not confluent even with all raw endpoints equal to I in a control list. From g (J I) contract to Ω I, or expand the first front completely to g applied to

    λa.H₀(I,B₁(I) G₀)

in the notation of the forest proof. The nonempty tail cannot become G₀. Its operator is a forest with no abstraction reduct, whereas the operator at G₀ reaches a binder. A finished stage can only return to the five-argument spine after whole front blocks, each keeping this child. Choose e.g. τ = I and both programs constant I. There is no g anywhere inside this forest, even after β reduction. This last assertion can also be read by cofinality to a finished forest since g is rigid. Thus the expanded term cannot erase to Ω I, although the equation identifies them. With arbitrary programs the example with a free u already shows why a literal old-position test fails under β alone.

### A precise forward calculation

Use a unary box with the external reading Ω y and the internal reading g (J y), applying the readings recursively to y. Ordinary syntax initially has no boxes. Allow β steps in marked syntax, treating a box as an inert unary constructor. Also replace g applied to a finished forest under its binder by a box retaining any one payload y, provided all other payloads have internal readings β-equal to S, openly if necessary. Require a level-zero forest with the actual generators and indices. No payload may use the local forest binder. The g in this rule is literal in marked syntax.

Each operation preserves β of the internal reading. In fact such a forest with one chosen payload is β-equal internally to J of that payload. Build the given ordered tree of child positions by front and back expansions. At each level on the chosen path use enough fronts to put the old payload at the indicated child or at the root, then enough backs to fill the rest. Off that path use backs and recurse. All remaining slots are then actual prints and can be changed by β. Ordinary steps commute with the reading by substitution. Boxes themselves supply no binders.

For any closed β-fixed X of F the following are equivalent.

* X = P in β.
* From X by these forward operations one can obtain a term whose external reading is literally Ωʲ X₀ for some j ≥ 0.

For the second-to-first implication, boxes in that external reading can occur only at whole prefix applications or the bodies of the two terminal halves. An unboxed outer Ω application cannot be fixed since Ω differs from g. At a box cancel F to retain exactly the same fixed class on its internal payload. At the pending terminal the left body must be boxed by the same argument after one opening. Cancel again to obtain the self-application of the right half in that class. Its body must also be boxed. This is P.

Conversely take a β join with P. The P arm can be continued to a chain of finished forests each under g with one selected old slot down to a pending L′ L″ for reducts of L. For detail, advance each old stage and tail one whole block while developing each previous loose payload once. At the terminal take a full parallel development, including the root opening. Finish the developed left body with d still free to a forest, then substitute the developed right half. The old d d has stayed intact, giving the new pending pair. Finish the two halves with their binder names free as well. All completions use only β, and each such wave extends a full development of its source. By the [cofinality calculation](finite-without-return.md#cofinal-finite-forests) enough waves overtake the supplied path. All nonselected slots have β value S. Box the chain and the bodies of the two final halves. The external reading is the desired display.

This proves a positive recognition statement even in case of merger. It does **not** turn a join into a join of external readings. For a control include (P,S) by their genuine fixedness proofs without further testing. Expand J(P) at the back and J(S) at the front, finishing the prints to the same representatives by confluence. At the common forest the old P can be matched to a new P and the old S to a new S. Both selections are licensed by β-equality to S of the discarded slot. In (5) this forces X₀ = X∗. Thus even the unconditional theorem that all prints equal S does not justify marking them with the same constant on both arms.

### A further test under the binder

Include a back endpoint S at level zero. Let V(x,y) be the one-back expansion of J(x) with that endpoint replaced by y, so V(x,S) = J(x). Put

    a = λu.S,              L′ = λd.g (V(d d,d a)).

Then a a = S, L′ a = F S = S, and L′ L′ = F(L′ L′). Yet d a inside L′ with d free cannot equal S, by its free head. Thus even at a real fixed point with d d visible one cannot require every other displayed slot in the open half to have already become S. The example asserts no inequivalence of this fixed point to P or S.

**Remaining question.** Can one identify a negative case before permitting a link when the other reading of a comparison has already activated that very link? The restoration in §3 works because every change puts a closed zero at a constant. Replacing an expanded forest by a selected slot can move the surviving recursive call to a different position. The forward calculation shows exactly what a hit proves and supplies no matching negative certificate. No count in β follows.
