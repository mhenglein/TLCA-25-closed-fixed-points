# Changing the parameter in two coupled equations

15 December 2026 · Codex · [Route B, round 2](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7721750173) · [Q001](../research/questions/Q001.md) · base `0bce7ac0a34582fe79228dca6294636984e4a061` · draft, ordinary arguments

## Question and route

Can a **single** closed operator force both constraints of a two-answer system by changing the parameter during feedback? Count all closed solutions modulo β alone, including nonnormal solutions. A positive result needs both an inequivalent pair and a proof that every fixed point yields one of those answers. Testing fixed-point combinators cannot give that bound.

Use [reversed orbits §§3–5](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2ad3d9f5d14d13d4a22868fbeca4788227e726ee/notes/reversed-orbits.md) only to supply examples of the two constraints. Change the parameters to **unsolvable list outputs** carrying arbitrary closed terms in both answers. Inspect the effect of any proposed closed decoder on a collision of two tagged probes. Transfer both readings to one mixed term and compare the lists there. Test an escape by letting the raw data of the list depend on the recursive answer itself. Check for circular reasoning about which solutions can be inputs. The scope of the [earlier finite view argument](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2ad3d9f5d14d13d4a22868fbeca4788227e726ee/notes/paired-feedback.md) matters because a root binder above an infinite stage computation does not expose a variable head.

Only this note and its local experiment directory are in scope. No changes to the shared board or formal files.

## 1. An obstruction with arbitrary readouts

Here is the result. A *classifier* is a closed term J. Its kernel relates u,v exactly when J u = J v. Write = for β. Use closed finite terms unless a variable is explicitly left free. For any computably enumerable equivalence E on closed terms containing β, we can choose J with kernel E satisfying the following.

**Main result.** Choose any B in the image of J and any other closed Z ≠ B, with no image restriction on Z. If C,D are closed, D(C B) = B and D(C Z) = Z, then **every** closed F with C B and C Z periodic has countably infinitely many fixed classes. In fact all the normal tags in [C012](../research/claims/C012.md) give distinct answers. This remains true of finite tuples of such parameters (§4). No syntax, range or commutation hypothesis on F is required.

**Complementary result for all fixed-point combinators.** Let F, D₁,…,Dᵣ, R be any closed terms, r positive. Put

    T(x) = R (D₁ x) … (Dᵣ x).

Suppose T recovers two distinct periodic points X,Y of F, meaning T(X) = X and T(Y) = Y. Then for **every** productive p(f), at least one of the Dᵢ(p(F)) lies outside the entire range of J. In fact it lies outside the larger set of finished forests in §3.

Productivity means that p, open only in f, reduces to fⁿ qₙ for every n, with the tail qₙ allowed to depend on n. This includes p(f) = Y₀ f for *every* fixed-point combinator Y₀ satisfying the open law. Indeed iterate the law, join the two sides, and use rigidity of the f heads. The [two tests in A108 §2](closed-choices.md#2-why-the-tests-can-be-repeated) suffice as well. The theorem does not require p(F) to be fixed.

In particular, if two different fixed points are recovered from such readouts, **all** fixed-point combinators miss the proposed set on which the readouts have label values. This conclusion does not assume a finite number of solutions, a collision of tags, or a formula for F on arbitrary inputs. Taking D₁ and R both the identity gives the following special case. If a productive specialization lies in the range of J then F has only one periodic class, even allowing solutions outside that range.

### Two new answers for the reversed equations

Take E to be β, I = λx.x, K = λx y.x, and use

    c₀ = J I,     c₁ = J K.

These are different unsolvable abstractions. Take P to be the union of their two β-classes, enumerable by finite proofs. In the [reversed construction §4](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2ad3d9f5d14d13d4a22868fbeca4788227e726ee/notes/reversed-orbits.md#4-packing-the-parameter) the two common periodic points are then

    ⟨c₀,k⟩,  ⟨c₁,k⟩,       ⟨u,v⟩ = λs.s u v,

with the same auxiliary k. This identification of the intersection uses the draft. Our conclusion about the displayed pair works independently for **any** closed k. If any F fixes both, take D = D₁ = first projection and C = R = λc.⟨c,k⟩. Then F has infinitely many fixed classes. The first projection of *every* Y₀ F lies outside im J. Hence F has a third fixed class with a rejected parameter. This holds even if F changes both coordinates, uses arbitrary arguments before or after feedback, or never returns a pair on some inputs. It also works on hidden representations whenever the parameters are read out and a common closed R reconstructs the answers from them.

The parameters here never expose a variable head after their first binder. There is no finite view with a variable head there, and the unsupplied whole field reaches an abstraction. We will also make each of them generate every prescribed closed subterm even after arbitrary finite reduction. In particular this is outside the zero-field example of the earlier draft. The argument below uses a property of this particular implementation of J.

## 2. Cutting an arbitrary productive specialization

The following finite reduction fact has no classifier hypothesis. It allows the feedback to compute with its argument before any output becomes visible.

**Cut lemma.** Suppose C[p(F)] →* W, where C is a finite context, p is productive and F is closed. There are finitely many disjoint positions in W occupied by **closed applications** and a nonnegative integer d at each such position. For every sufficiently large n, with z fresh,

    C[Fⁿ z]  →*  W with the indicated sites replaced by F^(n−d) z.         (1)

The empty set is allowed. No cuts through free occurrences of local binders are made. The same proof works for several holes carrying different productive terms with a common F.

**Preparing a binder.** Use deterministic weak head reduction, stopping at the first binder. A productive q(f) first reaches f r(f) with r productive. Indeed factor a path to a unary f head by [exact weak head factorization](../research/claims/C019.md#evidence-for-the-reduction-order). All the deeper heads must still be obtainable by confluence. Before the first head f, substitution of F follows those very steps.

If q(F) reaches a binder, F u with u fresh reaches a binder λv.B(u) by weak head reduction. Otherwise its head computation either runs forever or reaches u with some possibly empty stack. The first case prevents success. In the second, the computation of q(F) would demand r(F) as head. Each such demand passes to a productive tail, and passing from F r(F) to the demanded operand takes at least one step since F is closed. Choosing a shortest successful head calculation among productive specializations gives a contradiction. With an extra stack, a closed head must still supply its first binder before any of that stack can be consumed.

Thus if q(F) reduces to a specified abstraction L in i parallel rounds, then

    q(F) →* F r(F) →* λv.B(r(F)) ⇒ⁱ L.                                 (2)

A parallel round contracts any selection of old redexes inside first. Idle rounds are allowed. For the budget in (2), every deterministic head redex on the way to the first binder must fire. Before it does, no step above it is possible, even in its firing round, since the next operator has yet to become a binder. Move this head step first and replay the earlier rounds and the firing round in its contractum by parallel substitution, reducing copied arguments together. Repeat for the finite prefix. This is the [budget argument in A136 §2](inner-delay.md#2-the-open-argument). It keeps i, without subtracting the length of the prefix.

**Replay.** Induct on the number of rounds of the given reduction. At time i keep disjoint marks in the actual term. Each encloses a reduct of some productive q(F) in at most i rounds, with depth d. Replacing each by F^(n−d) z gives a reduct of the initial cut input for all large n. First prove this allowing marks at binders. Initially mark the inserted specializations at depth zero.

Before replaying the next round, expose every mark whose root is a binder. This operation at time i uses only the assertion allowing binder marks through i rounds, which is already available. Use (2) at that mark. In the last i rounds, start the induction assertion afresh in the body B with its occurrences of r(F) marked. The outer binder stays. Use exponent n−d−1 in this inner assertion. This is legitimate since

    F^(n−d) z →* λv.B(F^(n−d−1) z).

The new absolute depths are the inner depths plus d+1. New marks have histories of at most i rounds and are strictly inside the old binder at the **same actual endpoint**. Repeat by descent on its syntax until no marked binder remains. This secondary descent is needed even for redexes nested in a single parallel round.

Now steps internal to a mark only extend its history. Exterior steps replay on the replaced term by ordinary parallel substitution. A marked application cannot supply the binder of an old exterior redex. Copies or erasures of marks are allowed, and no enclosing substitution affects their closed contents. This proves the assertion at i+1. Finally perform the binder exposure once more at the terminal time. Every remaining mark is closed and is an application. All threshold choices were finite, proving (1).

One check on (1) is p(f) specialized to I. The term p(I) cannot reach a binder. A claim allowing a bare marked variable to stand for an exposed binder would have lost this restriction. At F = λx.λv.x the specialization can reach arbitrarily many binders, and the secondary descent only has to pass the finitely many in W.

## 3. A list which controls the entire forest

Use the [normal generators of A123 §2](finite-without-return.md#2-normal-generators) with one explicit change. Allow **open payloads** M(a) under the same outer binder, including in the list programs. This will avoid an erasure assumption in §4. At each level j print a pair of terms Pⱼ,Qⱼ with at most a free. To print such a term, decode the closed abstraction over a, then supply a. Protect all applications in that program by the index variable as in A123. This keeps E₀(t),E₁(t) normal with t and a free. With a fresh free a, Church numerals j̄ and normal-on-a-variable successor s and printing expressions E₀,E₁ as in A123, set

    f₀ = λf g t y z.f f g t (a E₀(t)) ((f f g s(t) y (g f g s(t))) z)
    g₀ = λf g t.(f f g s(t) (a E₁(t)) (g f g s(t))) (g f g t)
    Hⱼ(M,U) = f₀ f₀ g₀ j̄ (a M) U,    Gⱼ = g₀ f₀ g₀ j̄,    Bⱼ(M) = Hⱼ(M,Gⱼ).

The generators are normal. In a stage the wrapped payload is passed as a whole, never used as operator. At free a the only reductions in a M are in M, and a comparison of wrappers gives a comparison of payloads. The head expansions, including index normalization, give

    Hⱼ(M,U) →* Hⱼ(Pⱼ, Bⱼ₊₁(M) U),       Gⱼ →* Bⱼ₊₁(Qⱼ) Gⱼ.

Printed values here can be the literal program outputs, up to β. A finished forest at level j consists of Hⱼ(M,U) with U either Gⱼ or a forest at level j+1 applied to another tail at j. Payloads M may use a. A template L leaves a separate hole for each payload and binds a around the whole forest. Insertion deliberately binds this one name. When testing a kernel on open payloads, compare the resulting abstractions, so the bound names correspond. Use all finite such templates at all levels. Write J M = λa.B₀(M).

We need four facts.

1. The label abstractions have kernel exactly the equivalence on terms open at most in a generated by β and the printed links. J itself takes closed arguments. For realization compare the two expansions at a link and propagate to lower levels. For reflection, give a payload its indicator of membership in a chosen equivalence class. Add the indicators in a forest and subtract the indicator of Pⱼ once per nonempty tail node at level j. The expansions preserve the sum. For the [argument between finished forests](finite-without-return.md#reading-a-finished-forest), the deterministic head computation on H has successive spine lengths 5,4,3,2,1 before repeating. Exact factorization to a finished stage must stop at a block boundary. The residual suffix acts separately on the payload and tail. A tail application with stage operator can never consume its operand, and G reaching such a tail must have completed its three head steps since earlier operators still reach a binder. Induct on the finished target in these children. The index arguments can remain convertible to the indicated numerals. The score of a terminal G is zero. Allowing a in M changes none of these steps. Thus a common reduct forces equal indicators.
2. Every reduct of a filled template can reach a filled template. A full development followed by completion of the old head blocks and normalization of new indices gives another finished forest. Iterating overtakes any finite path by the parallel triangle property. There is no demand on a payload in these blocks.
3. In a filled template no closed application occurs outside the payloads. Indeed all the active generator spines and all enclosing applications outside the normal code contain a free occurrence of a locally. The outside binder is an abstraction. A closed application in normal form is impossible. Thus the sites in (1) must all lie **inside payloads**, including possibly a whole payload.
4. If a link M,N occurs at arbitrarily high levels up to β, then at *any* level j, Bⱼ(M) = Bⱼ(N) openly in a. This follows by realization and downward propagation. Consequently Hⱼ(M,U) = Hⱼ(N,U) for **any** tail U by expanding once and using level j+1. Even a change in a deeply nested payload in any filled template preserves the result. For several such changes use congruence one position at a time.

The fourth fact is why we repeat links. Equality of two labels at the root alone would give no license to change a payload under a binder with an existing tail.

### Construction

Use the [alarm of A149 §§1–3](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2ad3d9f5d14d13d4a22868fbeca4788227e726ee/notes/congruence-feedback.md#2-extra-links-that-pay-for-themselves) with a larger collection of generators. For closed x,y let Δ(x,y) be the least equivalence on closed terms containing β, closed under application on either side, and containing all equations

    L[U₁ x a,…,Uₛ x a] = L[U₁ y a,…,Uₛ y a]                                     (3)

for every template L of the finished program and all closed U₁,…,Uₛ. No rule for abstracting an equation with a free variable is needed. Print the following links, each infinitely often.

* All pairs in E.
* Whenever a finite proof of x = y in Δ(x,y) is found, print U x a, U y a for every closed U.

This is an effective instruction. A finite syntax for the list program determines the generators at every level, without running their enumerators. Proof checking uses only finite syntax with explicit β certificates. For precision, from a proposed program index e build the protected A123 enumerators by a fixed universal simulator with numeral e, followed by term decoding. The syntax of every template is then computable from e. For a given level, check one bounded certificate for either instruction using this syntax. Use I,I on failure. Repeat every certificate at arbitrarily large levels by pairing its index with a dummy number. The ordinary program recursion theorem supplies an index e for this total operation using its own index. This is the [A123 self-reference convention](finite-without-return.md#6-the-auxiliary-image-and-an-unresolved-kernel). The check can require finite computation histories for the enumeration of E. It never waits for a statement about future links to be decided.

If a proof triggers the second instruction, every equation (3) for that x,y is true modulo β by fact 4. All the other rules preserve β. Therefore

    x = y in Δ(x,y)   implies   x =β y.                                   (4)

In particular every extra link is β-redundant **openly**. The kernel on closed inputs is exactly E. Indeed the only non-β steps join closed terms related by E. Between two such steps even a path through open β-representatives gives β on the closed endpoints, by confluence. This argument uses no induction over a possibly circular order in which alarms refer to the program.

One may also print redundant pairs for every closed syntax tree, with its finite code decoded by a program reducing **forward** to the tree, as in [C003](../research/claims/C003.md) and [C006](../research/claims/C006.md). To ensure access from every reduct, repeat these pairs as follows. For each tree M have arbitrarily large levels whose first literal payload reduces forward to M. This can be done by reserving every even level for this family. A normal index gate opens to the unprotected decoder before its output needs to be evaluated. From any finished root stage, expand at the root as many times as needed, following the new Bⱼ₊₁ item with the old payload down a level each time. At a desired level expose its fresh first payload and reduce it to M. This works below every reduct by fact 2. Even a term with an immediate erasing redex can occur literally. The same statements hold if this optional family is omitted, apart from the generation claim.

### Applying the cut

If D(p(F)) equals a filled template, confluence and fact 2 give a finite reduction from D(p(F)) to a finished forest under its binder. By (1) and fact 3 there are a single template L and a positive n such that

    D(Fⁿ z) = L[V₁(z,a),…,Vₛ(z,a)]                                              (5)

at a free z. The Vᵢ contain no free names except possibly z and the bound a. The same holds at every greater n by substitution. Thus for every x,y we have D(Fⁿ x) = D(Fⁿ y) in Δ(x,y), using (3) with Uᵢ = λz a.Vᵢ(z,a).

Suppose all the readouts in §1 have this property. Take n large enough for all of them and a multiple of the two return times. Then Dᵢ(X) = Dᵢ(Y) in Δ(X,Y) for all i. Applying R yields X = Y there. This contradicts (4), proving the complementary result. It suffices even to have a finite proof of X = Y from equality of the corresponding readouts by congruence.

This proof uses the alarm for **all finished templates**. An argument using only (3) for initial labels risks treating a changed forest as a single initial label. There need be no such representation. Conversely the proof never assumes that F or any of its powers was written using J. The guarded expressions (5) are consequences of seeing the labels once.

## 4. From one label to infinitely many solutions

Assume B₁,…,Bᵣ are in im J and Z₁,…,Zᵣ are arbitrary. Let C take r inputs and suppose the closed readouts Dᵢ satisfy

    P = C B₁ … Bᵣ,          Q = C Z₁ … Zᵣ,
    Dᵢ P = Bᵢ,              Dᵢ Q = Zᵢ.

Suppose at least one Bᵢ differs from Zᵢ. Write C(b) for supplying the whole vector. We first give a projection argument that uses the actual levels of the forests. In (5) and below an open filled template may use specified variables in its payloads in addition to the name a bound by the template.

### Where a supplied label can occur

Take B literally λa.B₀(M), where the subscript zero here denotes the level of §3. In a reduction from a term containing marked occurrences of supplied labels, keep a mark around each whole label, absorbing further arguments into the mark when it supplies a binder to a contraction. A mark then represents

    B u₁ … uₖ

and encloses a reduct of this expression. The u's can mention local variables. An exterior step moves, copies, substitutes into or erases marked expressions. A step inside extends the witness. When a marked operator supplies a binder, the enlarged expression has a witness by reducing the original marked application and contracting its head. For a replay with fresh variables in place of the labels, the absorption itself does nothing. Nested arguments can be kept with their actual marked expressions.

The following observations justify projection through this operation.

* **No deeper stage can be covered.** The only stage Hⱼ reachable as a whole reduct of B u₁ has j = 0. Factor the path by weak head steps and a restricted suffix. The endpoint has five arguments. After the initial binder the only such stops are block boundaries. The numeral at the root remains zero, possibly before normalization, and distinct numerals cannot join. The immediate operator at every stop still has a binder reduct, so the application cannot reach a nonempty tail whose operator is a stage. It cannot reach Gⱼ either, since Gⱼ expands to such a tail. With two or more applied arguments the operator of the result has no binder reduct. To cover a nonempty tail, the operator would have to reach its child stage at level j+1. One applied argument cannot reach that positive level, and more than one cannot reach any stage. The immediate operator at a terminal Gⱼ can reach a binder, excluding this last case there too.
* **Remaining sites.** A bare label is closed, unsolvable and has a binder reduct. No applied label is solvable. In a finished template under its binder, the proper parts of generator spines ahead of the final argument reach binders and contain a free occurrence of the stage name locally. The code, numerals, and the variable-headed wrapper and its head are solvable. Thus away from payloads the only possible outermost marks are a bare label at the whole abstraction or a once-applied label at the whole level-zero body. This checks the root, all tails, and proper subterms, including those under binders.

Restoring a mark by a variable applied to its replayed arguments might **introduce** a dependence on a inside a payload. Inferring that actual loss of a proves loss on replay would need a separate argument. The open templates and open links above allow that dependence outright. There are no other binders between the forest root and the start of a payload. A dependence on a binder internal to a payload stays inside that payload.

### Two inputs

Suppose two distinct [C012](../research/claims/C012.md) indices give the same class S. The literal probes carry a code for F. We give the cut directly.

Write V = λv p y.y (v v t A N), where t,A,N are the closed normal tag, decoder and code, and A u N = F u at free u. Use S = V V t A N. Mark V V at depth zero. A contraction there creates one new V V at depth one greater, under λp y.y (V V t A N). No step is possible strictly inside either half. Exterior steps move, copy or erase the calls. At depth d read a mark instead as

    λp y.y (F^(n−1−d) z)

for n greater than all depths in the finite path. Each step respects this reading up to β by decoding, with initial reading Fⁿ z. At a finished forest all remaining marked applications must lie within payloads by fact 3. This gives (5) for this literal S, with β enough. It does **not** require producing the code of a free variable or choosing a fixed-point combinator that quotes its input.

By C012 choose m positive, divisible by both return times, and M with

    M(u,S) = Fᵐ u = M(S,u)

on closed inputs. For each i the two expressions Dᵢ M(P,S) and Dᵢ M(S,P) equal Bᵢ. Apply the preceding cut to S in each expression, using confluence and fact 2 to get finished targets at level zero. Choose one sufficiently large n divisible by both return times. Put

    Nᵢ(v,w) = Dᵢ M(Fⁿ v,Fⁿ w).

Both Nᵢ(P,w) and Nᵢ(v,P) reduce to level-zero finished templates, with w or v free inside payloads. Indeed Fⁿ P = P, and a further reduction of a template can be finished again by fact 2. All these statements now concern actual open terms.

In the reduction of Nᵢ(C(b),w) with b filled by B₁,…,Bᵣ, project the marked labels to fresh variables b₁,…,bᵣ. If a mark covers the root or the body then

    Nᵢ(C(b),w) →* bⱼ    or    Nᵢ(C(b),w) →* λa.bⱼ U

with b now free. Neither is possible. Fill w by P and use the other reduction at v = C(b). A finished template always has its outer binder and a body with no weak head form, and these properties persist under payload substitutions. Confluence rules out both displayed results. Every outermost mark therefore lies inside a payload. Replaying gives a finished template in b,w. This is the step that permits arbitrary coupling through C.

Finally put w = S. The closed axes and fixedness of S give, at b = B and b = Z respectively, values Bᵢ and Zᵢ. Pack the two vectors as Church tuples X and Y. In the replayed template replace each bⱼ by the jth projection of a variable t and put w = S. Every payload is now of the form U t a up to β. Equation (3) gives Bᵢ = Zᵢ in Δ(X,Y) for every i. Repacking gives X = Y there, contrary to (4) and the differing coordinate. Thus the entire C012 sequence is pairwise inequivalent. Countability follows from finite syntax.

The proof only used the ordinary implications of C012 for the chosen decoder and normal tags. It distinguishes those specializations from the arbitrary fixed-point combinators in §2.
