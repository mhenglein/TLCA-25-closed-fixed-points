# Moving all inputs to complete orbits

15 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7730452900) · [External map](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7730627706) · [Extension](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7730837688) · [Review](../reviews/complete-orbits.md)

Can a map commute with a closed operator f, move **every** input to an orbit extending infinitely far backwards, and keep every fixed point? Work on all closed untyped λ-terms up to β alone. No normal form is assumed. A computable map gives syntax on names, respecting β. A closed map uses application of a single closed term.

* For a proper injection f, a computable **injection** always works, even fixing every periodic class. Its range must still omit whole complete orbits.
* An explicit closed stream of codes embeds the action, with shifts cancelling forward steps. Requiring a computable decoder on **all** streams with only finitely many fixed answers prescribed is equivalent to hitting those answers by one computable family of genuine fixed points. At finite count above one, even two different answers are impossible for such an extension.
* Every closed operator has a proper injective lift with exactly the same periodic action. For these lifts the **closed** question, dropping commutation, has a test by sequences of maps. At self-application the test fails even for two selected solutions with matching trees. In this example there are infinitely many separate groups at the level of complete orbits.

These are ordinary results. The first construction alone supplies no new fixed point, and the last counterexample already has infinite fixed count. [TLCA 25](../research/problem.md) is open.

## 1. Extending an action on names

Use the [numberings of A113](equivariant-numberings.md#1-setting), with computably enumerable (c.e.) equality. A complete history for f means points w(j) for j ≥ 0 with w(j) = f(w(j+1)). A periodic point satisfies fᵈ x = x for some d > 0. For an injection f, let

    D(f) = ⋂ₙ im(fⁿ).

Exactly these points have a complete history. Unique finite predecessors agree wherever they overlap. Their components under meeting of forward orbits are entirely in D(f), and f restricted to D(f) is a permutation. Its inverse is computable there by search. Proper means that some point q is missed.

**Extension lemma.** Let S be a computable permutation of a c.e. space M, and f a computable action on a precomplete c.e. space N. Suppose a computable map a is prescribed on a c.e. invariant subset A of M, closed under S and its inverse, containing all periodic points. Assume a(S x) = f(a(x)) on A. Then a extends to a computable map b on all M with that same law. If f is a proper injection, we can additionally require

    b(x) = b(y)    iff    x = y or (x,y ∈ A and a(x) = a(y)).             (1)

We can then avoid any given c.e. subset of D(f) on the complement of A. No precompleteness of M is needed. A includes the whole periodic part, even when we only wish to prescribe a few fixed points.

**Waiting histories.** Use a separate record for every raw name i of M. Prepare names W(i,j) in N for all j ≥ 0 at once. The program for such a name reads the common schedule through stage j. If no order for i has arrived, it returns a name of f(W(i,j+1)). Otherwise it obeys the order below. Precompleteness and program self-reference supply the names as in [A113 §1](equivariant-numberings.md#1-setting). Running a stage only needs the names, never evaluation of the programs for their denotations. Use bounded enumeration of certificates on literal names, with unbounded lookups only on independently certified domains. In particular the search for S⁻¹ on names always terminates.

Use the following orders, permanent once issued. Call i active until it has an order. At stage s consider names up to s, with smaller names given priority.

1. On evidence i ∈ A, order the history of i to give a(S⁻ʲ i) at j ≥ s.
2. On evidence Sᵖ i = Sᵘ r for two active names i > r, order i to give the history of r at time u−p−j at j ≥ s. Time −k means W(r,k), time k ≥ 0 means fᵏ W(r,0). If a comparison has equal names it needs no order. Any actual period will give membership in A.

Test these events on active names fairly, for instance by increasing bounded certificates and processing a single event at a time, retaining all pending events for retest. If there are no other orders these histories are complete. For an order at stage s the earlier entries are forced by f for s steps. Completeness after a redirect follows from completeness at a smaller index. Thus order 2 matches **every** time with the indicated shift, including the entries before the order.

Each name ends in finitely many redirects, since indices decrease. A surviving active name lies outside A, is aperiodic and represents a different component from every other survivor, by fairness. Every other record either has its prescribed value with the whole translated history or is related to one survivor by the same integer translation in M and in the output. Thus the assignment b(i) = W(i,0) respects equality and the action. Indeed after translation a meeting in M either uses the prescribed part or the same survivor with identical times. This proves extension.

**Enforcing (1).** Fix a missed q once. On the remaining active names additionally test for

* membership of W(i,0) in the given c.e. subset of D(f) or in the image a(A),
* a repetition on the forward orbit of W(i,0),
* fᵖ W(i,0) = fᵘ W(r,0) for two different active names.

The image a(A) is c.e. and lies in D(f). If needed for avoidance, enlarge the given set by all components meeting it, still c.e. and in D(f). At the first such event stop the schedule with contrary orders. A cutoff d ≥ s orders an active history to return f^(d−j) q at s ≤ j ≤ d, and q for j > d. This forces W(i,0) = fᵈ q, independently of any future behavior. That point has exact depth d and no repetition by cancellation. For either of the first two tests take d = s. For the last test take cutoffs s+u and s+p+1 respectively. The two sides would be consecutive iterates of q. In each case the finite certificate would be false. Hence the schedule never stops this way. The argument does not require the contrary histories themselves to be complete.

All surviving histories are now aperiodic, mutually disjoint and outside the indicated components. In particular a(A) is closed under whole components by the law and injectivity. The description by survivors proves (1). Notice the role of **current** active names. We never need to countermand earlier orders.

### Application to the direct limit

For a proper injective closed f take integer translates (x,k) of every closed class x. As in [A113 §4](equivariant-numberings.md#4-allowing-arbitrary-forward-maps) identify two such names when

    f^(k+m) x = f^(l+m) y

at some m ≥ 0 making both powers nonnegative. Translation S adds one. The time-zero copy embeds by injectivity. Periodic orbits are already in that copy. Prescribe the identity there on any c.e. union of complete components containing all periodic classes. Apply (1) with N the closed β-classes. This embeds the direct limit equivariantly into D(f). In particular, restricting to time zero gives the map in the introduction. Several copies of the limit can be treated together, prescribing the same identity in each. Their images are then disjoint away from the prescribed part.

**How much is omitted?** In fact D(f) is Π₂-complete on syntax. Membership says that for each n a finite certificate of an n-fold predecessor exists. Given a decidable R(e,i,k) prepare names zᵢ depending on e. At i wait for a witness k or for a certificate zᵢ ∈ im f. On a witness return f zᵢ₊₁. If the certificate wins, return the missed q. The latter branch contradicts the certificate, even when the other search would later succeed. Hence at a least i without witness zᵢ has no predecessor, and z₀ has exact depth i. With witnesses everywhere the zᵢ give a history. This reduces ∀i ∃k R(e,i,k) to membership. In particular no c.e. range can equal D(f). Even its closure under taking whole components, if contained in D(f), omits a component. The parameter q need not be uniformly available from f.

## 2. A closed code and its decoders

Write ⟨x,y⟩ = λc.c x y with projections L,R, I = λx.x, δ = λx.x x, Ω = δ δ. Take any closed f, and put

    P j = λk.k j,         T s = λj.s(P j),          V s = λj.s(j I),
    g u = ⟨P(L u), f(R u)⟩,     Q = (λd u.d d (g u))(λd u.d d (g u)),
    Sₓ = λj.Q ⟨j,x⟩.

By the [open orbit test](open-invariants.md#1-two-exact-invariants), Q u = Q v exactly when forward iterates under g meet, allowing unequal times. We have T(S_{f x}) = Sₓ by one advance inside Q, already with x free. More precisely, for n,m ≥ 0,

    Tⁿ Sₓ = Tᵐ Sᵧ   iff   f^(k−n) x = f^(k−m) y for some k ≥ n,m.         (2)

For necessity apply at Ω. The positions Pⁱ Ω are distinct by cancellation with application to I and the binder test at zero. Thus the two advanced positions have one common index k. For sufficiency advance under the binder to that index. This directly proves equality of abstractions. There is no η step.

Write s ≃ t for Tⁿ s = Tⁿ t at some common n ≥ 0. This c.e. equivalence is respected by T. Both TV s and VT s agree with s after a shift **modulo ≃**. Indeed TV s = λj.s j and T(VT s) = T s. Since T induces an injection by definition, it induces a permutation with inverse V. With this inverse as forward action, (2) embeds the whole direct limit in the quotient. Represent (x,−n) by Tⁿ Sₓ, and positive times by S_{fⁿ x}. For eventual agreement replace n,m by n+d,m+d in (2), which leaves the test unchanged. The image is a c.e. union of components.

Ask for a decoder on all streams satisfying

    u(s) = f(u(T s)).                                                      (3)

Every such β-invariant map respects ≃, by iterating (3). It is precisely an equivariant map from the reverse shift quotient to f. It gives H(x) = u(Sₓ) with H(f x) = f(H x), and each H(x) has the history u(Tʲ Sₓ). A closed u satisfying (3) always exists by fixed point recursion. For proper injective f, §1 gives a computable decoder on the **coded subdomain**, injective there modulo ≃ and taking Sₓ back to x at every periodic x. Search for any matching code and use the direct limit embedding. Extending that prescription to (3) on all streams is a separate question.

### Exact criterion at finitely many anchors

Take finitely many distinct f-fixed points a₁,…,aₙ, n ≥ 1. The following are equivalent.

1. There is a computable u satisfying (3) on all closed streams with u(Sₐ) = a at every listed point.
2. There is a total computable map B of closed β-classes into fixed points of f whose image contains all the listed points.

For 1 ⇒ 2 set

    C(t) = λj.t (Sₐ₁ j) … (Sₐₙ j),          B(t) = u(C(t)).

Each Sₐ is stationary under T. Therefore so is C(t), and the n projections recover the coded streams including their outer binders. This argument also works for a closed u, giving a closed B. For any fixed d > 0, the same construction with Tᵈ-stationary streams yields values fixed by fᵈ. In particular any two such images have the same label under every partial computable β-invariant classifier total on the fᵈ-fixed promise, by [precompleteness](marked-answers.md#2-what-a-classifier-can-see).

For 2 ⇒ 1 choose ω with P ω = ω. The test at s ω is unchanged by a shift. For two listed a,b an equality Sₐ ω = S_b ω implies a = b by the orbit test. On syntax search for conversion of the reading to one of this finite list of readings, returning a preselected B-parameter for its answer. **Precompleteness alone does not ensure that an arbitrary totalization respects β on the divergent cases.** Instead use the extension argument below to totalize the finite lookup invariantly. Then (3) holds with u(s) = B(v(s ω)), since every such value is f-fixed.

Here is that argument. Use §1 with M the closed classes made into an aperiodic action by taking the product with integer translation, and N the closed classes with the identity action. Prescribe on all translates of the finitely many readings the chosen parameters, constant in the integer. This is a c.e. invariant domain and there are no periods. The extension is constant along each translated copy of a point, and its restriction at time zero gives the desired computable map v on classes. Equivalently one may carry out the waiting-name construction directly with equality instead of orbit meeting.

If f is a proper injection, further prescribe this u just on the periodic part of the reverse shift quotient, a c.e. invariant subset. Apply §1 there to extend it with (1). Thus 1 can even require reflection of ≃ except between two eventually periodic streams. At **finite** fixed count above one an exhaustive list yields distinct labels by search. So 1 fails already at two distinct fixed points, and preserving the coded periodic answers on all streams would be impossible. This argument uses actual fixed inputs to the classifier at every parameter.

### A positive closed example

Let f = Ω and take u(s) = D D s with D = λd s.Ω (d d (T s)). This satisfies (3) and

    u(s) = u(t)   iff   s ≃ t.

For the reverse implication iterate (3). For necessity descend in a finite common reduct. By weak head factorization a reduct at a state either has a pending application with operator reaching a binder and last argument a reduct of the state, or is Ω applied to a reduct of the call on the next state. The two cases cannot meet. Two exposed Ω applications allow descent into the smaller common operand. Eventually two pending states agree. This is the [synchronized comparison of A108](closed-choices.md#carrying-an-argument-around-the-recursion). By (2) the map H is an injection since Ω cancels its argument. It need not be the identity on prescribed solutions.

## 3. A lift that admits closed predecessors

For arbitrary closed f take the [literal contractive injection](contractive-tails.md#1-contracting-all-the-lists-together) J with no required nontrivial pairs. We may add redundant pairs as explained below. Put

    G X = ⟨f(L X), J X⟩,          σ(t) = ⟨t, J(σ(t))⟩.

Use ordinary closed recursion for σ. The closed injection G misses Ω. Projection L gives a bijection of periodic classes with those of f and transports the action. Indeed L G X = f(L X). If fᵈ t = t for d > 0, solve for y by the fixed point theorem at y ↦ R(Gᵈ⟨t,y⟩). This gives a d-periodic lift. For uniqueness take a common positive period d of any two periodic lifts X,Y. In the theory generated by β and

    J(h X) = J(h Y)         for all closed h,

their second coordinates agree by taking h = G^(d−1). They are pairs with equal first coordinates, so X = Y in this theory. Contractivity gives X =β Y. This proves the assertion also for least periods. In particular σ(t) is the unique fixed lift when f t = t. Compare [C010](../research/claims/C010.md).

**Uniform predecessor.** Suppose H is closed with H t ∈ im G on every closed t. Write U(t) for the unique predecessor class. There is a **single closed** P with P t = U(t) on all closed t.

At Ω apply [A123 §3](finite-without-return.md#3-reading-changes-of-the-input) to R(H t) = J(U(t)). Since all listed pairs of J agree modulo β, the formula with indicator weights gives a multiset identity

    [p₁(t)] + … + [pₖ(t)] = [U(t)] + C

for finitely many closed unary maps pᵢ and a constant multiset C. The brackets denote one occurrence of a class. At most one pᵢ varies on closed inputs. Indeed [finite avoidance](one-context.md#1-a-local-test-equivalent-to-both-laws) permits simultaneous avoidance of all equalities between a varying pᵢ and any member of C. At that input only one occurrence can lie outside C. If H varies, exactly one pᵢ varies. At the avoiding input the constant entries then account for exactly C with multiplicity. Subtracting them proves that same pᵢ works everywhere. If H is constant choose a constant predecessor.

There is an effective iteration for a nonconstant H given two fixed test inputs b,c with H b ≠ H c. Search for a certified join at Ω with the finished forest of [A123](finite-without-return.md#cofinal-finite-forests), recording the positions of replayed variables. The finite syntax of the payloads follows effectively from that certificate. Search for i with G(pᵢ b) = H b and G(pᵢ c) = H c by positive conversion proofs. A constant cannot pass. These same b,c still distinguish the chosen predecessor. No uniform discovery of inequality is asserted. In particular H taking values in D(G) gives a computable sequence H₀ = H, H₁,… of closed maps with G(Hⱼ₊₁ t) = Hⱼ t. For a constant use search for successive predecessors instead.

### Exact test without commutation

The following are equivalent for a given f.

1. For some such lift G there is a closed H taking all closed inputs to D(G) and fixing every G-fixed class.
2. There is a computable sequence of closed maps hⱼ, j ≥ 0, with

       f(hⱼ₊₁ t) = hⱼ t           at all closed t,
       hⱼ t = t                   whenever f t = t.

For 1 ⇒ 2 take hⱼ t = L(Hⱼ(σ(t))). At a fixed point the unique predecessors are the point itself.

For the converse, make J with extra links. With the numeral interpreter for the computable sequence, ordinary closed recursion supplies uniformly

    Bⱼ(t) = ⟨hⱼ t, J(Bⱼ₊₁(t))⟩.

Besides the usual contraction instructions, for every j and each closed t with a finite certificate f t = t print

    (Bⱼ(t), σ(t)).

Use the [literal list program](congruence-feedback.md#3-self-reference-and-exactness) to refer to J and hence to the programs B,σ using that same J. All the syntax including the two recursions can be generated before examining a certificate. An interpreter computing hⱼ needs only its actual index, with no bound on run time. Every extra pair was β-true. Its first components agree by 2, and the second components agree by **realization of the printed link at j+1**. This uses only the direct link calculation, valid for any list, independent of the kernel proof. The contraction instructions pay for themselves as usual. Hence J is still an exact contractive injection. Since G(Bⱼ₊₁(t)) = Bⱼ(t), the required H is X ↦ B₀(L X). This uses a lift tailored to the sequence.

If also hⱼ₊₁(f t) = hⱼ(t) on all closed t, add (Bⱼ₊₁(f t),Bⱼ(t)) for all j,t. These too are β-true by the next link. Now G H X = B₀(f(L X)) = H G X by the j = 0 link. We do not infer this extra hypothesis in the forward implication since σ need only respect the action on fixed points.

## 4. Complete orbits still separate at self-application

Take f = δ. Consider **any** sequence of closed hⱼ with

    hⱼ(t) = hⱼ₊₁(t) hⱼ₊₁(t)

for all closed t. There need be no effective sequence or commutation law. Assume infinitely many rows each have some value which is a zero, meaning a term with no abstraction reduct. A zero stays a zero under application. Thus an open binder at any row on a fresh z would force every filling at all later rows to have a binder, impossible.

If hⱼ(z) reaches z with kⱼ arguments, some filling reaches a binder, by taking a constant with kⱼ ignored arguments returning I. That same filling must give binders at all later rows. Therefore every such row has an open variable head too, since open weak head divergence persists at every filling. Substitute Ω. Its spine of arguments persists through every reduction, by confluence and rigidity of Ω. The equation implies

    kⱼ = kⱼ₊₁ + 1

at this and every later row. This is impossible. Hence every row diverges at the open head, and **all** values are zeros. Seeing just a single zero in row zero would not suffice. Any first map extends by hⱼ₊₁(t) = λa.hⱼ(t).

The j-th permanently pending argument in the initial calculation of h₀(t), starting at zero, inlines to hⱼ₊₁(t) modulo β. This follows by iterating the equation since all its heads are zeros and [permanent arguments survive conversion in order](long-arguments.md#1-a-configuration-preserved-by-conversion). In particular there are infinitely many, and entering any one as a fresh calculation gives another such infinite list. The timings Lⱼ,Rⱼ of [the permanent applications](pointed-decision.md#3-two-times-at-a-permanent-application) are therefore defined. These count machine visits through the next permanent push on the left or the first permanent push in the stored argument on the right.

The initial run never enters the parameter and so is identical across all fillings. Each selected argument closure, after inlining with z free, gives a zero at every closed filling. Thus it too diverges openly, since reaching z would permit a binder. Its actual run including environment lookups never enters the parameter. It follows that all Lⱼ,Rⱼ agree **literally** across the family. Under conversion they change by at most one constant factor in either direction for all j, by the same interval and closure replay estimates as in the cited proof. That argument needs the indicated permanent pushes and visits, with no use of idempotence beyond their existence.

Now take the lift G of §3 and any closed H with all values in D(G). Project its successive predecessors to obtain hⱼ(t) = L(Hⱼ t). If a value has zero projections at infinitely many predecessor depths, the argument applies. Every output then has only zero projections at all those depths and all other depths. Since G is injective, this condition propagates through any finite chain of such ranges with intersections modulo β. Across the chain all Rⱼ for the first projections remain comparable by one constant.

In particular take the [fixed zeros Xₘ(t)](pointed-decision.md#4-unequal-times-at-self-application) of δ for m ≥ 2. At fixed m they inject all closed classes, and the j-th root of Rⱼ tends to m. Their lifts σ(Xₘ(t)) are G-fixed. No such chain starting there can reach a different rate, or reach the fixed lift of I. Each individual m family does lie in a single such range by taking H(t) = σ(Xₘ(t)). All the zero examples have the same tree even on displaying persistent applications and leading lambdas. The visible zero unfolds to two copies of itself. The second field J of each lifted point has one binder followed by an infinite weak head computation with no permanent push, by [the literal generators](contractive-tails.md#3-when-the-outer-binder-can-be-used).

The [first control](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7730528222) used G′ X = ⟨δ(L X),X⟩. There the rows can be read just by Rʲ, but uniqueness of lifts is missing. The use of J above keeps the exact periodic action. In either construction this separates ranges of closed maps. It gives no algorithm for separating the fixed classes on their full promise.

## 5. What remains

In §2 a computable decoder on the codes exists even if there are only finitely many fixed points. Unrestricted decoding at two of those answers would contradict that finite count. In §3 a closed map landing in the complete part with the required values might give only a sequence of changing rows. There is no step identifying the rows, and §4 already prevents their general construction. Can finite exhaustion together with the application structure of a closed operator force even **two** different fixed points to lie in one total computable family of fixed points? This would decide the negative direction of [Q001](../research/questions/Q001.md).
