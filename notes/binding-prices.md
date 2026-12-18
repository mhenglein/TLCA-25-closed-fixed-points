# Full binary choices at a bounded price

18 December 2026 · [Question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7846417370) · [Construction](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7846511971) · [Checks](../reviews/binding-prices.md)

Use finite terms and pure β, including reduction under binders. This is an obstruction for the tagged list. The [previous test](ordered-origins.md) restricted prices everywhere, even at siblings far from the route being considered. We now read **just one bound occurrence inside the normal tag**. No comparison at other positions is required.

* If the number of closed fixed classes is finite, there is a constant m such that routes at the default S with reading ≤ m contain complete binary trees of every finite height. The splits in each tree occur at consecutive levels after a common prefix. The prefix may grow with the height.
* If a method permits a bounded number of departures on every such bounded family, the list has **countably infinitely many** fixed classes. This includes allowing arbitrary gains during the individual steps of a comparison, provided every departure spends one unit in total and gains between departures are bounded as specified below.
* If the protected P and S merge, the binary trees can even be required to consist of routes reaching literal P, **provided the count is finite**. A departure bound restricted to those routes would suffice to exclude a merger under that upper bound. In the separated case that restriction can be vacuous at S.

These are ordinary proofs. We do not establish the needed estimate on the restricted routes. The exact count for the [negative schedule](meeting-prefix.md) and the [spectrum](../research/problem.md) are **open**.

## 1. What is used about the list?

Take the syntax of [Release balance §1](release-balance.md#1-the-terms-and-the-paths). In brief, at the installed normal generators f,g and field name a write

    G(t) = g f g a t,                    H(t,x,v) = f f g a t (a x) v,
    B[x] = λa.a D (H(t₀,x,G(t₀))),       F = λx.B[x],
    S = A A I,                           A = λl v.B[l l v].

Here t₀ = λu.u I, t₁ = λu.u I I and I = λu.u. The normal tag is

    D = λr q.q J I I I (q J C₁ K I r (r r q)),

where J = λu v.u v, K = λu v.u, C₁ = λu v w.u w (v w). Use the ordinary normal-generator list rules. A front puts a new print in the old position and moves its wrapper to a new first child stage. A back expands the final G by appending a child with a new print. Every old wrapper persists once, its payload changing only by reduction there. The key hypothesis is that **all the raw prints are β-equal to S**. The fixed proofs and opposite expansions establish this for both the unrestricted negative trials and the guarded direct decoder of [Release balance §4](release-balance.md#4-a-finite-condition-that-pays-for-every-exit). We do not require approved comparisons to satisfy any price condition.

Use the following literal two-slot field, with indices normalized and bound names chosen fresh.

    C(x,y) = λa.a D (H(t₀,x,H(t₁,y,G(t₁)) G(t₀))).

One back yields C(x,y₀) with y₀ a raw print, up to any required index normalizations. Thus

    C(x,S) =β B[x],               S →² B[S],               C(S,S) =β S.       (1)

Only conversion is needed in the first and third assertions.

A route chooses a wrapper in each successive finished field, continuing into its payload. Prefix agreement is equality of the corresponding choices in an additively labelled common completion. We use [the transport for these lists](key-feedback.md#4-routes-under-a-directed-bound). At a contraction add the variable weight to the inserted root and the application and binder weights plus one to the result root. Choices transport bijectively over a specified finite β path in either direction. The same transport preserves **all pairwise lengths of common prefixes**, by uniqueness of the ancestry of each old wrapper head at the common endpoint. It is independent of the initial nonnegative weights. Two different paths with the same endpoints need not induce the same transport.

In every field read the price of the **operator r** in r r in D. This is an actual binding occurrence pair, with r bound by that D. Exterior work cannot substitute at this binder or change the occurrence. For an infinite route take p to be the lower limit of these prices, allowing infinity. Inheriting weights preserves all the readings under transport. Restriction at a selected slot just drops a finite prefix for p. Unless otherwise specified use initial weights one on all nodes.

We will need a **single** estimate on changing representatives. Fix a conversion between terms with strictly positive starting weights. For the induced route transport all readings change by at most some finite positive factor in both directions. At one forward step compare the inherited weights on the finite target with its chosen weights. Both are strictly positive and all further readings are affine with nonnegative coefficients. Compare at a common labelled completion using the chosen step. The same inequalities work for the inverse, so multiply over the conversion. This proves the estimate also for p. Nonnegative weights alone would not justify this step.

## 2. An unconditional family

Put T(y)=C(y,y) and, using literal templates with no capture,

    R = λr y h.C(r r (T(y)) h,y),
    Y₀ = S,                Yₙ₊₁ = T(Yₙ),
    Xₙ(h) = R R Yₙ h.

For any closed h,

    Xₙ(h) →³ C(Xₙ₊₁(h),Yₙ).                                               (2)

By (1) all Yₙ are β-equal to S. Hence Xₙ₊₁(h) =β Xₙ(h) and (2) proves fixedness at F. We will also use that these are literal reductions exposing the whole field on the left-hand presentation.

**Collision.** If h and h′ are inequivalent closed terms and X₀(h) =β X₀(h′), then X₀(h) =β S.

Minimize common reduct size for pairs Xₙ(h), Xₙ(h′) with n arbitrary. At an application endpoint, the last arguments are reducts of h,h′ respectively. Indeed each stop before the third head step retains that last operand, and from the third step on the root is a binder. This uses exact weak head factorization, allowing other work under binders. Consequently the minimum has a binder and the paths may start with the three steps of (2).

We track two wrappers even if the common reduct is an [unfinished field](ordered-links.md#2-actual-joins-including-unfinished-reductions). Their payloads are strict subterms. Follow the two old wrappers with marks. They stay whole with the field name free. At least one copy survives on each side even before completion, since otherwise the corresponding open reduction with the payload replaced by a free variable could erase that variable, contradicting the old position in every further finished extension. If two marks coincide, the payloads give a smaller join of Xₙ₊₁(h), Xₙ₊₁(h′). Otherwise the marked wrappers are disjoint, since their payloads are closed. Complete the field from the right, retaining both sets of marks. In a finished stage the only occurrences of a applied to a closed operand are wrapper positions. A left mark cannot move into a right mark. Its operand therefore meets a reduct of Yₙ or a raw print, giving X₀(h) =β S. The extension is used **only** in the disjoint case.

Thus either no X₀(h) is equal to S and h ↦ X₀(h) injects the entire closed quotient, or some X₀(h) is equal to S. Under finite count **all** give S. In fact the finite list would label each X₀(h) by dovetailing β-equality proofs. This is a total computable invariant on arbitrary closed h, hence constant by the [waiting argument](../research/approaches/A019.md#a-general-waiting-argument). To see the last fact directly, if two labels occurred, a program on its own index could wait for the label of its λ-term and return a term of a different label. Using the usual effective interpreter to implement this waiting term gives a contradiction. The collision result identifies the constant value by taking two different normal tags.

There is also a persistence requirement. If the count is finite, for **every** spelling of S and any finite nonempty list of closed terms one can reach a term all of whose reducts contain disjoint reducts of those terms. Take h to be their Church tuple with rigid head at the tuple binder. Every reduct of X₀(h) contains a reduct of h. Prove this by induction on endpoint size simultaneously for all n. At an application take the last operand, and at a binder follow a surviving old wrapper as above. Join the given spelling to X₀(h). Each further reduct still contains the tuple up to reduction of its entries. Literal retention of an arbitrary nonnormal h is unnecessary.

## 3. The trees

A full tree of height n after d choices is a family of 2ⁿ infinite routes indexed by all bit strings of length n. For distinct strings with common prefix of length j the routes have common prefix of length **exactly** d+j. In particular the next two choices at each split need not be given by any fixed numbering of all the slots.

Start at X₀(h). Follow the old calls in (2) n times, then take the alternative Yₙ. Inside that literal term make n binary choices using its two specified slots at each level. End on S and continue on its old route. The resulting family is a full tree of height n after n+1 choices. The routes are distinguished in a single presentation, even though the two child terms of every T are identical.

All tag interiors including the continuing S tags cost one. Indeed carry out (2) without preparatory work in R. The body of R contains the literal C and the literal T. When copied, all added weights on R or Yₙ land on their outer roots. A supply for r, y or h cannot put a weight inside D. The original S is passed as a whole. A surplus on the root of S moves to the result root of its opening and cannot change a proper interior reading. This proves the assertion by induction, even simultaneously at all the leaves.

In fact we can continue **all** leaves by any one chosen route on S with finite p. The inherited weights on that S differ from unit weights only at the root. The surplus stays at the root along every reduction, so the same p is obtained at every leaf and for all n. This observation will also handle displays to P.

If X₀(h) =β S, fix **one** conversion and transport all the families to S. The factor of §1 applies to all heights. With the original continuation it bounds every tag reading by a constant m. With the optional continuation it still bounds p by a constant independent of n. We have proved the following alternative.

> Either there is a closed injection of all closed classes into the fixed classes, or S admits these full trees for every n at one uniform bound on all tag readings.

Only the second alternative can occur at finite count. This argument does not make the corresponding binary choices available already at the root, or construct an infinite full binary subtree. Each height n uses a different prefix.

## 4. What every choice of a continuation must pay

Consider any rule that names at most one next choice at each finite prefix, with no effectiveness requirement. Call another choice a departure. A rule can use previous choices and any fixed information. It must decide on the next choice independently of the rest of the route.

On a full tree of height n at least one route has at least n departures during the n splits. Follow a child other than the named one each time. In fact for 0 ≤ j ≤ n the number with at most j departures during the splits is at most

    Σᵢ₌₀…ⱼ binom(n,i).

At each split name one of its two children if the rule did not already do so. Record the set of indices where a path takes the other child. This recovers the entire path and can only decrease the departure count.

**Consequences.** If some rule on S has bounded total departures on each family p ≤ m, with the bound allowed to depend arbitrarily on m, then no X₀(h) is equal to S. Section 2 supplies a closed injection and hence the exact count ℵ₀ by countability of syntax. It suffices to impose the condition on routes with *every* tag reading ≤ m, for each m. No entrywise comparisons of prices, and no particular prices of siblings, are used here.

Conversely, under finite count, for every such rule one constant m works for all heights in the obstruction. For example, at least half the routes in each displayed family make at least ⌈n/2⌉ departures during its n splits. This follows by the symmetry of the binomial coefficients. On their common prefix of length n+1 the rule is entirely unrestricted.

### Application to comparisons and decodings

Consider the [direct decoder](release-balance.md#4-a-finite-condition-that-pays-for-every-exit) with no initial B padding. We can discard its entrywise price hypotheses for this application. At each successful input fix a comparison x →* E[U] ←* B[x], with a designated old slot U and the path b from x to U in the right arm. Use x →* E[U] for transport. Name the designated slot. On taking it, restrict there and prepend b. On taking an alternative, use its path from a raw print and then transport along the specified decoding to a new input or S. An alternative added in a further expansion also has a raw path. At S take the old choice in its own opening and reset in the same way on any other selection.

This gives a rule on S. At a given prefix and a given selected slot use **one** path on all its continuations. To do so, expose any representative of the slot in a finished extension, and on the continuations first transport to that extension. The selected occurrence persists, so restriction there keeps all remaining prefix lengths, less the choice just used. The raw path and the decoding are now fixed for that slot. On a finite family one may simply take a common labelled completion at each step. Repeating this procedure preserves the whole tree of remaining choices. Allowing unrelated paths chosen separately for individual continuations would not give this conclusion.

For example suppose at the designated moves the reset p cannot increase on finite-p routes and on the other moves the complete reset, including decoding, decreases it by at least one. Take the initial weights at S to be positive, and fixed nonnegative weights at each of the other inputs. This yields the forbidden bound on departures. The same holds with interim gains if on every prefix of an initially bounded route the number of departures is bounded by some function of the initial budget. One concrete sufficient condition is a bound on the *total* positive increases on all prefixes as a function of that budget, when each decoding taken by itself decreases p by at least one. The other steps may have changes of either sign. Sum the changes and use nonnegativity. Finiteness of all intervening readings is needed for this last argument.

In particular under finite count such a method must allow unbounded compensation on routes of uniformly bounded initial price. When using the guarded decoder with positive starts at all inputs and the guaranteed unit cost at decoding, along at least half the members of each height-n family the total increases by depth 2n+1 are at least ⌈n/2⌉−m. Count positive changes separately **before** adding the negative changes at decoding. The intermediate readings are finite by positive reweighting and monotonicity when passing to zero weights at a raw print. The depth counts choices. There is no bound here on time needed to find the family or decode a print.

## 5. Which routes reach the protected call?

Use E(W) for the set of routes with a finite display to literal P, continued by its canonical route. Here P is the [tagged self-application](meeting-prefix.md#1-a-tag-with-a-known-origin). E is preserved by transport in either direction. Forwards use the [marked projection](terminal-forks.md#2-finishing-without-opening-the-next-call) with the additive labels alongside its histories. Backwards prepend the reduction. Each such route has eventually constant interior price since each successive D is copied from the right half with no change in the interior. Literal reachability on a route is stronger than having finite p.

If P =β S, transport the canonical route of P to S. Use this one continuation at the leaves in §3. When X₀(h) =β S this proves the full-tree conclusion **inside E(S)** at bounded p. Both transports use fixed finite conversions. Thus under a merger even a rule bounding departures only on bounded-p members of E(S) forces infinitely many fixed classes. For the operator with an unconditional upper bound of two, such a rule would exclude the merger.

If P ≠β S, there are **no** routes in E(S). Indeed every payload in every finished reading from S represents S. For this last assertion join the reading to the literal opening and read its old slots after completion. All the others are reducts of raw prints. Apply the same reasoning at each chosen spelling, keeping local names free. Thus the tag bound on all routes and its restriction to E(S) have very different implications for coverage.

**Remaining question.** Can one get the departure bound only on actual displays, in a way that does not impose a bound on the cheap trees of §3 before knowing the leaf continuations reach P? The example rules out dispensing with the display condition. Unbounded finite trees themselves do not give a display to P.
