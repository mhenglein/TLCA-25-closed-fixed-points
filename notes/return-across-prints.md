# Following one return through all the instructions

19 December 2026 · [Question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7862891563) · [Repeated visits](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7863158186) · [Cycles](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7863236961) · [Review and replay](../reviews/return-across-prints.md)

The list of [Meeting prefix](meeting-prefix.md) has one or two fixed classes. The difficulty is whether the two indicated fixed terms can be β-equal when every nondefault print needs a negative certificate. A merger gives a route to the protected term traversing infinitely many decoders by [Release balance §3](release-balance.md#3-an-interior-tag-and-the-cost-of-repeated-exits).

We follow **one and the same route**, using the actual proof at each instruction. A state consists of an approved address i and a displayed route r at its input. Give it the number D = Nᵢ + d, where Nᵢ is the padding and d is the least display depth **on r**.

* For each bound L there is a computable bound on the number of visits with D ≤ L before a state repeats. Thus every such itinerary is eventually periodic or **D tends to infinity**. The number of possible slots at one field is infinite, even at a fixed input.
* Given any one finite cycle of choices, one can decide whether its periodic route is displayed. Also one can find **all** displayed cycles staying at D ≤ L, without any prior list of choices or period bound. Both tests work before knowing whether the proposed classes differ.
* For a modified padding rule we can prescribe any computable quota qᵢ of visits at which D does not decrease. Every suffix of a displayed itinerary has to exceed some quota within a computable number of transfers from its starting D. At every counted visit the split can be forced beyond any local computable bound fixed before the padding. A large alternative must be present in the repeated comparison.

These are ordinary arguments in pure untyped λβ including all closed divergent terms. The [Lean replay](../reviews/return-across-prints.md) checks the numerical bound on repetitions. None of these tests rules out all cycles or the alternative D → ∞. [TLCA 25](../research/problem.md) is **open**.

## 1. The program and its routes

Use the [literal syntax, decoders and canonical opening](meeting-prefix.md#1-a-tag-with-a-known-origin), with m = 2 in the [negative walk](meeting-prefix.md#2-finite-data-and-repeated-choices). The following recalls what we use. Write I for identity, J = λu v.u v, C = λu v w.u w (v w), K = λu v.u. With the installed normal generators f,g put

    t₀ = λh.h I                tᵢ₊₁ = λh.tᵢ h I
    D₀ = λr q.q J I I I (q J C K I r (r r q))
    B[x] = λa.a D₀ (f f g a t₀ (a x) (g f g a t₀))
    P = D₀ D₀ Q               S = A₀ A₀ I              A₀ = λl v.B[l l v].

Here Q is the normal two-pass code in the cited definition. The operator is λx.B[x]. We write D₀ for its tag to keep D for the numerical value of a visit. In one prescribed opening P reduces to B[P], using its right D₀ for the tag and both new halves. The only redex of P is D₀ D₀. The two heads of S give B[S].

A finished field has a finite ordered tree of stages, each holding one wrapper a Y with payload Y. A front at a node of depth i puts a new front print there, moving the old wrapper into a new first child. A back appends a child holding a new back print. Old wrappers persist separately. A raw print at i uses tᵢ before any index work and has the form

    B¹⁰[M(tᵢ) I],       M(tᵢ) →* λu.Ŷ,       (λu.Ŷ) I ⇒² Y = Bᴺ[x].

The code is normal with every application guarded by u. Here ⇒ counts parallel β rounds. The back and failed front use x=S. Each successful front uses a closed input x and the supplied comparison

    a : x →* E[U] ←* B[x] : c,                 b : x →* U.                (1)

E is finished. The indicated wrapper comes from the original x on c, with restriction b. Retain this particular c. Let A ≥ 1 and B₀ ≥ 0 bound the parallel lengths of a and b. Take N ≥ i+10+M₀ and N ≥ 2B₀, where M₀ is the finite walk bound in the certificate. The later choice in §6 affects only padding. All valid finite submissions still get an address. Opposite expansions and (1) give x =β S for every approval. Every fixed point outside P supplies a successful certificate by the coverage argument cited above. So the same upper bound holds.

A display follows one chosen wrapper in each of d nested finished fields reached by reduction, stopping at literal P. Continue by its canonical old choices. Write E(X) for these **infinite routes** on X and d(r) for the minimum depth giving r on its current spelling. Keep local names free in payloads. Use [additive transport](key-feedback.md#4-routes-under-a-directed-bound) along specified paths. A common labelled completion compares choices, a forward path transports bijectively, and its inverse prepends the path. These facts hold for E(X) by [Release balance §1](release-balance.md#1-the-terms-and-the-paths). A forward path of p parallel rounds raises d(r) by at most p. Prepending never raises it.

Let h be the minimum depth over all displays from raw prints, allowing infinity. Then h ≥ 15, and P =β S iff h is finite, by [Meeting prefix §4](meeting-prefix.md#4-the-first-exit-of-an-approved-input). We will use that two displayed routes of depths at most v agreeing on v choices are equal. Indeed at a first disagreement after k ≥ v choices [the two-route inequality](release-balance.md#2-what-happens-after-a-shared-prefix) would give depth at least k+1+h−3 on the other route. This also covers v=0.

## 2. Getting back to a specified raw print

From x transport along a in (1). Read the first choice by pulling back along the **given** c from B[x]. If old, the tail at x is the one obtained by prepending b to the route inside U. Repeat at x. Otherwise take the tail at the raw print that supplied the chosen wrapper. In a literal B field use the same rule with the empty comparison. At S first take the prescribed two steps to B[S].

### Why the raw source is well defined

One can make the choice visible by extending the given field. In a finished extension, read the exterior by [factoring into front and back blocks](finite-without-return.md#reading-a-finished-forest). Delay work on an index into its copies. A newly created wrapper has a specific origin, side and index, and a restriction from the initial raw print to its actual payload. Use that restriction to pull back the residual route. We justify using the result on *different* extensions.

Start at B[x] with the same weights and take a common additively labelled finished extension of the two paths witnessing agreement. On this common tree the following sorting argument gives the same raw sources with the same tail transports.

1. At a stage the number of front blocks is the final first child coordinate of its original token, taking zero for the root. Each front translates the coordinate by one, even when the token is already below a child. By [noncrossing and old wrapper persistence](key-feedback.md#4-routes-under-a-directed-bound) the coordinate agrees on both paths. If positive, take the first six head steps first on both. This preserves the labelled endpoint by substitution. Continue until the counts are exhausted. If zero, the wrapper and tail reduce independently.
2. A tail application with a stage on the left persists as an application. At a terminal facing a nonempty tail take the four back steps first on both sides. A terminal facing a terminal has made no complete block. These are the [tail stops](ordered-links.md#2-actual-joins-including-unfinished-reductions), with the extra local a argument here. Recurse in the smaller child and tail pieces. At each exposed stage apply step 1 with its current token. This works also for stages with children already present.
3. Thus the block order can be made the same, up to independent steps. Keep indices literally unnormalized at each forced block by the same head factorization. Normalizations then occur in their individual copies. In particular the raw print of a token is determined by its **birth**, which can be much earlier than its final depth. Exterior steps on old wrappers carry their entire payloads without adding a weight inside. At a given token the two restrictions from its identical source have the same additive endpoint. Resetting weights there preserves equality of the transports by the [reset argument](key-feedback.md#4-routes-under-a-directed-bound). Taking the common extension did not change either pulled back tail.

This is also a way to read a finite choice effectively. One may search for the finite labelled completions and factorizations with the indicated properties. The argument starts the two paths at B[x] using the same c when (1) is involved. Equality of the final terms without the labels does not fix an origin.

### Two projection details

We need the estimates on the given route, including when there are other, shorter displays. We give details about the uses of labels.

* In [Nested cuts §§3–4](nested-cuts.md#4-all-earlier-operands-at-once), normalizing disjoint normalizing pieces in a context raises the displayed depth by at most three. Carry the additive weights as well as the boxes. Give the boxes no weight and use the contraction on erasing them. The crossing and internal squares preserve these weights by the same prefix and substitution rules. The normal forms on the prescribed side have unique inherited weights by labelled confluence. At the selected terminal take its internal normalization first. Until it is blocked, open the marked D₀ D₀, including under the waiting binder. At the first blocked generation j ≤ 3 replace the marked application by a fresh variable with its root weight, retaining its interior in reserve. Complete with the j prescribed openings to Bʲ[z Q] by a labelled join and restore D₀ D₀. The early openings commute with the traversal because the marked call is closed and the traversal retains the recursive argument intact. Thus the extra choices follow the canonical continuation. This is [the terminal argument](nested-cuts.md#3-the-terminal-in-a-normalization) with the restoration convention of [Meeting prefix §3](meeting-prefix.md#forcing-two-openings). In particular transporting through the fixed decoding of M(t) I costs at most **five**, including the two final rounds.
* Given an actual path from a spelling W to a finished field, expose its [early payloads](nested-cuts.md#4-all-earlier-operands-at-once). If the chosen wrapper is already in the field, [zero-loss descent](meeting-prefix.md#2-finite-data-and-repeated-choices) gives a display one shorter on its early payload with the actual residual agreement. If it is absent, a positive display of depth e gives a display from the chosen raw print of depth at most **e+2**. Indeed normalize the exterior with the early payloads retained and their wrappers marked. This costs at most three. The selected wrapper cannot have an old mark, by agreement after projecting to the prescribed field. Expose the fresh wrapper by exterior blocks, spending one choice. Those same blocks can be replayed after doing the prescribed work on old payloads, since none of this work enters the fresh print. Restriction and the sorting argument above give the required tail from that raw print. If the field was reached by a labelled square, use the other side of that square to read the origin in its literal B field.

## 3. One transfer

At an approval i use (1) repeatedly until the first choice other than the indicated one. Write k for the number of preceding indicated choices. At a raw print follow the route in the ten literal fields. If it takes all ten old choices, use the fixed decoding, then follow it in Bᴺ[x]. A fresh selection in any literal field starts a new raw print. Reaching a default S means using its own opening, including further old choices as necessary. Stop on reaching the input of a successful front after **all** its N literal choices. Keep the address even when two approvals use identical terms.

**Transition estimate.** Start from (i,r) with d=d(r), N=Nᵢ and D=N+d. The rule reaches another such state (j,r′). With D′ = Nⱼ + d(r′),

    k+1 ≤ 2(d+B₀),               D′ + 5 ≤ d + (A−1)(k+1).              (2)

Indeed [Meeting prefix §4](meeting-prefix.md#4-the-first-exit-of-an-approved-input) gives k < 2(d+B₀) and excludes agreement forever. A projection through a takes a displayed route to a binder, so a choice is made even if the depth before projection was zero. It leaves depth at most d+A−1. At an indicated choice pull back by b. At the last choice pull back by the restriction from the raw print, using §2. Thus the first raw arrival costs at most d+(A−1)(k+1). This works also for k ≥ d.

Every literal choice reduces the remaining display depth by at least one, using the reading of a finished field and prepending the path from the original payload or the fresh print. An old or fresh choice from S does too. A display from S must take its two heads first, since the argument I cannot become Q before the field appears. These exchanges preserve the transport. A decoding can add five but only after ten literal choices. Thus an abandoned countdown leading to a new raw print strictly decreases the depth, even if abandoned after decoding. The same applies to any completed default followed until departure. An infinite sequence of old S choices is impossible. This proves termination, and the final ten choices, decoding and Nⱼ choices give (2). In particular a display starting on **any raw print** of depth e reaches an approval with

    D′ + 5 ≤ e.                                                        (3)

The elementary decisions about a route depend only on its finite truncations through the choices made. Each selected wrapper carries exactly one tail by §2. Therefore these are deterministic transitions on states, including when a route has several displays. On a finite display one can compute the choices by common labelled completions with canonical extensions. There is an infinite itinerary iff there is a merger. For the reverse direction every display starting at an approval gives a display from its raw print by prepending the decoding and all the literal choices.

### Following a finite sequence of presentations

Here is the precise finite branching used below. At the current structural term Y keep an actual path q from Y to a payload Z at which we have arrived in a prescribed presentation. Initially Y=Z=xᵢ. Use the next field Y →* T from (1), a literal B or the opening of S. At a waiting M(t) I, include its entire decoding to Bᴺ[x] in this exposure. There is a field because N ≥ 10. Complete q and this exposure additively to **one finished field** W, giving Z →* W and T →* W. Fix effective choices throughout, for example by search for the first finite witnesses.

Keep **all** wrappers present in W, including any added by completion. For each one the specified right side followed through T →* W supplies the next structural source Y′ and an actual path q′ to its payload. For instance, using (1) it gives xᵢ via b or a raw print via its restriction. At a literal old choice use the remaining literal body, moving to x or S when its countdown ends. At a decoder the first literal choice is included in this prescription. All transports commute with these restrictions by construction.

If we also start with an early spelling reducing to Z and a positive display there, factor the path from this spelling via Z to W as in §2. At a present choice pass to the early payload and its path to the chosen payload of W. The display loses one choice and nothing more. At an absent choice use the fresh case in §2 once and pass directly to the raw source on the itinerary. This calculation allows arbitrarily much work in q. It never asks that a prescribed root path be shortest.

## 4. Counting bounded visits

Call a visit **low** if none of the next d transfers has smaller D. This uses d of the current route. At d=0 there is no condition.

**Finite test tree.** At address i and depth d there are only finitely many states of that depth that could be low. A computable bound is the number of leaves after d successive field choices in the finite branching prescription of §3, starting at xᵢ and using only present choices.

Indeed take a depth-d display on the given route. If its first absent choice is the ℓ-th, 1 ≤ ℓ ≤ d, successively use the early descent through the preceding ℓ−1 present choices. The remaining display has depth d−ℓ+1. The fresh case of §2 now gives a display at the chosen raw of depth at most d−ℓ+3. The next approved input then has

    D′ ≤ d−ℓ−2 < D

by (3). It is reached within ℓ transfers from the start. Each previous transfer used at least one of the ℓ−1 earlier choices, and this new one is the first approval reached after the fresh choice. Hence a low visit follows the finite tree all the way. Each leaf fixes a route prefix of length d on xᵢ. By §1 it accounts for at most one route of depth d. In particular it is enough to count leaves. No decision about the existence of an infinite itinerary at a leaf is needed.

Sum the tree sizes at their last level for Nᵢ+d ≤ L over approvals i and nonnegative d, obtaining H(L). Only addresses i ≤ L are needed. Write V=L(L+1)/2. From any visit with D ≤ L we get a low visit with D ≤ L within V further transfers. While the visit is not low take a smaller one within d ≤ D transfers. This strictly decreases a natural number, giving the stated total delay.

Consequently **any interval of different states** has at most

    (V+1) H(L) + V                                                      (4)

visits with D ≤ L. Each low state inside it can account for at most V+1 visits. The final V positions allow for low visits beyond the interval. The argument applies to arbitrarily late intervals and to the entire itinerary if no state repeats. Since the transition is deterministic, a repeated state starts a periodic suffix. Otherwise (4) for every L gives D → ∞. This controls the **number** of bounded visits. It gives no bound on the last time of such a visit.

### Finding all cycles below a bound

In fact one can list the low states up to L exactly. At each leaf test the last early spelling for reduction to P by [the root test](meeting-prefix.md#1-a-tag-with-a-known-origin). Such a spelling reduces to the payload of a finished field and represents a fixed term. A hit gives a route displayed at the prescribed depth by prepending the early choices. If a route with this prefix is displayed at this depth, it gives a hit by successive zero-loss descents. All hits lifted at the same leaf give the same route by §1.

On a route given by a finite display we can find its minimum depth. Use its own choices through the exhibited depth, taking early cuts and testing at every level, including zero. Each hit lifts to a display on a candidate route. Check agreement with the given route through the original exhibited depth. The first agreeing hit gives the minimum, by the same descent and uniqueness argument. One can now check the depth at a leaf and simulate the next d transfers to test lowness.

A displayed cycle staying at D ≤ L must have a low visit at its minimum. Its least period is bounded by (4), by considering one period of distinct states. Simulate that far from each listed low state and test for return, discarding any proposed cycle leaving the bound. This gives exactly the cycles in question.

There is also a test with a bound on the **total number of field choices in one period**, in place of the bound on D. At any visit with no later smaller D, every future choice is present in the cumulative prescription from there. For a first miss at ℓ > d, extend the original display canonically to depth ℓ before applying the argument above. A fresh print would have display depth at most three, contrary to h ≥ 15. The cases ℓ ≤ d were already excluded.

Start a cycle at a visit of minimum D. For a proposed length p in field choices, each of its active addresses has Nᵢ ≤ p. Indeed each arrival takes all Nᵢ choices through its decoded body. This gives a finite list of starting addresses. Enumerate the finite prescription trees through p choices there, keeping only strings that close at the same address just after completing an arrival. Every actual trajectory around a displayed cycle at a minimum is included. Each string produces a finite cycle tested by §5. Thus all displayed cycles up to that length can be found even when no bound on their display depths is given.

The distinction between the two roles of finiteness matters. A display can at first choose any one of arbitrarily late back positions. The finite tree need only cover low visits. The replacement of an absent choice by a later state of strictly smaller D is what permits the count for all visits.

## 5. Deciding a specified cycle

Use finite sections of the following form on spellings of fixed classes, allowing enclosing names free with the equality holding openly. From X expose a specified chain of ℓ finished choices ending at Z, and supply a second path from Y to the same Z. Thus

    u : X →* T[Z],                 v : Y →* Z.                           (5)

The map from routes at Y to routes at X transports along v, adds the indicated prefix in T and pulls back along u. A section with ℓ=0 just transports along a join. The elementary choices in §3 give sections of this form, by exposing the chosen wrapper and using the actual path from its structural source. They compose. Join v and the next exposure at Y by a labelled completion with the next chain retained. Extend u in Z by the arm starting there. Extend the last right path by the restriction within the final payload on the other arm. This gives exactly the composed map by transport, with lengths added. Use fresh local names throughout.

Close a finite string at its starting spelling, including any closing transport explicitly. Let ℓ ≥ 1 be the total number of choices. The composed map L has a unique fixed route α on X. Indeed it adds ℓ to common prefix lengths, and iterating the prescription gives all finite truncations of α. For a specified itinerary cycle the fixed route follows all its choices on repetition. This uses each specified section on the entire cylinder of its choice, without imposing any other test on its tail. We decide whether α belongs to E(X).

### A depth bound

Let ρ be α transported along v to Z. As in [Meeting prefix §2](meeting-prefix.md#2-finite-data-and-repeated-choices), join v and u and finish through the ℓ designated choices, giving the conjugate prescription

    u₁ : Z →* T₁[Z₁],                v₁ : Z →* Z₁.

Here v₁ is the restriction from the indicated Z on the u side. Its prefix map L₁ fixes ρ. Repeat once by composition to expose 2ℓ choices on Z with a right path also from Z. On this **left** exposure start with distinct preorder numbers and take the ordered histories of [Meeting prefix §3](meeting-prefix.md#3-proof-of-the-prefix-bound). Let K₀ ≥ 1 bound the sizes of the contracted binder words. For r(V) the maximum number of right application edges on a syntax path put

    M = ℓ max { r(V) | Z →≤2K₀ V }                                      (6)

using individual contractions. This is a computable finite maximum.

Suppose ρ has a display of minimum depth d on that route. Project the 2ℓ exposure over this display, keeping the ordered words and separately the additive transport. Two successive marked activations at D₀ D₀ are forced. Otherwise [the one-opening argument](meeting-prefix.md#forcing-two-openings) gives a display of depth e ≤ d+1 in the completion on the same route. The 2ℓ prescribed wrappers are retained. If e < 2ℓ, literal P would be at an already exposed field binder. Otherwise restrict there and prepend the right path to get a display back on ρ of depth e−2ℓ < d.

Thus both terminal binder words are bounded by K₀. The second activation contains the original right binder word. The [old operand argument](splitting-heads.md#getting-an-old-operand-edge) gives a V of (6) through which the same display passes with the last right edge of D₀ D₀ intact. This uses the ordered words on the supplied path, without minimality among other routes. Compare v followed by that display with u followed by the very same display at Z. Their routes agree forever. Open P another ℓ+1 times on the shorter side and once on the longer. Complete with additive labels. Use the outer binder of the rigid tag after d+ℓ choices as in [the one-step shift](meeting-prefix.md#an-old-edge-and-a-common-tag).

Give unit width to the d+ℓ selected wrapper edges, zero elsewhere. On each reverse opening the tag or the recursive right half goes to the preceding right half. The preceding old wrapper unit, if present, returns to its operand edge. Hence at the two depth-d displays the last intact edge carries ℓ and zero respectively. The paths above that edge in V have the same intervals, translated by ℓ, since the other ℓ units on the long arm are outside Z. Any interval longer than ℓ would cross its translate by the [noncrossing rule](gate-intervals.md#1-noncrossing-without-a-normal-form). The sum of widths above the edge is d. This proves d ≤ ℓ r(V) ≤ M.

### The terminating test

Follow the repeated choices on Z through M early descents, using the actual repeated squares of (5) and retaining the route at each early cut. Test for reduction to P at the **last** early spelling. This terminates by the [root test](meeting-prefix.md#1-a-tag-with-a-known-origin) since each selected payload is a spelling of a fixed term. If ρ is displayed, extend its minimum display canonically to M. Zero-loss descent gives a hit there, including M=0.

On a hit, lift the path at the last spelling back through the prescribed early choices. This gives a route s on Z displayed at depth M and agreeing with ρ that far. If ρ is displayed, it must be s by (6) and §1. Conversely s is ρ exactly if s = L₁s. The latter route is displayed at depth at most

    M + ℓ + parallel length of v₁.

Indeed project through v₁, prepend the ℓ choices and pull back through u₁. Test agreement through this displayed bound. This is a finite labelled comparison and suffices by §1. A hit on a different route need not constitute success.

Thus the test decides each proposed cycle. One can also detect an actual repeated state given two finite displays by comparing their prefixes through the greater exhibited depth. No computable bound on the period of a possible witness is asserted.

## 6. Forcing repeated large alternatives

Call a transfer a rise if D′ ≥ D, including equality. A rise transfers to a specific raw print by an actual first split after k indicated choices. At **any** additively labelled completion of the specified repeated squares for those k+1 fields, on the indicated chain, there must be a different wrapper already present at the last field with an early payload W reducing to its prescribed value Z. Start with empty histories on this particular W →* Z, as in [Terminal forks §1](terminal-forks.md#1-what-can-already-be-in-the-target). If s is the number of sites of Z with nonempty bracket history there, then

    |Z| ≥ s ≥ N + 1 + min(d,k+1) ≥ 1 + (N+k+1)/2.                       (7)

Here is the check. Extend the original display to depth max(d,k+1) on the same route if necessary. Use the zero-loss steps on the first k choices. At the last field an absent selection would give a display from the required raw print of depth at most max(0,d−k−1)+3, by §2. Then (3) contradicts D′ ≥ N+d. At a present selection the prescribed one is excluded by disagreement. We have the actual early path W →* Z with

    d(W on this route) ≤ max(0,d−k−1),       d(Z on its transport) ≥ D′+5.

The second inequality uses the path from the specific raw print, its transported tail from §2 and (3).

The [endpoint estimate](terminal-forks.md#4-charging-different-tags) gives an increase of at most s+4 on this route. For clarity, carry additive weights in both residual rectangles of that argument along with the coloured brackets. Both satisfy the same substitution squares. In finishing the selected terminal the prescribed side starts each opening at B[P] with its old wrapper. Restrict to that wrapper and repeat on the remaining activation generations. Thus the d(W on this route) original choices and all extra ones up to the final P agree at the labelled completion. The canonical continuation there gives agreement at every further truncation. The count of distinct contributing sites in the endpoint estimate applies to precisely that display. Combining the inequalities proves the first lower bound on s. For the second use k+1 ≤ 2(d+B₀) and N ≥ 2B₀. In particular this does not assume k < d at high addresses.

### Choosing the padding

Use any total computable local bound fᵢ ≥ 0 on the address and its finite trial data, before setting its padding. Choose positive integer quotas qᵢ by any total computable rule, now allowed to see **also** Nᵢ. Write cᵢ = 2Aᵢ on success, and take cᵢ = 2 on failure. Set

    R₀ = 1,              Rᵢ₊₁ = Rᵢ cᵢ^qᵢ.

In increasing order make Nᵢ strictly increasing, subject to §1 and

    Nᵢ ≥ (i+2) Rᵢ,               Nᵢ > (Aᵢ−1)(fᵢ+1) on success.           (8)

The data at i involve only verification of finite traces. The decoder may compute earlier entries up to i, with no need to run itself to validate a claimed reduction. This is the same numerical program recursion as [the original installation](nested-cuts.md#5-a-computable-test-for-the-threshold). The total rules for f and q must work on finite data without requiring a decision about this installation's β behavior. One may set qᵢ = 2^Nᵢ for example. The back can use ordinary default padding. The negative rule, coverage and all estimates above still apply.

Every rise has k > fᵢ by (2) and (8). Also, for **every** transfer,

    D′ + 1 < cᵢ (D+1)                                                    (9)

since k+1 ≤ 2D. This estimate depends on the price at the departing instruction only.

### A finite horizon in every suffix

Start anywhere at value D. Choose m with Nₘ > (D+1) Rₘ, for example m=D. Within the first

    (D+1) Rₘ

transfers, some single address i < m must be used for **more than qᵢ rises**.

Indeed, until a quota is exceeded, let rᵢ count the remaining possible rises below m, initially qᵢ. At current value E use the natural number

    (E+1) ∏_{i<m} cᵢ^rᵢ.

It starts below Nₘ. While it has not increased the current address is below m, since E is at least the padding there. A strict decrease of E decreases this product. A rise within quota removes a factor cᵢ, so (9) gives strict decrease again. A positive integer cannot decrease that many times. See [the Lean check](../reviews/return-across-prints.md#numerical-replay).

This is stronger than saying some address recurs. Either some address supplies infinitely many rises or infinitely many different addresses exceed their respective quotas. Otherwise start after the last rise at any of the finitely many exceptional addresses. The suffix assertion is impossible. It applies to the same displayed route, throughout, with no new optimization over routes.

## 7. What remains

With one [unfiltered seed](meeting-prefix.md#5-a-late-split-with-just-one-unfiltered-seed) an itinerary can reach the seed's canonical route and stay there. The next transfer need not exist. This is where that example loses the repetition argument. Conversely, [the growing alternatives with a second code](instruction-order.md#6-one-comparison-giving-large-alternatives-without-an-unfiltered-seed) show why (7) alone would be insufficient. Their tag counts can grow even though the code is different and they do not supply the required display.

For the fully filtered program there are two possibilities for each itinerary witnessing a merger. A periodic witness can be checked one cycle at a time by §5 or with a bound as in §4. In the absence of a periodic witness D must escape every finite interval. With the strengthened padding (8) the same itinerary must also keep exceeding the prescribed quotas of rises, each satisfying (7). Neither a bound on the cycles nor an exclusion of this escape follows. A next question is whether a **single fixed instruction** can supply unboundedly many of the charged rises on a nonperiodic itinerary without producing a displayed cycle. The quota argument allows the instruction to vary.
