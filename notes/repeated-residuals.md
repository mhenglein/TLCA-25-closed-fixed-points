# What one comparison must pay for on repetition

19 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7863720355) · [Finite test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7863939152) · [Countertest](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7863995625) · [Review and replay](../reviews/repeated-residuals.md)

We test a restriction on the **one-list** proposal of [Carried activations](carried-activations.md). A single finite comparison can keep earning credit on every repetition. Can a check on its two arms prevent this?

* A finite check on the syntax nodes can cover **all** repetitions. The terms and the numbers of steps in them can still grow without bound. In the unrestricted proposal, a merger would need comparisons failing this check infinitely often, with suitable computable guard lengths.
* Making this check an admission condition gives **countably infinitely many closed fixed classes**. We give a closed injection of all closed β-classes. A more general obstruction tests the actual residuals, allows a common linear rate on the old choices and needs this rate only along an infinite subsequence. It allows an unrestricted number of steps in each comparison.
* The witness uses the same list as the proposed operator. A datum in the recursive call advances by one or more places at each opening. It can always advance by β-reduction, but advances have a lower bound in precisely the price protected by the guards. We compare two displays **on the same route**. Their finite depths can be different, and a join can work inside the data arbitrarily early.

These are ordinary proofs in finite pure λβ with no normality assumption on inputs. The numerical checks have a smaller scope. The unrestricted program accepts the expensive comparisons too. Its count is still one or two, with separation open. [TLCA 25](../research/problem.md) is **open**.

## 1. Setting

Use [the tagged fields](meeting-prefix.md#1-a-tag-with-a-known-origin) with the [serial preparation and guarded default](carried-activations.md#3-a-variant-with-measurable-costs). Put I = λu.u, Ω = (λu.u u)(λu.u u), and write ⟨s,t⟩ for λc.c s t with c fresh. Brackets in the following templates mean literal insertion.

    B[x] = λa.a D₀ (f f g a t₀ (a x) (g f g a t₀)),          F = λx.B[x],
    S = L₀ L₀ I,   L₀ = λl v a.a D₀ (v f f g a t₀ (a (l l v)) (v g f g a t₀)).

The normal generators f,g have six and four arguments. The normal tag D₀ stays unchanged. Under the free a the old wrapper a x persists once. In the tree of a finished field a front at a stage puts a new wrapper there, moving the previous one to a first child. A back appends a child with a new wrapper. Indices start at t₀ = λh.h I, with successor λh.t h I. They are normalized on the exterior of a finished field. Work in a wrapper's operand is independent of the exterior.

Each new wrapper comes from a particular raw print. Use either side, at any address, allowing the address numeral before, during or after normalization. The print and its preparation are

    B¹⁰[M I],              M →* (λv₁ … v_H.I) I … I A,
    A = λu.Ŷ,              A I ⇒² Y = Bᴺ[x].                                (1)

There are H ≥ 1 operands I before A. The code A is normal, with each application guarded by u. The default x is S. At a successful front i the program uses the literal input xᵢ of a finite comparison

    aᵢ : xᵢ →* Eᵢ[U] ←* B[xᵢ] : cᵢ,       bᵢ : xᵢ →* U.                    (2)

The letter a in a field is independent of the path name. Eᵢ is finished, U is in the indicated old wrapper, and bᵢ is the actual restriction there on cᵢ. Keep the paths from the other raw births in cᵢ too. Use the [factoring with unnormalized indices](return-across-prints.md#why-the-raw-source-is-well-defined).

These conditions suffice below for the infinite-count test. In particular the test needs no negative searches. When making claims about the unrestricted program we retain the padding, negative walk and exhaustive schedule of Carried activations. The [opposite expansions](meeting-prefix.md#2-finite-data-and-repeated-choices) give xᵢ =β S at every approval. Under unrestricted coverage each closed fixed point outside the protected class P supplies such a trial. In the restricted versions we make no such inference.

## 2. A price carried by actual residuals

Charge each individual β contraction one unit unless given permission to take it free. A free step must have the following property. No substitution on outside names and β reductions of the two components can make its redex

    (λv₁ … v_h.I) I           for any h ≥ 1.                             (3)

Equivalently one can rule out joint β equality to these two normal forms on all such instances. Treat all locally enclosing variables as available names. The exclusion is inherited by residuals. A substitution can be composed with earlier ones and reductions can be replayed after substitution. No decision of this property is needed. One can charge everything, use sound finite witnesses of freedom, or in an ordinary lower bound allow every permitted saving.

### Height

Start with nonnegative integers on syntax nodes. On contracting an application of value u with operator binder of value v and charge c, keep the old values on surviving nodes. At their roots take the maximum with the following contributions, including both rules when they meet.

* The result receives u and v+c.
* Each copy inserted at a variable receives that variable's value and v+c.

The price of a path is the greatest value **ever** present, including initial values. With no starting values specified use zero. Concatenating paths costs at most the sum of their zero-start prices. Indeed increasing every initial value by a common number increases every later value by that number. Restricting to steps in a permanent payload, restarting at zero, cannot increase the price.

### Projection

Let p and r start together with values w. On the opposing path r use **artificial zeroes** at every step, whether eligible or not. Denote its final values by r⁰(w). For the actual β residual p/r retain charges from p. Then

    price(p/r, r⁰(w)) ≤ price(p,w).                                      (4)

Use elementary residual squares, keeping each projected group of copies together and developing inside first. The same calculation can carry the additive labels of the routes separately.

Here are details including losses by erasure. For two choices of old redexes give each occurrence in their union one charge, retained by its copies. Both union developments give the same final values. This follows by the substitution calculation of the [coloured squares](terminal-forks.md#1-what-can-already-be-in-the-target) with maxima. An extra maximum at a root stays at the result root through an internal reduction. A contribution at a variable goes to the root inserted there. Substituting before a body step therefore gives the same maxima as substituting after it, including a variable at the whole body. For an operand step each surviving copy gets the same internal change. A prefix added to the entire old application leaves its operator binder untouched.

In a crossing of a charged path with a zero path, at coincidence use the charged value on the paid-first reading and zero on the other reading. Thus following any prefix of p by the zero opposite residuals dominates the corresponding endpoint on the other side. This holds pointwise by monotonicity, also for developments of copies. To bound intermediate values, take an individual step of p. Its immediate binder value does not change on a surviving redex across the opposite residuals. Steps in the body or operand leave that binder intact, and substitution around the redex can add to the whole application but not to this binder. The same holds for the remaining copies while a group is being developed. Thus the binder value of each projected step is at most the original one. The only possible new maximum is that value plus the charge, already counted at the original result. This proves (4) even for values gone by the end of the group.

### Debit

Suppose a path of price b on M I in (1) has fired the outer application. Projecting it through the prescribed preparation and decoding gives a path from Y to a reduct of the original endpoint at price at most

    b − H,                 with b ≥ H.                                  (5)

Indeed project the operator prefix before firing over the preparation. Its operator endpoint is a binder and remains one under reduction. On the prepared side the only steps until a binder are the H successive instances of (3) and I A. The first H cost one each. Each result puts its height on the next binder. The projected firing survives since the comparison so far only normalized the operator, and A,I are normal.

Just after the H steps the sole redex I A has binder value at least H. This lower bound on **every redex binder** persists. An old redex keeps its binder value, also when copied. A new redex has its binder at a result root or at a substituted operator root. Both receive the bound. Consequently truncating all values by t ↦ max(t−H,0) commutes with the updates on this suffix, including the addition at a contracted binder. Starting afresh with zero can only decrease the values. Project across the remaining decoding by (4). This proves (5) without requiring the supplied path itself to pass through the literal guard.

## 3. Two ways to finish a field

**Waves from a finished source.** From a normalized finished field use an exterior wave. Perform a full block at each existing stage and terminal, and normalize the new exterior indices. Do nothing in any payload, including newborns. For a path q of n parallel rounds from the source, project over n such waves. The residual q/waves acts **only inside wrappers**. The other side of the square continues the endpoint of q. The common endpoint includes the projected payload steps.

In one round the only possible exterior redexes are the disjoint f f and g f. Begin the wave with all of them. Those chosen cancel. Steps in old payloads commute to their unique copies since a stage passes w and v linearly, and neither the old wrapper nor its tail enters a new print. Thus the residual of the first round is only in old payloads. The remaining n−1 rounds project to at most n−1 rounds on the new finished field with these updates. Apply induction. The further bare waves commute past the first residual, so this gives the stated rectangle on the original source. A birth in wave j has no residual work in the first j rows. The proof also works for individual steps as rounds and with empty groups. The exterior steps in this prescription are themselves eligible for zero in §2. Indeed f,g are normal and different from the erasing binders in (3). After their first head step, test each remaining partial block operator with I for **every** remaining formal parameter. Even after arbitrary outside substitution the installed f f gives the indefinitely repeating stage head. Every erasing binder of (3) applied to that many copies of I would reach a binder, even if there are more operands than erased variables. A successor index step has an operator normalizing to a spine numeral.

At a newly born wrapper use the raw at the **normalized parent index** for prices. Where the route is read from the original raw, prepend the reductions in the copies of the index for transport only. They give the same additive endpoint by the [sorting argument](return-across-prints.md#why-the-raw-source-is-well-defined). At an already existing wrapper in Eᵢ retain the given restriction of cᵢ, including all its work on the index.

**Reading an already finished target.** Suppose q goes from a literal field, possibly already expanded, to a finished field. For each target wrapper the actual payload is reached from an old payload or a raw print by a path of price at most price(q,0). Here allow the parent index before normalization. No further reduction of the target is needed.

Use the [finite forest reading](finite-without-return.md#reading-a-finished-forest). Each forced weak head step may be brought to the front by a residual square. It persists once until taken, so the other residual of that step is empty. Dropping this step on the source side and retaining the residual of the given path costs no more by (4). At a stage the six-operand stop requires entire blocks, and the last suffix works separately in the arguments. At a terminal making a nonempty tail, take the four steps first, then work in the children. An already nonempty tail has a forest operator with no abstraction reduct and reduces separately. Work under the permanent wrappers restricts with no increase. This proves the reading by recursion on the finished target, leaving copied index reductions in the particular payload paths. The same argument applies from S to a finished field. First take its two head steps. I f must fire to attain the stage arity and I g must fire to give a finished terminal or a nonempty tail, as in [the guarded opening](carried-activations.md#3-a-variant-with-measurable-costs). The old S comes through once.

These two readings serve different purposes. The first constructs a common endpoint with a prescribed projection. The second preserves the depth of an existing display exactly.

## 4. What can be tested on a single comparison?

Omit the subscript i in (2). Use actual residuals and let

    e₀ = id at x,          eₖ₊₁ = b followed by (eₖ/a) restricted at U.       (6)

At the projection on E use the bare waves of §3. The restriction at U is unchanged, since the waves carry its wrapper once and do nothing inside it. Use elementary squares with a fixed ordering for developments of copies. The paths are nested if one retains their groups, allowing empty ones.

For the **other** wrappers in the completed E at repetition k record the paths given by those projections starting at each birth. For an existing wrapper include its c restriction. Let R(k) be the greatest of their prices, or zero if none. Fix eligible charges from b and c and retain them on projection. Also put

    T(k) = price(eₖ,0).

All these numbers are finite for each k. They concern only the repeated comparison, before projecting any further path. Let C bound the prices of all the other restrictions on c.

### The finite test

For values w on x let b⁺(w) mean the final values using the assigned charges. Seek

    b⁺(w) ≤ a⁰(w)|U                      pointwise,                         (7)

using artificial zeroes on a. Write J = price(b,w). Then for every k

    price(eₖ,w) ≤ J,              T(k) ≤ J,              R(k) ≤ C + J.     (8)

For the induction (4) puts the projected path at price at most J with initial values a⁰(w). Inside U use (7) and prepend b. This gives the first inequality. For all other wrappers restart at zero and include the restriction from c if applicable. The same reasoning works if just one variable initial maximum M ≥ J bounds the price of a further path from x with start w. Projection and prepending b keep that bound through any number of indicated choices.

For fixed charge assignments (7) is decidable. Each right side is the maximum of a nonempty list of original variables. Each left side is a maximum of original variables plus fixed nonnegative costs. Choose one right predecessor per node of U. Impose that it dominate every left term there, an edge from the left variable to the chosen one of weight the left cost. Feasibility for this choice means that no directed cycle has positive weight. Necessity follows by summing the inequalities. Otherwise use greatest incoming path weights, including the empty path. Deleting cycles cannot decrease the weight. For completeness pick maximizing predecessors in any solution of (7). This algorithm can always use unit charges throughout b. Using a free step instead requires a sound permission as in §2.

**Example of (7).** There can be a charged step in every repetition. Take

    D = λl.⟨(λz.I) I,l l⟩,       r = D D,       p(u) = ⟨I,u⟩.
    Z = λy u v h a.a D₀ (v f f g a t₀ (a (y y p(u) v h)) (v g f g a t₀)).
    x = Z Z r I Ω.

Use b on r, opening D D and contracting the erasing redex in the new pair to reach p(r). The first step can be free since its operand has a normal form different from I. Charge the second. On a take the four head steps and the two generator guards, giving B[Z Z p(r) I Ω]. On c use b in the old argument. Mark just the root of the literal I in p(u) inside each of the two Z copies in x with one. All other values start at zero. The two Z copies in U on a inherit the same mark from the argument Z. The newly displayed p(r) has its I marked from the operator Z. These cover every positive final value on b. Thus (7) holds with J=1. In (6) the path in the register opens the terminal D D and does the indicated erasure at every turn. The closed term keeps growing.

### Consequence for the unrestricted proposal

Use the itinerary and the [firing lemma](carried-activations.md#2-the-incoming-path) of Carried activations. Start at a suffix minimum of D there. At each approval use the prespecified projections with bare waves. Every choice is present, and each decoder reached has already fired on the incoming path. These assertions need the displayed route, its minimum and the unrestricted program's full hypotheses. No new eligibility condition is used here.

At a visit to i with incoming zero-start price z, apply (7) when available. Starting that path with w costs at most z+J. The induction of (8) allows any number of indicated choices with bound z+J. At the first other choice the price from the raw is at most z+J+C. Further choices in literal fields or at S do not increase the price, by (4) and §3, projecting first over the prescribed opening at S. At every decoder subtract H by (5). The prescribed preparation agrees in route transport by uniqueness of the additively labelled normal code. At least the decoder of the arriving approval j is used. Thus

    z′ + Hⱼ ≤ z + Jᵢ + Cᵢ.                                               (9)

Choose Hᵢ > Jᵢ + Cᵢ at each approval passing (7), computing the values on the finite submission before setting its guard. Keep all the earlier lower bounds. If all visits in a tail passed, z+Hᵢ would decrease there forever. Thus a merger requires **infinitely many visits** failing the chosen finite test. This need not mean infinitely many different submissions.

## 5. Fixed terms with an advancing datum

Here is the cost of making (7) compulsory. More generally fix a positive integer L and suppose that **every** successful front i has a comparison (2) with eligible charges such that

    Rᵢ(k) < Hᵢ for all k,              liminf Tᵢ(k)/k < L.                (10)

The paths, witnesses and subsequences can depend on i. For instance Tᵢ(k) ≤ b₀ k + cᵢ′ along any infinite subsequence suffices with L > b₀ common and no common bound on cᵢ′. By (8) the finite test with Hᵢ > Cᵢ+Jᵢ gives (10) with L=1. The assertion about (10) requires only that the data exist, with no effective test of the limits.

**Theorem.** Under (10) there is a closed injection of the entire closed β-quotient into the fixed classes of F. In particular this is an obstruction even if one could find the requisite comparison on another spelling of each intended output and print that spelling.

### The data

Use the following ordinary terms and expanded templates.

    p(r) = ⟨I,r⟩,        s(w) = λz.w (λx.z) I,
    Λ = λl w.⟨w I,l l s(w)⟩,            d = Λ Λ I.

Opening d, contracting I I and reducing s(I) to I gives p(d). Iterate in the terminal to obtain pⁿ(d). For every j,n ≥ 0,

    pʲ(d) →* W ←* pʲ⁺ⁿ(d)    implies    price of the left path ≥ n−1.     (11)

Use zero starts throughout. Drop the j rigid pairs and take n ≥ 1. On the left path project over n **bare** openings of d, with no reductions in the successive arguments or entries. The nth entry starts at sⁿ⁻¹(I) I. It must reach I, since the right side has n literal I entries and the pair heads preserve them in every reduct. Now project the entry path over

    sᵏ(I) I →* (λx₁ … xₖ.I) I … I,             k = n−1.

Indeed peel s from the outside in, replacing the first operand z by λx.z and adding the argument I to its right. Finally apply the initial I to the resulting constant, leaving k arguments. The only path to I from here uses k steps of (3) in series with each new result the next operator. Twice using (4) proves (11). This shows how a **single** fixed return can project to arbitrarily long serial charges, even though one turn itself is short.

### The calls

For any closed t set

    Y = λy r v h a.a D₀ (v f f g a t₀ (a (y y pᴸ(r) v h)) (v g f g a t₀)),
    Xₘ(t) = Y Y pᵐ(d) I (Ω t).

Y is normal. There is a literal opening Xₘ(t) →* B[Xₘ₊ᴸ(t)] by the four head steps and the two guards. The terms Xₘ(t) are all β-equal at fixed t, by d →* p(d). They are therefore fixed. Hereafter allow a terminal of index m and tag t to be any

    Y Y r I (Ω t′),             pᵐ(d) →* r,          t →* t′.             (12)

Its prescribed opening has a terminal of index m+L by literal insertion. Every step of the opening can be free in §2. The first operand Y is normal and different from I. The next operand r has a pair reduct with rigid head under its binder, hence cannot normalize to I. For the application to I, the operator has remaining binders v,h,a and body headed by a with two arguments. No reduction can give the erasing binder of (3). The last operand Ω t′ cannot normalize to I and the two generator guards have operator I.

In particular there is a direct comparison at X₀(t) with the path d →* pᴸ(d) used as b. The projections insert each previous path under the L new pairs, so eₖ in that datum reaches pᴸᵏ(d). By (11), T(k) ≥ Lk−1 with **any** eligible charges. Thus this particular comparison fails (7). The [negative walk](meeting-prefix.md#2-finite-data-and-repeated-choices) still allows it. With the prescribed openings, each early call has the same controller with a pending or advanced datum and the final Ω t. Until the field binder all head stops keep that operand, which cannot reach the normal protected code Q in P = D₀ D₀ Q. After the binder the root cannot be P. These squares and negative tests are available for every finite walk. The unrestricted program can therefore print the very terms used against the restriction.

## 6. Comparing finite displays at a common route

Fix L and t. Use displays through finished fields to (12), continuing by the prescribed old choices there. Give a display of depth l ending at index m the **offset**

    o = m − L l.

Indices are witnesses. We do not assume that syntax determines m. In particular a term with more exposed pairs can also be reached from an earlier index.

### Finishing at zero cost

Start at an **already exposed display endpoint** with l literal finished fields on the chosen path and (12) at the end. After any finite reduction from it one can continue at zero price to a display on the transported route at the **same offset**. If there are already l outer fields, they remain, and each new field on the old call raises the index by L. Moreover, from an arbitrary reduct of Xₘ(t) we obtain such a display starting with offset m.

At a finished field project over the bare exterior waves of §3. The continuation of the given endpoint is free because it consists of residuals of those exterior steps. All old wrappers survive and the chosen payload just has its own reductions. Recurse in that payload.

At a terminal mark its Y Y, and on firing it mark the unique recursive y y instantiated with the same Y, even under the pending binders. Y is closed normal. A mark is a closed unit until it fires. In counting generations ignore all similar occurrences in the other syntax, datum and tag. With no activation the term is still (12). Otherwise the other steps before activation are confined to separate arguments. Put this activation first, then project the rest across the remaining prescribed opening. The opposite residuals are free as above. On the B side all further marks are in the old wrapper. Their maximum activated generation has dropped by at least one when counted from the new mark. Indeed a step around a marked unit can only copy, pass or erase it. The other opening steps do not activate it, and a newly created recursive redex is never a residual of an old redex. This is the [generation argument](terminal-forks.md#2-finishing-without-opening-the-next-call) applied to Y Y. The exterior waves do not activate the mark either. This proves termination by induction on the initial depth and then the remaining generation bound. The squares preserve additive transport. The prescribed free steps raise the depth and index in the stated proportion.

### Reading the data

Suppose a path from one display ends at another on the transported infinite route. If the initial depth and index are l,m and the final depth is l′, then l′ ≥ l. From the initial datum r there is a path

    p^(L(l′−l))(r) →* r′                                                  (13)

to the actual final datum r′ of price at most that of the given path. The final tag argument is a reduct of the initial one.

At each existing field use the reading of §3. The chosen wrapper survives and must be the chosen one in the target. Indeed different existing wrappers remain different through every further finished comparison, and transport agrees at this choice. Its path restricts without an increase of price. A field cannot reach an application terminal.

At a terminal Y Y r I (Ω t′), a target which is again of that form requires that Y Y has not fired. Before the field binder the head stops have four, three, two or one operands with binder at the head. Only the initial stop can reach the four-operand target by internal reductions. Here use [exact weak head factorization](../formal/FrontierResearch/WeakHead.lean#L284), and the normality of Y. The datum and argument then reduce independently. The head loop of Ω can do nothing but reproduce Ω. For a finished field target take the four forced head steps and the two generator guards first as in §3. This supplies exactly pᴸ(r) in the old call. Each of these exchanges leaves the given endpoint and loses no agreement, and restriction of the residual cannot increase the price. Induct at the next chosen payload. Lifting a datum path through p adds no cost. This gives (13) even if the original path had begun work inside the call before exposing the field.

### Two paths

From a common source take paths q₀,q₁ to displays having the **same infinite route there**. Suppose the first display ends with datum r₀, supplied by a fixed finite path p^(m₀)(d) →* r₀ of price b₀, where m₀ is its terminal index. With o₀,o₁ their offsets,

    o₁ − o₀ ≤ b₀ + price(q₁,0) + 1.                                    (14)

Take the residual square. From the first display it costs at most price(q₁,0) by (4). Complete this common endpoint on the first route as above for free. The result is a finite display of some depth l′, reached from both with agreement there by the labelled square. Read (13) from each side. On the first prepend the fixed path for r₀ inside the additional pairs. The final datum is therefore reached from p^(o₀+L l′)(d) within the claimed price before the extra one, and also from p^(o₁+L l′)(d). Apply (11) when o₁ is larger. This proves (14). The proof needs no universal bound on the cost already sunk into r₀. That path is fixed once, before varying the other display.

## 7. Why the restriction leaves an injection

We prove that under (10) there is **no display of §6 from any raw print or S**. Consider otherwise the minimum h of their zero-start prices, allowing every eligible zero. Among paths attaining it choose a shortest display in number of fields. Fix the tag t throughout. It is enough here to include the raw sources with the original, normalized or partly normalized spine indices, closed under adjoining successors and reducing the indices. Each one has (1).

At S depth zero is impossible. The last argument I before the binder cannot reach Ω t′, and afterwards the root is a binder. By §3 a display must give one at S or a raw with strictly smaller depth at price at most h. This is impossible. At a raw, through all ten initial fields, taking a fresh birth would give the same contradiction. Hence we have a display from M I at price at most h. Even if it now ends at depth zero, the application to the final I must have fired. Apply (5) and the free completion of §6. This gives a display from Bᴺ[x] at price at most h−H. Neither a fresh choice nor arrival at S is possible. Thus a successful front i has supplied a path q₀ from xᵢ to a display of some offset o₀ with

    price(q₀,0) ≤ h−Hᵢ.                                                  (15)

Notice that the minimum is over **paths**, without assigning a common value to convertible terms.

### Iterating on the one proof

Drop i from the notation again. After k indicated choices keep a path qₖ from x to a display of offset o₀+Lk, of the precise form

    eₖ followed by a path of zero-start price at most h−H.                (16)

Project first eₖ over a and complete that projected field by the bare waves of §3. Project the suffix in (16) over the opposite path to this endpoint, again using (4). Finish the field with further bare waves for that suffix. This is one labelled comparison with the original display. At the common endpoint on the display side take the free completion of §6. At the outer field this may add more exterior births. For precision one can finish the projection in the following order.

1. The endpoint reached from E after both sets of waves and the residuals is already a finished outer field. If the display previously had positive depth, read the chosen old wrapper of that display at this endpoint. If it had depth zero, the path to the outer field must have opened the call, and one can read its old wrapper by the forced opening. Either way, the endpoint has a definite chosen wrapper. Inside it apply §6 to finish the remaining display. This adds only free steps.
2. At a wrapper already in the first completed field, the projected suffix restricts at price at most h−H, since the further exterior waves transport that wrapper once. A new birth in the further waves has at most this same price from its raw, with no earlier path to include. The finishing inside the chosen wrapper increases neither bound.
3. A choice other than U therefore gives a display from a raw at price at most R(k)+h−H or just h−H. Both contradict the minimum by (10). This uses actual costs at the other wrappers, even when a computation in them extends well past its own decoder.
4. At U prepend b. Its first projected part is exactly eₖ₊₁ of (6), since the waves passed U once and never worked inside it. The remaining path has the required suffix bound. Removing the first field increases the offset by L.

The infinite routes of all qₖ from x agree. In fact the route of qₖ transported along a takes the indicated choice and continues by the route of qₖ₊₁ transported along b. This is the very square used in the construction. Induction on truncation length says that the alternatives agree to every finite depth. There is no assumption that unrelated proofs at equal terms transport routes alike.

### Contradiction and distinctness

Apply (14) with the original q₀ fixed and the paths qₖ in (16). This gives

    Lk ≤ b₀ + T(k) + h−H + 1          for every k,

contrary to (10). This proves the assertion about raw prints and S.

If X₀(t) =β X₀(u), take a join and continue it along the t route to a display by §6. Read it from X₀(u) starting with the forced openings. If the chosen wrapper were ever different from the u call's old one, the reading of §3 would give a raw display of the t terminal. Thus at every one of these finitely many fields the old wrapper must agree. At the terminal the four-operand comparison of §6 gives a common reduct of t and u. Conversely equality of the inputs suffices by congruence. So

    t ↦ Y Y d I (Ω t)

is a closed definable injection on β-classes. All its outputs are fixed, including those for divergent t. The positive integer L in Y was fixed for the whole operator. There are countably many closed terms and infinitely many distinct normal forms, proving the stated exact count.

## 8. Consequences and boundary

The proof uses the one-list program itself, with no extra field recording data at every position. The datum appears only in the unopened recursive call. The [earlier two-list escape](fresh-guards.md#2-the-mandatory-cost-of-one-more-layer) read a compulsory first field at each visit. Here (14) replaces that observation. Just checking that a supplied comparison can work at many different guards, or can pay one particular charge, does not give (14).

For the unrestricted program each X₀(t) is eligible by §5, hence equal to S. In particular a raw display of it exists, using the very success printing that term. For any fixed L,t the minimum proof gives a successful front i with the following alternative, for the chosen comparison and charges.

* At some k, Rᵢ(k) ≥ Hᵢ. On an actual departure it is the chosen other wrapper that has to meet the price.
* If there is never a departure then Tᵢ(k) ≥ Lk − c for all k with a constant c. On that comparison the indicated infinite route reaches the t terminal in the sense of §6.

This allows very large costs at just one comparison. It is compatible with the direct proof of §5. It supplies no merger of P with S. Nor does a serial payment inside the data show activation of fresh program instructions at unbounded addresses. For a uniform open computation giving the firing of (1) in a bounded number of steps, (5) would bound H in every substitution instance. Our payment in (11) is instead projected over successively longer bare openings.

**Next question.** Can one allow the expensive comparisons needed to cover the advancing data, while excluding their use to transport a display of the specific protected P? A bound on all repeated work in the old slot, even with a separate constant for each trial, loses these solutions. The distinction between the route to P and the routes to (12) is essential.
