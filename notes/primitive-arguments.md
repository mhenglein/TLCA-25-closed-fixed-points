# A closed injection or a live universal argument

18 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7826676658) · [Self-test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7827412829) · [Arbitrary labels](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7827432819) · [Periodic classes](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7827624247) · [Open observation](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7827751835) · [Review and checks](../reviews/primitive-arguments.md)

Suppose F has two closed fixed classes. Look at **one** of them. If it has a normal form, or even if one can find a single closed zero that never occurs live up to reduction there, one explicit closed λ-term embeds **all** closed β-classes into the fixed points of F. The test can be made in the class of any periodic point. For certain operators one can already test **F z itself**, with z free.

The result is a dichotomy with no finite-count assumption. It gives one open expression, one threshold and a bounded cost of installing live copies of a universal program in all the late powers specified below. It applies even to observers that agree on every closed input. Nothing here identifies that agreement with β-conversion at a free letter.

## 1. Statement

Use pure β on finite untyped terms. Letters chosen as free are fresh and protected from capture, also under binders. A zero has no abstraction reduct. An expression needs a free name if no reduct omits it. By confluence this is a property of the β-class. A position is live if replacing that occurrence alone by a fresh name makes the name needed. For a group replace all its positions at once by that name. Live does not mean reached in a head computation.

A closed observer H is eligible if H(Fʲ z) needs z for every j≥0. Contexts with repeated holes are allowed by abstraction. If H varies on every closed power image, it is eligible. If F has two closed fixed classes the identity is eligible. More generally assume just that all Fʲ z need z. If some power loses z there is a single fixed class by the ordinary fixed point theorem and constancy of that power.

Use the following inputs X.

* A closed representative in D₁, the intersection of the images of all powers on closed classes.
* A free variable.
* A closed zero.

A live occurrence of a closed zero U **up to reduction** means a live position filled by an actual reduct of U. We look in some reduct of the term under test. Section 2 explains persistence. There is one fixed closed zero V from which, after **any** reduction, one can reach any prescribed closed term literally in a live slot.

For each written closed F one can compute a closed term L with the following alternative.

1. L induces an injection of all closed β-classes into the closed fixed classes of F.
2. A finite success certificate gives p≥1, a closed zero a and an expression B(z,v) such that

       B(z,a) = Fᵖ z                 with z free,
       H B(X,v) needs v              for every eligible H and input X above.

   Every reduct of a reaches a live literal V. There is a nonnegative integer b, independent even of H and X, such that in at most b parallel rounds from H(Fⁿ X) one can get at least ⌊n/p⌋ disjoint individually live **literal** V slots. Here n≥p. Every subsequent reduct keeps that many disjoint live slots up to reduction. Multiple slots can be advanced independently. The expression B and the cost bound are obtainable by positive search after the certificate.

Under finite fixed count the second conclusion is compulsory. The cases are implications from failure and success of a search. There is no decision procedure asserted for failure, and we do not say the existence of such a B precludes an injection by another method.

For a closed X the result is on H(Fᵖ X), with X as specified. In particular one can test H Y itself if for each n there is an X in D₁ with Fⁿ X=Y. Every periodic Y qualifies. Use a predecessor on its cycle. We do **not** assume D₁ itself is closed under taking predecessors within D₁.

There are two further conclusions.

* If E(z)=F z has no weak head normal form, or if no reduct of E has a **live** z as the immediate operator of an application, then success forces a live V up to reduction already in E. The same holds in every reduct cone of every spelling of E. Thus a missing live descendant of any one closed zero there suffices for the injection.
* On success there is a single open expression C(z,w) equal to Fᵖ z for each closed w, still with z free. H C(X,w) needs w for all the same H,X. Even after arbitrary reduction one may fill the surviving w positions **separately** by arbitrary closed terms and get the original class. This includes nonnormalizing labels.

The older [one-power argument](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/7eb71ed61b0afbcdc5c53d0781356755fc48c89d/notes/one-power.md#1-what-every-late-iterate-at-a-zero-would-have-to-contain) prescribes finitely many rigid markers before the threshold. [A137](finite-sections.md) proves independence for varying observations on doubly deep inputs under finite count. See also [bounded erasure](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/7eb71ed61b0afbcdc5c53d0781356755fc48c89d/notes/erasing-observations.md#3-one-finite-image-suffices-for-the-a137-obstruction) and [one live group per block](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/7eb71ed61b0afbcdc5c53d0781356755fc48c89d/notes/replication-rate.md#2-one-group-per-block-at-a-uniform-price). The new points include the actual closed injection on failure, one universal program on success, an open law uniform in the input and the observer, and the single-application test. No bound on finite erasure depths is assumed.

## 2. Zero projection and two streams

Tag a finite set of disjoint closed zero occurrences. Through any reduction, carry each whole occurrence, advancing it on internal steps and copying or erasing it on exterior steps. A contraction using it as the operator binder is impossible. On replacing the marks by private letters, every external step replays and internal steps disappear. Conversely an open reduction can always be followed with the actual fillings, which need not be identical at different copies. Distinguish occurrences by free letters before the replay. Identifying letters changes no redex. These arguments work under binders. For a formal version of projection see [Fill](../formal/FrontierResearch/OpenLabels/Fill.lean).

A live group of these zeros must leave a live group in every reduct by composition of paths. There is an individually live member. Indeed give each current member a private letter. If each is separately erasable with the others filled, project each erasure over the other zeros. Join the finite family of paths by confluence. Every name disappears, impossible. The same argument works directly with groups of free names. A live position filled by a closed subterm in a live closed zero is live in the whole term. To erase its private name would require erasing the outer zero or erasing that name inside it. For this assertion the zero with the test position replaced by a fresh name is still a zero, by specialization. Thus one may transfer a live closed zero to any β-equivalent spelling by a join and then continue in that spelling. We use no claim of persistence for an arbitrary subterm which can supply a binder.

Write I=λx.x, δ=λx.x x, Ω=δ δ. For a computable sequence Pᵢ of **written** closed terms use a stream with the following chosen steps, where the bar denotes a Church numeral.

    Sᵢ = D D d ī       →*       Ω Pᵢ Sᵢ₊₁.                               (1)

Here d is normal closed data and D is a normal closed abstraction on l,d,n in that order. Its body emits the indicated node and calls l l d (succ n). Guard each application M N of the body recursively as n I I M′ N′. The guard has variable head until the numeral is supplied, and ī I I reduces to I. Restore the written body first, including under binders. Compute the code of Pᵢ on data and numeral, normalize the successor, and decode the code by **forward** reduction. Use ordinary representation of total computable numerical operations and e.g. [the forward compiler](../formal/FrontierResearch/Generator.lean#L52) on the resulting combinator tree. In particular there is no need to normalize Pᵢ. For a specialized stream the program can ignore d. These steps are available at every n including zero.

All Sᵢ are zeros by confluence with (1). All protected slots there are live since Ω has only its self-step and cannot act on an argument. The following stages are cofinal. Advance one new node by (1) and take a complete development of each older payload. This extends one full development of the whole term. The only redex of the unfinished suffix at stage start is D D. Old Ω steps are harmless. For the cofinality assertion, write Δ for complete development. If U ⇒ W in one parallel round, W ⇒ ΔU, hence ΔU ⇒ ΔW by another use of the [triangle](../formal/FrontierResearch/FastestPoint/Development.lean#L43). By induction every i-round endpoint from U reaches ΔⁱU, which in turn reaches the i-th stage by monotonicity. Thus **from any reduct** of the stream one can reach later stages, including newly emitted literal slots.

Fix V to be S₀ for an enumeration in which every closed term occurs infinitely often. One may take any fixed closed normal d. This V does not depend on F. For the other stream a we use the same format with data d coding the **literal normal half D itself**. The decoding test is specified in §4. This avoids any need to read the syntax of a run-time argument. A program written before D need only know how, on an integer d, to form the code of

    (term numbered d) (term numbered d) d̄ 0̄,

using a default on invalid codes. Once D is written, supply its code as the third term in this display. The code of this starting term used by the test is then exact.

## 3. The driver and its marked paths

Choose closed normal Q with Q I →* F. For example abstract a fresh guard h over F with each application M N written h M′ N′. Use the zero-delay case of [the driver](zero-origins.md#2-a-label-surviving-every-pending-stage), this time with the raw tag a t.

    P = λs v h.h Q I (h s s v h)
    R(T) = I P P T I,                 G(y) = I Q I y
    L = λt.R(a t).

In particular R(T) →* G(R(T)) →* F(R(T)) **literally**, including with free variables in T. Before the step releasing G, the possible pending stages are

    I P P T I
    P P T I
    (λv h.h Q I (h P P v h)) T I
    (λh.h Q I (h P P T h)) I.                                           (2)

Keep the application as a whole marked at generation 0. At the fourth step mark just the displayed restart inside G at the next generation. A given arm of a path has disjoint pending applications. An internal step advances the indicated spine or acts within T, since Q and all the other code within the pending expression are normal away from that spine. For T=a t it advances either a or t, never applying the first to the second since a is a zero. Thus each remaining mark contains an actual T=a′ t′ with a→*a′, t→*t′. Exterior steps carry the pending applications as wholes until release. No assumption on F **after** release has been made. Marked drivers on the two original paths are closed. In uses with free parameters those parameters are never captured.

**Cut.** Take p at least the largest generation ever reached along a finite path, including lost marks. Replace the still marked expressions of generation i by F^(p−i) x, where x is fresh. The result equals Fᵖ x openly for a path starting from R(T). An internal step except release is ignored. A release respects the equation G(y)=F y at the next generation. Exterior steps replay by substitution. The argument works with a context and with different names for different initial drivers. In particular if all descendants of certain initial drivers disappear, the cut on these drivers yields a representative without any of their names.

**Contacts.** If two pending positions of opposite arms coincide, their phases and literal tags coincide. A proper containment of one pending inside another is possible only inside the other's tag. To see both assertions, compare left spines. The heads in the four rows have respectively one, three, two and one leading lambdas. The last is different from I. For a given head the number of arguments is fixed, so no shorter prefix works. In a head body or off the spine the only redexes are inside the tag. In the last row a larger application embracing the tag inside the binder is headed by h, and the whole enclosing abstraction is not a pending application. A pending cannot be *equal* to the whole tag a′ t′ because its immediate operator has an abstraction reduct, whereas a′ is a zero. Thus proper nesting is within either the operator a′ or the payload t′. We allow both before testing a certificate.

## 4. A positive search with a negative consequence

For the second stream of §2, compute the following predicate on finite data using the proposed starting syntax for a. Search over **all** closed written t,u and any two finite one-step β-reduction paths

    R(a t) →* Y ←* R(a u).

Carry the pending marks of §3 separately. At Y test whether the **operator positions** of the remaining marked tags a′ t′ on the left are disjoint from all those on the right. Disjoint means incomparable, excluding equality. Include dead positions. No comparison of t,u for inequivalence and no liveness test occurs here. Empty sets are allowed. All tracking and shape checks can be implemented on finite syntax, rejecting malformed paths or a step not of the specified types. For the actual a the rules always apply.

At slot i run just i steps of this search from its beginning. The input to every run is the **same finite syntax** a from §2, with the guarded program still written out. It is never an approximation in which uncomputed slots have been set to I. The checker verifies individual β-steps on the proposed written paths, even if a path goes inside that very program. Once verified, a finite pair of paths stays valid. No emitted slot or premise of a certificate is ever revised. Output Pᵢ=I until success and Pᵢ=V at and after success. This is a total operation on the input codes. The computation of this bounded arithmetic predicate does not require reducing a to find its own code. The λ-program simulating it may take arbitrarily many steps. Only the **simulated** budget is i. Take d and a as in §2.

**If the search never succeeds, L is the promised injection.** Every reduct of the standalone a then reaches a stage

    Ω I (Ω I (… Sⱼ …))

with only I payloads. There is no pending occurrence from (2) carrying any closed zero operator anywhere within this stage. Inside D, the data and the numeral all syntax is normal. The pending suffix Sⱼ has no proper closed zero, since D D and D D d have abstraction reducts. A marked pending would have a proper closed zero. The remaining possible roots Ω, Ω I and Ω I followed by a tail have head δ with one lambda and body x x. This matches neither of the one-lambda heads of (2).

Suppose there were a join for inequivalent t,u. Equality of opposite pending positions would give the same literal payload by §3, impossible. In every case of a pending nested within the opposite **operator** a′, reduce this a′ to a stage just described. These cleanup regions are disjoint. In fact a proper chain of three pendings would repeat an arm, impossible. The enclosing pending stays in place and still has one operator. On the other arm, inside the region, releases renew marks only inside it. They cannot escape since all chosen steps are internal to the region. At the end none can remain, by the stage test. No exterior opposite occurrence has changed. Nesting in a payload already gives disjoint operators. Thus the extended paths would be a successful certificate. This contradiction proves reflection of β, and preservation follows from congruence. In the following sections we use only the success case.

## 5. Two edits, with possibly different payloads

Choose a successful pair of paths and p≥1 bounding all generations on both. At the joint endpoint keep the **outermost** pending occurrences in their union. Open them with private letters to get a term M with two lists of holes, one per arm. All holes in these lists are disjoint. For each kept site of generation i write e=p−i and let P(x) have entry Fᵉ x there. Use subscripts L and R for the two lists.

At the literal endpoint cut the first arm, including its nonmaximal marks. This edit just replaces disjoint subtrees. It performs no subsequent substitution or reduction inside the opposite arm. At a maximal right site no left mark can overlap the operator of its tag. Such a mark would be inside this operator by §3, contradicting the disjointness test for the operators. Thus only the **payload** can have changed. At that position we still have, up to β, a driver R(a bⱼ(x)) for some expression bⱼ. Indeed (2) is a reduction of the raw driver with exactly that new tag, and its operator a′ is a reduct of a. When a changed payload lies under the last h it depends only on the new free parameter, so h cannot be captured. Write W_R(x) for these raw drivers. With the roles exchanged form W_L(x). The two cut calculations give

    M(P_L(x), W_R(x)) = Fᵖ x = M(W_L(x), P_R(x))                         (3)

openly. **Every** entry of W is openly fixed by the literal restart. It need not be independent of x or equal to the entries at other sites. We assert no fixedness for the result of making both cuts together.

### What forces a marked argument to survive?

For any context N on a list of names and closed payloads bⱼ, or payloads with other free parameters, suppose that

    N((Fᵏ yⱼ)ⱼ) needs the group of fresh names yⱼ, for every k≥0.           (4)

Then N((R(v bⱼ))ⱼ) needs v for a common fresh v. In fact mark all the displayed drivers. Throughout a finite path, a pending always contains v at the head of its tag. No tag can interact there since the operator is free. A reduction losing v must have lost every pending. Cut at the largest generation in that finite path, using yⱼ at the j-th driver and all its descendants. This contradicts (4). The [Lean experiment](../experiments/captured-arguments/primitive_lean.py) checks the implication for closed exteriors by an alternative proof using developments and arbitrary payloads with one free variable.

One can also reduce the parameter case of (4) to the closed-exterior check. Specialize all the extra parameters to Ω while keeping the test letters free. Any loss in (4) would lift back through these zeros, so (4) still holds. At this point the payloads are closed, leaving v as the only free variable in the marker test. If v could have been lost with the parameters still free, that loss would specialize. This is separate from (3), where the input x really must be left free.

On restoring v=a, any reduction projects through the zero to such a reduction with v free. Hence a live group of actual descendants of this designated a survives, including after joining to another spelling. The argument concerns **one orientation** of (3) at a time. It does not require a sole marked position or a semantic premise in the search.

### One orientation must work

After H take the first expression of (3) at X, leaving the W_R sites as the holes of N. Do the same in reverse. If both fail (4), increase their two failing exponents to a common k by substitution. The losses are statements about **free** names. In particular after one side has been installed, any further substitution at the names of the lost side preserves the corresponding equality to an expression omitting that side.

First suppose X∈D₁. Choose b with Fᵏ b=X. For arbitrary terms tᵢ(z),uⱼ(z) with at most z free take the expression

    H M((Fᵏ(l tᵢ(z)))ᵢ, (Fᵏ(r uⱼ(z)))ⱼ)                                 (5)

on three distinct free names l,r,z. Mask each l-headed application by the corresponding closed entry of P_L(b). This yields a term convertible to a closed term by the first loss, since Fᵏ P_L(b) is P_L(X) entry by entry. Mask instead the r-headed applications by P_R(b) and get a closed representative by the other loss.

Here is the needed form of [perpendicularity](../formal/FrontierResearch/Recurrence.lean#L217). A mask at l may substitute arbitrary syntax at disjoint l-headed spines. A reduction of the masked image lifts to a reduction of the source with such a mask at the endpoint. In particular if a revealed binder consumes a new argument, extend its mask to the larger l-headed spine. Conversely reducing the source permits reduction of the masked image with the mask maintained. Reductions inside a hidden spine are ignored. These are [pull](../formal/FrontierResearch/BohmView.lean#L82) and [push](../formal/FrontierResearch/Recurrence.lean#L83). Lift the two paths to closed images, join on the source side, and push both views to the join. No free variable can occur there. Following a path to one, the first masking root met in either view would have to be a free head in the other view unless hidden there as well. At a common first root the two different heads are impossible. More explicitly an l-headed spine cannot have a closed r-masked image, since following its operator children keeps l visible. The same holds under binders with the names weakened. A free name outside both masks would be visible in both. This proves closedness including absence of the third name z.

Set l=r=I. Take tᵢ(z)=P_L(z)ᵢ and uⱼ(z)=W_R(Fᵏ z)ⱼ. The entrywise open fixedness and (3) give H(F^(k+p) z), contradicting eligibility. The proof does not require W to be independent of z. [Square.forDeep](../experiments/captured-arguments/primitive_lean.py) uses exactly this three-name test. Only one of (3)'s readings is needed for this part.

Now suppose the inner input is Fˢ z for any s≥0. Enlarge k to be at least s. Both losses would give

    H M(P_L(Fᵏ x), P_R(Fᵏ y))

with one representative omitting x and another omitting y. For example in the first loss substitute F^(k−s) x in the original input and P_R(y) in the other list. By confluence the expression loses both names. One can distinguish each final y separately at the start of that erasure path without affecting any step. Now put x=z and at the separate y sites for entry j put W_R(Fᵏ z)ⱼ. Once again the resulting closed representative contradicts (3) and eligibility. For Fˢ U with a closed zero U, any loss of the fresh group in either test would lift to the same loss with a fresh z in place of U by §2. Thus the argument also handles this input. Forward powers of D₁ inputs lie in D₁. This proves the assertion for every input required inside a block.

## 6. A single expression and actual costs

Join **both** expressions of (3) to Fᵖ z openly, obtaining one J(z). On each path from an edit carry the displayed closed a operators of that edit's W entries by zero projection. Take the outermost positions in the union of the two resulting records, counting coincidences just once. Change each whole subterm at these positions to v. This gives B(z,v). Each subterm changed was an actual closed reduct of a, so B(z,a)=Fᵖ z openly.

Fix H and an allowed inner input, now also allowing the extra forward powers in §5. Carry the relevant path to J by substitution and congruence. For one of the two records the a group in H J(X) is live by (4). Use the following observation. If disjoint closed subterms cover a live group, then naming these outer subterms gives a needed group. Otherwise distinguish the outer names along a joint erasure. For each outer name substitute the closed subterm it replaced, first changing the covered positions belonging to the live group to a fresh test letter. Those subterms were closed, so they can be restored using only their own local binders and the test letter. The same path would lose the live group's letter, impossible. This applies also when an outer position covers several inner marks. Use this observation at H J(X) for the outermost positions above. Thus H B(X,v) needs v. There is no requirement that the same individual slot work for two observers.

Let b₀ bound the path **from Fᵖ z** to J in parallel rounds. From each of the finitely many a residues at the chosen positions advance to an actual live V by §2 and the positive answer in §4. Bound these costs by b₁. The finite paths, including the closed joins and later stream stages, can be found by search with the known syntax and origins. None requires deciding liveness. A newly printed V sits in a protected Ω slot by construction.

Split H(Fⁿ X) into ⌊n/p⌋ blocks each of p layers and a possible remainder. Use J simultaneously in every block. Parallel substitution, padding shorter paths by idle rounds, gives the result within b₀ rounds, even when H or a block duplicates the inner input. For one chosen block, opening just its designated positions in this composite gives, up to β,

    H(Fʲ(B(Fˢ X,v)))

for the numbers j,s of layers outside and inside that block. Indeed all the other templates equal their original blocks **openly**, including at an inner expression containing v. The observer with j layers is eligible. Thus every designated group is live. Distinct blocks give disjoint groups since the marked subterms are closed and contain no input position. Each group has an individually live member by §2. Advance at all designated positions in parallel within b₁ rounds. We obtain the bound b=b₀+b₁ of §1. The chosen V slots remain live independently as stated there.

For example if a term Y joins H(Fⁿ X) with cost c on the Y side only, **every** reduct of Δ^(c+b)Y has at least ⌊n/p⌋ disjoint live V slots up to reduction. Apply the [parallel rectangle](../formal/FrontierResearch/Directed/Budget.lean#L55) to the path of cost b and the uncharged path, then the triangle to the resulting path from Y. This is an estimate of actual parallel work. No uniform cost is asserted from every spelling of Y.

### Independent closed changes, including at a free input

Use the one-letter expression J₀(w) of [A137 §5](finite-sections.md#5-ten-positions-and-arbitrary-closed-fillings). It has one free w in every reduct and is constant modulo β on all closed fillings. For clarity the [normal list construction](finite-without-return.md#2-normal-generators) suffices. Print the pairs (I,Tᵢ) for an enumeration Tᵢ of all closed terms. Insert w as the initial payload under the rigid head of the outside binder. The root and tail expansions give equality at each pair. In the body the payload follows just one use of the old payload parameter. Along the intermediate contractions it stays either in that operand or in the new tail. The old tail parameter is also used once. Reductions at any of the resulting tail nodes obey the same rules. Equivalently the head expansion moves this payload to exactly one child and no step in the rigid box can consume it. See the [single payload calculation](axes.md#3-payload-slots-at-an-arbitrary-classifier-reduct).

Choose a stage of a emitting V and in that V a stage emitting the literal J₀(I). Write the same slot with J₀(w), giving a(w). Its only new free name is w, with exactly one occurrence in every reduct because of the surrounding Ω nodes. No specialization of w is needed to keep its outside a zero. At every closed filling a(w)=a. Use

    C(z,w) = B(z,a(w)).

The open law at closed w follows by congruence. Since v is needed in §6, at least one occurrence of the inserted zero must survive every reduction under H on each specified input. Each surviving copy of the insertion still has exactly one w. In any such reduct specialize these separately. The internal paths specialize, so each copy is equal to a, and the exterior path with all copies restored gives the asserted class. This reasoning works also in C at free z, independently of H, and preserves parameters other than w. It gives no inequality on two *closed* fillings. They are explicitly equal.

## 7. Testing a single open application

Use the identity observer at a free input. On success there is a live closed zero in the class of V in some reduct of Eᵖ z. Here E can be **any** spelling of F z. We prove the following downward step under either of the restrictions on E in §1. If a reduct of Eⁿ z with n≥2 has a live closed zero Y, then some reduct of E(z) or of E^(n−1) z has a live actual descendant of Y.

Consider the outside E(u) with its occurrences of u filled by E^(n−1) z, using distinct letters u,z. In the first case each filling has no abstraction reduct. Indeed the open divergent weak head reduction of E replays under substitution. If some term β-equal to this E had a weak head form, confluence and head factorization would contradict divergence. Project through the fillings as in §2 with z free in them and always protected from capture.

In the second case use the [record for dead applications](passive-arguments.md#2-what-to-keep-when-a-dead-argument-supplies-a-lambda). Here are the details needed. Maintain an actual reduct of E(u). At ordinary u positions insert individual reducts of the corresponding child. In disjoint exceptional regions, each an application with head u in the record, allow arbitrary actual syntax in scope.

* A step inside a filling or exception changes its contents. An exterior step acts also on the record. Copy or erase the positions, performing every enclosing substitution in exceptional contents as well.
* If a filling supplies a binder to an outside argument, leave the record alone and make the entire corresponding application exceptional. Do the same when an exception supplies a binder. This absorbs any exceptions in the operand. Its u head is applied in an actual open reduct of E, hence dead by hypothesis.
* For the finitely many exceptions at an endpoint, give the heads private letters, distinguishing also the ordinary u positions. Join their erasing paths by confluence. An application with that free head cannot contract, even with further operands. Ignore all work inside each whole region. The exterior path erases these regions whatever their actual contents, including with the ordinary slots open. Thus the live position cannot be inside an exception. No claim that arbitrary independently ignorable arguments can always be replaced together is used.

If Y is in an ordinary child it is live inside that child, since an internal erasure would suffice. Descend to that actual reduct of E^(n−1) z. Otherwise Y is disjoint from **all** ordinary children. It cannot contain one, as every such child still needs free z. This uses the open input and freshness at all surrounding binders.

Leave every exception **literally as it stands**, including debris inside Y. Replace all ordinary child occupants by u. This spelling equals E(u) by the common erasure path just proved, possibly with an extra free parameter z in the exceptional debris. The occurrence Y remains live. Indeed a path erasing its test name would lift on giving the ordinary u positions distinct fresh names. Substituting their actual child occupants would erase that test name in the original term. The occupants are independent of enclosing binders. Now join this spelling to E(u). Zero projection from Y supplies a live actual descendant in a reduct of E(u). This last join is needed. The spelling with the exceptions left alone need not be an actual reduct of E(u). In the first case the same proof has no exceptions.

Iterating proves the single-application test. We do not infer from a live zero in an arbitrary H(Eⁿ z) that the zero came from E. It could have been in H to start with. Here H was the identity. For general applications a live child can consume outside data and disappear as a whole. The isolation argument would fail.

## 8. What this does and does not decide

If any of the mandatory tests fails, the concrete λ-map L on **all** closed inputs is the injection. Its role is stronger than just finding infinitely many fixed classes. For example the images of the distinct Church numerals are a computable sequence of pairwise inequivalent solutions. The map is computed before deciding which alternative holds. A proof of failure need not produce a negative certificate mechanically.

In the success case the construction can place arbitrary programs live while keeping every closed filling of an auxiliary input in one class. Substituting a new program into such an invisible argument cannot itself give an injection. A useful next test would have to relate an actual recursive argument to a change that **survives in the closed β-class**, or obstruct the joint uniform template at one eligible observer. No general such argument is known here. [Problem 25](../research/problem.md) remains open.
