# Constraints across different rows of matched calls

16 December 2026 · [Question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7777516139) · [Shifts](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7777637993) · [Controls](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7777876970) · [Active cells](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7778117383) · [Review](../reviews/shifted-calls.md)

Suppose H(t) does not admit a reduct with all remaining t under root-active subterms. We call this **uncovered**. Let P = Ω I, Q = Ω κ as in [Inert coverage](inert-coverage.md). Can one join

    H(P) →* V ←* H(Q)

support the unbounded rows needed there? We give a decidable obstruction for a **specified join**, a failure of its converse on closed terms, and a constraint on what one walk must do simultaneously across the rows. Existence of an uncovered H with such a join remains open.

## 1. Transport between rows

Use just the walk of [§3](inert-coverage.md#3-balancing-the-two-deletions), with no further comparisons. Each head contraction either survives an arm of the comparison as the corresponding head event, or is deleted on it. Match the survivors on the P arm to the survivors on the Q arm by their common target event. Use this orientation **even in blocks where the Q arm retains more events on proper prefixes**. A row is an orbit of this partial bijection. It consists of events 0 through n in match order, all of one arity in one block. The event 0 is deleted on Q, n on P. Include n = 0 for a double deletion. The walk descends at a doubly retained head when the two counts balance. Thus there are no fixed edges. Within each row chronological order is either match order or its reverse.

Recall that e leads to f if a bit put on the operand and result roots at e reaches the later contracted binder at f. All marks on a binder pass to both roots when it is contracted. This relation is transitive, and dates strictly increase along it.

**Claim.** From a row of length n+1 to one of length m+1, the relation of leading to a later event is a union of entire translations

    i ↦ i+d,    0 ≤ i ≤ n,    0 ≤ d ≤ m−n.                             (1)

Indeed if i leads to j and i < n, then j < m since the P projection of i survives. The projection transports the bit. Lifting on Q preserves the transmission in reverse, hence i+1 leads to j+1. For i > 0 apply the same reasoning on Q first to move backwards. This uses both directions of [bit comparison](inert-coverage.md#2-projecting-a-walk). Iterating gives (1), even if the rows interleave. Within a row this also proves incomparability, since a transmission would have to be to itself.

**Growth.** An infinite path of transmissions exists by the [ordinal argument in §39](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/17d16f16c92004b8d452559516f180c16d493237/notes/overnight-coupled-r2.md#39-a-single-infinite-chain-and-gaps-between-its-layers). That proof uses descent to an arbitrary child, so applies here as well. Specifically, without an infinite path give each event the supremum of one plus its successors' ordinal values. From a larger common initial ordinal, lower both roots to at most the event value on each contraction. This is legal since the only preceding values on the binder are those of transmitting predecessors. It contradicts the safety theorem there.

In **any** run of k links on such a path let l,r be the initial distances to the ends in match order and L,R the terminal distances. Write K ≥ 1 for the uniform bound on endpoint dates and differences of neighbouring dates. Then

    L ≥ l,     R ≥ r,     k ≤ (1+L−l) K,     k ≤ (1+R−r) K.             (2)

Indeed translations give the first two inequalities. Translate the whole path back by l, using (1) at each link. Its last event has date at least k and is L−l from the first end. Use the date bounds, then translate the original path forward by r for the other end. Thus along that path arbitrarily large rows of calls must all continue transmitting forever, via the same translations. This applies to each member, including both low-date endpoints. The translates have distinct events in each row. There can be other transmissions too.

## 2. The pending stack

In one block write a row in **chronological** order as e₀,…,eₙ. All these events have arity a, counting the operand consumed. For 1 ≤ b < a, suppose some event of arity b follows e₀ in the block. Then the first such event fᵢ after **each** eᵢ exists there and

    eᵢ < fᵢ < eᵢ₊₁   for i < n,            eₙ < fₙ.

The fᵢ are consecutive matches, in the same chronological direction as the eᵢ. In particular the minimum arity in each gap, including its starting event but excluding its ending event, is the same as in the last interval from eₙ through the end of the block.

To prove this, give the result root at eᵢ a bit. While the a−1 remaining arguments are pending, that bit stays at the root of the operator applied to them. A step inside that operator preserves its root bit, including at a root contraction. The first event of arity a−1 receives it on its binder. No lower arity can occur first. Repeat from that pop through the first event of arity b. Consequently fᵢ survives on every arm retaining eᵢ. Its image must be the first b after the corresponding target event since no earlier b intervenes on the source. For i < n project by the arm matching eᵢ forward in time. The same target event at b must lift by the other arm after eᵢ₊₁ within the same block. Therefore fᵢ₊₁ exists, survives, and projects to that event. Its match with fᵢ is strictly forward. If eᵢ₊₁ came before fᵢ the two first b events would coincide, impossible. This proves the assertions.

## 3. Checking one finite join

Number the nodes of the two initial terms alike outside the inserted probes and disjointly inside them. Use distinct numbers at distinct positions. Carry the [ordered histories (219)](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/17d16f16c92004b8d452559516f180c16d493237/notes/overnight-coupled-r2.md#92-one-history-for-all-later-choices-of-proof). At a redex with application word a and binder word b prefix A[b] to the operand root, prefix each replaced occurrence's word on its inserted copy, and prefix a R[b] to the result. The date is maximum bracket depth. Number V afresh. Let h₀,h₁ replace each V number by the word at its position after the two reductions respectively. Act inside brackets too. Let D₀,D₁ be the finite sets of binder words of steps of those reductions.

Both source readings of each walk event have exactly the same binder history. Until a descent ends a segment the probes cannot supply a binder. Internal probe letters are confined to marked copies, no descent enters them and no step is taken there on the source walk. External steps can add prefixes to such copies but cannot extract anything from them. This uses the choice of uncovered focus and exclusion of a head t in [§3](inert-coverage.md#3-balancing-the-two-deletions).

By labelled projection a deleted event reads the binder word of a step of the corresponding supplied path. The identity persists under taking residuals, since a copied redex can receive an extra prefix on its application only. A retained event reads the target binder word with the corresponding h applied. The substitution and prefix laws giving this statement are the ones in (219). Consequently every row gives a path on words

    D₁  ∋  u₀ → u₁ → … → uₙ  ∈  D₀,
    uᵢ = h₀(wᵢ),     uᵢ₊₁ = h₁(wᵢ)                                    (3)

where wᵢ is the actual binder history at the common target event. The bracket depths attained on these paths are unbounded.

**Finite test.** Flatten the words with three separate delimiter letters for the openings A and R and for closing. Each h is a nonerasing word morphism fixing the delimiters. Test

    ker h₀ ⊆ ker h₁     or     ker h₁ ⊆ ker h₀                            (4)

on all finite strings over the target numbers and delimiters. Either inclusion proves H(t) covered. Indeed, in the corresponding direction the transition in (3) is a partial function. For each ordered endpoint pair, all paths are initial segments of the same orbit. If the finish occurs twice, the orbit thereafter cycles. Thus only finitely many words occur on paths between the finite endpoint sets. Allowing ill-formed strings only strengthens the hypothesis of the test. Distinct terminal numbers on one arm suffice, by parsing its images from the right and recognizing each delimiter separately.

Here is a decision procedure for the first inclusion. Parse two strings with equal h₀-images. At each step keep the two image suffixes left after removing the common prefix. Extend the shorter side by one letter, choosing the left side at equality. Discard incomparable prefixes. One suffix is empty and the other is a suffix of a single letter image. Thus the graph is finite. Begin and end at the pair of empty strings. Every pair with equal images can be read in this order because all letter images are nonempty. Conversely every such return gives equal images.

Keep only states on paths from start back to start. Carry the analogous cancelled pair for h₁ along each edge. Reject if prefixes are incomparable or if two paths to a state give different pairs. Indeed one fixed continuation back to start must equalize the h₁-images on both paths. The two strings emitted on this continuation determine the required unmatched suffix uniquely by right cancellation and the length difference. Otherwise the pair assigned to start is always empty on return, proving the inclusion. One assigned pair per state suffices. Run the same check with arms interchanged.

**Finite prefixes.** One can repeat the test independently after different prefixes of the target walk. Contract or descend on V with both sets of inherited histories, then use the resulting node words as the two substitutions on the current focus numbered afresh. Any finite prefix of this walk cuts at most finitely many rows, because each target contraction accounts for one edge. All later intact rows still obey (3) with the original endpoint sets and the new substitutions. An infinite source walk here gives an infinite target walk. Otherwise after its last target move only bounded-date deletions would remain.

It therefore suffices to pass (4), in either direction independently, on a finite frontier meeting every possible infinite target walk. For instance test a finite tree branching at each step over all possible immediate descents and the weak-head step, when available. Stop early on success. A terminal node with no further moves also suffices. At rigid displays split directly into the children. At a variable spine one can go straight to its operands, since a walk going only along the spine cannot continue indefinitely. All these finite tests are decidable given the join and a depth bound. There is no bound asserted on the required depth.

**Two infinite paths using recurring calls.** There is a stronger necessary condition than unbounded excursions. Use the rows traversed by one infinite path of transmissions, and keep only edges w that occur in infinitely many of those rows. On this restricted graph there is an infinite simple path forward from some word in D₁ and an infinite simple path backward from some word in D₀.

Indeed each vertex has finite in-degree and out-degree even counting the different w, since the two morphisms are nonerasing on finite alphabets. In the successive rows the selected vertex dates tend to infinity. From the first endpoint to that vertex, remove loops from each finite path. The remaining lengths tend to infinity by the date bounds. Passing successively to infinite subsequences with common first vertex, first edge, second edge and so on gives the first simple path. Use the other ends for the second. Every fixed finite initial portion can be read, after omissions, in infinitely many of the **same actual rows**. Both paths can be selected simultaneously in this way. One can also pass to a subsequence of rows of one chronological direction.

At every such edge occurrence on these rows, the P-side source event starts an infinite path of transmissions by (1). Its whole path survives on P since the first event does. Thus in the target too each of these individual occurrences has an infinite transmitting continuation. In particular merely storing both alphabets for ever is insufficient. We have not shown that the two simple paths meet, or that the continuing transmissions from different rows are disjoint.

## 4. An exact false positive

Take H(t) independent of t, with D = λx.x x and Ω = D D. Use

    H = (λu h.h u u) Ω,                  V = λh.h Ω Ω.

Duplicate first. Then contract the first Ω once on the left arm, the second once on the right. Both arms have endpoint V. Let bᵢ be the binder word at the i-th step from the original supplied Ω, starting at i = 0. Each step puts the preceding binder under an A bracket on the newly supplied operator. More explicitly the next binder word is the function occurrence word, then A of the current binder, then the other half's word. The two variable occurrences inside the halves have date zero and the other half's date before step i is at most i. Hence bᵢ has date i.

Duplication prefixes the Ω **application** roots, leaving all these binder readings intact. At step i in the first target copy the two h readings are bᵢ₊₁ and bᵢ. At step i in the second they are bᵢ and bᵢ₊₁. Both endpoint sets contain b₀. Thus (3) admits excursions to every height and back using exclusively edges individually read on actual walks. The two neighbouring directions need different copies. Splitting at the rigid h separates them and (4) holds on each operand, since the arm leaving that copy alone has distinct terminal numbers. Also successive steps within a single Ω transmit.

Even the finite frontier need not succeed for covered terms. Replace the body λh.h u u by T T u u where

    T = λd p q.Ω (d d p q).

Use the same two arms, operating in the last two arguments. After each turn of three head contractions descend into the right argument of the permanent application. Each argument copy acquires prefixes at its application root alone. At every such boundary both directions of the same unbounded excursions are available on the two subalphabets. No earlier prefix on the walk can have passed (4), since either inclusion is preserved by precomposition with the common substitution for new letters, including restriction to a child. This computation carries both copies forever but never contracts either on that walk. Both examples are controls with vacuous coverage.

## 5. Infinitely many separate active calls

Could even one recurring word with infinitely many continuing transmissions be impossible? Use this closed program, with the expressions as literal templates under fresh binders.

    C = λc k.k(c c),       Y = C C,         N = λn h.n,       L(y,r) = λn h.h y r,
    D = λd u l m.l (Ω(d d u L(u,m(L(u,N))) I))
                   (λy r.y (λv.d d u r (λw.m(L(v,w))))),
    S = D D Y N I.

Run weak head to the permanent Ω application, descend to the argument and repeat. The accumulator m starts as I and appending v replaces it by λw.m(L(v,w)). Each visit of a cell evaluates Y K to K Y in two steps. Its continuation K appends the returned Y to the accumulator and continues with the rest. When the list runs out, add the fresh u at both ends, reset the accumulator and descend. The pending list expressions may have unapplied work from the previous pass. They expose the same cells in order, since applying the accumulated function to a tail puts its entries in front of that tail. A pass starting with 2n cells therefore finishes in finitely many steps and the next has 2n+2.

Select just the first C event of each visit. On pass n ≥ 1 these events have arity two and dates

    0,1,…,n−1,n−1,…,1,0.

All cells of the same age have exactly the same binder word. Indeed passing a Y as a whole only prefixes its application root. The first fresh C binder of a cell retains its original number. In the returned c c the two binders come from the previous second half, prefixed with their respective occurrence words and A of the first binder. The occurrences inside each C are unchanged. Both new binder dates are one more than the previous common date, and the two new words depend only on the previous pair of words. The two freshly installed cells each start with the original pair.

Each selected event leads to precisely its own cell at position i+1 on the next pass, with no transmission within a pass between selected events. Its bit is sent inside the two copies of c. The result bit also reaches the k binder, which transmits it to K and to the result root. When K consumes the returned Y the bit goes to that Y's root and to the outermost result. A bit at the outermost root stays there through weak-head steps without entering an operator. It is lost at the descent. The cell is used once in the accumulator, and marks on it cannot enter another cell. Thus these calls give whole rows with (1) and (2) on the selected events, each with an infinite continuation.

**Why the full walk fails.** The first d events of D have arity four. They transmit successively by self-application, even across descents, so their dates are unbounded. They are the only events of that arity. The other three D binders take successively three, two and one operands. The data list is applied to two cases. Its delayed forms are I on a tail or an accumulated λw on a tail, each with just those two additional operands. A constructor consumes the two cases and the nonempty case gets two arguments. A cell C C takes one continuation and that continuation receives one cell. This exhausts the steps before descent. A sufficiently high d event would require a distinct incomparable event of arity four in its block, which is impossible. The example therefore realizes the selected shifts without giving a walk of the required kind on all events.

## 6. What this would exclude

Let a closed F fix a zero and let F x be uncovered at a fresh variable. Use the bare family Uₜ of [§5](inert-coverage.md#5-applying-the-test-to-one-operator). Except for the identity action, Uₜ is an uncovered zero in the free tag. Thus a finite fixed count requires U(P) and U(Q) to agree. **Every** join must fail the test of §3 at every finite depth. Moreover (1), (2), (3) and the stack constraint must hold on a single walk that stays at uncovered foci. If the two probes separate, the family already yields countably infinitely many classes by the finite range argument there. A successful test on a join under just the hypotheses of §3 would instead prove coverage, contradicting an independently proved lack of coverage.

No general argument forces either outcome. In particular in the passive example the history ambiguity is never needed by the infinite path. Can opposite ambiguities be forced to contribute to one transmitting chain on which a free input stays uncovered? These are ordinary arguments. They leave the root-active systems and the [full spectrum](../research/problem.md) open.
