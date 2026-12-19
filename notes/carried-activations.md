# Which decoders have fired at a minimum?

19 December 2026 · [Question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7863364257) · [Firing](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7863480878) · [Review and replay](../reviews/carried-activations.md)

In the one-list construction, a merger of the two indicated fixed terms gives a displayed route visiting infinitely many instructions. Start at a visit of least value D. As we follow that route, a comparison gives a path q from each successive structural term to the actual payload reached. At each decoder **the incoming q has already fired the application**. This remains true even when we abandon the decoded countdown or go through a default. It holds for the [previous total installation](return-across-prints.md) as well.

For a specified variant, charge for this work on every finite prefix. The only sources of credit are the actual right sides of the supplied comparisons. We obtain a decision about cycles bounding only the total number of indicated choices at approvals. It allows unboundedly many visits in principle, arbitrary choices in decoded fields and arbitrary waiting times at the default. We give a version counting even fewer choices in §6.

These are ordinary pure β arguments, including for nonnormal terms. The [numerical checks](../reviews/carried-activations.md) cover only specified parts. We have no bound on the charged choices in all cycles, and a nonperiodic itinerary is still possible under the estimates. [TLCA 25](../research/problem.md) is **open**.

## 1. Terms and paths

Use [Following one return §§1–3](return-across-prints.md#1-the-program-and-its-routes). In brief the closed operator is λx.B[x], with

    B[x] = λa.a D₀ (f f g a t₀ (a x) (g f g a t₀)).

Here D₀ is the normal tag, f,g are normal front and back generators and t₀ starts the index. Each field has an old wrapper a x. It survives, whole and once, in each further finished field. Other wrappers have specific births at blocks of the generators. Their payloads reduce from raw prints of the form

    B¹⁰[M(t) I],           M(t) →* A_Y,         A_Y I ⇒² Y = Bᴺ[x].

Here I = λu.u, t represents the index and A_Y = λu.Ŷ is normal syntax with each application guarded by u. Each back or failed front uses the default S for x. A successful front at i has a closed input xᵢ and a checked comparison

    aᵢ : xᵢ →* Eᵢ[U] ←* B[xᵢ] : cᵢ,               bᵢ : xᵢ →* U.

Eᵢ is finished and bᵢ is the restriction of cᵢ on its old wrapper. Write Aᵢ ≥ 1 and Bᵢ ≥ 0 for parallel lengths or bounds on aᵢ,bᵢ respectively. Use Cᵢ ≥ 0 bounding the parallel lengths of the restrictions from the raw births of **all other wrappers** in this particular Eᵢ. Use the [factoring of cᵢ](return-across-prints.md#why-the-raw-source-is-well-defined) starting with unnormalized indices, taking their reductions in the individual copies. These paths may also be supplied with the submission, with the additive endpoints checked. There is no cost bound assumed on the chosen proof of fixedness.

A display follows chosen wrappers in successive finished fields by reduction to a literal P = D₀ D₀ Q as in [Meeting prefix §1](meeting-prefix.md#1-a-tag-with-a-known-origin). Continue it with the prescribed old choices of P. Keep the resulting infinite route, transported via common additively labelled completions. At approval i let d be the minimum display depth on this route at xᵢ and D = Nᵢ + d. Follow the choice transported by aᵢ. At the indicated old wrapper pull the tail back to xᵢ via bᵢ and repeat. After k indicated choices the next choice goes to another wrapper, read from its raw source. Follow the route, taking fresh raw sources as necessary and decoding after each ten old choices. Stop the transfer on taking **all** Nⱼ old choices of a decoded success at j. This gives the next visit and D′.

Use the same finite negative trials with parameter two and the same lower bounds on padding, in particular Nᵢ ≥ i+10 and Nᵢ ≥ 2Bᵢ. The [transfer and raw estimates](return-across-prints.md#3-one-transfer) give

    k+1 ≤ 2(d+Bᵢ),                D′ + 5 ≤ d + (Aᵢ−1)(k+1),            (1)
    D′ + 5 ≤ e      from an intervening raw display of depth e.

A departure to another raw can happen before decoding. Between approvals one can decode many times. Every finite prefix of choices and their indicated transports can be computed given a display. Two occurrences of an address can have different routes.

## 2. The incoming path

Start at a visit with **no later smaller D**, retaining its d,D for this section. Such a visit exists on every infinite itinerary. At a structural term Y keep an actual path q from Y to a spelling Z, initially the identity at the starting input. Take a labelled completion against the prescribed next exposure on Y, finishing the field. At an approval use aᵢ. On a literal field use that field, and on S use its prescribed opening. At a decoder use the normalizing and decoding path to its literal fields. On the side from the exposure, read the chosen wrapper and its path from the next structural source, using cᵢ first at an approval. This gives the next q. We include the incoming path **before** each decoder, separating it from the first field choice after decoding.

Every choice in every such finite succession is present in its completed field. Indeed at a first absent choice numbered l, extend the original display canonically to max(d,l) on its route. By the [early descent and missing choice estimates](return-across-prints.md#two-projection-details) there is then a raw display of depth ≤ max(0,d−l)+3. Equation (1) contradicts minimality. This is the all-present assertion of [§4 there](return-across-prints.md#finding-all-cycles-below-a-bound). A zero-length comparison to another spelling between two exposures may be included by composing the next completion. Only the choices count for the descent.

**Firing lemma.** At any waiting M(t) I, the given q has contracted the outer application with final operand I.

Suppose instead it ends at M′ I. Write l for the number of choices so far, at least ten. Extend the original display to l+e for

    e = max(1,d−l).

Successive zero-loss descents through the l present choices give an early spelling W reducing to M′ I. It has a display of depth e agreeing with the required route. Factor the specified path from W by [weak head factorization](../formal/FrontierResearch/WeakHead.lean#L284) at the application stop. This leaves L R with L →* M′ and R →* I. A positive display must pass the same weak head prefix on its way to a field binder. The head exchanges preserve additive endpoints.

Normalize the disjoint L and R to A_Y and I, then decode in two rounds. By [the normalization argument with labels](return-across-prints.md#two-projection-details) the prescribed route at Y now has display depth ≤ e+5. Indeed on the q side M →* M′ →* A_Y reaches the same labelled normal form as the prescribed preparation of M. On the early side one can use the given reductions L →* M′ and R →* I first in the two normalizations. Resetting at the common spelling preserves the tail agreement. No firing of the exterior application was crossed in either normalization.

If this success is followed through all its old fields, the next D′ is at most e+5. Otherwise one must spend at least one choice to get to a fresh raw, possibly by way of S. Old choices at S cannot continue forever by the depth decrease. Now (1) gives D′ ≤ e−1. Either way

    D′ ≤ e+5 < Nᵢ+d = D

with i the **starting** address. The contradiction does not use minimality of any later visit. The argument also works if t was partly or fully normalized at birth. Use the same normalization path in its copies before executing the decoder.

## 3. A variant with measurable costs

For the rest of the note change the programs and the default. The resulting pure closed operator includes these changes through f,g and the corresponding Q. Choose computable positive integers H at all addresses and sides after verifying any finite submission. Require M(t) to reduce at the supplied index to

    (λv₁ … v_H.I) I … I A_Y

with H consecutive I arguments before the normal code. This is the [serial preparation](bounded-reading.md#1-programs-that-can-wait) with total approval tests. The external program computes the syntax to output after checking the finite data. As in the original installation the program knows the installed syntax by numerical self-reference. Its finite calculations below require no decisions of β equality.

Use as default

    S = L L I,
    L = λl v a.a D₀ (v f f g a t₀ (a (l l v)) (v g f g a t₀)).

L is normal. Two heads followed by the two I guards give B[S]. No preceding stop reaches P, since the last I cannot normalize to Q and the next stop is a binder. Each positive display can take this opening first. To see the guard exchanges, a stage before removing I f has seven operands and its operator stays I. A finished stage needs the six-operand stop. At a terminal before I g there are five operands and the operator stays I. A finished terminal needs the four-operand stop, and forming a nonempty tail also requires passing that guard. The terminal can travel whole as the suffix of a longer tail. It is required there by the same argument. Thus both steps are forced and commute to the front, preserving weights and the old wrapper.

Consequently every literal or default field still spends one choice, and a whole decoder still costs at most five by normalization to the guarded code and the two final rounds. The guards are normal in the templates at a free index, as in the cited preparation. The proof of (1), the root test, the calculation for two displayed routes and the [decision on a given cycle](return-across-prints.md#5-deciding-a-specified-cycle) are unchanged. In particular P still has its sole redex D₀ D₀ and retains the same origins at a prescribed opening.

**Count.** Every true finite submission is still tried. The [fixedness links and coverage](meeting-prefix.md#2-finite-data-and-repeated-choices) require S →* B[S], the literal raw reductions, the finite negative proof and the root test on spellings of fixed terms. These hold here. Each approval represents S. Each closed fixed point outside P supplies the required comparison and negative trial and therefore represents S. The argument covers all divergent inputs. As before the count is one if P =β S and two otherwise. In the first case a display exists from a raw print, hence an infinite itinerary. Conversely such an itinerary includes a displayed approved input, giving P =β S by the raw and default argument in [Meeting prefix §4](meeting-prefix.md#4-the-first-exit-of-an-approved-input).

## 4. Carrying parallel rounds

Let p count the parallel rounds in the current q. Use idle rounds if needed. We choose completions as follows. All projections use the [parallel rectangle](../formal/FrontierResearch/Directed/Budget.lean#L47) with additive weights. Indeed an inside-first development commutes with simultaneous substitution with the variable prefixes on each inserted copy. The application and binder prefixes at a contracted redex land on the result root on either path. The parallel triangle has the same weights by this calculation. It gives the common endpoint by developing the remaining old redexes. Thus we may pass from any p-round arm on a finished field to p cofinal waves there.

* A wave [advances each existing stage and terminal](finite-without-return.md#cofinal-finite-forests) by one block. Start with normalized exterior indices. Take one full parallel development **inside each existing payload** and leave newborn payloads untouched. Normalize the new exterior indices. This extends full development and no later exterior work enters the old wrappers. In particular a token born in wave h, starting the count at one, has at most p−h rounds from its birth. Its index is the normalized index at the parent. Charge from this actual spelling. To read a route from the original unnormalized raw, prepend the index work in its copies as in §1. The additive endpoints agree by head exchange. We never assume an arbitrary old payload is a reduct of the raw with normalized index.
* At an approval i project q against aᵢ. The arm from Eᵢ has p rounds. Extend to p waves there. The indicated choice has a new path from xᵢ via bᵢ of price ≤ p+Bᵢ. Every other choice present already in Eᵢ has a path from its own original raw via the restriction in cᵢ of price ≤ p+Cᵢ. A birth in the waves has price ≤ p−1. These are arms of the prescribed comparison of §2, with labels reset only when starting the next comparison.
* At a literal B field use p waves directly. The old choice costs at most p and a birth at most p−1.
* At S with p ≥ 1 the first nonidle round, if any, has to contract L L. Cancel this common step against the prescribed opening and project the rest over its remaining steps. This gives at most p−1 waves on B[S]. With all rounds idle use the bare field. At p=0 use the bare field and zero price. This last case forces old S at zero price forever. Since the choices are present and old S spends one unit of display depth, this case never occurs on the itinerary.

### Debiting a decoder

By §2 the last application fires on q. Let r be the number of rounds before that firing and s the number starting with the firing, so r+s=p and s ≥ 1. The operator reaches an abstraction C in r rounds. Project over the preparation in §3. Its prepared term must reach an abstraction in r rounds, since a reduct of C is still an abstraction. There is just one successive spine redex, with normal arguments and normal body. The H unused binders must go and **I A_Y must also fire**. Thus r ≥ H+1 and the common abstraction is A_Y. In particular C normalizes to that precise labelled code.

Project the remaining s rounds on C I over the internal normalization to A_Y I. The first round still fires the outer application. Its result on the prepared side is exactly Ŷ[I/u], since A_Y and I are normal. Project the remaining s−1 rounds over the final decoding round to Y. This gives a path out of Y costing at most

    s−1 ≤ p−H−2.                                                         (2)

The opposite side, starting at the actual endpoint of q, is unrestricted. The whole square preserves the prescribed decoding transport because M has a unique labelled normal form. This sharpens the [preparation price](bounded-reading.md#3-a-price-which-survives-a-different-order). In particular none of the H steps needs to occur at a literally prepared subterm on q.

## 5. A single account for a whole itinerary

In any finite number of complete transfers from a visit of no later smaller D let p be the final price, starting from zero. Write w for the number of choices at S plus the number of fresh births selected in the waves, **including** those taken at S. Then

    p + w + ∑ over all reached decoders (H+2)
        ≤ ∑ over departing visits (k Bᵢ + Cᵢ).                           (3)

Induct through the individual actions of §4. The two debits at a fresh S choice are justified since the waves there already start with at most p−1 rounds. At each departing approval there are k indicated choices and then one other. Every transfer has at least the decoder of the arriving approval. Abandoned countdowns and defaults each use their actual decoders in (3). In particular the credits are **not** restarted when the next instruction is reached.

For a cycle start at a minimum in its period. Apply (3) through one whole period. The addresses of the arriving successes and the departing visits form the same multiset. Thus

    ∑ (Hᵢ+2) + w ≤ ∑ (k Bᵢ + Cᵢ)                                          (4)

even when the returning spelling has a different q. Here Hᵢ means the guard of a successful front. The same inequality works if a period is repeated many times.

**Finite search with a bound on the comparisons.** From a known starting address and given a finite bound on the total number of comparisons ∑(k+1), use the completions in §4. Keep just present choices, which are finite in number at each step. Reject a decoder without the firing on q and prune zero price at S. Between two approval comparisons this search terminates. A literal chain of old choices is finite. Each fresh literal choice, decoder or S choice strictly decreases p, with no credits until an approval. The ten layers of a new print and the N fields of a decoded body are always finite. This gives a finite computable tree by induction on p and the length of a remaining literal chain, then on the comparison bound. No unknown route depths are used.

At a return to the same address just after an arrival, test the finite cycle by [the periodic route test](return-across-prints.md#5-deciding-a-specified-cycle). This checks that there is a displayed route fixed by the specified composite and hence taking exactly these choices on repetition. Conversely a periodic itinerary started at its minimum must follow these completions, including all debits and present choices. It suffices to search through one period. A test giving several rotations can be deduplicated by comparison of the finite displays. Section 6 bounds the starting addresses and the comparison count together.

## 6. Bounding only the excess at selected visits

For Bᵢ=0 let zᵢ be the maximum size of any other payload in Eᵢ, or zero for an empty list. On these approvals take Nᵢ ≥ zᵢ as well. For every success choose any total computable allowance fᵢ ≥ 0 using the address, the checked finite data and even Nᵢ. Require

    Hᵢ ≥ Cᵢ + Bᵢ (fᵢ+i+1) + i+1.                                      (5)

Use any positive guard on the other prints. The [earlier quota padding](return-across-prints.md#choosing-the-padding) can still be imposed before choosing fᵢ here. No closure under projections is required of the submissions.

For every T one can find **all displayed cycles** satisfying

    ∑ over visits with Bᵢ > 0 of max(0,k−fᵢ) ≤ T.                       (6)

This includes taking fᵢ=0, so a bound on the total number of indicated choices suffices. It also allows, for example, leaving the first 2^Nᵢ indicated choices of each visit entirely uncounted. Increasing the allowance in (5) changes the operator.

### Counting the visits

By (4) and (5),

    ∑ (i+3) + w ≤ ∑ Bᵢ (k−fᵢ−i−1)                                     (7)

using integer differences on the right. A strictly positive summand requires Bᵢ>0 and i < k−fᵢ ≤ T. Put

    R = T max({Bᵢ | i<T and i approved} ∪ {0}).

Drop all nonpositive summands. By (6) the right side is at most R. Hence there are at most R visits, all at i<R, with k ≤ fᵢ+T whenever Bᵢ>0. This already decides the empty case R=0.

### Visits with zero reverse cost

Here U=xᵢ literally. Independently of the cumulative q, compare on this transfer alone by repeating the bare Eᵢ at its indicated slot. The tail map is the prescribed one because bᵢ is idle. For a first difference after k indicated choices, extend the given display to max(d,k+1). Use zero-loss descent and write u=max(0,d−k−1).

If the last choice is missing from Eᵢ, the raw depth is at most u+3. Otherwise at the chosen early payload we have a display of depth ≤ u reaching its prescribed payload Z by a separate path. The [endpoint estimate on that route](return-across-prints.md#6-forcing-repeated-large-alternatives) gives depth at most u+|Z|+4 at Z. Prepend the path from its raw birth. In both cases D′+1 ≤ u+zᵢ by (1). Since k+1 ≤ 2d and zᵢ ≤ Nᵢ, we obtain

    2D′ + k+1 ≤ 2D.                                                     (8)

In particular a long run here can only spend depth. At the other visits, (1) gives D′ ≤ D + (Aᵢ−1)(k+1). Summing around the period,

    ∑ (k+1) ≤ ∑ over Bᵢ>0 of (2Aᵢ−1)(k+1)
             ≤ R max({2Aᵢ(fᵢ+T+1) | i<R and i approved} ∪ {0}).         (9)

This bounds the total number of comparisons required in §5. Each listed hit can be tested for (6) on its actual period. A smaller period, if present, also satisfies (6) and is included by the same argument. Thus the algorithm is exact with no bound on D, period, or field positions supplied separately.

## 7. Recurrence on positive-cost comparisons

Here is a version for nonperiodic itineraries too. Enlarge the guard lower bound (5) by (Aᵢ−1)(fᵢ+1). Define gᵢ = 2(Aᵢ+Bᵢ)+1 at successes and gᵢ=2 elsewhere. Given any positive computable quotas qᵢ, put

    R₀ = 1,          Rᵢ₊₁ = Rᵢ gᵢ^qᵢ,          Hᵢ ≥ (i+2)Rᵢ.

Set each guard before its own quota, which may depend on it. All the quantities at smaller addresses are available by ordinary finite recursion. At a suffix minimum start the prescription of §4. At each subsequent visit set

    V = D + p + Hᵢ,

where p is the incoming price at that visit. Call a visit exceptional if Bᵢ>0 and k>fᵢ. Then

    V′ < V at every other visit,                 V′ + 1 < gᵢ (V+1) always.

Indeed p′+Hⱼ+2 ≤ p+k Bᵢ+Cᵢ by §4. For k ≤ fᵢ the enlarged guard covers the positive terms here and in (1). At Bᵢ=0 use (8) regardless of k. In all cases k+1 ≤ 2D, Cᵢ ≤ Hᵢ and (1) give the second estimate.

The [finite product argument](return-across-prints.md#a-finite-horizon-in-every-suffix) now applies with V and **exceptional** visits. Start anywhere on this prescription with V=v and put m=v. Until some address below m has more than its quota of exceptional visits, multiply V+1 by the product of the gᵢ below m each raised to its remaining quota. Initially this is (v+1)Rₘ. At a first visit of index i ≥ m even V would exceed the initial product by the guard bound. At a smaller index an ordinary step decreases the product, and an exceptional step within quota also decreases it by cancelling a factor gᵢ. Hence within (v+1)Rₘ transfers some i<m exceeds its quota. Every infinite itinerary has a suffix minimum, so either some single address with Bᵢ>0 is exceptional infinitely often or infinitely many such addresses exceed their own quotas.

This uses the same route for the depth and the incoming price. The allowance in the earlier rise estimate had to precede Nᵢ. Here even a computable function of that padding can be used, with the guard chosen afterwards. There is no claim that D itself rises on the required visits.

## 8. Limitations

The [precomputed registers](activation-order.md#2-any-finite-path) show why the local number of contractions in bᵢ by itself gives little information about their effects on projection. Equation (3) allows a comparison to supply work on every repetition. If k becomes sufficiently large, it allows an instruction to pay for its own guard. Likewise (7) can be satisfied numerically at a single address with Bᵢ>0 by taking k large. These observations are not examples of displayed cycles.

For separation the search leaves unbounded excess and the [escape D → ∞](return-across-prints.md#4-counting-bounded-visits) to handle. The next issue is whether actual residuals in successive comparisons can keep paying for the selected decoders when **one fixed proof** is used for all indicated choices of a visit. The bounds here count rounds and do not require their redexes to have that common origin.
