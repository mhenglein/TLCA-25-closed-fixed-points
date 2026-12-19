# Two closed tests determine how a protected return can shorten

19 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7859966035) · [Full levels](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7860023126) · [Two tests](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7860061309) · [Review and checks](../reviews/substituted-displays.md)

Use the installed tagged list of [Meeting prefix](meeting-prefix.md#1-a-tag-with-a-known-origin). Write δ(x) for the least number of field choices on a reduction to the protected call P, with ∞ for absence. Let Ω = (λv.v v)(λv.v v) and I = λv.v. Suppose a template W agrees with the nth iterate on **two** closed inputs, n ≥ 0.

    W(Ω) =β Bⁿ[Ω],                   W(Ω I) =β Bⁿ[Ω I].

Then for **all** closed u, even divergent ones,

    δ(W(u)) = min(δ(W(Ω)), n + δ(u)).                                   (1)

The first entry is also the depth with the parameter left free. There is no charge for how much computation the template does, how many times it uses its parameter, or the conversions at the two test inputs. The formula concerns actual forward reachability, which in general changes under β. It works even if the two proposed points have already merged.

There is a second result for **any surrounding context** in §§5–7. Inserting any closed terms admitting a field gives the same kind of minimum up to **four choices in total**. At a first exit one changed input must by itself account for almost the entire delay. And if P and S differ, every operation taking the two fixed classes to fixed classes is constant or a projection, at every finite arity.

These are ordinary proofs. [One projection lemma](../reviews/substituted-displays.md) also has a Lean stdin check. Neither the distinctness of P and S in the full schedule nor the [unrestricted spectrum](../research/problem.md) is settled.

## 1. What is demanded at a return?

All terms are finite, with fresh binders and pure β. Allow extra ambient names kept free. Recall the syntax, applications to the left.

    J = λu v.u v                  K = λu v.u              C = λu v w.u w (v w)
    D = λr q.q J I I I (q J C K I r (r r q))
    P = D D Q                    B[x] = λa.a D (f f g a t₀ (a x) (g f g a t₀)).

Here Q is the normal Church tree with arguments for application,C,K,I in that order. It represents (C I I I (K I I)) R, with R the [forward bracket compilation](../formal/FrontierResearch/Generator.lean#L52) of λe x.Bₑ[x], the expression with e in the tag position instead of D. With the actual normal generators f,g a front block at a stage takes six head steps, puts a print at the root and moves the original wrapper into the new first child. A back block at a terminal takes four and adds a last child with a print. A finished field has its outer binder and rigid head a, normal tag D and such a finite tree of stages with literal generators and normalized indices. Each stage has a wrapper a Y. The payload Y can be arbitrary.

By [field reading](nested-cuts.md#1-the-list-and-the-new-terminal), every reduction from a finished field extends to another. In any such extension each original wrapper survives once with a reduct of its payload. Other wrappers come from prints, all representing the default S in this program by the links before separation. Every spelling of S can be finished and all the payloads of any finished spelling again represent S. Indeed join to B[S] and complete on that side. Thus S is **full**. Depth at least zero imposes no requirement. Depth at least m+1 means reaching a finished field with **every** payload of depth at least m. Full means every finite depth. At each m this test is β-invariant by confluence, completion and the same reading, by induction. In particular every finished presentation of a passing term passes.

A **display** at depth d follows one wrapper per field for d fields, ending at literal P. Each field is obtained by reduction and we keep all enclosing names free. At d = 0 require just reduction to P. A child in the same field costs no extra choice. We have P →* B[P] by the two traversals. Consequently attainable display depths form an upper interval.

### Lifting a reduction

Use templates W with any finite list of parameters zᵢ and specialize at closed terms uᵢ. Lift a path out of W(u) back to W(z) by the [neutral masks](closed-images.md#2-selecting-a-predecessor). Its endpoint is the concrete target with disjoint subterms replaced by expressions zᵢ M₁ … Mₖ. All parameter occurrences lie in these masks, and each mask specializes to a term reducing to the concrete piece it hides. Keep the initial copies whole, ignore work inside them and absorb an application into the mask whenever a masked operator supplies its binder. All other steps replay by substitution with the current local arguments. This proves the assertion by induction, including under binders. In particular a mask with no arguments can cover only a closed subterm.

At the all-Ω filling each mask is Ω with a stack. Its head can never supply a binder, even after local substitutions. Conversely a path out of W(Ω,…,Ω) can be lifted keeping the original Ω's marked intact, just omitting their stuttering steps. In a finished field no such mark can be exterior to the payloads. The closed prefixes f f, f f g, g f and g f g admit binders, the longer spines contain the local name and the generators and other prescribed data are normal. P too has no Ω. Thus all-Ω displays and all finite depth witnesses lift openly, leaving the unconstrained payloads arbitrary.

### Three boundary cases

Suppose W(u) →* P and lift to the masked P. Write W₀ for the all-Ω filling. Then

1. If W₀ has depth at least two, W(z) →* P.
2. If W₀ =β B[Ω], the hit is impossible.
3. If W₀ =β Ω, then W(z) →* zᵢ and uᵢ →* P for some i.

Here are the checks, including the rôle of the passive D. Until the first demand for an opaque piece, weak head computation follows the intact path with the same stack outside the masks. A missing part of the head spine itself also blocks. A reduction to an abstraction requires success on this path by weak head factorization.

The outer traversal Q J I I I has the entire second traversal as a pending operand. Each application node uses J to activate its two children successively as operators on the continuation. Every leaf acts as I and every leaf kind occurs. Hence the entire tree, all four initial binders, J and each of the three supplied identities are demanded. In the second traversal the prefix C I I I (K I I) gives I and tests all of the supplied J,C,K,I before the decoded result is applied to the tag and recursive arguments. In particular C I I I reduces by head computation through I I (I I), and K I I returns its first identity. The discarded leaf in the code was tested in the first traversal. There is a single source Q for both traversals.

If a field is possible, the connecting spines and this data are intact. Finish the decoding under the binders before supplying the last two operands. The tag is supplied by the bare r from the first D and the second D substituted there. It must admit normal form D by the permanent head and the field requirement. A missing r or any damage in that second D is impossible. All possible damage is now inside r r q in the **first** D. Its instantiation gives the payload of the original wrapper. With two levels this payload must give a field. The whole call, its operator spine, the operator r and q are required, and the other r supplies the next normal tag. This proves 1. One level alone fails. Replace r r q in the first D by z r q. At λr q.r r q reduction under the binders restores P, whereas at Ω we get B[Ω D Q], with just one level.

For 2 the original payload of this opening must equal Ω. Indeed the original Ω from B[Ω] cannot meet a fresh print in a finished join, since the latter admits a binder. Every subterm of r r q contains a local variable. Thus every mask there has a positive stack. Its Ω cannot emerge as bare Ω. The application to its first operand persists whenever the mask survives, since its operator cannot give a binder. If all masks disappear, the same exterior reductions work with the concrete pieces restored. That would reduce the intact recursive P to Ω, impossible by confluence. This includes the case with no masks.

For 3 the first missing head part must leave bare Ω, since every reduct of Ω is Ω. With no missing part one would get an abstraction. Even a single pending operand at the missing head rules out bare Ω. The only closed subterms of P are the whole P, D D, the two halves D, Q and the indicated constants J,I,C,K in D. To see the assertion for Q, each proper tree piece uses an operator variable and every suffix abstraction below the first binder still uses the application variable. The proper binder bodies in the constants also use local names. The self-application and its operator have pending operands. The passive D is data until the field, and Q and the demanded constants are used with pending operands by the two traversals above. Thus only a mask at **the entire P** with no stack works. Its specialization gives the asserted reduction from uᵢ.

### Where the exact target matters

Take the next presentation after the waiting binder has been supplied,

    R₂ = Q J I I I (Q J C K I D P).

In the second Q only, replace the discarded I leaf in K I I by z i, where i is the local I variable. At I one recovers R₂. At Ω the damaged term still reaches B[P]. But openly it cannot reach R₂.

Indeed the number of weak head steps to the first binder cannot increase under reduction and strictly decreases on a head step. For the first assertion induct on that number. An internal step projects across the first head step to zero or more internal copies or ordinary steps at the successor, to which one applies the smaller bound successively. A binder stays a binder. Here the length is unchanged by the edit, since the leaf is discarded. Hence the first head step cannot be taken in reaching R₂, by exact head factorization. The last operand would have to reach the intact second traversal. Its own head length is likewise unchanged, so again its first head step cannot be used. Its normal operator Q with the edit would have to reach Q, impossible. This example concerns the **specified intermediate target**. It does not contradict 1.

## 2. Through any number of fields

**Same depth.** If W(u) has a display of depth d and W₀ has depth at least d+2, W(z) has a display of depth d. In particular if W₀ is full the set of display depths is identical at all fillings and at free variables.

The base case is §1. For the positive step first lift the path to the concrete finished field, with its chosen wrapper. At Ω the masked field can still reach a finished field, by invariance of depth. In that reduction ignore all internal work in surviving masks. They can only be inside payloads at the end by §1, since the argument stack from a marked Ω uses only left edges, whereas entry to a payload is a right edge. Erased masks need no work either. An enclosing substitution still acts on a mask's operands.

Replay this exterior path in two ways.

* With z free it still gives a finished field.
* Restore the concrete pieces hidden by the original masks, applying local substitutions along the way. This gives a reduction from the **intact original field** to another finished field. Nothing is required of a restored piece in a final payload.

By field reading, the original selected wrapper persists as an exterior wrapper on this last path. Accordingly no mask could have covered it. A whole mask would be erased or finish strictly inside a payload. This reasoning allows damage in a generator used as first operator, including in a part of its program which becomes a new payload. It makes no claim that such a generator is itself normalizable to f or g.

Leave the selected wrapper's payload untouched throughout the exterior finishing. It was at the argument of the permanent name a and travels whole, so this changes only that payload. Call it V(z). Then V(u) reduces to the original concrete payload and V₀ has depth at least d+1. Apply the induction hypothesis there and prepend the open exterior. The reverse implication for any filling follows by substitution. This argument also gives the positive step **with just one level guaranteed**, up to the point of descending into V. In that case V₀ is a payload of a finished W₀ with no numerical depth asserted.

The loss of a level in the counterexample of §1 can occur arbitrarily far down. Put the example under d literal B layers. At Ω it has exactly d+1 levels, using persistence of each original. If P and S are separate, no other choice gives a display, since every fresh print represents S. Even without separation, the chosen sequence of original wrappers cannot end at P openly.

## 3. Several parameters and incomplete branches

Permit Ω as a leaf of a tree of fields. Require W₀ to pass through every finite height m. At height zero accept anything. At height m+1 allow a reduction to Ω or require a finished field whose every payload passes at m. We call stops at Ω **defects**. The test at each m is β-invariant as in §1. This permits infinitely many defects and infinite branches. For example a finite presentation ending only in Ω or full leaves suffices.

Lift each such presentation by §1. Each defect strictly before the height cutoff is then either the literal Ω or a bare zᵢ. Indeed a surviving Ω mark in that position must be the whole Ω. Let lᵢ be the least depth of a leaf zᵢ among these finite lifts, or ∞ if absent. Then

    δ(W(u)) = min(δ(W₀), minᵢ (lᵢ + δ(uᵢ))).                            (2)

An empty minimum is ∞. One can compute all lᵢ up to any fixed finite cutoff on this promise by finding and lifting a presentation one level deeper. In general it would be impossible to decide finiteness of lᵢ. Use a recursive chain which at level j supplies z if a machine has halted within j steps and otherwise supplies a field B with the next call as old payload. At Ω it passes every height. The ordinary finite simulations give the presentations, and independence below gives a variable defect exactly on halting.

**Independence of the presentation.** At every m the multiset of pairs (depth, literal defect) at depths strictly below m is determined at free z, including the constant Ω. Join two open presentations and complete through height m. Each old wrapper survives, all additions are full, and a full position cannot contain a defect down any chain of finished choices. A defect itself cannot give a binder, and different defect labels are inequivalent. Thus defects must correspond with no change of depth or label. The same comparison without labels applies at the all-Ω instance. One can also prescribe any open finished field in advance. Each payload at Ω then passes every height test by β-invariance. Lift its presentations inside that field. The same comparison just partitions the defects among the old payloads, subtracting one from their depths. These arguments concern finite witnesses separately and do not require an infinite joint reduction.

**Proof of (2).** All finite upper bounds hold by open lifting and substitution. For the converse take a concrete display at depth d. Full W₀ is §2. For W₀ equal to Ω, at positive d the entire first binder must be masked or W₀ would admit a binder. This mask can only be a bare variable since a positive stack cannot give Ω. This yields W(z) →* zᵢ and the concrete display from uᵢ without a lost choice. At d = 0 use §1 case 3.

It remains to consider a field with at least one defect. At d = 0, if there are at least two complete levels, §1 case 1 would give a full W₀, a contradiction. Otherwise there is a defect at the first field. By the same masked opening as in case 2 there can be just one, since every fresh addition is full. Its old payload must be Ω up to β, contrary to case 2. For positive d apply the one-level argument in §2. In the open field descend at the selected V with remaining depth d−1. To compare any particular defect, lift the all-Ω presentations in every payload through a common finite height beyond it. A contribution from V₀ gives an open display by prepending the field. A contribution from a variable at a defect gives one from the same variable one level deeper by independence. This proves the lower bound by induction on d.

**The two probes.** In (1) the first probe gives one defect at depth n. If it were constant Ω, at Ω I the same presentation would still have just that defect, all other branches remaining full. Compare with Bⁿ[Ω I]. Neither Ω nor Ω I can give a binder and they are inequivalent, since they only stutter. The defects would have to coincide. Thus the defect is z, proving (1), including n = 0. Without the second probe the constant template Bⁿ[Ω] shows the other possibility. No law for arbitrary open arguments was assumed in (1).

## 4. What can pay for the first exit?

Consider the total negative schedule of [Terminal forks §5](terminal-forks.md#5-the-alternative-actually-reached-at-a-first-disagreement), including padding N at least the number of parallel rounds on the old restriction b. Assume a merger. Take any minimizing instruction with input x and write

    d = δ(x),                   L = N+d,                    h = min δ(raw).

We use the following consequences of the cited proof. The actual fixedness comparison specifies one repeated choice. A shortest display first disagrees with it after k < d choices. At that field there is an alternative with early spelling A and later spelling Z, with enclosing names free, satisfying

    A →* Z,              δ(A) ≤ d−k−1,              δ(Z) ≥ h ≥ N+d+5.       (3)

In particular this is one of the alternatives **already present** in the prescribed field, with a path to Z from a raw print on the other side. This uses the three-choice normalization allowance only to exclude a fresh exit. The early spelling has the full saving of k+1.

Try to explain the change by arbitrary substitutions in one template W as in §3. Even allow the following orientations, with no cost on either arrow.

    W(u) →* A,                          Z →* W(v).                         (4)

There must be a **single** parameter i with

    lᵢ + δ(uᵢ) ≤ d−k−1,                lᵢ + δ(vᵢ) ≥ N+d+5.                (5)

Indeed δ cannot decrease on a reduction. The constant entry in (2) is at least δ(W(v)), so attaining the first bound requires a variable entry. All entries satisfy the second bound. If uᵢ reduces to vᵢ, even with unbounded duplication elsewhere, that change alone must cost at least N+k+6 parallel rounds by [one opening per round](meeting-prefix.md#4-the-first-exit-of-an-approved-input).

**A constraint on which approvals can occur.** If uᵢ is a reduct of any instruction input xⱼ with padding Nⱼ, then

    Nⱼ ≥ N + k + 1 + lᵢ.                                                   (6)

This is just L ≤ Nⱼ+δ(xⱼ) ≤ Nⱼ+δ(uᵢ). Thus one cannot explain (3) by substituting reducts of the trial itself or of any set of no more expensive trials, no matter what changes follow in those parameters. Here the costs of trials are their actual paddings. The argument also excludes at the selected entry every reduct of a raw print, by h alone.

The result iterates. At any pair uᵢ,vᵢ with (5) use another template with the orientations in (4), now towards uᵢ and away from vᵢ. The new inequalities have the sum of the two leaf depths in place of lᵢ. One can continue down a single branch, with the **total** of these depths at most d−k−1. So even a possibly infinite tree of such explanations fails if every infinite branch accumulates unbounded depth and every leaf either costs fewer than N+k+6 parallel rounds from left to right or comes on the left from an input violating (6) with the accumulated depth. There is no sum over siblings or over numbers of substitutions. As always, a join with A in place of the first arrow of (4) would need an additional bound.

### The stream test

Use the [growing alternative](instruction-order.md#6-one-comparison-giving-large-alternatives-without-an-unfiltered-seed). Write H for the approved D D Q′ there, s for its positive integer speed, p for the outer padding dₗ and q for dⱼ. At the kth alternative take the following template.

    W(t₀,…,tₖ) = Bᵖ[Y(⟨t₀,⟨t₁,…,⟨tₖ₋₁,Z(tₖ)⟩…⟩⟩)].

At k = 0 use Z(t₀) alone in Y. Here Z(v) is the stream v,Bˢ[v],B²ˢ[v],… and Y advances its stream one cell on its old choice, putting Bᑫ of the indicated cell in the auxiliary. The untouched positions are full. With all tᵢ set to Ω, every finite height therefore passes §3. Expose the controller and pair projections only as far as that height. At cell i < k there is a defect at p+i+1+q. At i ≥ k there is a defect at p+i+1+q+s(i−k), supplied by tₖ. These are all defects by reading these presentations. Thus lᵢ = p+i+1+q for every i ≤ k.

The early values are all H. The later values are B^(si)[H] at i = 0,…,k. The minimum over variable contributions is the same at the two ends in this example. Indeed δ(H) = 1+h by the cited computation, and δ(Bʲ[H]) = 1+h for all j by the original slot and fresh prints. Thus the display depths **agree exactly**, even though the prescribed comparison carries at least sk(k+1)/2 active tag positions. The same equality holds replacing H by any closed term t with δ(t) ≤ 1+h, since the first component stays t and later powers cannot improve its depth. This last calculation asserts no approval of the changed stream.

For contrast use [one unfiltered seed](meeting-prefix.md#5-a-late-split-with-just-one-unfiltered-seed). The reader selects cell 2n after twenty literal layers. Take independent parameters for the 2n cells and the last stream seed. With all Ω the pair projections give B²⁰[Ω], and openly the only defect is the final seed at depth 20. Earlier cells are dropped by those projections. The early and late seeds are P and B²ⁿ[P]. Their depths are 0 and min(2n,1+h), since a fresh choice can enter any print in one field. The threshold there gives h ≥ N₁+n+26, with N₁ the padding of the negative trial and n > N₁+12. Thus 20+δ(B²ⁿ[P]) ≥ N₁+n+26 = N₁+d+5, while 20 = d−k−1 for d = n+21 and k = n. In fact the reader's constant entry is 1+h, by the twenty literal layers and the bare Ω at the selection. Hence the two actual minima are 20 and 1+h, using h ≤ N₁+n+31 for the latter. So (5) can indeed locate a large change in **one** seed. This control uses a seed which was exempted from the negative rule.

## 5. Arbitrary contexts of whole fields

We can dispense with the test on W₀ when the **inputs themselves** expose fields. This also gives a way to use the first-exit bound without knowing what happens to any other output on inserting zeros.

Take any context G with finitely many parameters and arbitrary sharing, even one which makes no field on some fillings. Write G(B[z]) for simultaneous insertion of B[zᵢ], with fresh distinct zᵢ. Define

    c = δ(G(B[Ω])),
    jᵢ = least j such that G(B[z]) displays bare zᵢ after j+1 choices.

Use ∞ if absent, and keep local names free. A display to zᵢ has the same convention as one to P, only changing its terminal. Consider closed inputs Tᵢ of the form

    Tᵢ = λa.a D Mᵢ(a),       Mᵢ(a) →* a finished root stage at a.             (7)

Thus Mᵢ need only reduce to the **stage**, with no bound on the number, cost or contents of the exposed slots. It need not itself begin with a generator. Then

    δ(G(T)) = min(c, minᵢ (jᵢ + δ(Tᵢ))).                                  (8)

In particular for literal Tᵢ = B[uᵢ] one can use 1+δ(uᵢ) in place of δ(Tᵢ). The constant c already allows every fresh exit. Compare the [full-depth test for two labels](independent-copies.md#1-the-depth-formula), which asks for all choices through a finite height.

### Where the input can act

Keep just Mᵢ(a) as an opaque occurrence with argument a, leaving the binder, rigid head, tag and applications outside. Write Mᵢ(r) when the argument has changed. The occurrence cannot supply a binder under **any** substitution. Indeed it reduces to the installed stage with receiver r, which has no abstraction reduct by the same front blocks as at a variable. They never consult the receiver.

In an actual reduction skip steps inside an outermost such occurrence and carry it along whole. At every step its concrete content is a reduct of the indicated Mᵢ(r), expanding any further occurrences in r. This assertion is preserved by substitution, including when r itself has changed under a binder. A redex crossing an occurrence as operator is impossible. Thus the exterior replays with any of the expressions (7) at the marked places. The same argument on a receiver reaching a bare free variable gives that variable for every such replay, since no mark fits at the endpoint.

The only possible hit by a mark on required syntax of a display is at a **whole root stage**. Here are details for a reduct of Mᵢ(r), allowing arbitrary payloads and occurrences in r.

* It cannot reach a binder or a variable head, even with operands, since the installed stage forever takes weak head steps. This excludes all normal data, rigid spine pieces, proper stage or terminal prefixes with a binder reduct, and all subterms of P. The nonnormal pieces D D and P both have binder reducts.
* A finished stage at index k always retains k. The terminal Gₖ at that index (here Gₖ denotes g f g a tₖ) finishes to a terminal or a nonempty tail, and a nonempty tail stays nonempty. Compare any proposed hit with Mᵢ(r)'s indicated finished reduct after substituting r. Join and finish on the side of the hit. The comparison starts on the other side with an installed root stage at r.
* At a finished stage stop there are six operands, hence a whole number of front blocks have passed. The initial receiver r is forwarded to the receiver position and the numeral remains t₀. Thus k = 0 and r →* a. At a four-operand stop for a terminal the **second** operand is t₀, whereas the terminal needs g. The normal forms differ. A nonempty tail application has seven operands with binder at the head of the spine, whereas the stage stops run from six to one. These comparisons use exact weak head factorization. They also rule out a hit on the entire tail after first expanding it.

Take the first hit along the display, after j previous choices. Every preceding field can be replayed with the selected chain intact up to that stage. Finishing the receiver to a is possible on replay. An untouched mark in an unselected payload imposes no requirements. The selected stage itself can therefore be replaced by the initial stage from any new input at that position.

In the **concrete** display we can replace r by a with no extra choices. In fact r →* a, so no reduct of r can give a binder. Mark copies of r in the path from Mᵢ(r) to the stage with its selected continuation and omit their internal steps. Every surviving mark reduces to a. In the required syntax it can therefore be only the literal a. The normal pieces give no other such term, the wrapper application a Y cannot lose its operand, and stages and tails cannot reach a. The last P is closed, with all local names chosen fresh. Replacing every copy by a thus preserves this suffix display. Restoring the binder and tag gives

    j + δ(Tᵢ) ≤ the original display depth.                              (9)

This use of the receiver needs no price for normalization.

### The minimum

If there is no hit, replay with B[Ω] gives the same depth. At a hit, replay instead with B[z] and the original slot gives zᵢ at depth j+1. This and (9) give the lower bound.

Every display in G(B[z]) ending in zᵢ must have a hit, since the variables were inserted only in the marked portions. At the first hit restore a as above, this time with terminal zᵢ. A fresh print is closed and cannot supply this variable. An old payload at a literal B[zₖ] is just zₖ. Thus k = i and the hit was at the very last field. Replaying with T there lets us append any positive-depth display of Tᵢ, giving the variable upper bounds. Every Tᵢ starts with a binder, so its depth cannot be zero.

Finally consider the constant bound c if finite. A witness without a hit replays unchanged. At a hit after j choices there must be a fresh exit from the corresponding B[Ω]. Its cost from there is at least 1+h, with h = min δ(raw). Any Tᵢ in (7) can take any such fresh exit in one field. Expose the stage, descend as needed to the address by front steps and use the indicated front or back there, with the same successor normalizations as in the raw choice. So this upper bound also holds. Equivalently, for the fresh exit with a particular unnormalized address one may follow newly inserted fronts from t₀ to form its entire successor spine before normalizing any of it. This proves (8) and the assertion about literal fields.

## 6. Unbounded weak head work in one pass

For terms m,n write m R n using the following inductive rules.

* Relate a variable to itself and use structural rules at applications and binders.
* After m R n allow a weak head contraction n → n′ to give m R n′.

A weak head contraction works along the left spine and never under a binder. This permits any number of them at a given node **after** the work on its children. There is no structural restart under a newly exposed binder. One pass includes any individual parallel round.

**Projection.** If m R n and m →* p, there exists q with n →* q and p R q. In fact a parallel round on the m →* p side gives a parallel round on the n →* q side.

For the parallel assertion induct on R. Substitution of related terms preserves R by induction, using stability of a weak head step under substitution. An abstraction at the source relates only to an abstraction with related body. Thus the structural cases include the case of a root contraction by simultaneous substitution in the two lower boundaries. In the last rule project the final weak head step over the parallel round supplied by induction. It is consumed or remains a single weak head step. At the head redex this follows by substitution in the body and operand, and with further operands by induction on the spine. Append that one step if present. Iterate along the path. The [stdin check](../reviews/substituted-displays.md) proves these projection and substitution assertions with the repository's pure reductions.

**One field in total.** For the tagged list,

    m R n    implies    δ(m) ≤ δ(n) ≤ δ(m)+1.                              (10)

For the upper bound project over the displayed reduction to d nested fields ending at P. At P the two D's and Q are normal. The structural work can do at most the step D D exposing the waiting binder. The rest of the pass is a weak head prefix up to the first binder. Each such prefix completes to literal B[P]. Indeed after supplying Q in the first two steps, temporarily use a fresh w for the recursive argument P. The prescribed decoding reaches B[w] and therefore by [exact factorization](../formal/FrontierResearch/WeakHead.lean#L284) can go through the first weak head binder on the way. The head prefix does not consult w. Restore P.

To isolate this calculation, follow the path to the terminal in the source of the projected pass. Strip trailing head rules and descend by the structural premises. This leaves one premise P R T. Replace it by w R w. Every later head rule still works. The terminal is the immediate payload of a permanent wrapper, whose local binder is protected in turn by the next outer wrapper or the unapplied outermost field. No head rule on a proper ancestor can enter it. Complete the exterior to finished fields with w retained and restore T there, then complete T to B[P]. For d = 0 use just the terminal calculation. This proves (10). The other direction follows by prepending a reduction.

### All spellings with fields

Let Xᵢ be arbitrary closed terms admitting finished fields. The context G is unrestricted as in §5. Use

    m(G,X) = min(c, minᵢ (jᵢ + max(1,δ(Xᵢ)))).

Then

    δ(G(X)) ≤ m(G,X) ≤ δ(G(X)) + 4.                                      (11)

First expose the weak head binder of each Xᵢ. In its body use weak head steps to expose a Eᵢ(a) Mᵢ(a). This is possible by factorization of a field reduct. We have Eᵢ(a) →* D and Mᵢ(a) reduces to a finished stage. Normalize just these tag arguments. This gives terms Tᵢ as in (7), with

    δ(Tᵢ) = max(1,δ(Xᵢ)).

Indeed every **positive** display can take both deterministic prefixes first by exact factorization and the tag must then normalize independently. A zero display can first be extended by the canonical opening at P. Thus (8) gives δ(G(T)) = m(G,X), proving the first inequality. By (10) the second weak head pass costs at most one on the entire context. Simultaneous normalization of the disjoint Eᵢ costs at most three by [the tagged normalization argument](meeting-prefix.md#1-a-tag-with-a-known-origin) using [boxes](nested-cuts.md#3-the-terminal-in-a-normalization). This holds also under binders. Applying (10) to the first pass as well would give five.

To save the first unit mark the closed Xᵢ's until they supply an applied binder. At that use the actual abstraction reduct can be reached from the first weak head binder by factorization. Omit the internal steps until then and replay using this binder. An unopened mark at the displayed endpoint is still closed. In required syntax it can only be a whole selected field or the terminal P.

* No Xᵢ has a normal form since its finished field has a stage with an endless weak head computation. This excludes the normal pieces. The closed proper prefixes f f, f f g, g f and g f g expose at least two binders, incompatible with the field head at Xᵢ. Longer spines and wrapper applications involve a local name.
* The proper D D inside P has head arity five after one binder. Xᵢ has arity two there. These head forms persist. Thus that proper site is excluded as well.

If every unopened mark is off the selected chain, the binder exposures therefore cost zero, and the last two charges give four. Otherwise stop at the first unopened mark on that chain. The suffix is a display directly from Xᵢ. The prefix from G(X) can leave this copy of Xᵢ **untouched**, ending at the root or in a permanent wrapper. This follows by the same replay, restoring the original X's and doing work in a marked copy only at its first use as operator. The argument allows a different copy to have been applied earlier.

Project the chosen paths Xᵢ →* Tᵢ in all original positions over this last prefix by ordinary residual squares. At the untouched endpoint copy they project to exactly the chosen path. In detail, for one source contraction the copies of its mark travel through disjoint steps and substitutions, with no interior contraction on the untouched lineage. Substitution into a closed copy does nothing. Thus at the specified occurrence the projected round does just this contraction. The opposite projection carries the same untouched lineage of the resulting closed term. Iterate on the finite source paths, idling at positions already finished. At the endpoint after each round the copy is protected by the original wrapper, which stays whole through any incomplete exterior blocks. Completing the exterior keeps the final Tᵢ. This argument uses the indicated residual squares, not an arbitrary confluent join. Append the suffix from Tᵢ, which costs at most one more choice than the original suffix, including when that suffix had depth zero. This proves (11).

### A positive charge can be necessary

Write H(a,Y) = f f g a t₀ (a Y) (g f g a t₀) and take

    X = λa.(λr.a r H(a,Ω)) D,
    U = λr m q.q J I I I (q J C K I r (r r q)),       G(x) = x U Q.

Thus X reduces to B[Ω]. But G(X) reduces to P. After the first contraction, reduce under λr to obtain (λr.U r H(U,Ω)) →* D, leaving the operand D alone. So δ(G(X)) = 0. In contrast G(B[Ω]) reduces to B[P] and cannot reduce to P. Before supplying Q the only two-operand stops have penultimate operand U or H(U,Ω), neither able to give D. After supplying Q the term is R₂ of §1, strictly closer than P to its first binder on the weak head path, so cannot reduce back to it. Thus c = 1 and m(G,X) = 1. One can replace Ω in X by S and get a genuinely fixed input with the same saving. The initial two-operand stops in this argument refer to the G(B[Ω]) comparison, as required for c.

## 7. Consequences for the count

**Unrestricted contexts at the first exit.** In (4) now take W to be absolutely any context and suppose just that each uᵢ and vᵢ admits a finished field. There is no requirement on W₀ or on fixedness of the components. Use the common c and jᵢ of §5 for W. By (3) and (11),

    m(W,u) ≤ d−k−1+4,                   m(W,v) ≥ N+d+5.

Consequently a single i satisfies

    jᵢ + max(1,δ(uᵢ)) ≤ d−k+3,          jᵢ + max(1,δ(vᵢ)) ≥ N+d+5.        (12)

The vᵢ entry must use δ(vᵢ) > 1. Even an arbitrarily large number of simultaneous replacements of whole terms with fields must move one display depth by at least N+k+2. In particular if uᵢ comes by reduction from an instruction input with padding Nᵢ, then

    Nᵢ ≥ N+k+jᵢ−3.

This follows as for (6). In particular no substitution involving **only** reducts of inputs with paddings ≤ N can account for this exit when k ≥ 4. There is no computability assumption on how the surrounding context or the changes are chosen. An arbitrary context could of course return the very early alternative itself from a parameter. Then the restriction falls on that parameter.

**Operations on the two proposed classes.** Assume P and S are distinct. For any fixed inputs Xᵢ, δ(Xᵢ) is finite precisely at the P class. A spelling of P can be joined and completed along its canonical old choices. In a spelling of S every payload again represents S, excluding a display. Thus (11) gives for **every** G

    G(X) has a display   iff   c is finite or some jᵢ is finite with Xᵢ =β P.

If G(P,…,P) is fixed, at most one of c and the jᵢ's can be finite. Indeed c finite gives an open display to P from G(B[z]) by lifting the Ω filling. A finite jᵢ gives an open display to zᵢ. Two distinct such displays can be brought to one finished prefix with **different, incomparable** terminal positions. To see this, join the open presentations. A bare variable at a permanent wrapper is retained. The P terminal may have to be opened further, but can be completed at its own position through its old choices to a new P. A distinct fresh variable cannot occur in any reduct of a closed P, and one variable cannot have any other terminal inside it. This excludes agreement through the shorter route, including at depth zero.

Now put P for every variable. The result represents the fixed G(P,…,P). Each split has at most one payload outside S, by comparison with B on that fixed term. After entering S no display can occur. Two incomparable P terminals are therefore impossible. In particular a closed operation total on the two fixed classes with fixed outputs induces only a projection or a constant. Even if fixedness holds just on a subset containing the all-P tuple, the same restriction holds on that subset.

Neither conclusion decides separation. At a first exit it remains possible that substitutions into a **part** of a term which has no finished field cause the whole change. For instance with V(z) = z I, replacing λw.P by λw.Bⁿ[P] changes neither input's display depth (both infinite) and changes the output depth from 0 to min(n,1+h). These inputs themselves have no field. The next question is whether a change of this kind at a minimizing exit needs to involve a later or more expensive **approved input**, even when the stored program is still waiting for its arguments. The original problem remains **open**.
