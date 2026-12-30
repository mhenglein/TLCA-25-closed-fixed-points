# A late supply is below a previously fixed successor

H27-0828. [Trace review](../../../../../reviews/dec27/hourly/20261227-0828/traceaudit/review.md) asks why decorating E itself in a supplied index does not invalidate (B). Such decorations really **can** survive at a first activation, see [raw test](../../../../../results/dec27/hourly/20261227-0828/central/observations.md#out-13). There is no inference Raw(Wild) clears. The claim used at (B) is fundamentally different. In particular S below is the actual index successor, not a Scott successor applied to a pair as data.

Write R(t) for the dormant raw, in which t is a free index name. Write S(t)=λd.d E (λe c.c π π box(t σ)). Each live index N occurring on the exterior, with all earlier history unmarked, has one of the following descriptions up to alpha.

* A single parameter.
* An ordinary reduct of t₀ or of Sᵏ(t₀) or Sᵏ(t) with k≥1. Here only the free name t may be pending.

This follows by induction from the literals. Internal work stays in the indicated reduct class. At a supply, substitute the supplying index's **unreduced** description for the one parameter in the old path, reduce every copy along the supplying path, and use that concatenating successor iterates is another such expression. There is no binary operation on exterior indices. The same proof gives for each active payload w an ordinary path

    R(t₀) →* w,  R(Sᵏ(t₀)) →* w  or  R(Sᵏ(t)) →* w   (k≥1).

Choose a representative per occurrence, including in partially applied generators. If a name disappears we may keep a dummy parameter in the path. Do not infer this by inspecting the syntax of w. This strengthens the usual exterior invariant by retaining the pending parameter and the strict positivity of k before substituting the next index. It uses normality of R(t) before activation. A bare substitution on R(t) alone leaves it dormant.

For (B), w was **already** active before the supply t := N*. Mark any site in the supplying N, obtaining N*. Fill exterior names by any Wild assignment ρ. Its resulting index y=N*ρ reduces to an arbitrarily decorated t_j by the ordinary normalization lifted from this decorated source. At a pending occurrence the two paths now have the following **identical decorated source**, where none of the previously fixed S constructors or R syntax has this new mark.

    R(Sᵏ(y)) →* w[y/t]                           by Path.supplied
    R(Sᵏ(y)) →* R(t'_(k+j)) →* clean              by choice of reductions

For the second path normalize y in every copy. At the innermost successor the only use is y σ inside its second component. Project to its numeral. Whatever the mark on y does, it stays inside the second component. The guard E of this successor is a **separate clean constant**. This successor now has its entire normal outer pair clean except for possible marks on its numeral. Repeat to the outermost successor. Thus t' is Safe. The numerical dispatch lemma applies. For the other two descriptions of w the new substitution is immaterial. This square is valid for *any* late annotation, including the reviewer's E′, without assuming that reducing under t in w preserved a visible guard or that it can be undone. By decorated confluence and preservation of absence of live boxes, w[y/t] has a clean descendant. This holds pointwise for all ρ.

After the particular marked supply, use the all-Wild property on that recipient and its descendants. Internal steps preserve it by substitution then confluence. A further substitution composes Wild assignments, since the argument still reduces to some decorated t_j under every Wild filling. Even copying the recipient cannot mix it with another payload, since payloads are confined to atoms. The endpoint contradiction is the protected S root at the same D-side atom as in activation.md. The proof never changes annotations on an old step after the fork. The marker is present at the cut before the supply and all copies are obtained from that source. In the first displayed square the old open path contains no such marker before substituting y, so substitution propagates that marker to exactly the indicated free occurrences, with colors lifted.

If k=0 and the initial description is R(t) with a genuine free t, the second path fails: y π may be E′. This is precisely why (B) excludes dormant recipients. Part (A) uses only marks in the numeral in that case. No claim is made for a previously marked successor's own E.
