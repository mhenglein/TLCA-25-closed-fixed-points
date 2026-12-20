# Observations outside the first argument of Ω

[Route C](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/151#issuecomment-7893345272) · [Problem](../research/problem.md) · Ordinary proof sketch

The [tree example](route-c-payloads.md) passes the
[finite observation test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7893154029).
Here is a stronger test that it fails. All reductions are pure β.

Put δ = λd.d d and Ω = δ δ. In every literal Ω w ignore the
whole operand w. In Ω w u this still leaves u visible. Ignore
these positions even under lambdas. Write P ≈ Q if P,Q have
reducts identical outside ignored positions, up to bound renaming.
This comparison is auxiliary. Fixed points are counted modulo β.

Let D₁ = ⋂ₙ im Fⁿ and D₂ = ⋂ₙ Fⁿ(D₁) on closed β-classes.
Take closed H and X,Y in D₂ with H X ≉ H Y. **If the fixed count
is finite**, for every finite list of closed terms M₁,…,Mᵣ,
some reduct of H X has the following property forever afterwards.
Every further reduct contains disjoint visible occurrences of
reducts of all Mᵢ. Only the roots of these occurrences need be
visible. Repetitions are allowed. Failure gives infinitely many
fixed classes. Neither X nor Y has to be fixed.

## Two substitutions

Literal agreement outside ignored positions respects substitution
of agreeing arguments. An ignored operand cannot supply a lambda to
the outside, and Ω only stutters. Thus any step on either side
can be matched on the other, doing nothing inside ignored operands
and contracting corresponding redexes elsewhere. Consequently ≈
is an equivalence by confluence at the middle term, and compatible
with application. One can advance either witness to any cofinal
sequence while maintaining literal agreement outside ignored positions.

Say a free variable is hidden if all occurrences are ignored.
Once hidden it stays hidden by the same argument. Suppose T(a,y)
can hide y by reduction and T(x,b) can hide x, with a,b closed.
Then **T(x,y) reduces to a term hiding both**.

Indeed lift the first reduction to the open term. The resulting
open reduct agrees with the target except at disjoint subtrees
where the open side has a spine x U₁ … Uₛ, s ≥ 0. Start with bare
x. Skip steps in a masked subtree, enlarge the spine to include
an application if its operator is masked and supplies a binder,
and otherwise replay by substitution. This is the ordinary
[mask projection](../formal/FrontierResearch/BohmView.lean#L80).

A target Ω w hiding y might have a changed head in this lift.
Replacing any nonempty disjoint set of subtrees of Ω by x spines
makes it reduce to an x spine. To see this, a modified δ is either
already x-headed, or after application gives an x spine or
u B where u is the supplied operand and B is x-headed. Applied
to B, any possibly modified δ gives an x spine. Thus if the first
half changed, apply it to the second and use this observation.
If only the second changed, first duplicate it with the intact δ.
This accounts also for masks of either occurrence of d under λd.

Handle the outermost ignored operands. A mask covering Ω w
already covers its y's. With a changed Ω reduce as above, covering
the whole application by an x spine. With an intact Ω leave w
alone. Any remaining y outside these regions must lie in a mask.
So every y is ignored or within an x spine. This condition persists
by substitution and reduction since a free head never contracts.
Lift the other axis symmetrically and join the open reducts.
An outermost visible x or y is impossible, since its covering
opposite head would itself be visible higher on the spine.

## Using finiteness twice

Take the [normal decoder and seeds](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/21a3509302577dc1b384559b953d516376cfcd5f/notes/switch-perturbation.md#5-what-survives-for-arbitrary-operators)
with R z Q = F z openly. Put

    Vₜ = λv p f.f (v v t R Q),    Zₜ = Vₜ Vₜ,    Bₜ = Zₜ t R Q.

All Bₜ are fixed. The closed map t ↦ Bₜ therefore has one
value b at finite count, by the [finite range argument](route-c-composition.md#two-facts-used-below).
Two distinct normal tags give a binary term W with

    W(z,b) = Fᵈ z = W(b,z) openly for some d ≥ 1.

Indeed join the two B's. Follow each Z through copying and erasure,
raising its generation from j to j+1 when it unfolds to λp f.f Bₜ.
Read a generation j mark as λp f.f (F^(d−1−j) z), taking d above
all generations. The unfolding respects β under this reading by
R z Q = F z. Exterior steps respect substitution. At the join the
two groups are disjoint since marked redexes have distinct normal
halves. Read both groups with separate variables. Filling either by
b restores those marks by β, giving the two equations.

Now use that **the very same b** is also Bₜ at the possibly
nonnormal tag t = λk.k M₁ … Mᵣ. Suppose H X cofinally lacks the
visible list, meaning every reduct can advance to one with no
such simultaneous display. For any closed context C with C[b] = H X,
join C[Bₜ] to H X and advance to such an endpoint. Follow Z as
before. Internal changes to either half only reduce its own tag.
At unfolding the next mark uses two copies of the second half.
The exterior tag passed as argument may differ, which is immaterial
since the reading discards p. Each surviving mark still contains
the whole disjoint list behind the bound k. No Ω inside a mark
can hide those roots, since the tag is variable-headed and the
other code is normal. Nor can the marked redex be part of δ.
Hence every surviving mark lies wholly in an ignored operand.
Read the marks as above with d replaced by any sufficiently large
k and fresh z. All ignored positions covering marks keep their
literal Ω. Thus C[Fᵏ z] reduces to an expression hiding z, using
confluence and persistence of hiding to turn conversion into reduction.

Write X = Fᵈ q with q in D₁. Apply the last paragraph separately
to H(W(q,b)) and H(W(b,q)), using the same large k. Choose v with
q = Fᵏ v. The two substitutions lemma at v,v now applies to

    T(x,y) = H(W(Fᵏ x,Fᵏ y)).

Fill y by b. Thus H(F^(d+k) x) has a reduct hiding x by confluence.
Filling x by respective predecessors of X and Y gives H X ≈ H Y,
a contradiction.

## Range and limits

For normal Mᵢ the conclusion extends to any P,Q identified by
the application-compatible equivalence generated by all pairs
in D₂, provided P ≉ Q. Indeed the permanent visible list
property for normal terms is invariant under ≈. Match a reduction
to its permanent display and then match further reductions back.
A visible normal occurrence cannot contain an ignored position
because it cannot contain Ω. In a finite chain starting at a P
lacking the property, the theorem forces each contextual step
to preserve ≈, contradicting the endpoint.

For [F x = Ω U x](route-c-payloads.md) use two seeds with different
short normal tags and H the identity. A supposed ≈ witness can
be advanced first to a cofinal display on one side and then on
the other. More explicitly, once the first display is reached,
the other term is the same nested Ω prefix and literal seed
except in the first operands. The seed has no Ω. Advancing that
side to its cofinal display can only open further copies of this
same seed, by the head-stop comparison there. Different tags
cannot match. Yet every cofinal display of the first seed omits
any sufficiently long normal binder chain outside the ignored
operands. So the new test detects infinitude even though the tree
supplies every ordinary menu. It leaves open the case where all
differences are ignored or all visible menus occur.

[Checks](../experiments/route-c/visible.py) exercise the changed
heads and finite displays. They do not prove the unbounded claims.
