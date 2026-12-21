# Actual protected activations outside the chosen route

21 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/151#issuecomment-7898082325) · [Controls](../experiments/route-c/rigid.py) · [Problem](../research/problem.md).

**Result.** A modified one-list program has at most two closed
fixed classes. For each s ≥ 1 a single genuine negative trial has
an early alternative Wₜ at every cut t ≥ 1 such that

    Wₜ →* V ←* any raw print   implies   left price ≥ st−1.

Allow the [free spine steps](route-c-spine.md#a-test-using-the-applications-above-a-redex),
parallel rounds for one and internal box normalizations for three.
The lower bound now requires activations of the **actual** protected
call, including its recursive copies. Yet Wₜ gives no saving in
display depth. The work occurs in a rigid argument which the display
never enters. This rules out a criterion based just on the code,
the spine and the number of activations. This is an ordinary argument
for a variant, with no separation claim for either list.

## Finite syntax

Use the stages, numerals, guarded decoder and ten literal layers
of [Meeting prefix](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/3568b1b2ef3130e7e1dece6cf5a8d8d7de7e6072/notes/meeting-prefix.md#1-a-tag-with-a-known-origin).
In every generator call replace p p g by p p g r d q and g p g
by g p g r d q. Correspondingly insert binders r d q after the
first two binders of both generators. Explicitly, at variables p,g,r,d,q
and local a write

    G(t) = g p g r d q a t
    H(t,x,v) = p p g r d q a t (a x) v
    J(z) = r r p g d q z
    B_z[x] = λa.a d q z J(z) (H(t₀,x,G(t₀)))
    E(z) = B_z[z].

The generator bodies after their binders are

    f: p p g r d q a t (a V(t)) ((p p g r d q a (s(t)) w (G(s(t)))) v)
    g: H(s(t),U(t),G(s(t))) G(t).

Here V,U are front and back prints. Each raw uses B_(d d q)
for all ten layers. Thus all templates are normal at the variables,
including the stream call J(z). Install p=f, g=the back generator,
r=R and d=D, where

    R = λr p g d q z k.k z (r r p g d q E(z))
    D = λr q.q r q (r r q) I.

Finally let Q be λd q z i followed by E(z) with f,g,R installed,
with i prefixed to the calls headed by R,f,g and to the first tag d.
Thus the first arguments of a are (i d), q, z, (i R R f g d q z).
The stage and tail start i f f g and i g f g. This is closed normal.
Install q=Q, put P = D D Q, B[x] = B_P[x] and F = λx.B[x].
There is no occurrence of the installed Q needed to write Q.
The numerical controller can use the usual recursion on indices
for its own syntax. We have literal reductions

    P →* E(P) = B[P],             J(z) →* ⟨z,J(E(z))⟩,

with pairs λk.k u v. In particular J is a stream of successive
expansions. D D is the only redex of P.

## Approval and coverage

Keep S = A A I, A = λl v.B[l l v]. The list still has the same
two expansions with the three extra parameters passed unchanged.
A front moves the original wrapper to the first child and a back
appends a child. This uses nine and seven head steps respectively.
The additional arguments of a are outside this list. For a finished
field allow arbitrary work in its third and fourth arguments z,J(z).
Only choices in the list count in a display. Keep the first two
arguments literally D,Q. Old wrappers persist and any new wrapper
comes from a raw print, by the same head factorization (the stage
arities now run from nine to one). Completing a join only needs to
finish the list. Exterior waves also developing the extra arguments
are cofinal, since they extend complete development.

Use a total enumeration of [finite negative trials](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/3568b1b2ef3130e7e1dece6cf5a8d8d7de7e6072/notes/meeting-prefix.md#2-finite-data-and-repeated-choices)
with both arms and prescribed early cuts, defaulting to S on failure.
One can take the same finite walk length there. Only finiteness is
needed here. For clarity, one may take successive comparisons by
ordinary residual squares, retaining the indicated old wrapper,
and record the factorization and failed root tests for each step.
No theorem on lengths of agreeing routes is used here.

Here is why the [root test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/3568b1b2ef3130e7e1dece6cf5a8d8d7de7e6072/notes/nested-cuts.md#2-the-root-test)
still terminates on spellings of fixed points. Compare D,D,Q at
the two-argument weak head stops before the first binder. If a
comparison neither succeeds nor finds a finite mismatch, the term
reaches those normal forms with some subtrees replaced by terms
without weak head form under their local names. Such a hole stays
blocked after substitution. In the first opening, a hole on the
required head computation blocks the outer binder or the required
head a with its five arguments. Otherwise the head calculation is
unchanged up to holes. The first two rigid arguments must reduce
to D,Q by confluence with a field. This forces the supplied right D
and Q to be intact, including any parts unused by this opening.
Indeed the tag is I applied to that D and the code argument is Q
itself. Damage to the final I in the operator D blocks the tag.
Damage to its bare r or q supplied for these two arguments likewise
fails. The only sites still at issue lie in the recursive r r q.
The third argument has to be convertible to P. A missing head or
whole application there blocks its binder, and a missing operand
or code fails the same two rigid tests on its next opening.
This exhausts the holes. A finite mismatch therefore suffices at
each unsuccessful stop.

As usual a closed fixed x has comparison arms by confluence with
B[x]. All early inputs on the indicated walk reduce to reducts of
x, with local names free. Thus if x differs from P it supplies
all required negatives. Every approved x has a positive fixedness
proof. Its raw reduces to literal layers on x and the opposite back
to layers on S. Opposite expansions at their address equate the two
fields on these prints, hence x =β S. This proves the upper bound
for all closed solutions independently of whether S =β P.

## One trial with growing alternatives

Use the back at address zero. Let C[w,x] be B[x] after just the
back expansion at the root, with w in place of that back print.
Write M(y) for this raw print with **only its outer J(P)** replaced
by y, and z = J(P). Let K(y) = ⟨P,y⟩. For any fixed s ≥ 1 put

    T = λl y h.C[M(y), l l (Kˢ(y)) h],         X(y) = T T y Ω.

Let vₙ be the first n cells P,E(P),…,E^(n−1)(P) followed by
J(Eⁿ(P)). Thus z →* vₙ by stream openings. Also Kˢ(z) →* vₛ
by advancing each of the s heads and the tail seed by respectively
0,…,s openings, always inside the earlier E contexts.

At X(z) take three heads on the left and this latter path in
the child. On the right open the back and take z →* vₛ in the
old X. The two results coincide. Repeat at X(vₙ) for n = st.
The alternative then reads M(vₙ). In the child Kˢ(vₙ) reaches
vₙ₊ₛ by the same preparation, now advancing each older entry
and the last seed by s. This is the residual square: the n stream
openings in the tail copy the seed path to all those positions.
On the other side first advance that seed then open n cells.
These operations commute by substitution, including labels.
Taking the controller heads before register work gives at cut t

    X(Kⁿ(z)),          Wₜ = M(Kⁿ(z)) →* M(vₙ) ←* M(z).

The prescribed walk starting after the right restriction starts
instead with seed vₛ. In all cases the last Ω survives until the
field binder, excluding Q at every two-argument stop. Thus this
trial is approved with any required finite walk, and uses only a
default back. No unfiltered instruction is needed.

## A bound for every join

In a join of Wₜ with any raw, compare the fourth arguments.
On the left the first n pair heads of Kⁿ(z) are permanent. On
the right the stream starts literally at J(P) regardless of
address or side. Factor the path to those pair heads one by one.
At J(u) the first binder is the pair with entries u,J(E(u)).
Hence at the last of these n heads we have inside the endpoint

    P →* V′ ←* E^(n−1)(P).                                         (1)

No completion or charge on the right is needed. On the left the
path restricts literally. A cell is under permanent neutral heads,
so its interior inherits parallel steps and box normalizations.
No free contraction there gains an argument from outside the cell.

For this paragraph alone read the **third** argument of a field
instead of its list. Measure the least number of such readings
to literal P, allowing reductions, requiring only the rigid
binder and head with five arguments. From P this number is zero.
At V′ it is at least n−1 because all those binders on the right
of (1) survive, and P itself is an application.

Transport a witness through a left step by projection. The
exhibited chain persists and the only redex of the terminal
is D D with exactly Q after it. Thus the free spine rules cannot
advance the terminal. One parallel round can add at most one,
by finishing the opening and reading its third argument.

For the price-three rule use the [box projection](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/3568b1b2ef3130e7e1dece6cf5a8d8d7de7e6072/notes/nested-cuts.md#3-the-terminal-in-a-normalization).
At the terminal mark D D, successively marking its recursive
self-application under q. After one firing both halves come from
the original right half. Thereafter only the two r positions of
that half in r r and inherited root boxes can block the next
operator. Hence either all generations are enabled or the first
block is at generation j ≤ 3 starting at zero. In the former
case no internal normal form is possible. Indeed replace a
generation beyond the finite calculation by a fresh p and earlier
ones recursively by λq.q D q (next q) I. Marked steps become
identities. The resulting source reduces to E iterated on p Q,
which keeps p on the third-argument path. A normal endpoint could
have no marks and so would lack p, contradicting confluence.
In the blocked case make the same replacement at j. All marks
surviving internal normalization have that generation. Join
openly to Eʲ(p Q), where the third-argument chain keeps p Q
literally. Restoring D D gives the required extension by j.
This works with extra copies in other arguments, which are ignored.
Thus (1) costs at least n−1 even allowing mixed batches.

The activations are genuine. Equivalently treat the marked
self-application as a constant mᵢ with rule

    mᵢ → λq.q D q (mᵢ₊₁ q) I.

Factor to the first binder in (1), then inside the third argument,
n−1 times. This head factorization works with the constants since
the only step at a constant is its deterministic opening and
argument reductions commute with it. Each exposure leaves
mᵢ₊₁ Q in that position. A mark survives there by the fresh p
argument above. Its lineage required at least n−1 successive
activations on the original path, since the indexing is retained
under the exchanges. Some may fire under a waiting binder before
receiving Q. The claim is about the actual recursive lineage.

## The missing connection

A list display ignores the fourth argument entirely. The path
Wₜ →* M(vₙ) works **only there**, so the very same list reductions
and choices to P can be replayed after it, at unchanged depth.
Prepend the raw path. Thus δ(Wₜ) ≥ min δ(raw), even if the two
classes merge. The comparison is free if we ignore all work in
these unused arguments. In particular their activations cannot
justify a price bound on the selected route. This does not treat
a step which can be copied both inside and outside that route.

The [script](../experiments/route-c/rigid.py) uses a one-layer
printer stub for literal opening tests, enumerates the six box
flags and checks the seed squares on exponents. It does not run
the self-referential schedule or decide the [spectrum](../research/problem.md).
