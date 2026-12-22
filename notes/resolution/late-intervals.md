# Late intervals in one conversion to a displayed route

22 December 2026. Issue #150, base d4f954e. Use the one-list setting
with the two-pass D and the extra rigid copy of D. The obstacle is
the unbounded number of times a single proof can be used before the
next printed input is reached. Test whether a whole group of old
choices packed into **one operand** on that input can survive this
use. The proposed guard puts two consecutive old choices in the
body of a redex with the selected continuation as its operand.

1. Project a path to the tag at arbitrary late depths, retaining all
   its simultaneous right-edge cuts at the earlier spelling. Compare
   with the individual openings of the displayed terminal there.
2. Check this condition at **all forward intermediates** of a single
   route, allowing a different attempted exposure at each return.
   The desired statement must apply before the endpoint of the
   original display. It must not depend on completing an already
   hidden guard.
3. Test whether the same statement can be passed backwards across
   a supplied comparison and used to pay for arbitrary strings of
   such guards. Stop if occurrences can disappear on those paths
   without restriction. That would leave the ordinary problem open.

Use only finite β-arguments including under binders. Any use of
infinite depths has to specify finite projections and their
consistency. Test the numerical part and a critical substitution in
Lean outside the repository.

## The bound on a forward cone

Use the notation and finite route transports of
[Meeting prefix §§1-3](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2bc131d9373a716dadbb27160c5318b5f3fa0674/notes/meeting-prefix.md).
Fix a particular display of depth d from X. It exposes d successive
fields, descends through a specified wrapper a u at each field, and
reaches the literal terminal P = D D Q. Continue by the prescribed
old choices of P. Number the fields from 0. For finite j expose the
outer binder of the tag D at field j. Give width one to each of the
j selected wrapper operand edges above that binder, zero elsewhere.

Use [the projection and noncrossing lemma](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2bc131d9373a716dadbb27160c5318b5f3fa0674/notes/gate-intervals.md#1-noncrossing-without-a-normal-form).
A competing exposure is compared after additively labelled completion
on the same transported path to this tag. In particular one may take
any forward prefix from X and continue to the transported exposure
by joining with the prescribed path. All exposed wrappers and tags
survive. A backwards projection across an insertion groups the widths
on the path through the body to the substituted variable on the old
operand edge, retaining the suffix in the operand. In all cases it
only coarsens the positive intervals.

**Claim.** On any such path at any intermediate, a projected interval
[u,v] with v < j satisfies

    v ≤ d  or  v ≤ u+1.

Indeed, for each d ≤ p < j stop the canonical arm after p choices,
with the remaining call still P. On this arm [p,j] occurs. To see it,
reverse the final opening first. The tag binder returns to the right
D of D D via the bare r supplied to the decoded operator, with zero
width there. At each preceding opening, this recursive right D comes
from the second r in r r q. The new wrapper unit returns through the
operand supplying the recursive call. Reversing the supply of q
keeps it on the body path, and reversing D D adds it to the width on
the old operand edge. The earlier exposed wrappers have separate
units throughout. This gives j-p on that edge at the stop in question.
All these stops can be taken on the same finite arm. If v > d and
v ≥ u+2 then [v-1,j] crosses [u,v], which is impossible.

For a fixed route collect in I the intervals of width at least two
seen at some such intermediate for some j strictly beyond the
interval. The same interval may have several witnesses. The claim
puts all right endpoints at most d. Along a forward reduction I can
only shrink, since a continuation after that reduction also gives a
continuation from the source with the same transported choices.
This does not require that intervals for different j form one tree.

For example, write B^m for m nested fields with their old slots
filled successively, and put

    G_m(w) = (λz.B^m[z]) w.

At a reached G_m(w) after k choices, let the chosen continuation go
through the m old slots to w and onwards to a later tag. Undoing this
contraction gives [k,k+m]. For m ≥ 2 the occurrence therefore requires
k+m ≤ d. This applies even to attempted exposures on paths different
from the original display. It requires the specified choices. A
field exited on a new front need not pass the test.

## One contraction can lose arbitrarily many late intervals

Here is a control with the actual list, positive fixedness comparison
and a displayed route. It deliberately allows P as a back entry. It
does not satisfy the negative filter used to try to separate P from S.

Use the installed f,g and the notation H,G,t of Meeting prefix. Denote
by C(v,x) the exact single front expansion of B[x] with new root v,

    C(v,x) = λa.a D (H(t₀,v,(H(t₁,x,G(t₁)) G(t₀)))).

Fix any m ≥ 2, using inlined syntax throughout, and set

    R  = λr.C(G_m(r r), r r)       X  = R R
    R' = λr.C(B^m[r r], r r)       X' = R' R'
    U  = R R'.

Install a front at 0 reducing to the literal G_m(X) and a back
at 0 reducing to the literal P. The remaining outputs can be P.
This only uses the syntax-printing part of the installation in
Meeting prefix. Omit the external padding, guard each application
of the finite output by the final parameter i, then supply I.
The index of the program determines the normal f,g by the fixed
compiler, hence also the finite B, C, R, Q and both requested
syntax trees. The program can obtain its own index by program
recursion. There is no recursive call to evaluate its outputs.
Equivalently let the normal generator at free p,q print the
templates for the first output using these as its two generators,
and construct Q from the installed syntax for the second output.

There is one contraction b from X to U, inside the right R. A
fixedness comparison is

    X    → C(G_m(X),X) → C(G_m(X),U)
    B[X] →* C(G_m(X),X) → C(G_m(X),U).

The step on the old x in the lower arm is b. Thus X is fixed.
G_m(X) is fixed too, since it reduces to B^m[X]. Opposite
expansions at 0 identify B[G_m(X)] and B[P], so X =β P here.

Take k,n ≥ 1. Expose k old choices at successive C's from X.
Then repeat n times a new root choice at C followed by m old
choices through G_m(X) → B^m[X], returning to X each time.
Finally at a C expand the last G(t₀) by a back at 0 and take
the new child printing P. This is a display with

    d = k + n(m+1) + 1.

For l = k + r(m+1), 0 ≤ r < n, the interval [l+1,l+m+1] belongs
to I by the reached G_m(X), using any j > d. The same route
transports across b by

    U  → C(G_m(X'),X')          X' → C(B^m[X'],X').

The first choice is old. From then on the recursive template
is R' and every indicated block uses B^m directly. In fact
**none** of the n indicated intervals belongs to I at U.

Here are details needed because I quantifies over other reductions
too. Follow the selected copies to a tag j > l+m+1. At entry to
the indicated block the selected application comes from two copies
of R' in the positions r r of an earlier unrolling. Until r is
supplied those positions are inert. In R' the wrapper for the new
choice at C and the m wrappers of B^m on this path are present
already. Internal reductions in either half before the application
fires preserve these wrappers and the selected r r, since all are
in old or designated slots of the existing fields. Front and back
expansions move such a slot intact. A particular chosen occurrence
cannot be exchanged with a newly printed one by taking a different
completion. The slots are distinct surviving positions in a common
finished list.

The application supplying r must fire on the way to this tag. Before
that supply the selected application still has an abstraction as
operator, with the displayed body under its binder. It cannot
already expose that field at its root. The same argument inducts
from U through the intervening selected calls, including the first
old choice. After the supply all m+1 wrapper units are separate and
permanent. In reverse, the path to the later tag must enter one of
the copies supplied to r in the selected r r. Its path through the
body includes **all m+1** wrappers. Thus just before the supply one
interval includes [l,l+m+1]. Still earlier projections can only
coarsen it, including before the application was formed. No stage
can give [l+1,l+m+1] as an interval. This argument also applies if
the competing path needs completion to expose the tag.

Thus even at fixed m there is no bound in terms of this b on the
number or lateness of the losses on one displayed route. This
rules out the proposed backwards transfer by counting occurrences.
It leaves open a bound on the structure of one lost interval as a
function of b, and does not exhibit any merger with the filter on.

## Checks and limits

Ordinary argument conditional on the cited list and projection
lemmas. Tested from formal/ by lake env lean --stdin with Lean
4.33.1 on two external files, using the existing FrontierResearch
definitions.

- Late.lean, SHA-256 b017c80e013c5be4410641b855fbf7662bbf5bf0ae1f9d3ec5894b4bb8f45814.
  Late.late and Late.noPack pass for the numerical consequence
  of noncrossing. The displayed axioms include propext, Quot.sound
  and Classical.choice. Other tests in that file used a preliminary
  template.
- Inlined.lean, SHA-256 ecb2e3b59843c743c56c7da06c6fa51021b147db4e53e5ce2bb1d7cb765c327b.
  Inlined.pack, trial and lost pass for the substitutions and
  parallel reductions above, for any single-hole and two-hole
  templates encoded over Unit and Bool. The displayed axioms are
  propext and Quot.sound. The one ordinary step uses the single
  occurrence of each hole in the actual C.

These tests do not formalize the installation, path comparison,
or the ordinary proof of absence. No conclusion on the full fixed
point count follows.
