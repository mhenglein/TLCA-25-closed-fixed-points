# Do both readings of a meeting have to lose information?

22 December 2026. #150. Base 6e324822ea4012c98fd5a22a504cd8dd1d2d9b86.
Use the [strip of comparisons](crossing-exposures.md) for the
[inspecting counter](checked-index.md), in pure beta. An intersection
can persist at every cut. Can one still limit advancement by looking
at the *same* intersecting redex from all the different orders of
the earlier cuts? First test one-way recoverability of histories.
A useful result should allow repeated intersections and arbitrary
copying on at least one path. Test a genuine crossing, then try to
break recoverability on both paths at once. Stop short of a filter
on arbitrary fixed points unless every true alternative is covered.
A bound for individual comparisons alone would still require an
argument about moving between them.

## Result

If either change of labels described below is single valued,
the counter cannot advance without bound. We allow arbitrarily
many intersections at arbitrarily late cuts. More generally the
same conclusion holds if an explicit relation on words has bounded
bracket depth on the walks between two specified finite sets.
The reduction to that walk problem is one-way.

There is a counterexample to automatic bounded depth. A single
fixed certificate has actual intersections with bracket depths
0,1,...,m,...,1,0 on the different readings of *one* step, for every
m. That example uses nothing in the moving exterior, so does not
supply an unbounded counter or settle the original fixed count.

## Reading the same redex along a diagonal

Write bᵢ for the one-cut tail in crossing-exposures.md. The data are

    aᵢ : Xᵢ →* Eᵢ[Xᵢ₊₁]                  bᵢ : Xᵢ →* Xᵢ₊₁
    aᵢ₊₁ = aᵢ / bᵢ                      bᵢ₊₁ = (bᵢ / aᵢ)|slot.          (1)

Here a₀ = a, b₀ = b, X₀ = X and X₁ = U. Keep the outside work in
bᵢ / aᵢ when taking a whole square. It is disjoint from the indicated
slot. The exposed counter is in Eᵢ at the state reached by the earlier
outside work. As before the slot is protected and retained once.
The result below does not require the other slots to recur.

Number the individual nodes of X distinctly. Use the ordered histories
of [the earlier test](history-test.md). They are words with letters
and two kinds of brackets R[h], A[h] around words. At a contraction
with application history j and binder history h, prefix j R[h] at
the result root and v A[h] at each insertion, using its variable
history v. Denote by rank the maximum bracket nesting. This gives
exactly the rank update of [closed sources](closed-sources.md).
Always read an event at its binder, not at the application.

These labels pass unchanged at a residual binder. Strict overlaps
commute by the substitution calculation, using associativity of
concatenation and fresh names. A mark prefixed at the whole operand
survives work on that operand at its root. If the root is itself
substituted the same prefix remains ahead of the variable contribution.
In particular the square is valid for words, not only ranks. Replacing
each initial letter by an arbitrary word, including within brackets,
commutes with every label update.

Number U afresh. Let L and R₀ be the two maps from U letters to
words on X obtained on the slot after a and on the target of b,
respectively. Extend them to all words by the replacement just
described. Use this relation on words on X

    L(H)  →  R₀(H)                    H any word on U.                  (2)

The two finite sets are the binder histories on b (start) and
on a (finish), both read with the X numbering. A walk includes its
endpoints, can have length zero, and need not be simple.

At Xₙ choose a meeting of the two arms aₙ and bₙ. This can be
a redex encountered in a cell while projecting their several rounds
across one another. For each k from 0 to n label Xₙ by reaching it
with n−k vertical moves and k horizontal moves. A vertical move
performs aᵢ and takes the slot. A horizontal move performs bᵢ.
Adjacent interchanges give the same labelling by (1), so the order
does not matter. Use those labels on the same meeting in its cell.

* At k = 0 its word is a binder history from b by repeated
  restriction of residuals. At k = n it is from a, by projection
  across the horizontal moves.
* Between k and k+1 take different first moves, then identical
  remaining moves in identical order. The meeting has some history H
  starting from the fresh U numbering. The two words on X are
  exactly L(H) and R₀(H).

Thus the n+1 histories form an actual walk (2). In particular all
meetings of aᵢ against *any finite tail* from Xᵢ are covered. At
the jth subsequent square use n = i+j, k = j for the labelling
induced by first taking i vertical moves and then j horizontal ones.

## Why a bound on meetings suffices

Suppose all meetings with these labellings have rank strictly
below d, with d a positive integer. Mark the vertical steps of rank
at least d. Also mark every step with a marked binder. Pass marks
to the result and all inserted roots at a marked step. As always,
keep the old application and variable marks there even at other
steps. Start clean on X. Carry marks down the vertical moves.

Every finite horizontal tail is clean in these markings at its
starting cut. At cut zero the horizontal rule marks a step only
if its binder is marked, so this is immediate. Project such a clean
tail across a vertical path. All strict interchanges respect the
marking since the step keeps both its binder mark and its rank.
In a coincident cell the vertical rule cannot mark by rank by the
hypothesis, and cannot mark by inheritance since the same binder
is used by the clean step. This is precisely where both readings
of a meeting matter. Restricting to the slot proves the induction.
In particular arbitrary future advances at the exposed counter
come entirely from clean steps, at *every* cut.

Consider the full nested vertical path through the exposure at i,
with all earlier exteriors retained. Project it across the initial
d full developments of X. These developments use only ranks below
d, so can be taken unmarked. In this square giving a step the mark
when its rank is at least d or its binder marked works on both
arms. From the prepared X every remaining step is marked, because
all ranks are now at least d at redexes. Thus at the common endpoint
the maximum run of clean nodes is at most height(X★^d), by the
run bound in closed-sources.md.

The other residual path, out of the nested exposure, consists of
low-rank steps. Its work at the exposed counter commutes with the
future clean advances, using just the binder-mark rule on both
paths. Indeed any of its steps which happens to have inherited a
mark already used that rule. Its fixed finite head progress cannot
exhaust unbounded future progress. Use the same strip at earlier
exteriors or simply work inside the indicated protected slots.
Consequently if progress were unbounded, the archived numeral test
at this common endpoint would give, for every starting block nᵢ,

    3nᵢ + 1 ≤ height(X★^d).                                            (3)

This is impossible for the inspecting schedule. With a known bound d
the proof works up to the first overrun as in crossing-exposures.md,
allowing for the bounded cost of b on the last move.

## One-way determination

If (2) is single valued, all walks in question use only finitely
many vertices. For each start and finish take a shortest walk if
reachable. Any prolongation to the same finish first follows this
walk and then returns from the finish to itself. If any positive
return exists, take the shortest one. All subsequent visits follow
its repetitions by determinism. The same proof applies to the
converse relation by reversing walks. No claim is made that
unreachability between the finite boundary sets is decidable.

For example, one path suffices if throughout it every binder being
contracted has at most one occurrence at the time of contraction.
Use the direction starting with that path's labelling. The last
letter of the label at each U site then occurs exactly once there,
nowhere else among the U labels, and is outside all brackets.
Indeed every still present node has a distinct original number,
and a prefix or bracket uses the numbers of removed nodes only.
To check the latter assertion inductively, the prefixes may repeat
the contracted binder's number but never copy a surviving node's
last letter. Restrict to U at the end. Decode a concatenation at
the marked last letters at outer depth. Each such letter fixes
the whole word ending there. All other top-level brackets are
external constructors, whose contents are decoded recursively.
Equivalently delete the other original letters and internal brackets,
keeping the bracket constructors of the given word. This proves
injectivity on words. The opposite path can duplicate arbitrarily.

## A genuine unbounded return

Use the concrete counter M with the inert payload update of
crossing-exposures.md. All insertions below are literal, avoiding
capture. Let T(l,r) = λk.k l r and put

    δ = λx.x x             Ω = δ δ
    D = λd y.T(d d y,d d y)                G = D D Ω
    V = λv r.M(0,v v T(r,r))               X = V V G.

One step at Ω gives Ω again. Keep track of these steps. Take the
two supplies to V, then one such step inside the left G, for a.
For b perform the two supplies to D in G, then take one such step
inside the right G. Thus U is literally V V T(G,G). The following
calculation is about these specified paths and their residuals.
It does not replace them by shorter paths having the same endpoints.

At Xᵢ the last argument of V V is the complete binary tree of
height i on G with constructor T. Call a left move ( and a right
move ). For a word w label two conditions

    Lw    every prefix has at least as many ( as )
    Rw    every suffix has at least as many ) as (.

On aᵢ perform the V supplies, prefixing one letter to the old
leaf words. The residual stutters occur at (w exactly when Lw.
On bᵢ open every old G, appending one letter. The residual stutters
occur at w) exactly when Rw. At i = 0 both properties hold for
the empty word. In the next square the supplies commute, copying
the openings into both subtrees. Each left stutter is copied to
both new ends and each right stutter under both new beginnings.
At the common leaf (w) the two steps coincide and delete one
another from the projections exactly when both conditions hold.
They are at the same Ω inside that leaf. Nested substitutions of
the argument have not changed the redex. Hence for a letter e

    L(we) = Lw and not(e is ) and Rw),
    R(ew) = Rw and not(e is ( and Lw).

These are exactly the stated prefix and suffix tests. For example
with Lw true a new close spoils it just when w was balanced,
equivalently when Rw also held. This proves the strip calculation
including the orders of the steps, up to disjoint permutations.

Take w consisting of m opens then m closes, so n = 2m. There is a
meeting at (w). Read it after n−k vertical moves and k horizontal
ones, doing vertical ones first. A vertical move adds on the left,
so these first form the first n−k letters from right to left.
If this piece contains c closes, the first c opens encountered
cancel them without a stutter. Each remaining open adds a stutter.
Appending the last k letters from left to right then adds no
stutter. Indeed a close in this phase always has an excess open
just before it. The total is min(k,n−k). Each stutter increases
the rank of the next Ω binder by exactly one. The two inserted
halves get the old binder contribution plus one, and their interior
variable histories were untouched. The controller and opening
supplies affect at most the root of Ω or of a larger term. They
never supply an internal binder of a half. Thus the meeting ranks
are exactly

    0,1,...,m−1,m,m−1,...,1,0.

In particular actual walks have arbitrarily large depth although
the two boundary ranks are zero. Neither orientation determines
the other here. The exterior clock stays at block zero throughout.
Even this calculation does not show that a large rank can help
*inspect* a long numeral. The stutters are dispensable. Removing
all of them from the initial comparison gives another certificate
for the same input without these meetings.

## Changing terms at the intersection

The same phenomenon does not need a redex reducing to its own
literal text. Take I = λx.x and use the operators

    P(t) = λz.t             Q(t) = t I         Q(P(t)) → t
    h = λk z.k k (z I)     W(t) = h h t       W(t) →² W(Q(t)).

Use fresh names. Keep T from the preceding example. Set

    D = λd t y.T(d d P(t) y, d d Q(t) y)
    G = λt.D D t W(t)
    V = λv r.M(0,v v (λt.T(r P(t),r Q(t))))
    X = V V G.

For a supply V, then supply the abstractions G on both sides.
On the left use the W pair of steps at P(t) and the displayed
Q(P(t)) step. For b use the three supplies to D in G, then the
W pair on the right. The two presentations of the next slot agree
literally at V V applied to

    λt.T(D D P(t) W(t),D D Q(t) W(Q(t))).

In the strip the tree now sits under a lambda. Each leaf has the
form D D u W(v), where u and v may differ. The only paths needed
inside these data, apart from the W steps, operate in u or the last
argument of W. Each left extension supplies the entire abstraction
to P(t), each right alternative of that same extension supplies it
to Q(t). This is substitution in the data, including any sited
reductions there. Each extension at the far end performs the
three D supplies at its leaves and passes the W argument to both
children whole. Hence on projecting, an indicated W pair has exactly
the two copies in question unless spent at an intersection. The
substitutions of data can neither create nor consume either of its
two selected redexes. When both sides prescribe the pair they
project to each other step for step. In particular a Q(P(t)) step
remaining after the pair has met can still act in the data. It
does not amount to a further W pair.

This proves the same two recurrences by induction, with a W pair
in place of a stutter and with the additional parameter steps left
in the actual paths. The first h binder of the next call again
gets exactly one additional rank from the first contraction. The
second puts a prefix at the whole application, not this binder.
Thus the same ranks occur at the first event of meeting pairs.
Neither of the two steps is a self-step. For example, on an
all-right branch the repeated result at the free parameter is
W(t I ... I), with one more operand each time. The cancellation
used the ability to remove one operand by supplying P(t).
The clock again has no exterior advance.

## Scope of verification

Lean 4.33.1 on the named base, from formal/ with lake env lean --stdin,
external Orbit.lean, SHA-256
13c09240e4b4d03205d8f7e438cde590b67733cfcbc426085d50e8b77fbdc303.
Orbit.bounded proves boundedness of any natural-valued weight along
all finite walks with one specified pair of endpoints of a functional
relation. Orbit.commute and Orbit.crossings check the two extension
orders and the cancellation recurrences on unmatched counts.
Orbit.vertical and Orbit.horizontal give the gains. Orbit.atLeft,
Orbit.atRight and Orbit.mountain check the resulting counts for
every substring and split of the chosen word. Axioms reported are
within propext, Classical.choice and Quot.sound. These checks do
not formalize the embedding into beta reductions, the rank labelling
or the counter bound.

The remaining issue is whether meetings that sustain a real counter
advance can also show this unbounded depth. The calculations rule
out treating the heights at the two extreme readings as a bound at
the intermediate readings. No conclusion on the unrestricted
number of fixed classes follows.
