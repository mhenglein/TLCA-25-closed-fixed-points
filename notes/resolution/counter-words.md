# Which paths can avoid cheap instructions?

23 December 2026. #150. Base f4e9fe9. Try to force a large cost on
every late use of a link by asking for its activation on a counter.
To avoid a reset of the test during comparison, keep the whole input
as well as the new one. Check this first with *arbitrary* finite
alphabets of argument updates and both directions of the comparison
priced separately. The intended gain would be to charge for old
calls since the last reset even if a single proof supplies them all.
Test the uniformity on all words, and test the converse on a path.
Work in finite pure beta. The unrestricted goal needs separation and
coverage for one and the same closed operator.

## Two fields

Here is the proposed use of that cost. For simplicity of notation take
one letter s, with t_n = s^n(z), z free, s(u) = λb c.c u. At the
level of the list equations use

    H X = λz.J_z(⟨X, X(s z)⟩),            P = λz.J_z(p).

Assume these simultaneous definitions by a finite program and the
following equalities for J_z on the indicated pairs. The argument
only uses the equalities. As usual p is a separate tag, and equalities
between inputs below mean equality *after* applying J at that stage.

* Pair P and P(s z) with tag p.
* For every approved closed q with proof q = H q, pair q and P(s z)
  with p at free z.
* Pair q and q(s z) with p at t_m, for m chosen on that approval.

The whole first field matters. On encountering the second or third
link in a comparison of packets with an intended exceptional answer,
a match of first fields compares the *whole* function to q. On the
second link the other field also tests P at the next stage. Unlike a
test requiring equality with P in the first field at every early
stage, the second link allows actual coverage. At t_m the third
link and the proof give q(t_m) = P(t_m). For n < m, equality at
t_(n+1), the proof, and the second link at t_n give equality at t_n.
At n = 0 abstract and use the two defining equations to conclude
q = P. This uses no eta on arbitrary q. This calculation alone gives
neither an approval test nor separation. For instance approving every
fixed q also collapses every proposed fixed exception.

The proposed payment would grow with the number of consecutive
advances before the third link is used. Even complicated changes of
the parameter have a restriction on such a payment.

## A bound in every window

Let the state be a finite tuple of terms, initially distinct free
variables. Each letter i gives a fixed simultaneous substitution g_i
for the tuple. When the current tuple is v and letter i arrives, form
g_i with v substituted in it. A word w is written in chronological
order. Write M[w] for the result of substituting the tuple after w in
a fixed open term M. Terms can have other parameters, held unchanged.
This treats a shift, copying the state, saving multiple clocks and
discarding arguments in the same way.

For a proposed test M = N at a word w record the *set* of pairs
(r,s) of parallel budgets sufficient for a join of M[w], N[w].
A round can contract any collection of redexes present at its start,
inside first, and can idle. We may instead track a finite conjunction
with fixed witness terms, or charge just one arm. The following holds
even if all we know is a finite collection of specific positive joins.

1. For any prior history u, all budget pairs at w are still available
   at uw. Indeed, M[uw] = (M[w])[u] by composition, in this order.
   Apply the same substitution to the whole join. Every parallel step
   is preserved with the same bound, including those under binders.
2. Suppose the alphabet is finite, nonempty, and *every infinite
   continuation from the initial state* has a nonempty prefix passing
   the test. There are L ≥ 1 and finite r,s such that **after every
   finite history, within the next L letters of every continuation,
   at least one test passes at (r,s)**.

For 2, the tree of words with no nonempty passing prefix is prefix
closed and finitely branching. If arbitrarily deep it has an infinite
branch by always choosing a child with unbounded remaining depth.
This is excluded. Thus every length L word has a nonempty passing
prefix for some L. Choose one join for each and take componentwise
maxima. Apply 1 with the history before the window. This also gives an
effective search on the promise, by dovetailing finite tables of
joins. In particular any finite list of tests each satisfying the
hypothesis can be requested one after another. One can accommodate
them in every block of length the sum of their L's, in any given
order. There need not be a simultaneous hit.

For a single letter, after the first finite comparison the minimum
joint sum, minimum joint maximum, and each separate directed price
can only decrease, and each eventually stabilizes. For a finite
alphabet, item 2 excludes payments tending to infinity on *all*
passing visits even along one chosen path, under the stated
hypothesis. This restriction applies to a coverage proof by
advancing all children of a finite tree to enabling leaves. It
does not apply if the proof may choose just one child, or to an
extra condition on a particular match at a stipulated position
unrelated to any fixed finite join. In particular this rules out
using just a rising required cost of the same enabled link in the
one-letter proposal above. Freeze that test.

## Why one chosen path is different

Put D = λd v.v d, I = λx.x. Use the two updates

    1(v) = λp.I,                     0(v) = λp.p p v

and the test z D = I. Starting at the free variable z, the test
fails on any word of zeroes, including empty. Indeed each zero
takes the following three steps with the old v unchanged.

    (λp.p p v) D → D D v → (λu.u D) v → v D.

The final z D is normal and distinct from I. After the first 1
the test always succeeds. At a word whose last 1 is followed by k
zeroes the exact directed cost from the test is 3k+1, the other
arm costing zero. All stored words and D are normal. There is only
the one redex at each step until the final (λp.I) D contracts.
Hence even a parallel round advances at most one step. On the path
1 followed only by zeroes this cost tends to infinity although the
test passes at **every** nonempty prefix. There is no contradiction
with 1 above. The new letter is appended on the right, and an
arbitrary prior history is added on the left. This example does
not supply coverage on the all-zero path.

## Checks and limit

Lean 4.33.1 on the stated base, from formal/ with
`lake env lean --stdin` on each temporary input.

* CounterWindows.lean, SHA-256
  `a2b53a22972ba4de4032d9697a24448eefc393f67a4f70675ccb7f0b30394a61`,
  Windows.everyWindow checks the substitution argument and the
  assertion on arbitrary histories from a uniform finite table.
* CounterPrice.lean, SHA-256
  `99256d79414b407b9e2fd7cb9ef2ec78e661b7445dc6d8d6da0d1ca055266a22`,
  Trips.price checks the exact iff for every k after a reset.

Both report propext and Quot.sound. The finite-branching argument,
the failure before the first reset, and the conditional two-field
calculation are ordinary proofs. No separation or finite example
has been obtained. The case left by this test is a propagation proof
which selects one letter while every continuing old comparison can
be directed to a different one. It would have to handle further
propagation links as well as enabling links.
