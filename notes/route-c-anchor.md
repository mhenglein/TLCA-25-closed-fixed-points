# One extra pair defeats admission in every proof order

**Follow-up.** [The extra pair is unnecessary](route-c-unanchored.md).
The argument below remains specific to the augmented operator.

[Claim](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/151#issuecomment-7927197528) · [Problem](../research/problem.md) · [Finite controls](../experiments/route-c/anchor.py)

Add one pair Z — F Z to the [price construction](route-c-prices.md).
This lets a program prove an answer fixed before a search in Z finishes.
For a specific search, **every** sequential admission rule with the
collision stop makes only finitely many grants. The resulting operator
always has infinitely many fixed classes. This holds for every effective
exhaustive proof order. The exact price test survives. We can even
present the challenge with a globally injective operator.

This is an ordinary λβ argument for the **augmented** construction.
The [original promise](route-c-unanchored.md) now has a separate refutation.

## A guaranteed answer before the search

Keep S and B₁,…,Bₖ₋₁ for k ≥ 2. Use H for the literal field, F = λx.H(x).
Rename the four-argument selector of the price note to avoid Z.
Reserve indices 1 and 2, moving regular rows to higher indices.
The partner map sends 1 and 2 to 2 and everything else to 0.
Print Z at 1 and H(Z) at 2 up to β. Put A = H(Z).
[C021 realization](../research/claims/C021.md) gives

    F A = F Z = A.

Search for the first proof of any of the following, breaking ties in a
fixed order. On A = S return B₁. On A = Bᵢ or any target collision
return S. Return here means the β-value of Z. On divergence Z must
have no binder reduct. This is a strict search through finite proofs.
Use a bounded check at each numeral and recurse on failure at the head.
The index recursion supplies the syntax of Z,A,F and the targets
without running the search or the grant machine.

A reply makes Z a target and A that same target. Hence a reply implies
a target collision, and conversely. While targets are distinct A is
outside them all. All ordinary pairs have equal ends by fixedness and
realization as before. Thus by the exact kernel F is injective after
a reply. On divergence the only nonsingleton fibre consists of Z and A,
which differ since A is a binder. In particular **do not** cancel F
indiscriminately in the separation proof.

## Literal implementation and the empty grant log

Use the [normal dispatcher](route-c-kits.md#two-families-installed-together)
E = D D I. Force the Scott index j before selection, by putting
j select (λv.select) in place of select with v fresh. Thus E Ω
has no binder reduct. Keep the final dummy I. The special branches are

    λu.u Z                 λu.u Ĥ(Z)
    Z = wait (λu.u Ĥ(B̂₁)) (λu.u Ĥ(Ŝ)) I.

Here wait chooses the first exit for B₁ and the second for S.
At fresh exits it reaches the chosen name with no arguments, or
diverges at the head. All hats are application guards as before,
with the two D occurrences in E treated as atoms. In Ĥ(Z) leave the
inserted Z untouched. Write Z twice from the same template independent
of j. Inside D use r for D and b for the guard, later supplied D and I.
Guard the computing heads and keep the displayed final I operands.
In B̂₁ and Ŝ guard the whole target including its outer applications.
Thus D stays normal and one parallel round removes all indicated masks
in each exposed field. Regular branches retain their **unused** dummy,
including at the end of an accumulator traversal.

With no paid grants give S, all regular answers and their raw ends
one colour. Give each Bᵢ a separate colour. Give Z,A and all special
raw ends the reply colour, or a fresh colour on divergence. Include
the literal S = V V I and every choice spelling of the regular
families. The first field of each term that reaches a binder, after
the [receiver steps](route-c-kits.md#a-necessary-condition-on-any-literal-c021-example)
if needed, erases to H(Y) with Y in the same colour. For A and the
second branch Y = Z. For a returning Z it is the literal target.

Suppose two different colours join, minimizing endpoint size. At an
application, exact head factorization preserves the last operand of
some head stop up to reduction. Here are the exclusions.

* Different wheels cannot meet. Against the unrestricted last argument
  of P Z★ t use the [rotation test](route-c-wheels.md#separation-before-any-grant).
  Equality of prefixes applied to U makes Fⁿ(U Rₙ … Rₙ U) fixed,
  with n−1 internal copies. Choose U from Ω I and Ω K so the inner
  term with no binder reduct (a zero) differs from Z. The two
  choices give distinct zeros by their last arguments. The chosen
  zero cannot equal A either. On divergence its first iterate
  differs from A since only Z and A map to A. All further iterates
  are binders up to β, so they avoid Z and inductively also A.
  Cancel back to obtain a fixed zero, impossible.
* Before dispatch a special end retains its Scott index, then I.
  A special wait likewise retains I. At a stop ending in I, replacing
  this last operand by Ω prevents a binder, since the special exit
  uses u at the head. At an ordinary dispatch stop ending in the dummy
  I the same replacement gives a fixed answer. Scott indices cannot
  match I or a different index. At a stop ending in the index the
  prefix equals E and fails the Ω test too.
* The remaining special stops I T have prefix I and T either Z or a
  possibly masked field. This T has no head normal form and at most
  one leading binder. It cannot meet an index, I, a three- or
  four-binder code or Rₙ. The latter also cannot meet any index or I.
  Against P Z★ t every special prefix fails on Ω, whereas P Z★ Ω
  is fixed. The same test applies to V V in S. The unrestricted
  prefix includes all head stops before t is consumed. The other
  regular families retain their rigid code up to their binder.

At a binder compare the two fields. If the receiver still trails on
one side, the other side is already an ordinary or masked field
(only regular answers need receiver steps). Its body cannot end in
the bare receiver in any reduct. Indeed erasing masks would leave
that ending or the bare receiver itself, impossible for a literal
stage. Thus the receiver steps factor as in the cited test.
Erase remaining masks on one path and then the other at the join.
Each erasure is a sequence of contractions decreasing size. Carry
the other path's marks along those contractions. Erasure projects
each step to zero or one step on the unmasked term, including under
substitution. This gives a no-larger join of H(Y),H(Y′).
[Extraction](../formal/FrontierResearch/Links.lean#L188) connects
Y to Y′ through raw ends by links and strictly smaller joins.
Every link preserves colour. A change of colour requires a smaller
join, impossible. Colours here are well defined on literal vertices.
All payloads Y and all raw ends are applications, so a literal
coincidence across colours would itself be an application join,
already excluded independently of size.

Thus without paid grants the targets are distinct, whichever outcome
was hypothesized for the search. In particular there can be no reply.

## Prices and the last query

Use just the threshold enumerations. In the
[least-cost comparison](route-c-prices.md#exact-reading) include Z
and A as rivals. The special stops cannot meet the probe at an
application. Its final operand is a four-binder code. At a binder
A already is H(Z). A special raw end or Z exposes a field costing
at most one round to H(Z) or H of a literal target. These rivals
are included. A divergent Z has no such join. Hence the identical
debit m+9 applies. This proof uses projection, never cancellation
of F. If b is the supremum of paid prices, Xₘ(q) = S at m ≤ b
and the entire tail above b is jointly injective outside the targets
and A. Allow b = 0 or infinity.

Run the [sequential controller](route-c-prices.md#one-program-with-two-possible-outcomes).
Compute the position n of a certificate for A in any effective
exhaustive order of written certificates. Proof search terminates by
realization even with the price requirement, since we can also search
for a finite join of the interpreter spelling with its field.
All syntax generation is separate from execution. The physical printer
simulates a bounded number of steps even inside that search.

* If the targets stay distinct, no completed classification can cover
  A. There must be a permanent wait by n. The query x then lies outside
  the targets since the equality search is fair. No later grant occurs.
* On collision the stop rule gives a last grant by the empty-log result.
  Its query x equals S by realization and it is the only further grant
  from that query onward.

Thus prices are bounded and the count is infinite. To refute a proposed
semidecision of the first case against the second, cap processing at n
as in the [order argument](route-c-priority.md#a-finite-bound-on-the-erroneous-run).
In the distinct case processing cannot finish even that prefix.
In the collision case the last grant was a false acceptance. This gives
a computable bound on the disputed position even if a collision proof
would have taken much longer. All earlier classifications and the
grant log may be supplied. For increasing proof codes charged at their
own value i, row i distinguishes the two outcomes and all rows above
i are injective in both.

## Even with an injective presentation

Use the [pair construction](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2a986e4306cf021ea6ab6fec8e000d48a698efa3/notes/cross-readings.md#1-the-presentation-and-its-count)
with a second C021 classifier J. Only fixed points are needed here.
For Church pairs and first projection π put

    G x = ⟨F(π x), J x⟩,
    lift(y) = ⟨y, Θ(λr.J ⟨y,r⟩)⟩

where Θ is any fixed point combinator. Print in J every pair u,v
with finite proofs G u = u, G v = v and π u = π v. Use reflexive
defaults and the ordinary even-to-odd partner map fixing odds.
Numerical recursion makes these bounded proof checks on the actual
syntax. Each successful pair has equal J images by realization,
hence equal G images and therefore equal ends. The exact kernel
makes J and G injective.

If y is F-fixed, lift(y) is G-fixed by unfolding. Every G-fixed x
projects to an F-fixed y, so x and lift(y) occur together on a trial
and are equal. Thus projection and lift are inverse on the full fixed
sets. In particular lift(A) has a computable proof, and lifting the
threshold rows preserves all their equalities and inequalities.

One can process **proofs for G itself**. For a grant of x submit π x
to the inner F list. Include in the certificate the price evidence
for the interpreted projection. Such evidence exists for each fixed x.
A grant gives π x = S and hence x = lift(S). All proofs, the lift and
the inner switch can be compiled together from proposed program indices
before execution. The same two cases now apply at lift(A), with every
target lifted. This does not turn the unmodified price operator into
the augmented one. The extra pair is the source of the early proof.

[The script](../experiments/route-c/anchor.py) checks five open link
joins, finite dispatcher paths including an erasing negative control,
the two lift reductions and finite schedules. It cannot certify the
unbounded descent. The [later argument](route-c-unanchored.md) forces an early answer
without adding a pair to the original list.
