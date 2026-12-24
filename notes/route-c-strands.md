# Recovering all periodic values through unary retractions

[Route C](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/151#issuecomment-7894317890) · [Problem](../research/problem.md) · Ordinary proof sketch in λβ

Let F have two distinct closed fixed classes. Suppose a positive
power E satisfies E(E t) = E t for every closed t. Its image is
exactly the periodic classes of F since E permutes each finite
cycle. Assume E z at a fresh variable is a zero (no abstraction
reduct) of finite persistent width k. No open power law is assumed.

We obtain a closed encoding Φ of **all** periodic values with a
closed left inverse Ψ there. At each closed argument t, Φ(u) t
is a tuple. Each field passes through a unary **open retraction
of width one** depending on E t. At every periodic t some field
distinguishes t from any prescribed different periodic u.

The retractions have a prescribed form. Split one application of
E into k occurrences. Each retraction uses that very program with
all but one occurrence pinned at E t. The split, positions and
grouping work simultaneously for all t,u. The entire encoding
need not have width one. Its dependence on t matters for recovery.

**Review repair to [8355722](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/83557229e4f8ab4935ab27cc296c561a3aa335a7).**
An upper bound on variable-variable pairs alone was too weak.
A matched name also paired with a pin would invalidate specialization.
We require exclusive pairing below, and check it at construction,
composition and expansion.

## Comparisons with all closed parameters

A site of z is persistent if renaming just that occurrence to a fresh
name leaves a term no reduct of which loses the name. Width is the
supremum of the number of such sites over reducts. Use the ordinary
results in [Selector blocks §§1–3](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/4628bf958200d4b14d37ffe16bc9a3df71e80013/notes/selector-blocks.md)
and [Closed associativity §§1–2](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/4628bf958200d4b14d37ffe16bc9a3df71e80013/notes/closed-associativity.md).

* Split E into a k-ary D with D(z,…,z) = E z openly. Take a reduct
  attaining k, separate the persistent sites and fill dispensable
  ones by I. Renaming sites does not create redexes, and confluence
  allows simultaneous erasure of all dispensable names. Each new
  variable is needed and has width one. Otherwise join to the
  erasure path and identify the names to exceed k. Also D on free
  inputs is a zero by its diagonal. Width zero would imply constancy.
* Write Dₙ for the complete depth n tree of D with separate free
  inputs on the words of length n over [k]. Every leaf has width
  one. Inserting a zero creates no crossing redex. An outer copy
  and an inner site must both be persistent, and this suffices
  since the whole copy cannot supply a binder. This is the
  [width product](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/4628bf958200d4b14d37ffe16bc9a3df71e80013/notes/linear-images.md#2-recovering-multiplicities-and-the-open-equation).
* A comparison at a pin t between these trees is a single program
  on a list of pairs. Reading the left entries gives the first tree
  openly, reading the right entries gives the second openly. An
  entry is a variable on its respective side or the closed t.
  A partial bijection of leaf lists is an arrow if for every
  closed t some comparison uses only these four types of pairs

      (Xᵢ,Yⱼ) for i ↦ j,     (Xᵢ,t) for i outside the domain,
      (t,Yⱼ) for j outside the range,      (t,t).

  **Every** occurrence of a matched name in the list must use its
  specified partner. Pairs may repeat. Giving matched variables
  equal values and all unmatched ones t therefore makes the trees
  agree, even at free values for the matched variables.

There is an arrow between any two positive depths. The diagonals
agree on closed inputs. Fill both by one permanent clean wait,
a zero with cofinal stages containing no proper closed zero.
Join, track the supplied copies, and clean the outermost ones.
Across histories the surviving copies are now disjoint or coincident.
Give every position of the union a separate name and erase dispensable
sites simultaneously. A persistent position belonging to a history
is persistent in its projection to that tree's variables. Indeed
restore the other positions as closed zeros, which cannot enable
an exterior erasure. Hence each leaf has at most one persistent
original position. Every leaf has at least one such position because
the projected leaf is needed. Further copies retain that position's
pairing. In particular a shared position for a leaf precludes a
separate unshared position for that leaf after the erasure.
Abstract the surviving groups and restore unmatched opposite
positions by the wait. This gives a **partial** bijection at the
wait, with unpaired sites allowed on either side.

There are finitely many candidates. If each failed at a pin, a
self-referential search for any such finite comparison at its own
text could reply with that candidate's failing pin. No hit is
possible, so permanent waiting would give a hit. This is finite
choice in the cited results. Only the original diagonal equality
at the closed wait used the power law.

Arrows reverse and compose. For composition first use two distinct
permanent clean waits as pins. Join the open middle readings. Every
free middle variable is marked from both sides. The wait marks from
opposite sides cannot meet or nest after cleaning. Thus variable
pairs in the outer comparison only follow the composite, by the
composition table in Closed associativity §1. For clarity, along
i ↦ j ↦ k, a left i can enter the new list only through a free
middle j. Every such occurrence comes with right k, and conversely.
At a first-only wait the argument pair is (left entry, first wait)
and at a second-only wait it is (second wait, right entry). A variable
there was unmatched already. Thus even the exclusive rule holds.
Finite choice for this one condition on two pins now lets both be t.
Starting with a repeated pin could create extra edges.

We can construct arrows acting on any contiguous block of letters.
For a prefix above the block place the comparisons in parallel
under D. For a suffix of length r use the original comparison at
pin Dᵣ(t,…,t). Expand each pair of entries by a depth r tree on
each side, replacing a variable by its block of variables and a
pin by a block of t's. Feed the results through the original
program. Only identical suffixes are linked. The four allowed pair
types expand to pairs of the same respective types. This constructs
particular arrows. Other arrows may cross the block boundaries.

## What stays in the middle

Let Kₙ be the intersection of the domains of all arrows from n
to n. Its partial identity is an arrow. First compose each arrow
with its inverse to get the identity on its domain, then compose
these finitely many partial identities. Every arrow n → j maps
Kₙ bijectively onto Kⱼ. Indeed restrict by the partial identity
at j and compose back. Its domain must still contain Kₙ. Apply
the reverse argument too. By acting on the two blocks separately,

    Kᵢ₊ⱼ ⊆ Kᵢ × Kⱼ.

Write S = K₁. For closed u,t put P_t(u) = D(u on S, t elsewhere).
For each periodic u the **only fixed point of y ↦ P_y(u) is u**.
Indeed P_u(u) = u. If v ≠ u were fixed too, use the partial identity
on S at any pin w. Construct M(x,y) from its comparison by feeding
u for each matched pair, x for each (left variable,w), y for each
(w,right variable) and the constant w for (w,w). By exclusive pairing
exactly the variables outside S occur in the two one-sided types.
Thus

    M(v,w) = P_v(u) = v,       M(w,u) = P_u(u) = u.

This contradicts the failing pin in Selector blocks §1 (ignore the
third argument), with M allowed to depend on w. So S is nonempty,
since otherwise the row fixes every periodic term. Also P_t(u) ≠ t for every t ≠ u.

Fix an arrow from depth 1 to 2. Restrict it to S by the partial
identities at both ends, obtaining an arrow

    f(i) = (L i, R i)       bijective from S onto K₂ ⊆ S².

Expanding **any one position** by f takes Kₙ bijectively onto
Kₙ₊₁. We use equality of the resulting sets. Equality at the
same starting word can fail in the finite combinatorial test.

Put A = L(S) and B = R(S). Comparing first letters of K₃ from
the two expansions gives L(A) = A, so L permutes A. Similarly
R permutes B. For n ≥ 2 the first and last letters determine
a word of Kₙ. This holds at two. Expand the first letter to go
up one depth. The new first letter determines the previous one,
and the last is unchanged.

Every middle letter m of a triple in K₃ satisfies **f(m) = (m,m)**.
Expand m, then expand either one of its two children. The two
words of length five have the same ends and hence agree. Thus
L²m = Lm and R²m = Rm. Since m belongs to A and B by the block
inclusion, both permutations fix it. In particular for a ∈ A
we may use m(a) = R a by expanding a in any pair (a,b) of K₂.

## Recovery and the whole fixed set

Write gᵢˢ(x) = D(x at i, s elsewhere). For s = E t and m a
middle letter, use the restricted arrow f at pin s, leaving only
position m active. Since f(m) = (m,m) and E s = s, this gives

    gₘˢ(x) = gₘˢ(gₘˢ(x))                    with x free.

It has width one. Indeed E z either has an infinite weak head run
or reduces to z with h operands. In the latter case compare E Ω
and E(E Ω), where Ω = (λd.d d)(λd.d d). Their Ω spines have h and
2h operands, so h = 0 and E is openly the identity with k = 1.
In the former case all E outputs are zeros, so specializing the
other inputs of D to s preserves width by projection.

For each a ∈ A define

    Bₐ(u,t) = D(u at ALL b with (a,b) ∈ K₂, t elsewhere)
    Φ(u) t  = tuple over a ∈ A of g_{R a}^{E t}(Bₐ(u,t)).

Use Church tuples with a fixed order. Define J(t,q) by putting
the a-field of q at position L a of D for every a ∈ A, and E t
elsewhere. Then

    J(t,Φ(u) t) = P_t(u)                          for all closed t,u.

Indeed compose f with expansion of the first letter, restricting
again to K₃. Use this comparison at t. The selected paths in D₃
are exactly (L a, R a, b) for (a,b) ∈ K₂. At the bottom each
unused depth-one subtree returns E t. A whole unused depth-two
subtree returns E(E t) = E t. Raw t goes at the leaves, including
the unselected leaves of Bₐ. At the top L permutes A. For fixed a
all selected b's share a single middle position R a, with no bound
of one on their number. Thus D receives exactly the stated fields.
This proves the formula. At periodic t, Φ(t) t has every field t.
For periodic u ≠ t at least one field must change by P_t(u) ≠ t.

Let Y be any fixed point combinator. Set

    Ψ(q) = E(Y(λt.J(t,q t)))       H(q) = Φ(F(Ψ(q))).

For periodic u the unique row solution gives Ψ(Φ(u)) = u. And Ψ
always returns a periodic value. Consequently H(Φ(u)) = Φ(F u)
there. Every periodic q of H belongs to the image of Φ on periodic
inputs by its last step. Thus Φ and Ψ identify the actions and
**all fixed classes** in both directions. No equality of two
abstractions is inferred from agreement on closed inputs.

[Finite checks](../experiments/route-c/strands.py) enumerate the maps
on 2–5 letters passing equality of the two triple sets, test every
expansion through depth eight and check the formula on binary tables.
These are checks of the combinatorics, not a realization theorem.

The open width-one retractions can distinguish the answers without
themselves being powers of F. Their outputs need not be F-fixed by
the argument. Recovery feeds an unknown t back to the tuple. Getting
a new H-fixed class still requires consistency across that feedback.
No claim covers arbitrary F without the closed law and width bound.
