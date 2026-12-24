# Counting paths through changing arguments

21 December 2026 · [Route C](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/151#issuecomment-7921684767) · [Problem](../research/problem.md) · [Controls](../experiments/route-c/trace_width.py)

**If two tagged solutions coincide, every block of d iterations doubles
the required number of matching paths in one closed computation.** The
test can read an interior argument even if every call returns and every
argument at the selected slot differs from all earlier ones. No common
operand class or bound on the number of readings is required. The
conclusion counts actual visits, including visits with identical data.

This is an informal argument in finite pure λβ. It uses
[Long arguments §1](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/5fbff0e2b44c0969bace4faf0c99d95c00b863cb/notes/long-arguments.md#1-a-configuration-preserved-by-conversion)
and contrasts with the eventual agreement test in
[Open stacks §§4–5](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/5fbff0e2b44c0969bace4faf0c99d95c00b863cb/notes/open-stacks.md#4-reading-an-operand-despite-the-extra-equations).
The remaining problem is to force an input reading with too few
matches for arbitrary F having two fixed classes.

## Reading a path

Use the unshared call-by-name machine. Start with empty environment
and stack. An application pushes its operand closure and enters the
operator. A lambda pops and binds the operand if present. A bound
variable follows its closure. Stop at a free head or unapplied lambda.
Count one visit per dispatch, including each lookup.

At a push that later pops, its length counts visits from push through
pop inclusive. Its record consists of its slot (stack height before
the push) and, with environments inlined, the terms

    A, B, C₁,…,Cₛ

for operator, operand and previous stack top first. Compare the terms
separately modulo β. Its visit number is **not** part of the record.

Starting with at most z free, an observer plays as follows.

* It may stop if its term equals z openly. Otherwise a challenger
  gives any finite lower bound on length.
* Pick a completed push longer than the bound. Form the next term by
  any closed program on the recorded terms. Start a fresh run there.

The choice of program may use the selected visit but cannot mention
z freely. The observer wins if every play ends successfully after
finitely many moves. This is a mathematical condition. In particular
the next bound can depend on the entire finite past. Requiring only
arbitrarily large lengths somewhere in a path would be weaker.

For a fixed closed V, match a play in a closed run by using the same
successive programs and matching each record after z := V. At the
start and after each reading the closed side may use **any prescribed
β-equivalent spelling** of its current answer. Fix the convention
before play. It can depend on the closed past. For example always
restart a particular class at one selected term. Count distinct
sequences of push visit numbers, keeping the previous choices when
restarting. Record equality never identifies two visits.

## The bound

Take the [normal tagged seeds](route-c-common-cuts.md#preparing-the-sequence)
with one recursive call. In detail let I be identity, W = λs q.q I s
and Q closed normal with Q I →* F. Guard every application of F by
a fresh variable and abstract it to get Q. For distinct closed normal
numerals t use

    Vₜ = λv p f.f (v v t W Q)       Zₜ = Vₜ Vₜ       Sₜ = Zₜ t W Q.

All Sₜ are fixed since Zₜ → λp f.f Sₜ. Suppose Sₜ = Sᵤ = V with
t ≠ u. There is d ≥ 1 depending only on the collision. For any b ≥ 1,
n ≥ bd and closed H, a winning observer at H(Fⁿ z) has a play with
**at least 2ᵇ distinct matching paths at H V**, for any prescribed
closed spelling convention. We can also impose arbitrary lower bounds
on the closed push lengths at every restart, chosen from the closed
past before the next push. H can be omitted.

Consequently, if for each possible tagged V there are winning tests
at arbitrarily large n in which **all** plays have at most qₙ
closed matches where log(1+qₙ) = o(n), the displayed Sₜ are pairwise inequivalent.
The observer, H and spelling convention may vary with V,n. Here take
b = ⌊n/d⌋ on a proposed collision. Even for a single n, an upper bound
q on all plays excludes every collision there with 2^⌊n/d⌋ > q.

## Proof

Use the [two axes argument](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/5fbff0e2b44c0969bace4faf0c99d95c00b863cb/notes/spare-argument.md#6-what-the-original-open-iterates-must-contain).
Join the two solutions and follow each initial Z independently. At
its root step mark its successor Z with generation raised by one.
Other steps copy or erase marks whole. The halves are normal, so
the two sets at the join are disjoint. Pick d above all generations,
starting from generation zero.
Read generation j on one side as λp f.f (F^(d−1−j) x) and on the
other with y. The successor applied to t W Q gives the old payload
up to β. Restoring one side by filling its name with V gives that
side's original marks up to β. Thus the doubly edited endpoint M has

    M(x,V) = Fᵈ x = M(V,x)       openly.

Build a full binary tree of M of height b, giving each leaf a distinct
variable. Apply H after n−bd extra powers of F. Call the result T and
put m = 2ᵇ. On axis i leave just leaf i free as z and fill all others
with the literal V. Then

    Tᵢ(z) = H(Fⁿ z),       T(V,…,V) = H V.

These are conversions. They do not initially give matching visit numbers.

**Transport.** Across a fixed conversion of a fixed number a of β-steps,
pushes longer than 2·4ᵃ match injectively in order, preserving records
and losing at most a factor 4ᵃ in length. In one contraction the
[local replay](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/5fbff0e2b44c0969bace4faf0c99d95c00b863cb/notes/pointed-tests.md#1-the-cost-of-an-observation)
deletes visits to the application, its immediately consuming binder
and lookups of that binding. Only length-two pushes can disappear.
The retained push and its pop correspond, and its pending slots
correspond since no deleted push surrounds another visit. Inlining
the environments gives the separate β equalities of Long arguments.
This works for open runs too, up to their stop. Fix one comparison
per source and target at a given path prefix, using it for **all**
outgoing choices there.

**Simultaneous choices.** Maintain one current observer term E(z).
For every i keep an open term Uᵢ(z) equal to E by a finite conversion,
initially Tᵢ. Filling Uᵢ at V gives the literal computation along a
path from T(V,…,V). Compare that closed term to the prescribed closed
term at the corresponding matched prefix. Initially use the common
comparison from T(V,…,V) to the chosen spelling of H V.

Before asking for a push, choose one bound large enough for all m
open comparisons from E to Uᵢ and the closed comparisons that follow.
There are only finitely many. For open and closed costs a and c,
a bound 4^(a+c) times the larger of 2 and the requested closed
minimum suffices. The observer supplies **one** push, transported
separately to each Uᵢ. A completed push in Uᵢ occurs unchanged at
the very same visit on substituting V. A dispatch of the free z would
have stopped the open run before completion. The record specializes
component by component. Transport these visits through the closed
comparisons. All match the original record at V.

Apply the same chosen program on all sides. Its open results supply
the new Uᵢ and their comparisons to the new E by congruence. Their
specializations are literally the new raw closed terms before changing
spelling. Use one closed comparison for each distinct raw path prefix,
shared whenever prefixes still coincide. Thus distinct raw paths stay
distinct on the prescribed closed side, even if a later restart chooses
identical syntax. No bound on inlining costs between rounds is needed.
The winning condition ends this joint play.

**Why the m raw paths differ.** Suppose i,j chose the same sequence of
visits in the literal runs from T(V,…,V). Keep just these two leaves
free, as x,y. Along the common path both one-free runs have completed
the selected pushes. The two-free run therefore reaches those pushes
too. Until its first dispatch of x or y it has exactly the same visits.
Such a dispatch before or at the selected pop would stop the axis
keeping that name free, impossible. Inline the recorded closures in
the two-free run and apply the same program. Its two specializations
are precisely the two one-free terms of the next round. Induct.

At the end we have a term B(x,y) with B(x,V) = x and B(V,y) = y.
Its weak head run must expose x or y. Divergence, an unapplied binder
or a different rigid head would persist. On the axis leaving that head
free there can be no pending operand, by confluence. Thus B equals
that bare name openly and the opposite axis fails. This contradiction
proves the count. The other axes need never take the same visits.

## A counter at an interior argument

Use Scott zero o = λa b.a, s(n) = λa b.b n, triples [n,x,L] = λp.p n x L
and their second projection argument π = λa b c.b. Take arbitrary
closed L, including the [universal stream](route-c-prefixes.md#reading-the-collision).

    D = λd n u.d d s(n) [n,u π,L]
    F x = D D s(o) [o,x,L].

Use the displayed body for a layer. In the unshared run the jth
slot-zero push, from j = 0, lasts j+6 visits. There are three pushes,
j lookups of d and three pops. All pushes return. Its operand equals
[j,x,L] using Scott j, by induction with π. First projections distinguish
all these operands even on a closed fixed input. There is no eventual
single class at this slot.

At each of n layers choose any sufficiently long slot-zero push and
apply its operand to π. The new term equals the preceding layer.
If needed pick the push by transport from the literal layer to the
actual open term. After n readings the answer is z. On the closed
side restart at the literal layer on V each time, since V is fixed.
At most one slot-zero push per layer has the required first projection. Thus
there is just one matching path. This excludes every collision.

[Finite controls](../experiments/route-c/trace_width.py) check 336
counter pushes, 240 ordered pairs after identity deletions and 5,133
two-axis examples with both reducers. An initial comparison of only
outer Scott constructors failed on an identity inside the numeral.
The corrected comparison reduces the counter fully. The Ω loop also
gives repeated identical records at distinct visits. No computation
establishes the universal bound or forces a winning observer for
arbitrary F.
