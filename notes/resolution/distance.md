# Unbounded recovery with a unique closed fixed point

25 December 2026. [Question on #149](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-8068490352).
Pure beta on finite terms, up to renaming bound variables.

## 1. Statement

How much of a closed recursive call can one recover literally,
after arbitrary work? For closed X,Y and a closed operator F,
write d(X,Y) for the least n ≥ 0 with

    X →* C[Y]          C[z] =β Fⁿ(z) at a fresh name z.            (1)

C has no other free name, and substitution avoids capture.
Allow infinity when there is no such n. We can equivalently
require Fⁿ(z) →* C[z]. Join the two open terms, then replay
the exterior work on C[Y], leaving Y untouched even if copied
or erased. In particular d(X,Y) = 0 iff X →* Y. Filling a
second witness in each hole proves the triangle inequality.
Forward reduction in X can only increase d. Forward reduction
in Y can only decrease it.

**Theorem.** There is an F with a unique closed fixed class,
such that d(X,Y) is finite for every two closed members of that
class and, for **each** such Y,

    { d(X,Y) | X closed, X =β F X } = {0,1,2,...}.                (2)

In fact, from any such X one can reduce to representatives
with arbitrarily large d to Y. This rules out a uniform ceiling
even if all solutions coincide. The ceiling in
[the delayed list](heights.md#6-a-fresh-packet-after-arbitrary-work)
uses a property of that particular printer. Agreement of all
closed labels on one call would give even less information
than uniqueness.

**Route.** List every certified fixed term. For a lookup at
level i give its answer i extra fields, which does not change
its fixed class. To force a lower bound k on recovery, do
preparatory work inside the table on just the first k entries.
The remaining indices are already large. The critical question
is whether a future use can bypass this work by meeting the
old call during a partly evaluated lookup. We use a free
projection on the actual argument at that meeting, without
finishing the rest of the computation.

## 2. A table inside a list

Use I = λx.x, δ = λx.x x, Ω = δ δ. A field with closed
parameters l and T is H(l,T,x) = Ω List(l,T,x). Use these
literal expressions, with a bound around the list.

    f = λh g t y z.h h g t (a U(t)) ((h h g S(t) y (g h g S(t))) z)
    g = λh b t.(h h b S(t) (a W) (b h b S(t))) (b h b t)
    List(l,T,x) = λa.f f g t₀ (a x) (g f g t₀).

Here U uses l,T and W uses T. For all parameters, the
[five and three supplies](heights.md#2-one-link-per-trial)
are available without doing any work in the prints. For
tᵢ = Sⁱ(t₀) they imply

    H(l,T,U(tᵢ)) =β H(l,T,W).                                     (3)

Indeed take a front expansion down the new first children
i times on both sides, carrying the original wrapper. At i
take one back on the left and one front on the right. Both
then have U(tᵢ) at the root and W in the new child. No
normalization of the indices is needed.

For the table suppose first that C is any closed program with
C ī →* code(xᵢ) for a sequence of closed terms xᵢ, using
Scott numerals. Use the
[boxed translations and handlers](heights.md#3-printing-without-opening-the-bottom)
of the delivery proof. In particular

    π = λu v.u         σ = λu v.v           box(x) = λa b.x

with fresh binders. A free step has at least one side of the
contracted redex starting with two lambdas or literally I.
The projection in the cited proof says that if X has a free
path to Z and an arbitrary path to Y, then Y has a free path
to a reduct of Z. Only the two-lambda part is needed for the
following deliveries. Use nᵢ = tr(ī) and

    Inc(n) = λe c.c π π box(n)
    Raw(n) = (λj.tr(C) box(n) box(Aⱼ) box(D₀)) E
    G = λd n h.h Raw(n) box(d d Inc(n))
    Tᵢ = box(G G nᵢ)                     T* = T₀
    Cell(x,T) = box(λh.h x T).

In Raw, Aⱼ, D₀ and E are the two handlers and the evaluator
from the delivery proof. Inc(nᵢ) is literally nᵢ₊₁. Two
supplies inside the box and free delivery at nᵢ give

    Tᵢ →* Cell(xᵢ,Tᵢ₊₁)                                            (4)

for free, with the answer and tail untouched. Thus this table
can be expanded as far as wanted before a single lookup.

Use Head(T) = T π π π and Tail = λs.s π π σ. On a displayed
cell these return x and T respectively, for free when T is
boxed. The argument to Tail is itself boxed. The final supply
to either selector has the boxed tail as argument. Put

    t₀ = λf z.z π π                  S(t) = λf z.f (t f z)
    X(t) = Head(t Tail box(T))
    U(t) = t l box(box(X(t))) π π    W = Head(T).

The parentheses in the last line are significant. For every
M,y, the term tᵢ M box(y) reaches Mⁱ(y) for free. Supply M
while there are two binders and then supply the box. Recurse
on i with the same M and box, without simplifying tᵢ first.

The original iteration and operator are

    D = λd p.box(H(d d,T*,p π π))        L = D D
    H₀(x) = H(L,T*,x)                    F = λx.H₀(x).

Here L → λp.box(H₀(p π π)). Thus it sends a boxed input to
a boxed field for free. By (4), for the original parameters,

    U(tᵢ) →* H₀ⁱ(xᵢ)                 W →* x₀.                      (5)

Both paths are free. To see the first, the iteration on Tail
selects the i-th cell. The iteration on L starts with its
**boxed** answer, applies L i times, and removes the last box
with π π. Perform each unboxing of the old argument under its
wrapper. No step is taken in a delivered xᵢ.

## 3. Exhausting the fixed class

Use the [normal labelled call](cover-test.md#1-three-tests)
at I. To distinguish it from the table handlers, write

    D' = λd q a v w b.q I
    B = λx.x D' Q I (x x)                V = B B.

Choose Q by guarding every application of F with a fresh j
and abstracting j. Thus Q is closed normal and Q I →* F
literally by removing the guards only. B is normal, starts
with one binder and differs from I. We have

    V → B D' Q I V → D' D' Q I (D' D') Q I V
      →⁶ Q I V →* F V → H₀(V).                                      (6)

It remains to specify C, since the text of F uses C. At i
decode a proposed finite certificate consisting of a closed
term x and two paths x →* y ←* F x. Check syntax, closedness,
all steps and literal endpoints. Output x if the check passes,
and V otherwise. Include every such finite certificate.

For clarity fix a universal interpreter P on two-input
programs, returning the normal code of the closed answer when
the program outputs closed syntax. Such code is computable by
the fold described in [the delivery proof](heights.md#3-printing-without-opening-the-bottom).
Given a number e, compile Cₑ = P ē ē, and form Fₑ,Vₑ by the
finite formulas above using Cₑ as text. Write a two-input
program taking e,i and doing the stated check at i with
literal Fₑ,Vₑ. It never runs Cₑ or normalizes a proposed
answer. If b is the index of this program, use C = C_b.
Indeed P b̄ b̄ ī now returns code(xᵢ) for the stated total
choice at the actual F,V. This construction quotes only
effectively given syntax.

Each answer is fixed by its certificate or (6). Every closed
fixed term occurs **literally** by confluence. Equations (3)
and (5), followed by fixedness, give xᵢ =β x₀ for every i.
This proves uniqueness over all closed solutions.

## 4. Reading a literal term

An open field is a reduct of H₀(z) at a fresh name. The old
wrapper a z is preserved exactly once, with no redex crossing
the boundary of the argument when filled, by the
[exterior argument](heights.md#4-finding-a-printed-pair-in-an-unfinished-list).
This uses only the exterior. In particular f and g need not be
normal. Briefly, for wrapper, index and tail sorts Y,N,A, the
two programs have recursive sorts

    L' = L' → G' → N → Y → A → A        G' = L' → G' → N → A.

As in [the corrected exterior](../../reviews/heights.md#the-application-of-a-child-to-a-tail),
also allow an application of two A terms to have sort A.
A child with five supplies uses this rule to take the remaining
tail. No exterior abstraction has sort A. Thus this application
cannot itself contract, since both parts retain their sorts.
The free old wrapper and variables of sorts Y,A are linear.
At each application split the free linear names disjointly
between the two parts. Require that a term supplied to a slot
of sort L′, G′ or N have no free linear name.
Only function and index supplies may be duplicated and they
contain no free linear variables. A nonempty partial supply
to either template never has sort L' or G'. Regarding the
brackets a u as atoms with internal work on u proves the
assertion by substitution. The list binder is never supplied.

For a closed target Z, a depth zero reading is exactly Z.
A reading at depth h+1 is C[y] with C an open field and y
a depth h reading. By independence of the old argument and
the exterior these are the nested open fields obtained by
reducing H₀ʰ⁺¹(z) then filling by Z. Thus d(X,Z) is exactly
the minimum depth of a reachable reading. Here we may use the
inlined H₀ in (1) by equality at a free name.

Write a(X) = d(X,V). A free path from a reading for V stays
a reading of the same depth. Indeed the bottom V cannot
change by a free step since its only redex is B B. Thus a
free path preserves a, by projection over any path to a
reading and monotonicity in the source.

**Finiteness in both directions.** First a(X) is finite for
every X =β V. By confluence it suffices to prove this on a
reduct of V attained in p parallel rounds. Induct on p. An
idle first round can be omitted. The only possible nontrivial
first round is the root of V. Continue this step by (6) to
H₀(V) and project the continuation over the remaining p−1
rounds by parallel diamonds. The original reduct thus reaches
a reduct of H₀(V) in p−1 rounds from that field. Its old
argument is a reduct of V in p−1 rounds, with idling allowed,
since the old site travels once and does not interact with its
surroundings. Induction there gives a depth at most p in total.

Next let Y =β V and choose i with xᵢ literally Y. Use (6)
and follow the old wrapper down i fronts in successive new
first children. At level i take one extra front, delivering
H₀ⁱ(Y) by (5). In the open field starting at H₀(z), take the
same first i fronts and at level i take one back instead.
At that node the open side has the old z at the root and
W in a child, and the other side has H₀ⁱ(Y) at the root
and V in the same child. Join W and V inside that child by
uniqueness and (5). Filling z by H₀ⁱ(Y) now matches the two
expressions literally. No work was needed in Y. This gives
d(V,Y) ≤ i+1, so the triangle inequality gives d(X,Y) finite
for all members X,Y of the class.

## 5. Preparing finitely many entries at once

Use R₀ = V, T⁰ = T*, L₀ = L. Recursively write

    Hₖ(x) = H(Lₖ,Tᵏ,x)                Rₖ₊₁ = Hₖ(Rₖ).

When Rₖ is available for k ≥ 1, set

    Lₖ = λp.box(Hₖ₋₁(p π π)).

For each i < k choose yᵏᵢ with xᵢ →* yᵏᵢ ←* Rₖ. Let Tᵏ
consist of the first k displayed cells with these yᵏᵢ as
their entries, followed by the **original** Tₖ. This works
in the following order. Inductively L →* Lₖ₋₁ and T* →* Tᵏ⁻¹
give that Hₖ₋₁(z) is an open field. So Rₖ =β V and is itself
a depth k reading. Hence the finite joins exist. Expand (4)
k times and work inside the first k entries to obtain
T* →* Tᵏ. Also unfold L once and advance the two parameters
in its body by the preceding induction to obtain L →* Lₖ.
In particular Hₖ(z) is an open field as required for the
next step. No reduction Tᵏ⁻¹ →* Tᵏ is assumed.

**Claim.** For all k ≥ 0 and all closed X,

    a(Hₖ(X)) ≥ 1 + min(k,a(X)).                                     (7)

This claim concerns **any** reading reachable from the field,
including one in which an unfinished print supplies the old
site of the reading. No field reaches V, by the operator Ω,
which proves (7) for k = 0.

Assume the claim at k−1 for k ≥ 1, and that a(Rₖ) = k. For
k = 1 the latter follows at once from k = 0. First bound the
heights of **all** the printed answers in Hₖ. Write uᵢ = yᵏᵢ
for i < k and uᵢ = xᵢ for i ≥ k. With these parameters the
same free paths as in (5) now deliver

    Hₖ₋₁ⁱ(uᵢ)             and             u₀.                       (8)

Indeed the first k cells are already displayed, and Lₖ uses
exactly Hₖ₋₁. For i < k, a(uᵢ) ≥ k by Rₖ →* uᵢ. For i ≥ k
we need no information on uᵢ. Iterating (7) at k−1 adds at
least one until k and never drops below k thereafter, so
both answers in (8) have height at least k.

Now take a reading at depth h+1 reached from Hₖ(X). At its
specified old site there is an a y, where y is closed and is
a depth h reading. On the source side that bracket is either
the original one, giving X →* y, or a print. This is the
[unfinished bracket test](heights.md#4-finding-a-printed-pair-in-an-unfinished-list).
In the print case y is a reduct of U(tᵢ) or W with the
prepared parameters for some i. To see the index assertion,
fill pending index names by arbitrary syntactic iterates of S
on t₀. An index is then a reduct of such an iterate and a
print is a reduct of the corresponding template. An index
substitution preserves the assertion by using the unreduced
iterate for the parameter first and then reducing its copies.
Other steps on indices or payloads are internal. Filling the
pending names leaves the closed y unchanged.

Project the appropriate free path of (8) over this path to y.
The result is a free path from y to a reduct of the answer.
This is still a depth h reading, so h ≥ k. In the original
case h ≥ a(X). This proves (7). Applied to Rₖ₊₁ it gives
a(Rₖ₊₁) ≥ k+1, and its own reading gives equality, completing
the induction.

## 6. Every base point and every depth

Fix any Y in the class. By §4, c = d(Y,V) is finite. Start
Z₀ = Y and put Zₖ₊₁ = Hₖ(Zₖ). All Zₖ are in the same class,
and (7) gives a(Zₖ) ≥ k. Thus

    k−c ≤ d(Zₖ,Y)        and        d(Zₖ₊₁,Y) ≤ 1 + d(Zₖ,Y).

The first bound uses the triangle inequality, and the second
extends a reading by the open field Hₖ. The values start at
zero, are finite and unbounded, and can rise by at most one
per index. They therefore assume every natural number. From
an arbitrary X in the class one may also join X with any Zₖ.
The common reduct still has d to Y at least k−c by monotonicity.
This proves (2) and the additional assertion.

**Limit.** Uniqueness here is proved directly by the checked
enumeration, independently of the depth calculation. Neither
an unbounded recovery depth nor agreement on the labelled calls
separates fixed classes. The remaining question for finite
counts is whether one can forbid the specific identification
needed at an exceptional input, while retaining exhaustion
elsewhere.

## 7. Checks and limits

From `formal/`, pipe the second block of
[the external tests](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-8069844522) through
`LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true -j1 --stdin`.
Lean 4.33.1 passed on base 92aeb8577f55bb3d632ef7b443324027f44b1d02.
The SHA-256 of the fenced source with the final newline is
`f1d3ad906bfd9740b395479a114f0dde0cd2607158fd27c64e4b14a42b30bea5`.
In `PreparedTable.tables` use the predicate of reaching a
reading at a specified depth. A back is covered by the i=0
case of extraction since it prints u₀. The hypotheses include
extraction, impossibility of depth zero for a field, and
transport of a reading from an entry in the prepared prefix
back to Rₖ. This checks the induction from these hypotheses.
Theorem `reach` checks the intermediate value step of §6.

Run `python3.12 experiments/resolution/table_distance.py`
from the root without optimization. Python 3.12.5 passed
the 30 lookups (prefix lengths 0 to 4, indices 0 to 5)
and six iteration depths. It uses two outputs, with a redex
in each, a literal tail test, distinct marked prefix entries
and a field with free parameters. These checks cover syntax
and the permitted deliveries. Exhaustion and arbitrary preparation
are ordinary arguments. The [review](../../reviews/recovery.md)
records a worked example in which an unfinished decoder opens
a call early. The projection in §5 only asks for a reduct
of the delivered answer, as that example requires.
