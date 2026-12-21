# Which delays can safely be ignored?

**Correction.** [The original rotating targets fail](route-c-unanchored.md).
A139 rules out finite count under separation. A single closed
injection defeats the admission test in every effective proof order.

[Claim](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/151#issuecomment-7926381021) · [Controls](../experiments/route-c/kits.py) · [Problem](../research/problem.md)

Ordinary λβ argument. In the [rotating construction](route-c-wheels.md)
we can assign all outputs of two families to S simultaneously, even
with arbitrarily expensive work **inside** the first abstraction.
This includes all open fixed point choices at the two operators below.
The targets stay separate without optional grants. Even finitely many
optional grants still leave an injection outside the targets.

## A necessary condition on any literal C021 example

Write F = λx.H(x) as in [C021](../research/claims/C021.md). Write
d(X,Y) for the least parallel rounds on X to a join with Y, or ∞.
For fixed X reach its first binder λa.U by deterministic weak head
steps. Open it at fresh a. While the current body has form V a with
last argument literally a, take a weak head step. Reclose at the
first other form. Call this term T(X).

Every reduct of H(Y) has body ending in an **application** as last
argument. The tail starts at G₀, which reduces only to applications
by [gCases](../formal/FrontierResearch/Stages.lean#L319) and nonempty.
Each full block prepends an item incapable of reaching a binder.
The same is true with any initial open payload in place of a Y,
by [Carry](../formal/FrontierResearch/InnerDelay/Carry.lean#L63).
Thus the computation of T(X) terminates. Factor a finite join with
H(X) first at the binder and then in its body. A restricted suffix
at any earlier body stop preserves the last a. This also proves that
**every** such endpoint, even against an arbitrary initial payload,
is reached from T(X). Only the right path is refactored.

Let M contain all literal ends. If some b works for every fixed X
in M in the sense

    d(T(X),H(Y)) ≤ b    for some Y in M,

then infinitely many fixed classes miss M. Indeed take the
[inner probe](inner-delay.md#3-forcing-the-charge-inside-the-first-abstraction)
Z of delay h > b. A least hit d(Z,X) = i gives d(Z,T(X)) ≤ i by
the preceding factorization, since Z already has the open payload form.
Append the displayed comparison. [Drop.charge](../formal/FrontierResearch/InnerDelay/Drop.lean#L13)
gives a hit with Y or a literal end at cost ≤ i+b−h, impossible.
Adjoin Z, raising b by taking the maximum with d(T(Z),H(Z)), and repeat.
In particular finite count requires a fixed class of literal ends
with unbounded d(T(X),H(X)). The next example separates this test
from charging at the first binder.

## Two families installed together

Use the indices, defaults and optional proofs of [the previous construction](route-c-wheels.md#install-the-mandatory-links).
A choice P[z] is any expression with only z possibly free and
P[z] = z(P[z]) at a **free** z. Write P V for syntactic substitution.
Use I for identity and K for first projection. Put E = D D I with
normal D specified below. In F guard applications u v recursively
as i u′ v′, treating the two supplied D terms in each E as atoms.
Call this normal template F′. Inserting I for i gives F with extra
identity redexes. Write Ĥ(x) for the resulting body after literal
insertion of x for the first parameter. It erases to H(x) in one
parallel round. With L =β I and arbitrary closed q put

    Z★ = λh t.Ĥ(h t)                  p(q) = λi j k.j F′ q
    Z_L = λh p a.L (p I K I) (h p) a.

The mandatory answers are all

    P Z★ t                 and                 P Z_L p(q).

Take S = W(I) as before. The first family includes W(t) by taking
P z = (λr.z(r r))(λr.z(r r)) and reducing under binders. The second
includes the [delayed answers](route-c-wheels.md#why-finitely-many-grants-still-leave-an-injection)
at **every** g with the D-atomic code above. Take L = I and
P z = N Iᵍ N with N = λu₁ … u_g r.z (r Iᵍ r), using g separate
arguments. Substitution and contraction under the binders give exactly
the stated delayed half. Guarding also inside D gives a different
code argument and is not claimed here.

Here is the literal implementation. Enumerate proof certificates of
the open choice law, all closed arguments and natural delays on
mandatory indices, with standard defaults. A numerical interpreter
returns a closed spelling of λz.P[z] up to β. Applying that spelling
to z gives another allowed open expression.
Use the same for t and q. Take L to be the literal term

    Lₙ = (λv₁ … vₙ.I) Iⁿ

on the rows for n. This suffices up to β for all L. To generate Lₙ
under the receiver without first performing its work, use the normal
terms

    A = λr n f k.n (k f) (λm.r r m (λv.f) k)
    C = λr n f k.n (k f) (λm.r r m (f I) k).

At any computed Scott count n run A A n I (λw.C C n w k).
Each traversal calls its continuation with the indicated literal
accumulator, by head computation on the two Scott exits. The first
inserts unused binders, the second appends arguments. Take
k = λl u.P Z_l p(q), ignoring u. Keep one final I pending outside
the traversal. For the other branch use λu.P Z★ t and for an optional
grant λu.read. Selection at zero gives W(I) up to β.

For clarity D = λr b j.select(j) branch₀ branch₁ grant I with
the following syntactic conventions. All substitutions avoid capture. In F′ use r r I in place of
E before guarding, leaving r atomic. For Z★ use the same guarded
field with b for its guard and the literal h t in the payload hole.
All computing expressions (selector, interpreter, count and read)
are guarded recursively by b. Prefix a computed operator by b
if needed to keep its application normal. Use b A A and b C C
to launch the traversals. Leave Z_l and p(q) unchanged apart from
the guarded computation of q. Thus D is normal, including inside the
branches. Supplying D and I for r and b restores exactly the indicated
templates. Computations are correct by β. The selector applied to
fresh branch names reaches the chosen name with no arguments, so
the last I stays pending up to the indicated dummy binder. The
numerical controller can obtain the syntax by the same index
recursion as [before](route-c-promise.md#the-family).

## Separation from the rotating targets

Include all displayed spellings, with arbitrary choices and L =β I.
The head path of P[z] reaches z (Q[z]) with Q[z] = P[z] openly,
by confluence and splitting the free head. Thus Q is itself a choice.
After substitution the final argument t or p(q) remains pending
until consumption immediately exposes a binder. For the first family
this is Ĥ(Y) with Y the corresponding Q call. For the second it is

    λa.L (p(q) I K I) Y a,           Y = Q Z_L p(q).

The body head path keeps the final a until reaching the body of
Ĥ(Y) exactly. Indeed L applied to a fresh name reaches that name,
the selectors return the guarded code, and the two literal binders
consume Y and a. The masked field ends in a guarded tail application.
Thus T of either answer or its raw print is Ĥ(Y). Both answers are
fixed since Y equals the starting answer. All printed links consequently
have β-equal ends by realization, and F is injective by the exact kernel.
Every mandatory answer equals S. On a row printing Lₙ even comparing the
first binder to **any** H(U) requires at least n rounds. Before
removing the n guards of Lₙ only one can go per round and the last
a remains. Yet d(T(X),H(Y)) ≤ 1.

With no optional grants minimize join size for a rotating Bᵢ against
any different Bⱼ, mandatory answer or raw end. The
[application argument](route-c-wheels.md#separation-before-any-grant)
still applies. Before dispatch the last operand is an index or I.
The second family's last operand has a head normal form, unlike Rᵢ.
For the first family, equality of prefixes would make Rᵢ⁽ⁱ⁾ Ω fixed
since P Z★ Ω is fixed. Rotation and injectivity exclude this.

At a binder the first side is a reduct of H(Bᵢ). Factor the other
side as above to obtain a reduct of Ĥ(Y), or H(Bⱼ). To remove masks
without increasing join size, mark each extra I u as a unary node
with child u. A step either drops such a node or projects to a β step
after erasure, since substitution carries the marked nodes with it.
No step can consume the child through an intact node. Erasing remaining
nodes by contraction therefore gives a no-larger join with H(Y).
[Links.extract](../formal/FrontierResearch/Links.lean#L188) gives a
strictly smaller join of Bᵢ with Y or a raw end by taking the first
edge leaving Bᵢ. It is not syntactically a raw end or a rival
(the last operands differ in the second family, and a literal first
family coincidence would already give the excluded prefix equality).
This contradicts minimality.

## What still escapes

For finitely many optional raw ends take b bounding their d(y,H(y)).
Use the earlier delayed X with **four** code binders λi j k l.j F′ q,
supplying one further I after I K I. Take g above b, 1 and its
constant decoding cost. Minimize d(X(q),y) over hits with raw ends,
both families or targets. Application joins are excluded as before.
Three code binders followed by head j cannot match four. At a first
family prefix apply λi j k l x a.a, giving I on the probe side
and a fixed answer on the other. I cannot equal an H output.

For an optional hit append the comparison to H(y), paying b. Otherwise
a binder join is required. In either case debit g guards on the left,
then advance the residual for free to H(X(q′)) with q →* q′.
For a mandatory rival **now** refactor its path to start at T(y),
since the new left is a literal field. Pay one round on the right
for the masks. For Bᵢ use H(Bᵢ) directly. [Projection](../formal/FrontierResearch/Directed/Project.lean#L145)
gives another hit at cost ≤ the old minimum plus max(b,1)−g.
The [unequal-tag descent](route-c-wheels.md#why-finitely-many-grants-still-leave-an-injection)
is unchanged, proving the injection.

Thus a bound on the disputed proof index in case A still follows
from the past. The unbounded waits hidden before T cannot help with
[one late optional grant](route-c-promise.md#information-given-to-the-recognizer).
No decision procedure for that grant or finite example follows.
