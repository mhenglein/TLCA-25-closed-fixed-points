# What happens to a stationary counter in an advancing equation?

22 December 2026. #150. Base 78abb76a14c18f14c7e17e398339afd188bcacf4.
After the [parameter rate test](parameter-rate.md), try using a free
argument z with one more trailing I at each iteration, visible in the
head of every field. The first proposed separation is by a persistent
counter value on one of the solutions, with every ordinary input
moving. To make the stationary solution legitimate add one exceptional
link. Does the original counter value actually distinguish it, even
allowing different finite computations which arrive at the field?
Check the whole link, in both directions. If it already supplies a
moving presentation, ask exactly where the extra comparison would
have to occur and freeze the proposed invariant. No lambda
extensionality or agreement at all closed fillings is used.

## The two steps

Write I = λx.x, s(z) = z I, zᵢ = z followed by i copies of I.
The z in these expressions is a free letter. Use the template

    B_z(y) = λa.a z (C₀(y))             Cᵢ(y) = Hᵢ(y,Gᵢ)

with the generators at parameter z. Work in the scope of a for the
stage H and tail G. As in the
[one list](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2bc131d9373a716dadbb27160c5318b5f3fa0674/notes/meeting-prefix.md#1-a-tag-with-a-known-origin)
take installed generators p,q and a normal numeral tᵢ. Thus

    Hᵢ(y,v) = p p q a tᵢ (a y) v          Gᵢ = q p q a tᵢ
    Hᵢ(y,v) →* Hᵢ(Eᵢ, Cᵢ₊₁(y) v)
    Gᵢ      →* Cᵢ₊₁(Dᵢ) Gᵢ.

All symbols here may depend on z except a and the index. Make the
following choices with a absent from the inserted terms.

    P(z) →* B_z(P(z)),         S(z) →* B_z(S(s(z))),
    E₀ →* P(z),                D₀ →* P(s(z)).

At i positive one may use Eᵢ →* Xᵢ(s(z)) and Dᵢ →* S(s(z)),
where every Xᵢ solves the moving equation. The conclusions only
need the two root rules except where explicitly stated. No claim
about a negative trial is assumed.

For instance, taking the first and second alternatives at every
positive i to be S(s(z)) needs no list of trials. For implementation,
start with Scott zero, use the literal Scott successor and branch on
the index at the root. The templates can be made normal on a free
index by the usual guarded constructions. More explicitly, on the
Scott numeral t let c(t) = t I (λr.I), which gives I on every
numeral. Guard an application M N in the branch program by replacing
it with c(t) M′ N′ recursively. At a supplied numeral one can remove
all guards before any of the original applications. A normal
alternative on a free t uses t for the zero versus successor test.
To obtain the stationary and moving programs from the installed
p,q one can use the actual variables for these generators inside the
two print bodies. Use, with a fresh a,

    Vⱼ = λv u.B_u(v v (sʲ u)),         j = 0,1,

where s⁰ u is u. Use P(u) = V₀ V₀ u and S(u) = V₁ V₁ u.
Here generators at u must be available as expressions in u.
Use p,q for the programs **before** supplying this parameter and
thread u as an additional argument through both blocks. Thus use
p p q u a t and q p q u a t in the stage and terminal above, with
this argument suppressed in their notation. The root bodies have
p,q available to form these expressions at any parameter. Guard
the applications in the print programs before installing p,q.
This is finite syntax, and the extra parameter just adds one supply
per block. It also lets a literal program for a trial use the
variable z. Nothing needs to read a variable as a numeral.

The operator of interest is

    H x = λz.B_z(x(s(z))).

There are two closed solutions λz.P(z) and λz.S(z). Here the
opening of P by itself has **zero** increment. For any t define

    J_z(t) = λa.a z (H₀(P(z), C₁(t) G₀)).

The following are forward reductions at a free name, with the
chosen term t literally retained.

    B_z(t) →* J_z(t)                    by one front and E₀
    P(z)   →* J_z(P(s(z)))              by its opening, one back and D₀
    S(z)   →* J_z(S(s(z)))              by its opening and the first rule.

In particular P is a solution by the first two reductions. More
importantly, the operator with B replaced by J is openly beta equal
to H. For it, **both solutions have a literal forward unfolding**
at the same positive increment. All the indicated choices can be
made before specializing the free parameter and each block has a
bound independent of the number of earlier moves. The new old
slot is the indicated entry in the first child. Each of the two
unfoldings can be iterated there without entering P(z) in the
exterior or opening another child of that level. In particular
the terminal P at zⱼ is reachable at depth j from *either*
solution for every j≥1. For S take j−1 forward unfoldings, its
ordinary opening and a back, selecting the new D₀ slot. From
that P one may stay stationary forever. For j=0 the same stationary
route starts at S by one opening and one front, choosing E₀.
An existence test for a route with eventual constant shift, even
with the terminal value specified in advance, fails here.

## Deleting the first operand at a free letter

In fact a change of spelling of the moving argument cannot hide a
cost for either arm of a comparison. The following fact allows
unrelated divergent terms at different occurrences.

Mark any set of free letters. In M replace each occurrence of a
marked x by x N, with **any** N at that occurrence, even in the
scope of surrounding binders. Never mark a bound occurrence.
Call the result a decoration. It uniquely determines M. The first
operand directly attached to each marked head outside the added
operands is deleted. A bare marked variable is not a decoration.
This is unambiguous by syntax, also under fresh binders.

A parallel round on a decoration projects to one parallel round
on M with decorated target. Inside an inserted operand discard
the work. No contraction uses a bare marked head as abstraction.
At a root contraction the decorated binder body is still a decoration
after substituting the decorated operand. At a marked variable of
that body the substitution merely changes its arbitrary extra operand.
At a use of the bound name it installs another decoration. These
are all cases besides congruence and the other unchanged variables.

Consequently any join of two such terms in k,l rounds projects
to a join of the originals at **the same budgets**. If each x
gets one common Nₓ by capture-avoiding substitution, the converse
holds by parallel substitution. The construction can be repeated
for more than one argument. Specializing z to zᵢ in particular
preserves and reflects the entire set of feasible pairs of budgets,
hence also either one-sided price. The statement concerns the same
substitution throughout both compared terms. Specializing the head
z itself to a closed function would be a different test.

## What a real merger still needs

Assume all positive slots are as specified and Xᵢ are fixed, including
literal S as a possible default. Take z free. Consider a join
from the two J forms.
At outer depth zero all first tokens exposed by further fronts have
label z, and all further backs have label s(z). Within each added
immediate child the designated input survives separately and every
new payload has label s(z). These labels are read by the first argument of the
head variable of the next field, where z and z I are distinct normal
forms. Thus the number of further top fronts agrees on opposite
sides of a finished join, by counting label z. The designated
children therefore align. The subtree at that child now compares
P(s(z)) and S(s(z)) through addresses ≥1 only.

Here is a version avoiding any cost of finishing a join. Use the
list kernel on the subtrees, without a size claim. From the original
B comparisons one obtains a chain of links on beta classes between
P(s(z)) and S(s(z)). This uses the
[ordinary list reading](../../research/claims/C021.md) with z held
free. The one exceptional pair has a leaf P(z), unequal to every
other endpoint by the head label, so it can be deleted from any
such chain. Conversely any chain at later levels lifts by the
common first front. This kernel statement by itself is vacuous
on equal inputs. It does not justify using a nonempty chain or
inferring that some particular ordinary instruction is responsible.

## Control with just the one link

Here is a separate finite operator with no unused level one program.
It makes the same alternative presentations possible, but the
stationary answer is actually distinct from the ordinary answer.
There is even a closed injection of every closed beta class into
the ordinary solutions outside that one. The case without the
other program cannot be used to infer separation in its presence.

Use this literal syntax for the remainder of the control. Put
s(z) = z I, Ω = (λx.x x)(λx.x x). Applications associate left.
With free d,q define

    R(d,q) = λr z a.a z (d d q z a (a (r r z)) (q d q z a) d)
    T(d,q,z) = R(d,q) R(d,q) z
    p = λd q z a w v e.e e q z a (a T(d,q,z)) (w v) e
    g = λd q z a.(a T(d,q,s(z))) (q d q z a).

The display for T is a template, not an extra redex. Use fresh
binders at insertions. Set

    H_z(w,v) = p p g z a w v p              G_z = g p g z a
    B_z(y) = λa.a z (H_z(a y,G_z))
    P(z) = T(p,g,z)
    W = λd z t.B_z(d d (s(z)) t)            Y_u(z) = W W z (Ω u).

The operator is again λx z.B_z(x(s(z))). The programs for the
solutions are λz.P(z) and λz.Y_u(z) for closed u. To package the
latter use λu z.Y_u(z). Direct weak head steps give

    H_z(a y,v) →⁷ H_z(a P(z), (a y) v)
    G_z        →⁴ (a P(s(z))) G_z
    P(z)       →² B_z(P(z))
    Y_u(z)     →³ B_z(Y_u(s(z))).

In particular, one back after opening P and one front from
B_z(P(s(z))) give exactly the same field. The fixedness claims
follow by congruence, including under the binder for z.

### Reading a comparison in unchanged syntax

Fix zᵢ as above and use it in place of z in all the programs.
In a proof comparing Y_u(zᵢ) with Y_v(zᵢ), u and v inequivalent,
or with P(zᵢ), minimize the number of nodes of a common reduct
over both kinds and all i. There is no assumption of a bound on i.
A shared nonabstraction endpoint is impossible. By
[weak head factorization](../../research/claims/C019.md), at a
stop before the last supply its last operand is still a reduct
of Ω u on the first side, and a reduct of Ω v or of zᵢ on the
other. The first comparison would give u = v since Ω has only
itself as reduct. The second is impossible at a variable head.
After the last supply there is a literal abstraction. Thus the
given common endpoint is reached from the displayed B forms,
without needing a new join.

Read the rigid a head and compare the two H stages. Each
deterministic head block has arities seven down to one, followed
again by seven. Factor the reductions to the actual endpoint,
performing whole blocks then the same number of partial supplies
on both sides. Indeed after each partial stop the head is a
binder with the indicated number of arguments, which internal
steps in the operator body and the arguments preserve. This uses
the head factorization with reduction below the head only.
All seven supplies are on literal syntax. The arbitrary further
reductions of p and g inside a stop do not require normality.

Until w is supplied, read w,v in the separate operand positions.
After it is supplied but before v is supplied, the body under
the remaining binders ends in the arguments

    (a T(p,g,zᵢ)) (w v) e,

where w is the actual wrapper and v is still bound. After v
is supplied, use the same positions with the actual tail.
The head is the remaining bound e. The wrapper w has the
form a M, so w v cannot contract at its root. The remaining
binder e is the reason for the final copy of p in the definition
of H. At every stop this reads a comparison of the current
wrappers and of the current tails at **proper subterms of the
same endpoint**. Fresh local names, if needed, can be removed
by replacing them with z or another variable. They do not occur
in the two compared payload sources.

After f whole fronts the visible wrapper followed by the
prepended wrappers in the tail has the following entries in order.

    P(zᵢ) repeated f times, then the original input, then G at zᵢ.

This is induction on the head block. The repeated terms and
the input here stand for payloads inside a wrappers. A prepended
wrapper applied to a tail persists as an application with a
variable head. Whenever one side needs another wrapper from G,
the four head steps are forced. A stop with an unsupplied
argument has an abstraction as head, whereas the required
shape has head a. The emitted payload is P(zᵢ₊₁). Thus up to
and including both original inputs we compare corresponding
entries at proper subterms, continuing with that constant back
value as necessary. This argument includes partial reductions
under all binders. It never counts the size of a newly completed
endpoint.

If both inputs came from Y and their front counts differ,
the earlier original Y_u(zᵢ₊₁) or Y_v(zᵢ₊₁) would compare to
P(zᵢ). This is impossible by the next rigid field label, since
zᵢ and zᵢ₊₁ are different normal forms. Equal counts give a
smaller comparison between Y entries. Against P the original
Y input must be **later** than the original P, by the same
labels. It therefore compares to a back P(zᵢ₊₁), again giving
a smaller comparison of the types minimized. Both are impossible.
This proves separation and injectivity. There are countably
infinitely many such classes by choosing closed normal labels.

In particular the existence of the two kinds of route described
above is consistent even with separation. The control proof
depends on the fact that a wrapper in the tail is under a
permanent variable head. Replacing it by a list at the next
address would allow the earlier input to move again and meet
an arbitrary approval before the smaller comparison was obtained.

## Checks and limit

On the base above, Lean 4.33.1 from formal/ with lake env lean --stdin,
external NeutralSlot.lean SHA-256
fa9c728bcd25356a949bafa7ba995453efea9945f94f1c08cfabb73cf21af588.
NeutralSlot.drop checks both projected budgets for arbitrary
occurrence choices, reporting propext. NeutralSlot.exactMeet checks
the equivalence for a common substitution, reporting propext and
Quot.sound.

At the same base with the same command, CounterVars.lean SHA-256
2835ce376fdbe5aaea08b65027b9952acd8e80d6269e1a26a79f3f714d7c15f8
checks the four literal control traces on distinct free variables
for z,a,w,v and the whole last operand of Y. CounterSlot.f, g, p
and y report no axioms. The trace lengths are respectively seven,
four, two and three. The instances above follow by substitution
because each weak head step survives substitution, by the root
substitution identity and closure on the left. The size descent
and list arguments are ordinary mathematics.

Freeze separation by the two speeds of these presentations. The
root link gives a moving occurrence to the stationary program, and
a stationary one to the moving program. This does not compare the
costs of *all* presentations across a joint reduction of the two.
The missing step is still to exclude iterations through ordinary
slots, including arbitrary approved spellings. No conclusion on
the full count follows.
