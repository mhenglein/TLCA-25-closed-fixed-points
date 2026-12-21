# A projection without any finite reset still carries the collision

[Route C](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/151#issuecomment-7922802702) · [Problem](../research/problem.md) · [Controls](../experiments/route-c/no_reset.py)

For **every** F we give G with the same fixed classes up to projection,
with sections through each fixed point as in the
[single-centre test](route-c-projected-trace.md#transport-a-collision-down-a-chain).
There is no reset even on the image of Gⁿ for any positive n.
Nevertheless every repeated base tag gives both open axes upstairs.
The example separates two possible routes for attacking a selected
collision. This is an ordinary argument in pure λβ.

## Resetting just the next step

Let P(G z) = F(P z) openly. A sufficient condition for the
[three-redex proof](route-c-triangular.md#three-redexes) is a closed U with

    P(U(t,a)) = F a,           U(G z,P(G z)) = G² z                     (1)

on free inputs. Indeed for F X = X, every T = U(T,X) projects to X.
We also need it to be a G output. Require this for such T, or
require U(t,P t) = G t on all inputs, as in the example below.
Then T is G-fixed. Thus if two different base tags give X and there
is a single G-fixed V projecting to X, both constructed solutions
equal V. The synchronization calculation with K = U uses only the
second equality in (1). For some n and M it gives

    M(z,V) = Gⁿ z = M(V,z)   with z free.

A reset E would supply U(t,a) = G(E(a,t)). We show that (1) can
work even when no E is available.

## An example preserving the count

Write K = λu v.u, L = λu v.v, I = λx.x and Ω = (λx.x x)(λx.x x).
Use the [normal list J](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/56ec95db37fbfd75c2ae6c6121c39bb7d86897b2/notes/finite-without-return.md#2-normal-generators).
Put

    B x = Ω L (J x).

Print every pair of certified B-fixed terms, with I,I on failed
trials. This is numerical self-reference on the printer index.
Given a proposed index, write J with that index in the interpreter,
write B and verify two given finite conversions on these literal
terms. Each trial terminates. The recursion theorem installs this
program. Every two fixed points have equal J fields by their link,
hence equal B images, so they agree. Write W for the unique fixed
class, which exists by self-application. All prints are therefore
equal pairs modulo β. The [list kernel](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/56ec95db37fbfd75c2ae6c6121c39bb7d86897b2/notes/finite-without-return.md#reading-a-finished-forest)
makes J injective on closed classes. So is B since Ω steps only to
itself and its arguments cancel by confluence.

For arbitrary F put

    P t = t K,             box(a,h) = λr.r a (Ω r h),
    G t = box(F(t K), J(t L)),
    U(t,a) = box(F a, J(t L)).

Then (G t) K = F(t K), (G t) L = B(t L), and U(t,P t) = G t.
Every G-fixed V has V L = W and V = box(V K,J W). Conversely every
F-fixed X lifts to box(X,J W). The same formula gives an open section
of P. We assert a bijection on fixed classes only.

## Why the receiver cannot be changed

Fix n ≥ 1. Suppose E satisfies both

    E(a,t) K = a,                 E(P(Gⁿ z),Gⁿ z) = Gⁿ z                (2)

openly. For a fresh p, E(a,t) p must expose p with two arguments.
Indeed divergence or a binder persists under filling, and a t head
fails the first equation. An a head would have to be bare by the
first equation and could not supply p in the second. At a p head
the second equation forces the arity. Consequently its second
argument is a program D(a,t,p) satisfying

    D(q,box(q,h),p) = Ω p h,
    q = Fⁿ(z K),              h = J(B^(n−1)(z L)).                     (3)

Replace z L by a fresh w, leaving z K untouched. This is justified
on a join in (3). Every free z sits in a whole z K or z L.
Substitution copies or erases these neutral applications intact.
Neither can supply a binder, and their different normal operands
determine which to replace even at the common endpoint.

Write hᵢ = J(Bⁱ w), so h is now hₙ₋₁. The only source of w on the
left is the box. In **every** reduct each w lies in the last operand
h′ of a subterm

    Ω r h′,                   hₙ₋₁ →* h′,

where either r has a binder reduct or this subterm is the immediate
operand of (s d) with s =β r. To see this, start under the binder
of the box, with s = r. The invariant is preserved by substitution
of a surrounding bound argument, which may introduce its own copies
with their own witnesses. Work inside h′ cannot move w outside the
two arguments of Ω. The operand h′ has no free surrounding bound
names. While (s d) keeps its application, reducing either copy of
the receiver preserves conversion. To contract (s d) at its root,
s must supply a binder, so r has a binder reduct by confluence.
This last property survives further reductions and substitutions.
Larger contractions transport entire witnesses or erase them.
This accounts also for duplication under binders.

On the right continue the join to a finished list display at each
of its n nested J fields along the old input. Use
[cofinal finite forests](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/56ec95db37fbfd75c2ae6c6121c39bb7d86897b2/notes/finite-without-return.md#cofinal-finite-forests)
successively. At each field the old token travels whole once, its
payload reducing internally. The new prints are closed. Thus w
survives once. On its path the only subterms of form Ω r h′ with w
inside h′ are the outer Ω p hₙ₋₁ and the inner Ω L hᵢ for i < n−1,
allowing reductions of the indicated h terms. Indeed a finished list
uses generator spines, child applications and a local variable
wrapper on that path. None has the literal head Ω with two operands.

No inner hᵢ can be convertible to hₙ₋₁. Substitute I for w, cancel
J and the common B steps by closed injectivity, and obtain I = Bʲ I
for j positive, impossible by the Ω head. The sole remaining witness
would be at the root with r = p. It has no parent and p cannot
reach a binder. This contradicts the invariant on the left, proving
failure of (2) at every depth.

The controls compare two reducers on finite receiver tests. Selecting
L really extracts Ω L h. It cannot change that L to the free p.
The tests use finite stand-ins for h, so uniqueness and unbounded
depth use the ordinary proof above. The open problem is to rule out
the axes at a selected collision or get new fixed answers by other means.
