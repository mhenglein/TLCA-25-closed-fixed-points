# The same delay at every open solution

23 December 2026. #150. Draft 937c813, pure beta. Count all closed
solutions including those with no head normal form.

## Target and tests

The specialization consultation asks whether one can distinguish
two classes by exposing an arbitrarily large head delay at a
parameter. It gave a lower bound with three rounds of slack, an
upper schedule and a separate argument for unbounded list prices,
conditional on projection for open entries. Close the gap by
reducing the open spelling before substitution whenever it would
help. Test whether a spelling can already pass one of the
controller's arguments during this preprocessing. Check the
first two complete developments on an already exposed body in
temporary Lean. Check the need for the output binder on the
printer. Then verify the open projection step and the use of
literal endpoints for the actual list construction.

For the counting problem the proposed separation must distinguish
the designated solution from the default class in the same list
that covers every other solution. A common cost would prevent
this one test. It would leave other observations and different
operators to be studied.

## Exactly one minimum

Take a term L_y(x) with only the displayed free variables. Write

    B_y = λr. y r (L_y(r r))       Φ_y(x) = y B_y (L_y(x))
    F = λX y. Φ_y(X y)            P = λy. B_y B_y .

Here x denotes the hole or holes of a term context. Work also at
a free y, suppressing the subscript. Closed fixed classes X of F
correspond bijectively to open solution classes M =β Φ(M) via X y
and λy.M. Indeed X =β λy.Φ(X y) gives the needed eta expansion
*by beta*. Two open solutions agree exactly when their L outputs
agree, by cancellation at the free y. P is a solution after removing
its outer binder.

For h ≥ 1 define

    I = λx.x        T = λa₁ … a_{2h}. I
    c = λr x. r T I^{h-1} x .

Here powers in a spine mean repeated operands. A round contracts a
set of initially present redexes inside out, allowing the empty set
and no newly created redexes. Minimize the number of rounds from
X' c' to a syntactic abstraction, allowing *any* X' =β X and c' =β c
as the two separately supplied closed terms.

**Result.** For every fixed X the minimum is at least 2h+4, with
equality if L_y(X y) has an abstraction reduct at free y. In
particular every fixed point of the literal list printer has the
same minimum, including imitations and the intended exception.
A compatible version for arbitrary printers must allow an infinite
cost. At L_y(x) = Ω even the intended point never reaches an
abstraction in this test. This qualifies the consultation's
Theorem 4 when read beyond its literal printer convention.

Proof. Advancing the source by arbitrary reduction cannot increase
the least cost to a lambda. Use the parallel rectangle, since every
reduct of the old target stays a lambda. By confluence at the free
binder and normality of c we can therefore prove the lower bound on

    (λy. y (λr. y r Q) N) c

for arbitrary Q,N in scope. Indeed X' has a common reduct with
λy.Φ_y(X y), whose variable heads remain rigid. For the upper bound
we can take this shape with N itself a lambda when it exists.

At each round take a complete development. This is fastest for the
test because any first-round endpoint reduces to that development,
so the rectangle applies to the remaining rounds. The first round
gives c (λr.c r Q₁) N₁. Put D(r) = r T I^{h-1}. The second gives

    (λx. D(λr.(λx. D(r) x) Q₂) x) N₂ .

The third gives

    T T I^{h-1} Q₃ I^{h-1} N₃ .

Subscripts allow the corresponding developments and substitutions.
Here there are exactly 2h+1 operands on T. At most one disappears per
round before I reaches the final operand. That redex takes one round
itself. The total is at least 3 + 2h + 1 and this suffices for a
lambda N. For literal printer bodies the same schedule also works
on P c directly since the first round can fire the knot under the
binder. The result concerns this minimum. It does not preclude
other observations of a specialization.

## Which endpoints are expensive

Use the following actual open printer. These are the definitions
in [Stages](../../formal/FrontierResearch/Stages.lean), allowing
programs e,s,d and the seed t to mention y. The printer's bound a
is fresh. Use their fixF, fixG, auxA, auxB with this a and the given
programs. Let f and g denote the resulting mutually unfolding
controls. Put t₀ = t, t_{k+1} = s t_k, E_k = e t_k, D_k = e (d t_k).
These two sequences give the **literal** ends. Write

    G_k = g t_k                       L(M) = λa. Item_0(M)
    Stage_k(M,R) = f t_k (a M) R      Item_k(M) = Stage_k(M,G_k).

All statements below work with no termination requirement on
any program or end. In particular the ends need not give
distinct beta classes. For terms in a common scope let d(V,W) be
the least left budget of a common reduct, with no bound on the
right, or infinity if none. This directional distance obeys the
triangle inequality by the rectangle.

**Open projection.** A comparison d(L(X),L(Y)) ≤ i gives d(X,Z) ≤ i
for Z literally Y or a literal end. Moreover the projected common
reduct can be taken strictly smaller in node count than the given
output endpoint. The budget statement was separately tested in
Lean in both open scopes below.

Here are details on the change from closed projection. Strip the
outer binder. The successive whole weak head moves on the stage
and terminal are

    Stage_k(M,R) →* Stage_k(E_k, Item_{k+1}(M) R)
    G_k          →* Item_{k+1}(D_k) G_k .

They never force the programs. Mark X on the left. On the right
every stored value comes from Y or an end. Use simultaneous
induction on the size of the common endpoint for matching stages
and matching tails. Factor into weak head steps then internal
reductions, keeping the left internal budget at most i as in
[Budget](../../formal/FrontierResearch/Directed/Budget.lean).
After any number of whole stage moves, the endpoint is an application
v u with tail endpoint u. By the literal binder order of auxA, v is
either an application with final operand reduced from a M, or a
lambda reduced from

    λz. Stage_k(E_k, Item_{k+1}(M) z).

For a mark in the current value these two cases cannot cross.
Cancel a in the visible case. In the pending case rename z to a
on both bodies, **keeping y unchanged**, then descend into the
smaller stage endpoint with a marked first tail item. This uses
renaming only and costs no rounds. A mark already in the tail
passes to u.

A marked tail begins with an item applied to the remaining tail.
No stage reaches a lambda by the stage description. So the
application persists. A bare a cannot match it. A right G_k can
match only after its whole move, since earlier stops have a left
child reaching a lambda by the binder order of auxB. Match the
first two items or the remaining tails according to the mark,
again descending to a proper subterm. This proves both assertions.
Neither renaming the pending binder nor dropping the unused
printer name after cancellation changes node counts. The same
reasoning allows a second free parameter besides y.

For example, consider the imitation

    V = λr v. y v (L(r r v))           W = V V B_y .

It too solves the open equation. If neither B_y B_y nor W hits an
end modulo beta, they differ. For a smallest common endpoint, if
both exposed y then projection on their second operands gives a
smaller one. This follows by head factorization through their first
y-headed terms, with the original knots inside L. Before exposure,
the first knot has an abstraction operator. The second either has
an application operator, impossible, or has already consumed its
first V. Matching the two abstraction operators now compares
L(r r) with L(V V r) under a fresh r. Projection gives an
impossibility since r r is normal, no end can mention r, and V V r
can neither reduce to r r nor erase its last r before exposing y.
This addresses imitation only off the list.

## A price obstruction in one beta class

Here the specialization consultation's repaired Theorem 6′
applies without assuming open projection. Use normal codes C_B,C_L
for B_y and λx.L_y(x). Protect each application m n as j m' n'
under a fresh outer λj, recursively translating both subterms.
For J = λa b.a b, choose c bounding the costs of decoding C_B J to
B_y and C_L J x to L_y(x). The latter works at arbitrary x by
substitution with idle reductions inside x. The letter c here is
a natural number, unrelated to the controller above.

For g ≥ c use fresh binders and define, for every closed t,

    U = λr p q t. y (p J) (q J (r I^g r p q t))
    N = λu₁ … u_g. U
    M_t = N I^g N C_B C_L t .

These are open solutions since the first y-headed term on the
head path is H_t = y (C_B J) (C_L J M_t), reducing to Φ(M_t).
For each g the following dichotomy suffices.

* With no hit M_t =β ℓ on any end, λt y.M_t is an injection on
  closed beta classes into fixed points of F.
* Given any hit, there is a literal end ℓ in that same class with
  d(ℓ,Φ(ℓ')) > g for **every** literal end ℓ'.

To verify the budget gain, suppose d(M_t,Φ(w)) ≤ q. The common
endpoint has head y, so the first copy of N into U must have fired.
This takes at least g+1 rounds. Prior to this firing only the guard
spine and tag can change, since its body and code arguments are
normal. Right after this round the pending three applications have
the original codes and a tag t₁ reduced from t. Advance freely by
these substitutions and decoding to Φ(M_{t₁}). Cancel y and use
projection. The result is

    d(M_{t₁},z) ≤ q - g - 1,      z literally w or an end.

In the hit case minimize p = d(M_t,ℓ) over the given hit class,
allowing all tags producing that class and all ends there. If
d(ℓ,Φ(ℓ')) ≤ g, the triangle and gain give a cheaper hit in that
class, impossible. In the absence of hits take a cheapest collision
p = d(M_t,M_u) for inequivalent tags. Until y is exposed the last
operand still has the original tag up to reduction, so their common
endpoint must be y-headed. On the right factor through H_u, then
use its c-round decoding and the rectangle. This yields
d(M_t,Φ(M_u)) ≤ p+c. The gain gives either a hit or a cheaper
collision, both impossible. This proof uses normal U prior to
substitution, repairing the initial informal variant in the report.

Consequently any finite spectrum here would require, in **one
fixed class**, infinitely many syntactically distinct fixed ends
of unbounded minimum price against the entire menu. Indeed for
every g ≥ c there is a hit. Pass to one class along unbounded g
by finiteness. Each individual fixed end has finite price against
itself. This does not exclude a self-printing menu. Even when
there is one such class, its minimum specialization delay is
exactly the same as the designated exception's.

## Evidence and limits

Ordinary arguments above. The specialization consultation at
f71f1f6 provided the guarded probes, imitation and the preliminary
delay analysis. The exact timing theorem, open projection tests,
and concentration of prices are follow-up work. Rechecked its
temporary GuardPhase and VacuousSpine in Lean 4.33.1, then tested
the stronger statements at 937c813, from formal via
`lake env lean --stdin < "$file"`. All passed. SHA-256 values

    GuardPhase       9e83952ea81265a280a2ae2b5a2f23c42e5d42ce2c47f0052986ad5972b2fd76
    VacuousSpine     12014c212135bee4f2d00a4a330244f35c2f9791af1289879fc91201fc547faa
    FullDelay        1b2437febc3f477a28f57c55182eec502473659a738eb5aa8262d4501870097e
    OpenProject      fb05af045917a60c216d9dbcb5567fa610f8e67e7c2460c3c1856a3067a40714
    OpenProjectTwo   d656ae8426b1fa8bce00a96212a702502f91fea97e3af76b196f2cb8c0855b11

FullDelay.lower takes any reduction to the displayed application
at h = n+1 and any i-round path to a lambda. It concludes
2(n+1)+4 ≤ i. Upper exhibits a path of this length at a literal
lambda N. It reuses the vacuous spine test and checks the first
three developments by the library dev. The open tests replay
Stages, Has, onLeft and Directed.Project on T Unit and T Bool
with an extra name for the printer and the revised closeName.
The conclusion is Found at the given budget with literal right
source. Reported dependencies are propext and Quot.sound, also
Classical.choice for lower and the consultation tests. No Lean
claim is made for the full informal arguments. No explored script
is part of the formal library.

This stops the minimum-delay test. Can the required high prices in
a single class force a merger using the actual proofs producing
the literal ends? The count of the unrestricted problem remains
open.
