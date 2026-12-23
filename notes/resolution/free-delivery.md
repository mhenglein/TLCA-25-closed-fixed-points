# Does stopping a single list leave infinitely many solutions?

23 December 2026. #150. Draft bd0303e. Pure beta on all closed
terms. The menu consultation identified a gap in applying the
[stopped first-list argument](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dce106aa6728b43870783176c4d4f3ebb250bf59/notes/stopping-printers.md#2-a-stop-on-the-first-list)
to a single list. Its infinitely many default inputs are themselves
fixed and the work of decoding them need not have a uniform
parallel bound.

## Route and first tests

Use the specific [delivery construction](../dec22/2026-12-22-delivery.md).
Let a weak head step at a term ending in I, or headed by I with an
operand, cost zero anywhere. Test residuals across an arbitrary
parallel step, duplication under a binder, and factoring through a
pending stage. A failure at the last operation would invalidate
the usual projection. Use guarded probes with no I argument on
their exterior spine, *including the tag*. Check first whether
a tag changing to I would undo the bound. If the rules survive,
use zero cost delivery for the raw ends and charge ordinary prices
only to actually approved spellings. A proof must allow arbitrarily
many default occurrences at arbitrarily late indices, and all
reducts of user tags. An unbounded family of exceptional prints
remains for the running case.

## 1. Answer

With this choice of delivery, **yes**. Even finitely many distinct
literal fixed inputs, printed infinitely often with arbitrary
delays and padding as below, suffice to give a closed injection of
all beta classes into fixed points. In fact one closed expression
realizes all the following comparisons at once. For arbitrary
closed h,k,t,u it satisfies

    X(h,t) =β F(X(h,h t))
    X(h,t) =β X(k,u)   iff   h =β k and ∃n ≥ 0. hⁿ t =β kⁿ u .    (1)

Here powers denote iteration. Thus the image models the inverse
step after identifying inputs that meet at equal times. For
example h = I gives the injection. For each positive period take
h to cycle the corresponding normal projections, giving a cycle
of that least period since simultaneous iteration never identifies
two different projections.

This concerns an installed operator. It does not replace the
decoder of a previously specified literal term by fiat. It uses
no equality test on classes and does not assume that the approved
values have different classes. It applies whether or not its
designated P and S merge.

## 2. A directed comparison with some steps free

Use ordinary parallel reduction, charging one per round. Also
allow any number of free rounds interleaved anywhere. In a free
round take an ordinary parallel step subject to this restriction
on every selected redex in the source.

* Its operator is the literal identity I, or
* one operand on its left-associated application spine, starting
  with the operand of the redex itself, is literally I.

Thus one can use this second permission up through operator edges
only. Passing into a binder body or the argument of an application
starts a new spine. Choices and tests use unlabelled syntax up to
renaming. In particular any one weak head step at H I is free.
For a path to a common reduct write d(X,Y) for the least total
charge on X, leaving the path on Y unrestricted. Use infinity in
the absence of a common reduct.

**Residuals.** The free round against an arbitrary parallel round
can be completed with an arbitrary parallel round after the free
one and a free round after the arbitrary one. To see the scope
of the permission, pass a flag h down the operator spine. At the
root it is false. At an application m n kept by the round pass
h or n = I on the left and false on the right. At a binder use
false in the body. A contracted root must have h, operator I or
operand I, and the reductions of body and operand have flag false.
Substitution of terms related by free rounds at flag false
preserves the flag of the receiving reduction. Prove by induction,
using that a literal I survives substitution, and allowing a flag
to increase. The parallel diamond induction now works with the
same flag on the free sides. A witness n = I survives the other
round since I is normal. When the other side contracts a retained
application, its operator had to be a binder, so its body has no
inherited permission. Use substitution on that body and operand.
When both contract use the same substitution argument. This
explains why the permission can safely extend through a spine.

Rectangles follow by iteration, one free or charged round at a
time. Consequently advancing the left argument costs nothing,
and d satisfies the triangle inequality. These statements do
not grant arbitrary advancement on the right.

**Exact endpoint.** Factor a path into weak head steps and then
internal steps with at most the original charge. Internal steps
reduce only the body at a binder, and at an application are
internal on its operator and unrestricted on its argument.
In an internal *free* step all binder bodies and spine arguments
have flag false.

For details take the [indexed parallel proof](../../formal/FrontierResearch/WeakHead.lean)
also for flag-carrying rounds. The development index adds under
application, is unchanged by a binder, and for a contracted root
is one plus the body index plus the argument index multiplied
by the number of substituted occurrences in the reduced body.
A noninternal round splits off one weak head step, decreasing
the index by one. At a root use the substitution lemma, whose
index is the old index plus the sum of substitution indices at
free occurrences in the target. Induction therefore factors a
free round at **either** initial flag into a head path and one
internal free round. To postpone an internal free round past a
head step combine them into a single round with initial flag
true and factor it. Only the single new spine contraction needs
that flag. The result is again internal at the end, irrespective
of which initial flag was used. Repeat along the head path. The
ordinary round case uses the ordinary factorization. Working
back from the last round now gives the assertion.

An important restriction is that at a persistent application
m n an unrestricted free round need not project for free on m.
The exception is n = I. If m can never reach a lambda and n
can never reach I, both children project with at most the same
charge by induction on the path. For a rigid variable head,
only its argument matters, so there is no restriction on n.

## 3. Reading through the list

Use the terms of [Delivery §1](../dec22/2026-12-22-delivery.md#1-terms-order-of-installation-and-costs),
F = λx.B[x]. Thus B[x] = λa.a D (Stage₀(x,G₀)) with

    Stage_j(x,R) = f f g a t_j (a x) R        G_j = g f g a t_j
    Item_j(x)    = Stage_j(x,G_j)             t_{j+1} = s(t_j).

The index t_j here is the literal iterated block expression.
The two raw ends at j are V(t_j) and U₀(t_j) with f,g installed.
The directed reading at charge i gives

    d(B[x],B[y]) ≤ i   implies   d(x,z) ≤ i

for z literally y or a raw end. The induction is as in
[Open projection](controller-answers.md#which-endpoints-are-expensive).
Strip the outer binder and rigid head. Whole weak head moves on
a stage replace the current x by V(t_j) and the tail R by
Item_{j+1}(x) R. The whole move on G_j gives
Item_{j+1}(U₀(t_j)) G_j. Before the final stage operand is
consumed, the operator either still has final operand a x or
is the lambda waiting to put the old item on the tail. These
are just the six and four binders of f and g. The pending body
comparison again uses renaming of its last binder, preserving
permission. At a wrapper a x keep the argument. In matching a
marked nonempty tail Item_{j+1}(x) R the item can never become
a lambda. Crucially R is G_j, another nonempty tail or the
bare variable a. None reduces to I. For G_j use the weak head
prefix just described, before and after the last operand is
taken. Thus both child projections in §2 are legal. In the case
of a right G_j, an early stop has an operator reaching a binder,
impossible against a left item. All descents are to a proper
subterm of the common endpoint, or to a renamed pending body.

By [Delivery §§2–4](../dec22/2026-12-22-delivery.md#2-a-normal-reader),
each raw print B¹⁰[M(t_j) I] reduces **for free** to B¹⁰[Y].
Indeed the delivery derivation uses only structural steps and
weak head steps at H I or I W. The running time of the code
computation is irrelevant. One can take Y = Bᴺ[x], or

    Y = Eʳ(J_s(Bᴺ[x]))

with arbitrary finite r,s at that instruction. Here E wraps
every node in I, and J_s inserts s vacuous binders and applies
them to s copies of I. All the added contractions are free,
including under binders. For this variant give the same reader
the entire delayed syntax as its output tree. No assertion about
unrelated implementations of a delayed decoder is needed.

## 4. A single bound and a single program

Assume a set M containing all raw ends such that each y in M
has some z in M with d(y,B[z]) ≤ b for a common finite b. For
the stopped single printer use the ends and every Bᵐ[x] for
m ≥ 0 and x a supplied input or default. Literal positive powers
cost zero by removing one layer in the choice of z. So do raw
ends by §3 since they deliver at least ten layers. At the finitely
many distinct literal inputs use z = x and take the maximum of
their finite charges since they are fixed. This is existence
only. It works for any schedule with such a bound, independently
of how many times the inputs are printed.

Write J = λa b.a b and K = λa b.a. Form the normal program C
by coding λx.B[x] under a fresh λj, replacing each application
recursively by j applied to its two translated children. Choose
c bounding the ordinary open reduction

    V*(x) = λa.C J x a →* B[x].

Decoding C J followed by substitution and supplying a to the
literal binder suffices. Choose g > max(b,c). Set

    ⟨h,t⟩ = λl.l h t             σ(w) = w (λh t l.l h (h t))
    U = λr p w a.p J (r K^g r p σ(w)) a
    N = λu₁ … u_g.U               with all u_i unused
    Z(w) = N K^g N C w            X(h,t) = Z(⟨h,t⟩).

In spines K^g denotes g operands. Start with any tag beta equal
to a displayed pair. This domain is closed under reduction and
σ. No tag in it can ever reach I, by the rigid pair head and
arity. Neither can K,N,C, all normal with more than one binder.
U is normal and distinct from I. The first head exposure of Z(w)
is V*(Z(σ(w))). This proves the first equation of (1).

In any charged/free path from Z(w) to a binder, the first g
vacuous contractions each cost a separate paid round. While
they remain the head is a normal vacuous prefix of U and no
operand can become I. An ordinary parallel round may consume
only one of these binders. An uncharged round cannot consume
even one. At the round consuming the last of these g binders
the result is U N C w' with w →* w'. In particular no work in
the body can have copied N earlier. This is why a plain
arbitrary tag in final position would be wrong. With final I
one can run **the entire head path of the operator** for free.

Given d(Z(w),B[y]) ≤ p, the endpoint is a binder. Charge through
the g guards, then advance freely on the left by ordinary
reduction from U N C w' to B[Z(σ(w'))], using the rectangle
on what remains. Read by §3. Hence

    d(Z(σ(w')),z) ≤ p−g     for z equal to y or a raw end.       (2)

If any probe meets M, minimize p = d(Z(w),y) over all such tags
and y in M. The b comparison and the triangle give a comparison
to B[z] at cost at most p+b. Equation (2) gives a strictly
cheaper hit, impossible.

Finally suppose two tags never become equal under simultaneous
iteration of σ but their probes agree. Minimize the comparison
price over these pairs. If the common endpoint is an application,
it retains as final operand a reduct of each tag by exact ordinary
head factorization, since consuming the tag immediately gives
a binder. This contradicts inequality at time zero. Otherwise
the right path factors through V*(Z(σ(w₂))). The rectangle for
the c-round decoding gives a comparison of the left probe to
B[Z(σ(w₂))] at price at most p+c. Now (2) would give a hit or
a cheaper collision of tags which still never synchronize. This
proves necessity in (1). For sufficiency unfold both probes the
common number of times, using equality of the resulting tags.
In particular arbitrary divergent programs and labels are allowed.

## 5. Relation to the proposed stop

The menu consultation (report SHA-256
41c6fabc6896d3f5f630bf993d6f7ef5b386697ff283473e8974d327209a0c8c)
also checked the following logical limitation. Suppose an actual
race fires on finding a valid positive test equivalent to merger.
If it fires, the targets have already merged. If, in a specified
stopped system, every first hit needs a nondefault committed
approval and every approved hit gives a merger, then no hit is
equivalent there to absence of hits on those approvals. Passing
such a test for every cutoff implies the same in a proposed
running system **if** every finite positive witness persists into
sufficiently late cutoffs. This last transport is an assumption
about the comparison of systems. A positive proof can depend on
the actual program text. Merely giving two different programs
the same initial outputs does not establish that assumption.

For the specified single reader, if the stop leaves finitely many
distinct literal fixed inputs and otherwise defaults, (1) gives
infinitely many solutions in that actual stopped case even when
the intended pair merges. This is separate from the conditional
argument across cutoffs. See also the
[graph level test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dce106aa6728b43870783176c4d4f3ebb250bf59/notes/graph-list.md#7-all-indices-at-one-level).

## 6. Evidence and limits

Ordinary proofs above. Focused temporary tests run from formal
at ca44010 with Lean 4.33.1 by `lake env lean --stdin < "$file"`
passed. SHA-256 values

    FreeFactor       156ab999318adef3e6f5b2aa04077898c25226e5c21315ffa0a952ef7e28e6f4
    FreeGuard        ad08354dbdfb3198ee1398b8de40843c561da0ebeef4b1e27f2eaff1611d04d4
    FreezeInert      dde5784fab3277593b63bd97159611593a04c08f105745c232f8a2190081267a

FreeFactor uses the indexed proof from WeakHead, with explicit
permission flags. Paid.rectangle, Paid.factor, Paid.inert,
Paid.headVar, freeHead and freeHeadI check the mixed paths,
including the side condition on a final argument. FreeGuard
adapts the consultation's GuardPhase to these paths, proving
gateLower and the opposite badTag test. Reported dependencies
are at most propext, Quot.sound and Classical.choice. The menu
consultation's FreezeInert only checks the outcome implications
under its explicit hypotheses. It makes no claim of lambda
calculus soundness for a race. The combined result is not a
formal proof.

For the running schedule there can be infinitely many different
literal approvals with unbounded charges even if all are beta
equal. Can a more selective permission distinguish just the
designated gate, while admitting an adequate proof at every
other class? The general problem remains open.
