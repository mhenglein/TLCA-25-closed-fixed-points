# Reading a hidden argument uniformly

23 December 2026. [#149](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149)
and [#150](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150).
Base f25a426. Finite lambda terms, beta only. Include divergent
inputs and all fixed classes.

## Target and route before testing

[Two actions](crossing-actions.md) can commute and retain a difference
even when each has a collapsing member, by letting one action run
on the result of a function and the other on its argument. Can
one retain a finite number of idempotents above one by coupling
the two actions in **one** monoid? Try to remove the action on the
results by the comparison for [zero outputs](common-factors.md).
The residual action on arguments might have no uniform program,
even when we have a program for the original family.

First test whether one can always read back a single argument
in this situation. With f fresh, suppose every closed input to
a program gives a term using f only in calls f v with one
common v. The v can depend on that input. There is no supplied
algorithm for choosing v, and the term surrounding the calls
may be different for every input too. Try one divergent input
and lift the finite list of calls there. The first possible
failure is a call under a binder acquiring a new argument after
the input changes. Check that the argument is independent of
these binders, and compare the list with a second closed input.
Use temporary Lean on the substitution and comparison. Apply
the result to the coupled actions, then test the need for
hypotheses on the two action families. A reduction that still
requires a monoid with arbitrary extra binders will leave the
[general counting question](../../research/problem.md) open.

## 1. Uniform recovery

Let t range over all closed terms. Let f and a vector b of names
be fresh. Use one fixed expression W(t,f,b), with no other free
names. Suppose at each t

    W(t,f,b) = C_t(b, f V_t(b)),               W(t,f,b) needs f.         (1)

Here = is beta equality at the free names. The expression C_t
can copy or ignore its slot syntactically, apply the slot to
additional operands, use it under binders, or diverge. Neither
C_t nor V_t may use f. Need means that no reduct omits the
indicated free name. It respects equality by confluence. No bound,
uniformity or decidability assumption is made on the witnesses.

**Theorem.** The argument V_t is unique up to beta. There is one
closed program H such that H t b = V_t(b) for every closed t,
with the b names left free. We can use a single expression for
the outer contexts as well, by replacing f in W by λv.y with
v fresh and using the resulting expression on slot y. Thus an
implicit factorization (1) can be required to be uniform. This
is a statement of existence. The conclusion does not assert an
equation at free t.

**Comparison.** A marked term at f is a term built using arbitrary
variables other than f, applications, abstractions fresh for f,
and whole marked calls f v. The v use only b freely. In particular
a binder put around a call does not bind a name of its argument.
Keep renaming fresh. Reducing inside the call can only advance
the argument. No call supplies a binder. Exterior steps move,
copy or erase whole calls and changes of local variables cannot
affect the inside of a call. Thus each surviving f anywhere in
a reduct still has its direct argument, a reduct of one of
the original arguments.

Whenever two such terms are equal and need f, take a common reduct.
A surviving f enforces equality of one argument from each side.
This proves uniqueness in (1). More generally if one side started
with a list of possible arguments and the other used just V, then
some member of the list equals V. Several f's can lie in the same
subterm. One f suffices.

**A finite list.** Choose Ω = (λv.v v)(λv.v v) for t. Take a common
reduct of the two presentations in (1). On the right every f occurs
in a call f v as above. Lift the left path back to W(t,f,b) with
t now a fresh name. The inserted Ω cannot supply a binder, has
no free names and only reduces to itself. Internal steps in copies
of Ω can be omitted. The resulting open reduct is also a marked
term at f, now allowing b and t in arguments. Indeed the f and
the application directly above it in the common reduct must
both be outside the substituted copies. Replacing those copies
in the arguments by t cannot introduce a local name. This is
why simply inspecting an arbitrary open use of f under a binder
would not suffice.

Write the resulting nonempty finite list of arguments as
V₁(t,b),…,Vₖ(t,b). Fill t with **any** closed term, which cannot
supply an f. This gives another marked reduct. Compare with
(1) at that input. Some Vⱼ(t,b) equals V_t(b).

**One choice.** For position j search for a finite beta proof of

    W(t,f,b) = W(t, λv.f (Vⱼ(t,b)), b).

By (1) and the comparison, this is equivalent to Vⱼ(t,b) = V_t(b).
The search uses no C_t or V_t as input. Each success set is
computably enumerable and invariant under conversion of closed t.
The sets cover all closed terms. One covers every input. For if
each missed some term, hardwire one missed term for each, and
take a program waiting for any success on its own text, returning
the missed term for the first successful search. The numerical
recursion theorem supplies such a finite text, as in the
[earlier finite choice argument](common-factors.md#3-from-arbitrary-right-factors-to-an-image).
There must be a success, contradicting invariance. Abstract the
corresponding Vⱼ over t and b. This proves the theorem.

In fact the first two steps give extra information even if the
successes do **not** cover every input. If (1) holds at Ω, a single
finite list works on every closed input satisfying (1). If just
W(Ω,f,b) loses f, all inputs lose f by the same lift. Without
need the output can be constant and the argument arbitrary.

## 2. A test on actual fixed inputs

There is another way to get a finite list, without using Ω or
an assumption on all inputs. Fix any closed F and use the point

    I = λx.x,       D = λd q a v w b.q I,
    P = λr.r D Q I (r r),               p = P P.

Choose Q closed normal with Q I reducing to F, for example by
guarding every abstraction with a fresh j recursively and
abstracting j. The guard replaces λv.M by j (λv.M′), leaving
variables and the application constructor unchanged. Thus every
application in the translated body has a variable head. The
[whole call](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dce106aa6728b43870783176c4d4f3ebb250bf59/notes/pin-interpolation.md#5-a-collision-and-two-different-outputs)
has normal halves. Its first contraction gives P D Q I p.
The operator P D Q I reduces to F, as one sees by first exposing
D with its six arguments. Hence p is fixed.

Suppose (1) holds at t = p. Then for some positive n the expression
W(Fⁿ x,f,b), with x free, has a beta-equal marked presentation as
in §1 with arguments Vⱼ(x,b). For **each** j we have

    Vⱼ(p,b) = V_p(b).

Indeed join W(p,f,b) to the right of (1). In the left history
track the supplied copies of p, keeping only the indicated new
recursive copy after each unfolding. This increases the generation
by one from an initial zero. A marked call cannot be used as a
binder before opening. All other steps copy, transport or erase
whole marks. Choose n above every generation reached, including at
subsequently erased sites. Replace every surviving mark at generation
g by F^(n−g) x. Read the history backwards. Exterior steps respect
this replacement by substitution. An opening respects it up to
beta since P D Q I = F. This gives the claimed equality.

In the endpoint each f was in a call f v with v a reduct of V_p(b).
These calls cannot be inside the changed marks, which are closed.
A change within v can introduce x but no local names. Restoring x
to p restores every mark up to conversion. This proves the assertion
for every j.

Here are two consequences without a monoid assumption.

* At **any other fixed point c** satisfying (1), at least one j
  works on p and c simultaneously. Apply the comparison at x = c
  using Fⁿ c = c. In particular a table of two such hidden arguments
  is realizable by a closed program on those two inputs. The index
  can depend on c. A finite list of fixed inputs is not the covering
  hypothesis of §1.
* If V_p(b) has normal form N, **all** the f sites may be taken to
  have argument N, with x still free. To see this, reduce all those
  arguments in the join to N before making the cuts. A surviving
  marked p anywhere in N would be a redex. Consequently for every
  c in the image of Fⁿ, W(c,f,b) has a presentation using f only in
  f N, including the possibility of no f. At every such c satisfying
  (1) we necessarily have V_c(b) = N. Thus two different normal
  arguments, one at the specified p, cannot be encoded in this
  way even inside arbitrarily divergent outer contexts.

The cut needs its chosen forward call. For instance, for the more
usual (λr.F (r r)) (λr.F (r r)) a half can already change how it
uses r r before the outer contraction. A proof by simply treating
its two halves as normal would not justify the same cut.

## 3. Coupled actions on results and arguments

Use composition u ∘ v = λa.u (v a) on terms having abstraction
reducts. Equality at a fresh argument determines such a term by
abstraction. Let R be a closed retraction on closed classes,
with image a monoid M under composition. Require that each
m in M have *some* description

    m = λf b.L_m (f (A_m b)),                                          (2)

with L_m and A_m closed abstractions. There is no supplied choice
of either program. Suppose some m f b has no abstraction reduct
at free f,b. We call such an expression a zero.

**Reduction.** If the number of idempotents of M is finite above
one, the following properties are necessary.

1. There is just one result action L for the whole family. It
   is idempotent and needs its input.
2. The argument actions are uniquely determined and give a monoid
   of abstractions under composition, itself the image of a closed
   retraction. The correspondence reverses the order of multiplication
   and preserves the exact count of idempotents.
3. **Every** argument action A has A b reaching a binder. Thus
   having even one zero at the second test rules out the proposed
   count. The two test members of M can differ.

In particular this addresses the case of two binders followed by
a zero for (2) when an argument action stops after its first binder.
The reduction to a further monoid does not in general remove an
iteration of this difficulty.

**Verification.** Use the [absorber argument](state-products.md#1-two-preliminary-obstructions)
to obtain an absorbing element z. Write e for the identity. The
result action is always unique, since at a free y

    L_m y = m (λv.y) I.

It therefore has a closed parametrization from m = R t. Substituting
(2) gives L_(m ∘ n) = L_m ∘ L_n. Its image has identity L_e and
absorber L_z. One L_m y is a zero, since an abstraction there would
persist upon substituting f (A_m b) for y. Thus L_e y is a zero as
well by the identity law. So e f b is a zero. In fact substitution
of a variable-headed application for y cannot introduce a crossing
redex. Every reduction exposing an abstraction would therefore lift
to one at y.

Suppose L_z y loses y. Then z = λf b.c with c closed. The operator

    G t = R(t ∘ t)

has exactly the idempotents of M as fixed classes, since each output
is in M and R acts identically there. Now c is a zero by the finite
view test [C004](../../research/claims/C004.md), as otherwise z and e
would differ at the third binder. Use the template T(x) = λf b.x
omitting both arguments. We have G(T(c)) = T(c), so G(T(x)) has
a reduct of that template at a free x. To see this, join the two
sides at c and lift the G reduction past the inserted zeros. Neither
outer binder can be supplied by a zero, nor does restoring a variable
in place of its residuals introduce either local name. Thus the
[argument erasure theorem §§1,6](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dce106aa6728b43870783176c4d4f3ebb250bf59/notes/erasing-arguments.md)
applies. At finite count a power on a fresh variable already has
that template. This puts e in it too, impossible for a left identity
of a nonsingleton M.

Therefore L_z needs its input. By the
[nonconstant absorber test](common-factors.md#3-from-arbitrary-right-factors-to-an-image)
on the result actions, their monoid is a singleton. This proves 1.
For every m the term L (f (A_m b)) needs f, by lifting past the
variable-headed input. Apply §1 to W(t,f,b) = R t f b. It gives
a closed H with H t b = A_(R t) b. We can make H t an abstraction
by the explicit final binder. Uniqueness holds for all choices
in (2). In the product the two result actions compose to L, and
the argument is A_n (A_m b). Thus

    A_(m ∘ n) = A_n ∘ A_m.

Conversely A_m determines m. For any input u let
Φ(u) = λf b.L (f (u b)). Then u ↦ H (Φ(u)) maps into the argument
monoid and fixes each A_m because Φ(A_m) = m and R m = m. This
proves 2. Now [Common factors §1](common-factors.md#1-the-conclusion)
applies directly to this retraction, proving 3.

## 4. Limits and checks

For any monoid N of abstractions on a closed retract, use
m_u = λf b.f (u b) for u in N. Products reverse and one recovers
u by applying m_u to I. A retraction is t ↦ m_(r(t I)), where r
retracts onto N. Here L is identity, with L y a zero since a bare
variable cannot expose a binder. Taking N to be all abstractions,
with r t = λb.t b, gives infinitely many idempotents, including
the constant maps. One can repeat the lift to get arbitrary finite
chains of argument tests. The original ground monoid need not be
presented with an explicit bound on such a chain.

For a lift with a binder at the left test take L x = λv.v (x I).
We have L (L x) = L x. With Φ as in §3, Φ(u) (λa d.a) b I = u b.
Therefore use the same reversed multiplication and replace t I
in the retraction by λb.t (λa d.a) b I. Both lifts preserve the
idempotent count of whatever N was used. Neither supplies a new
count by itself.

From formal/ at base f25a426, Lean 4.33.1, lake env lean --stdin,
external input HiddenArgument.lean, SHA-256
e63ef2d025138475307b868717add9bdb2c7d7b86338b718efabcde6f3c6622d.
HiddenArgument.menu checks the finite list step starting from
the lifted endpoint. Reflect says a variable whose image uses
only the allowed names itself belongs to the allowed names.
The test for f requires that it be the only variable mapping
to that bare name. In the application take the distinguished
name f separate from the allowed names b,t on the open side
and b on the filled side, with a dummy extra unused name if the
latter list is empty. The substitution t := Ω has the required
properties, since every excluded variable remains itself.
HiddenArgument.recover checks the comparison of the finite list
after substitution against a single argument through arbitrary
beta conversion, assuming need and a left inverse on the name
embedding. Both report propext and Quot.sound. The initial lift
of a path at Ω, finite choice, the marked cut in §2 and the
monoid arguments are ordinary proofs without independent review.

The residual question is whether a finite count above one can
persist in compositions that use their input function at more
than one argument, or return transformations with further
binders at every argument test. A general closed operator need
not even come from a monoid.
