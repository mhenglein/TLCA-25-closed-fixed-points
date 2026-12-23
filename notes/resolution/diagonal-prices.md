# Charging a diagonal in a proof about a swap

23 December 2026. [#150](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150).
Base 3c2d61f. Work in pure beta, including closed divergent terms.

## Test

A possible way to secure a prescribed two-cycle is to store both
x and F x at once, and use a printed diagonal (q,q) when q is
certified fixed. Even if the two entries on the diagonal advance
to exactly the same syntax, can we infer a strictly cheaper join
of x and F x from a join on the list containing their packet?
A positive answer would address the cost obstruction in
[Moving phase](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2bc131d9373a716dadbb27160c5318b5f3fa0674/notes/moving-phase.md).
One would still need separation against every possible matching
and coverage at period two. Use the same F in its own packet.
Try to defeat a joint or directed bound at one fixed certified q
with any prescribed extra delay. Check both orientations, exact
synchronization, comparison after an arbitrary fixed number of
iterations, and the complete fixed count of the control. Use
temporary Lean for the lower bound on the two arms and the
simultaneous upper bound.

## Result

The proposed cost inference fails. For any prescribed delay g, a **single
closed injective** F has a fixed q and inputs X_n with the following
properties. Write j for minimum sum of the numbers of parallel beta
rounds to common syntax, with idling allowed.

* Every join of X_n and F X_n uses at least n-c rounds on the first
  and at least n on the second, for a constant c independent of n,g.
* The two fields of (X_n,F X_n) can reach **the same** reduct R in
  n+c' simultaneous rounds. Two copies of q reach that same R in
  c' rounds. F stores the very packet (x,F x) in its second field,
  up to a fixed number of steps. A join of that field with a
  designated comparison value costs at most n+g+O(1) total.
* All inputs here are fixed. The same F also swaps genuinely distinct
  classes. The count at F, and at its square, is exactly aleph_0.

This is sharp for comparison of the packets. In general suppose
(x,y) and (q,q) reach a common pair in a,b rounds respectively.
The two histories of q have a common continuation using at most
b rounds on each arm by the parallel diamond. Projection at the
literal pair thus gives j(x,y) ≤ 2(a+b). Here even identical
histories on the right can cost the full factor two in the limit.
The two *directed* costs may both be large even when advancing the
copies of q costs a constant. This does not claim that either
directed cost must exceed the **sum** a+b.

## A list with one rule

Write (x,y) for λa.a x y with fresh a. Let I = λx.x and let D_n
be the left-associated application of n+1 copies of I. Put

    L = λl c s.l l c (c s)             V = λv c.c (v v c)
    d_r = D_g (r,r)                     e = I
    J_r(m) = λa.L L (a e) ((a m) (V V (a d_r))).

Here g is fixed. The syntax D_g (r,r) requires g+1 rounds to expose
the pair. Reductions in r can proceed while these are paid. We
only need the cost for this particular spelling.

J_r identifies e with d_r. On J_r(e) grow the right end once,
and on J_r(d_r) grow the left end once. Each word now reads e,d_r.
There are no further identifications modulo beta. Indeed apply
the two separate reduction grammars in
[One slot](one-slot.md#reading-an-arbitrary-reduct) with c = a e on
the left and c = a d_r on the right. The left grammar never
inspects the right parameter and conversely. Every reduct has
a last operand consisting of a word of left letters, one old
letter, and a right generator, possibly already exposing right
letters. When two reducts coincide, a letter cannot face an
unexpanded right generator, whose operator is V V or a lambda,
never a x with a free. Each old letter thus meets the other old
letter or a letter carrying a reduct of e or d_r. In the latter
case both old inputs are in the identified classes. In particular
J_r is injective on pairs, since e cannot be a pair. This
argument applies to all closed fields, including divergent ones.

## The operator

Use expression templates, inlining their bodies where indicated.

    π = λt.t (λu v.u)                   σ = λt.t (λu v.(v,u))
    P(x) = σ (π x)
    A_r = λs x.J_r((x,(P(x),s s x)))   H_r = A_r A_r
    F°_r(x) = (P(x),H_r x)             F_r = λx.F°_r(x)
    C_r = λs z.J_r((Z,F°_r(Z)))        where Z abbreviates (σ z,s s (σ z))
    W_r = C_r C_r                      X_r(z) = (z,W_r z).

In particular H_r x reduces to J_r((x,F°_r(x))) in two steps.
Thus equality of outputs of F_r identifies the J_r values and
then the first components x of the displayed packets. This gives
global injectivity, without assuming that either input is fixed.

Let z = (u,v) and z' = (v,u). Then

    F_r X_r(z) = X_r(z').

For the first field compute π and σ to z'. For the second,
H_r X_r(z) unfolds to J_r((X_r(z),F°_r(X_r(z)))).
The other field W_r z' unfolds to this very expression with
σ z' in place of z. Reduce σ z' to z everywhere. The joins
are bounded independently of u,v,r,g, since these are finite
reductions at free parameters, with d_r left untouched. In
particular F_r X_r(z) reduces to (z',T) with some T in at most
a constant c rounds by just computing the first field.

Now set z_* = (I,I), U = λs.X_{s s}(z_*), r = U U, F = F_r,
q = r and Q = X_r(z_*). Thus q reduces to Q by one step, and
Q is fixed. No parameter r is supplied by a test or an oracle.
For any closed t, X_r((t,t)) is fixed, and projection recovers t.
Taking Church numerals gives infinitely many classes. Countability
gives the reverse bound. Unequal u,v give a proper two-cycle by
the same projection. In fact F squared fixes all the X_r(z) with
z a pair. This proves both asserted counts without assuming that
these are all the solutions.

## Costs

Take X_n = X_r((D_n,I)) and Y_n = X_r((I,D_n)). Both terms reduce
to Q in n rounds by advancing every copy of D_n. One round can
shorten the spine of D_n by at most one, since initially only the
innermost application is a redex and all the I's are normal.
The constructors of both enclosing pairs persist in every reduct.
Thus any common reduct of X_n and ( (I,D_n),T ) requires n rounds
on **each** side. This applies to every T.

If X_n and F X_n join at i,j, use the c-round exposure of
((I,D_n),T) from F X_n. Residuals of those c rounds across the
j rounds cost at most c at the join, showing n ≤ i+c. In the
opposite direction the residual j rounds still cost at most j
after exposure, showing n ≤ j. These are separate rectangles,
so no simultaneous optimality of the continuations is assumed.

Meanwhile in n rounds X_n and F X_n reduce to Q and F Q,
respectively. Those have a fixed common reduct R at bounded
cost independent of n,g by the calculation at z_*. Thus both
fields can reach R in n+O(1), with q reaching R for a constant.
For the comparison

    J_r((X_n,F X_n))    versus    J_r(e)

grow the left end once on the first and the right end once on
the second. The words are e,(X_n,F X_n) and e,d_r. Keep the
two remaining generators identical. The differing letters can
now be joined at (R,R) with n+O(1) and g+O(1) rounds respectively.
The same upper bound holds starting with H_r X_n, using the
literal F°_r(X_n) after unfolding. No reduction of a waiting
generator or of an interior copy of F is needed to save cost.

Extra finitely many observations do not fix the bound. Fix k.
Every F^l X_n with l ≤ k reduces in O(k+1) rounds to a pair with
first field literally (D_n,I) for even l or (I,D_n) for odd l,
by projection and swapping. Opposition of parity thus still
forces both arms to cost at least n-O(k+1), by composing the
two exposures with the presumed join using residual rectangles.
Yet the entire finite tuple reaches identical entries in n+O_k(1)
rounds. First replace all D_n in the input positions by I, then
join the finite family F^l Q. The latter joins can be chosen
uniformly in g by first treating the delay operator D_g as a free
parameter throughout the fixedness calculation and confluence.
This last observation concerns the tuple cost, without asserting
that J_r prints tuples of longer arity.

## Verification and limits

Temporary DiagonalOverlap.lean, SHA-256
`8266abec636d649eb031fbcac1ab6d8f926d4b1b0a73a2f652537da4bb3bf6bb`.
From formal/ at 3c2d61f, Lean 4.33.1, lake env lean --stdin with
the file on standard input, PASS. Theorem offset is the lower
bound at arbitrary second fields after a c-round exposure on one
arm. Its inputs are parallel rounds of the actual syntax, with
two nested pairs using terms at the enlarged variable types.
Theorem allCopies advances any selection of holes together in an
arbitrary syntax by substitution. The printed dependencies were
propext, Quot.sound and also Classical.choice for offset. The
list argument, operator and iteration claims are ordinary proofs.

Freeze the attempted strict numerical descent from synchronization
alone. The example uses controls already in the same class and
does not equip a proper two-cycle with a certificate for release.
It does not settle whether a restriction on *which reductions*
can certify a release, or a proof involving the origin of the
two entries, can protect a nontrivial cycle. That is the missing
step before any use of such a swap for a finite non-singleton.
