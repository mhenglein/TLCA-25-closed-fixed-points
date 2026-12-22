# A counter test that keeps the whole function

22 December 2026, #150. Base 907391d. Work in pure beta. The
shifted-counter list uses X(s z) as its next input. In a long
comparison that leaves no copy of X on its own. Can a *different*
list, independent of the operator, enforce the backwards implication
for the counter while leaving the whole function as a payload? The
target is to obtain coverage at all counter stages and a decreasing
comparison to a protected solution. Test in particular whether an
activation at a late stage has to be paid for again at every step,
and whether the slow steps can be placed after the stage is known.

## Construction to test

Write s(t) = λb c.c t and t_n = s^n(z), z free. On closed functions put
u ~ v if u t_n = v t_n for some n ≥ 0 (beta openly in z).
Equivalently this holds at every sufficiently large n by substitution,
so this is a c.e. equivalence even with no eta rule. Take a fixed
literal classifier K for this kernel using all the indicated triples
u,v,n and finite proofs. K has no dependency on the operator below.
In particular its syntax may be fixed first.

Use H X = λz.J_z(K(X)). Here J_z has old payload K(X) and a single
list of instructions. On the open counter t_n an instruction i is enabled
only at n ≥ m_i, with m_i positive and tending effectively to infinity.
An enabled pair consists of K(x_i), K(S) for approved closed x_i and
a chosen fixed point S. Approval requires a proof x_i = H x_i. A
failed trial can be left disabled. With z free every smaller prefix
stalls at a free variable head, hence cannot equal a K output, which
has a binder. These are the tests on successive Scott constructors
of open-clocks.md, using the whole function for the data.

## Replacing the intermediate classifier by a single moving argument

An arbitrary list for K can match through many unrelated pieces of
evidence. The next test is a realization with no instructions in K.
Use i₀ a closed Scott zero, and

    D = λd i y.d d (s i) (λa.y (s a))
    K(x) = D D i₀ (λa.x a).

The intended readings are i_n and λa.x (s^n a). Check equality at
unfinished applications, carry the *same* counter to the two operands,
and keep the costs of advancing it. The price must be justified even
when computation starts in an argument before the counter has moved.

For the preliminary expression above the counter and payload disappear
from the pending argument list at different times. Instead *synchronize*
them by using just one operand. Here is the tested construction. All
templates are inlined with fresh binders. Let ⟨u,v⟩ = λp.p u v.

    N(w) = λa.w (s a)               B_n(X) = λa.⟨s^n a,X(s^n a)⟩
    D = λd w.d d N(w)               R = D D
    K(X) = R B_0(X).

The same syntax works at every input and contains no interpreter.
The term R contracts in one step to R' = λw.R N(w).
Let d be the parallel price of the first arm of a join, with no bound
on the other arm. The following includes arbitrary divergent functions.

    d(K(X),K(Y)) ≤ r  implies  d(X t_r,Y t_r) ≤ r.                       (1)
    K(X) = K(Y)       iff      X ~ Y.                                   (2)

In particular a single common depth suffices in these comparisons, and we
can specify one using only the number of rounds on **one** arm.
No assumption on the presentation of either closed input is needed.

## Proof

Write A(w) = R w. At any weak head stop in A(w) the last operand
is N^i(w) for some i, and the operator is R or R'. By exact weak
head factorization the last argument of *every* reduct is a reduct
of one of those operands. In fact the head computation alternates
between these two stops forever. Thus every K value is a zero.

If A(w) ⇒^r Z there is a W with

    Z →* A(W)            N^r(w) ⇒^r W.                                 (3)

Here ⇒ permits idle parallel steps. For one step the operator R
either stays literal or becomes R', since D is normal, while the
operand becomes some v with w ⇒ v. Continue to A(N(v)). Project
the remaining r-1 steps across this continuation by the parallel
rectangle and use induction at N(v). Prepend N^(r-1)(N(w)) ⇒
N^(r-1)(N(v)). Zero steps are immediate. This proves (3) without
placing an upper bound on the number of ordinary steps under a binder.

Apply (3) to the left arm of the given comparison. Continue both
arms to A(W). On the right use the last-operand calculation above.
It follows that for some i

    N^r(B_0(X)) ⇒^r W ←* N^i(B_0(Y)).

The left input reduces to B_r(X). Advancing the left input keeps
its bound by another rectangle. Every reduct of B_r(X) has form
λa.⟨s^r a,V⟩ with X t_r ⇒^r V at this endpoint, since the two
binders and the pair variable persist, and the first coordinate is
normal. This uses reflection of parallel steps along weakening.

On the right note the precise forcing fact. In the body of
N^i(B_0(Y)) take weak head steps to the first binder. For i positive
this is just applying N^(i-1)(B_0(Y)) to s a and continuing. The
first binder is the pair in B_i(Y). A reduction to *any* binder
factors through this prefix with its exact endpoint. This follows
from head factorization and determinism, including the case of
early reductions in the argument. For i zero we already have
B_0(Y). Thus the displayed endpoint is reached from B_i(Y), forcing
i=r by normality and separation of the counter fields. Its second
coordinate gives Y t_r →* V. This proves (1).

A finite beta proof gives a finite bound on the left by confluence,
so (1) gives necessity in (2). For sufficiency unfold n times to
R N^n(B_0(X)) then contract inside the argument to reach R B_n(X),
and do the same for Y. Agreement at t_n suffices by congruence.
No eta conversion or assumption of pointwise extensionality is used.

**Lean check.** In formal/ on base 907391d, Lean 4.33.1 with the
imported parallel and weak head definitions, lake env lean --stdin
on external Shift.lean (SHA-256
79144ff61419223cbe590b7f00f93eae6f5093a2d2e22b166c277caf538c16fc).
Whole.lower checks (1) and Whole.kernel checks (2). Both report
propext and Quot.sound. In lower, Compare r bounds only the X arm,
and readAt X r applies X weakened to the single free name to t_r.
The evidence does not formalize the surrounding list construction.
The original expression with separate counter and payload is not
needed for these conclusions.

## Coverage, and a limitation of the clock

Take H as above with this K. At m_i the link gives

    (H x_i) t_{m_i} = (H S) t_{m_i}.

By the two fixedness equations this gives x_i ~ S. Hence K(x_i)=K(S),
so H x_i = H S and x_i = S. The argument works with any assigned
fixed target, individually at each instruction. In particular with one
target and proofs of fixedness as the only approval condition the full
count is **one**. A filtering rule covering every fixed point outside
one protected class gives at most two. This is a coverage assertion,
not a rule that proves separation. Installation needs only the ordinary
simultaneous recursion on numerical program indices, since K is fixed
syntax and the trials only verify finite proofs. The Scott gates and
individual links are as in
[Open clocks §5](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2bc131d9373a716dadbb27160c5318b5f3fa0674/notes/open-clocks.md#5-a-stop-at-the-closed-counter).
In the other direction, no matter how many shifts are allowed, two
fixed functions agreeing on *one* t_n are beta-equal by (2). In
particular on the fixed set neither evaluation at a shifted fresh
name nor K identifies extra classes.

A price bound on the initial comparison is not automatically a bound
on what the same comparison can pay upon repetition. Test the latter
claim before using it.

## Exactly one comparison advances this counter without bound

Write A(x) = λz.J_z(x). Fixed classes of H = A ∘ K correspond
bijectively to fixed classes of G = K ∘ A by K and A, respectively.
This is substitution and the two fixed equations. Use the template
G x = R (w x) with w the abstraction of B_0(A(−)), or any fixed
closed w for the calculation. Define

    c_n = λu.R (N^n(u))       h(c) = λu.c (N(u))
    V = λv c.c (w (v v (h(c))))         x_n = V V c_n.

There is a path b_n taking x_n to x_(n+1) by the two head steps on
R (N^n(u)) underneath the argument's binder. There is also

    a_n : x_n →* c_n (w (V V (h(c_n))))
              →* c_n (w x_(n+1)) → R (N^n(w x_(n+1))).

In the middle step supply N(u) to c_n under the binder. This gives
N^n(N(u)), literally N^(n+1)(u) up to renaming. At n zero we get
one actual fixedness comparison

    x_0 →* R (w x_1) ←* R (w x_0),

with b_0 on the right, and choice of the old x_1 on the left.
If necessary supply w as well on each side.

The repeated incoming path on x_0 after j repetitions is b_0 … b_(j−1).
For detail, project those steps over a_0, contracting the declared
redexes of a_0 first. The two supplies at V copy the carrier's path
twice. One copy lies at the operator of the last application, the other
under h. In the first copy substitution of w x_1 for u simply substitutes
in each step. The result is j successive two-step advances of R on the
*actual argument*. In the other copy the substituent is N(u), giving
precisely b_1 … b_j in the indicated x_1. Projecting across the exterior
advance does not duplicate that copy since each N uses its argument once.
Equivalently one can develop this inner copy first. Prepend the b_0 of
the original comparison on the old argument. This proves the claimed
induction, with the empty path at j zero. Supplying w at the original
field keeps one occurrence of x_1 in the chosen old slot. The advances
in the exterior copy pass over this supply by substitution.

Thus the price in (1) is real but a fixed comparison can supply an
unbounded number of clock advances at the compulsory location itself.
This counterexample is specific to *advance*. The resulting argument
can still have j pending applications under lambdas. The calculation
does not pay for evaluating an instruction, or even forcing the
counter out of all those applications. In particular it does not
give a merger for a negative schedule.

**Further Lean check.** Same revision and command, Carrier.lean,
SHA-256 2c7b2d627d7a427951e543f405cd3d7a39d8129f8071135475c65b4d386bea35.
Whole.hitAt checks the displayed paths a_n for arbitrary w,n and
Whole.atStart checks the fixed equation at zero. Both report only
propext and Quot.sound. The identification of the residuals is the
ordinary argument above. Next test an engine that inspects its current
index before each advance, and distinguish moving an operand from
paying for its actual evaluation.
