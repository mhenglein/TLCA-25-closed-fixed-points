# One comparison gives arbitrarily many patterns after a single copy step

21 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/151#issuecomment-7899046854) · [Control](../experiments/route-c/copy_patterns.py) · [Problem](../research/problem.md).

**Result.** Fix both arms of one approved comparison. Repeat it n+1
times. In one auxiliary payload, project over an expansion that
keeps an outer redex intact. The surviving actions are exactly

* the single outer contraction, giving n+1 displayed copies of the
  same argument and one more in the tail,
* disjoint I I contractions at n+1 different sets of relative
  positions in the displayed copies.

They can be replayed in two parallel rounds at that endpoint.
The number of source rounds grows. Thus the [two-round restriction](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/3568b1b2ef3130e7e1dece6cf5a8d8d7de7e6072/notes/instruction-order.md#3-two-rounds-have-a-copying-restriction)
cannot be extended just by fixing the two arms and allowing arbitrary
repetition. For comparison see the [finite timetable](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/3568b1b2ef3130e7e1dece6cf5a8d8d7de7e6072/notes/activation-order.md#2-any-finite-path).
Here both arms are independent of n. This is an ordinary λβ argument.

## Terms

Use the serial tagged list of [Meeting prefix](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/3568b1b2ef3130e7e1dece6cf5a8d8d7de7e6072/notes/meeting-prefix.md)
and [Carried activations](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/3568b1b2ef3130e7e1dece6cf5a8d8d7de7e6072/notes/carried-activations.md#3-a-variant-with-measurable-costs).
Write B for its field, D for its tag, and D(i) for replacing the
first r in r r in D by i r. Write B_d for changing just the outer
tag to d. Use Church pairs with projections π₁,π₂, identity I and
the self-loop Ω. Define

    R = λr.⟨I I,r r⟩,        Q = R R,          J(t) = ⟨I,t⟩,
    L = λd x.⟨x,d d x⟩,      H = L L Q,        M = (λx.L L x) Q.

Let ρ contract the root M → H. Let u be the two heads
H →* ⟨Q,H⟩. Let v be the opening Q → ⟨I I,Q⟩ and the first I I
step, giving J(Q).

In B[y] take i+1 fronts successively down the original wrapper.
Call the result Cᵢ[w,y] when the last new print is replaced by w.
All other prints stay raw. At a successful address i the prescribed
decoding gives B^lᵢ of the approved input, including the ten layers.

## Three genuine trials

Use fresh names. Each line specifies a closed program at the given
arguments. Take the approvals in order, using the actual padding of
each previous one.

    W(q) = T T q Ω
    T = λw q h.B_(D(π₁ q))[w w (π₂ q) h]

Submit W(Q). Expose the three heads. Reduce π₁ Q to I, strip I r
and reduce π₂ Q to Q. This gives B[W(Q)] with identity restriction
on the right. Take an approval address j.

    Y(m) = V V m Ω
    V = λy m h.Cⱼ[B^lⱼ[W(π₁ m)], y y (π₂ m) h]

Submit Y(M). On the left expose the three heads and project M
to Q and H respectively. On B[Y(M)] take the fronts, decode j
and do ρ in the old argument M. Both give old payload Y(H).
Thereafter H projects to Q and H on every repetition. Take an
approval address i for Y(M).

    X(m,q) = Z Z m q Ω
    Z = λs m q h.Cᵢ[B^lᵢ[Y(m)], s s ⟨q,m⟩ J(q) h].

Submit x = X(M,Q). On a take four heads, then ρ in just the old
pair's second field. The i payload is literally B^lᵢ[Y(M)].
On B[x] take the fronts and decode i. In the old x take

    b on m : ρ then u,            b on q : v.

The common old payload is U = X(⟨Q,H⟩,J(Q)). These are positive
fixedness certificates. No self-prediction of the padding is used.

For the negative tests take the repeated squares below. At the
early stop on the old wrapper the next call can be left untouched.
For W the right restriction is empty. For Y the step ρ cancels
in the old projection, leaving the right restriction at H empty.
For X the induction below keeps all work inside the registers. The corresponding suffix can thus
be supplied separately. Before the last controller head the last
operand Ω cannot give the protected normal code, and after that
head the field is an abstraction. These negative root tests work
at every cut. This supplies all finite horizons required in the
negative trials, irrespective of the two proposed classes merging.

## Compute the surviving paths

Write p/a for residual projection across a. With e₀ empty, use the
actual recurrence from [Instruction order §5](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/3568b1b2ef3130e7e1dece6cf5a8d8d7de7e6072/notes/instruction-order.md#5-which-repetitions-can-keep-adding-work)

    eₖ₊₁ = b followed by (eₖ/a) restricted to U.

Write Qₜ = Jᵗ(Q). For k ≥ 1 the path eₖ does only the following.

1. In q take v at the successive tails k times to give Qₖ.
2. In m take ρ once and u at each of k successive tails, giving k
   entries before H. At entry j, numbered from zero, take v at the
   successive inner tails k−1−j times, giving Q_(k−1−j).

These descriptions allow reordering disjoint work. For k=1 this
is b. In the old q the new J carries eₖ on its tail. In the old m
the first entry receives the entire previous q path. The tail
receives the previous m path with ρ cancelled, since a did exactly
that step there. Prepending b gives the formula for k+1. Through
the other copy of m on a there is **no cancellation**. Thus in the
i payload inside Y(M), eₖ/a gives exactly the m path of eₖ.

Set k=n+1. In this M take the following opposing path. Under λx
unroll L L x to n+1 entries x followed by L L x. Independently
unroll the operand Q to n entries I I followed by Q, leaving each
I I intact. Now project the m path over this opposition.

The root ρ survives. After its contraction the body openings cancel
the k copies of u in order, by substitution of the common operand.
Its n opened cells are copied in every entry and in the final tail.
In entry j the n−j openings from v cancel with the first n−j of
those openings. None of their I I contractions cancels. All
remaining steps therefore have the exact relative sets

    {0,…,n−j−1}    for 0 ≤ j ≤ n,

including the empty set at n. Nothing is paid in the final tail.
Every remaining step is present after the root and they are
pairwise disjoint. Grouping them into one round gives a replay
of the endpoint. It does not assert that their original round
numbers coincide. The contractions and the triangular count
n(n+1)/2 are determined before any such grouping.

Each cell can supply an actual tag test. After the root take t old
Y moves and then the W exit at the fixed address j. After its
padding take c old W moves, with 0 ≤ t ≤ n and 0 ≤ c < n.
The projections select the cell at row t and column c in D(π₁ q).
Before any paid cell steps it gives (I I) r. After them it gives
I r for c < n−t and still (I I) r otherwise.
The unused projections can be left alone. These
are individual observations. They do not require one infinite
route to visit different rows.

## Limit for separation

The two-round source theorem still holds. The example uses
arbitrarily many intervening openings disappearing against a
longer opposing path. A bound using only the fixed trial size
and the number of rounds needed to replay the surviving steps
would fail. The schedule here is triangular. We have no proof
that any decoder must use this pattern. In particular
the old W continuation is excluded by its negative trial. A cost
argument for a merger still needs a restriction on the **forced**
work on a route reaching the protected call.

Run `python3.12 -B experiments/route-c/copy_patterns.py`. The
two-slot stub keeps the controller reductions and exposes m directly
in place of the padding and Y context. It computes residual positions
through every square, checks the two endpoints of each square and
reads the projected cells through n=8. A separate named reducer
checks the use inside the actual D. No printer or merger is assumed.
