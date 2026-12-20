# Separate visits from arbitrary starting tuples

[Route C](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/151#issuecomment-7896392369) · [Problem](../research/problem.md) · [Controls](../experiments/route-c/orbit_tests.py)

Ordinary proof sketch relative to [the normal embedding](route-c-algebra.md)
and [the systems argument](route-c-systems.md). Use closed terms modulo β.

Let G be a system of n ≥ 1 closed rows, updated simultaneously. Fix one
normal application embedding E, with image A. For each coordinate i
suppose that for **some arbitrary closed tuple** Xᵢ,

    (Gⁿ⁺¹ Xᵢ)ᵢ ∈ A.

The tuples and answers may all differ. Later visits also qualify by
changing the starting tuple. Then G has either exactly one solution or
a closed injection from all closed β-classes into solutions outside Aⁿ.
This concerns the original packed operator. Fixed points of Gⁿ⁺¹ would
not suffice. The [earlier test](route-c-systems.md) used inputs in Aⁿ
at the last step. Here none of the intermediate tuples need be internal.

Consequently at any finite count above one, **some coordinate misses A
on the entire (n+1)st image**, for each such E. The missing coordinate
can depend on E. At n = 1 this recovers [the second image test](route-c-entry.md).

## First attack

The row λv x.v (λq.x) returns E(i) at v = λp.E(i) (p I), by the T
block under x. This v exposes arbitrarily many leading binders. Yet
the supplied operand is an abstraction, not x. Thus the open row cannot
be read off from a single such delivery. We first show how the system
itself forces a stronger property of receivers.

## Receivers

Use the same literal generators, states and rigid product payloads
C(p,y) as in [the argument test](route-c-algebra.md#reading-every-supplied-argument).
Write W(p,y) = J(C(p,y)). Call a closed value a receiver if it equals

    λy₁…yₘ.T(pₘ),   with a designated C(pᵢ₋₁,yᵢ) in pᵢ for 1 ≤ i ≤ m.

Here m can be zero. The designated payload may occur anywhere in the
forest list of that state. Other second fields are arbitrary and can
depend on **all** y's. Allow them also to use local forest and pair
binders, as in [weak restoration](route-c-entry.md#restore-only-the-head-of-each-call).
When descending open every such binder at the same fresh variable on
both sides. No designated yᵢ is one of those local names.

Two details about this allowance matter.

* [Forest comparison](route-c-entry.md#a-comparison-that-remembers-order)
  still matches each payload to an opposite payload or a print. A
  wrapper h M passes unchanged through a block, regardless of h in M.
  In the pending comparison the new tail variable is fresh for M.
  Stripping rigid pairs merely opens their binders. This also gives
  the same T cancellation, since its new argument is fresh.
* The [argument test](route-c-algebra.md#reading-every-supplied-argument)
  still reads every operand at a proper subdisplay when a receiver
  application reduces to a clean display. Use the literal representative
  before taking that reduction. The prefix exclusion uses only first
  fields being states. In the finished forest descent each old wrapper
  survives with its h unchanged. The designated second field is the
  supplied operand weakened under fresh binders. Its reduct cannot
  acquire any of those names. Thus it can be read back outside them.
  Local dependencies in other fields need never be read.

## A row with a free head

Consider a row whose open head normal form is

    λx₁…xᵣ.vⱼ U₁…Uₖ.

Suppose on a tuple S of infinite-order inputs (arbitrarily many leading
binders) it returns E(i), and Sⱼ is a receiver. Then k ≥ r and the
last r operands equal x₁,…,xᵣ **openly**, in order.

To prove this, open the r binders and supply l = max(0,m−k) further
fresh names z, where m is the receiver's binder count. Put

    B = (U₁(S),…,Uₖ(S),z₁,…,zₗ),       M = k+l,
    X = (x₁,…,xᵣ,z₁,…,zₗ),            R = r+l.

On the left substitute the B's into the receiver and add W for each
excess argument. On the right expand E(i) on X. Cancel T. This gives
P_M = D_R where P_h has a designated C(P_{h−1},B_h) for h > 0,
D₀ = d(i), and D_s = W(D_{s−1},X_s) for s > 0.
All P's use the simultaneous substitution, including in earlier states.

A state equal to any d(t) has every payload equal to a print, by
forest comparison since A(t) itself is printable. Hence if P_h equals
such a state, **all** B₁,…,B_h equal closed internal values. Strip
the designated C, whose only possible prints have fields d(u),E(v),
and repeat. The same conclusion holds if just that designated C
equals a print.

Now descend from P_h = D_s with s > 0, starting at M,R. The already
removed suffix of B equals the corresponding suffix of X. If h = 0
or the designated C is printable up to β, P_h has a representative
without X_s. Indeed the earlier arguments can all be replaced by
closed values and the later ones by distinct later names. The receiver
was closed, and the opened local binders are fresh. But D_s cannot
equal a term without X_s. Substituting two different fresh names
would equate two singleton forests whose unprintable payloads have
different second fields. So h > 0 and the designated C must match
the sole payload of D_s. This forces B_h = X_s and P_{h−1} = D_{s−1}.
Repeat to s = 0. This excludes a rival payload even when it can
depend on every supplied argument.

Dropping the l extra names gives the desired suffix on the test tuple.
A term reducing to a bare x after filling the v's by infinite-order
terms already reduces to x openly. Its head computation cannot reach
a v with finitely many arguments, since this would still expose
arbitrarily many binders. A diverging head path, a lambda or a
different rigid head cannot work either. This proves the open claim.

In particular the row returns a receiver on **any** tuple whose jth
value is a receiver. Consume the k arguments, leaving any unused
receiver binders under the r initial ones. The trailing r supplied
variables followed by those unused binders give the designated
chain. Earlier operands can use the initial variables freely.
No η contraction is involved.

## Why every test has receivers at its last step

Run each row on free coordinate names. A bound head or divergence
after finitely many binders independent of the inputs contradicts
its visit to A. The remaining possibilities are an independent
infinite sequence of binders or a free head vⱼ as above. In the
latter case draw i → j. A cycle immediately gives the
[absorbing family](route-c-systems.md#remove-the-head-calls-first)
of genuine solutions outside Aⁿ. Use simultaneous recursion for the
other coordinates.

Otherwise assign depth 1 to independent rows and one more than the
target depth to rows with arrows. Depth is at most n. After at least
d updates each depth-d coordinate has infinite order, by induction
since finitely many arguments cannot exhaust infinite order. Thus
every test predecessor S = Gⁿ Xᵢ has infinite order in every coordinate.

At depth 1 join the row on its S to E(i′) and continue to a clean
display. Use [weak restoration](route-c-entry.md#restore-only-the-head-of-each-call)
with a different mark for each input. Marks can cover a T prefix,
but then count the whole T and its remaining arguments as one call.
No mark can take over the outer T or its leading binders, since
restoring it would give a free head in an independent row. Every
leading binder of the target came from a T block. Its designated
product survives the intervening forest blocks and its variable
cannot be covered by a mark. Nor can a mark cover the first state,
pair or wrapper. Thus restoring the row gives the receiver chain
on **every** filling, allowing opaque operands in other fields.

By induction each depth-d coordinate is a receiver after at least
d updates. Indeed the target of its arrow is already a receiver
at its own row's test predecessor, since n ≥ d−1. Apply the free-head
argument once at this test. Its preservation conclusion now applies
at every update from step d−1 onward. No agreement between test
tuples was needed.

## Return to the original equations

All n inputs at each test are now receivers. Choose literal
representatives of these closed inputs. Join again to the encoded
output and continue to a clean display. This time perform
[full recovery](route-c-systems.md#recover-the-finite-syntax-at-the-separate-tests).
A surviving marked application cannot occupy a generator prefix.
Each operand can be read at a proper subdisplay by the argument test
above. Recurse on target size. This removes the earlier allowance
for opaque operands and local names, since a clean target subdisplay
does not use its surrounding forest or pair names and the recovered
operands introduce only free coordinate names.

We now have exactly the extended displays for the **original rows**
used in [the elimination and separation proof](route-c-systems.md#remove-the-head-calls-first).
Its remaining steps use only these open expressions. Eliminate head
calls in dependency order, remove forced constants, then use the
selector-before-tag family if any rows remain. This gives uniqueness
or the asserted injection. One can search in parallel for an open
head cycle or reductions of all rows to the extended grammar. On
the promise one search succeeds, without any test for infinite order.

## Checks and limit

Run `python3.12 -W error -B experiments/route-c/orbit_tests.py`.
Two reducers check the early hits. A finite search gives rival
positions access to all names present anywhere in the argument list
and checks the suffix conclusion. A separate graph test compares
depth propagation with directly following arrows. These are controls,
not verification of the open reduction argument.

The result rules out a finite count above one from separate delayed
visits even when the orbits start outside the representation. It
leaves open whether one can put an arbitrary candidate into such a
system preserving the count. In particular merely representing its
application table does not control solutions outside A.
