# Eight rounds can merge the two proposed answers

26 December 2026 · [Question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8091751280) · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8091981720) · [Base](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/e6ecd4ee7d93ef20e571549fdaa40a59f8a1e367) · [Review](../../reviews/payments.md)

At index 0 the left arm of a certificate takes **8** parallel
rounds, the right arm **18**. The test rejects a key comparison
of cost at most 35. The key costs **36**. So the program accepts
the certificate and identifies its two intended answers. With
the very same numbers at index 1 it would reject by equality.

This answers two questions about [the single list](heights.md).

* Eight left rounds are necessary at **every index attaining a
  finite minimum**, even with zero delay. This sharpens the
  [earlier five](minimum-test.md). The lower bound uses the
  field argument. The example attains it.
* Separation fails for some complete schedules. It can fail
  even for a fixed enumeration of descriptions chosen independently
  of the example. There are also complete enumerations where
  the particular witnesses below are always rejected. We do
  not know whether one of these separates the answers.
  [Charging for the written proof](padded-minimum.md) rules out
  every minimum through eight left rounds in one such enumeration.

The merger uses the approved link alone. No clock lower bound or
height formula is needed for it. It is not a classification of
the fixed points at the exceptional key.

## 1. The terms and the test

Use the [literal templates](heights.md#2-one-link-per-trial)
including both list programs. All expressions are finite trees.
Substitution avoids capture. Write ⇒ᵖ for p parallel β rounds,
allowing idle steps and reductions under binders. Let j(c,K) be
the least sum of the two lengths to a common reduct, infinite
if none. Write

    F_c(x) = Ω c V(c,x) P,          V(c,x) = List([c,x]),
    b(c) = R_c R_c,                 R_c = λz.F_c(z z).

The list, the halves B of P = B B and the entire terminal P
stay fixed as c varies. For the main example let K be a literal
closed abstraction. If a tester T is required, use λz.z T and
wrap each answer the same way, **before** installation. Applying
to I recovers T.

A proposal at i consists of c,x,p,q and a finite comparison

    x ⇒ᵖ T ⇐ᑫ F_c(x).                                            (1)

One can equivalently specify just the four data and check
existence by finite search, since one parallel round from a
finite term has only finitely many results. An enumeration
of proof texts can include all the indicated marked steps.
Keep the chosen format fixed for the whole installation.
A valid proposal passes precisely when

    j(c,K) > i + 2p + q + 1.                                      (2)

The search at the threshold is finite. We also consider replacing
the right side by a total computable number s(i,p,q) fixed
independently of the proposal text.

There are two outputs at a passing level i, with Nᵢ ≥ 0,

    [c,F_c^(Nᵢ+1)(x)]              [c,b(c)].                      (3)

Otherwise both outputs are I. The two sides of the list link
are on **this same installation**. Indeed, move the old pair
through i fronts. Comparing the two incoming pairs l,r of (3)
at level i, expand the back of Jᵢ(l) and the front of Jᵢ(r).
After the two deliveries both have Aᵢ(l,Jᵢ₊₁(r) Gᵢ) there.
Thus List(l) =β List(r). The input is fixed by (1), so its
iterates, including v = F_c^(Nᵢ+1)(x), are convertible to x.
Consequently

    x =β F_c(v) =β F_c(b(c)) =β b(c).                             (4)

No inverse to List is used. **Whenever x =β P and c =β K,
(4) gives P =β b(K)** by congruence in c.

For every c not β-equal to K, every closed fixed x has a
comparison (1) by confluence. A complete enumeration offers it,
and no finite threshold rejects it. Thus (4) still proves
coverage of **all** fixed points away from K in every complete
schedule below. This includes solutions with no finite
observation distinguishing them.

## 2. A trial at height one

Let Cₘ(t) be m unused initial lambdas on t applied to m copies
of I, and C₀(t) = t. On the outer spine one can remove one
supply per round. Internal work on t can proceed too, but the
next supply is not initially a redex. Consequently

    j(Cₘ(K),K) = m.                                               (5)

Every reduct of K is an abstraction, and the other arm cannot
expose an abstraction earlier. Ignoring internal work reaches
K at exactly m.

Use M, D, B and the guarding of applications by j from
[the decoder](heights.md#2-one-link-per-trial). Two head
steps from P, leaving the terminal P alone, give

    P → (B M B D I) P → Y,
    Y = M M M D I (M M) B D I P.

For q ≥ 0 form D_q by replacing the **two designated**
occurrences of Kʲ in D by C_q(Kʲ). One is the key on the
spine, one is in the old pair. Leave the closed program
text untouched. Insert these supplies **after** guarding,
so they are redexes even under the unsupplied binders. Put

    x = M M M D_q I (M M) B D I P,
    c = C_(2q)(K),              d = C_q(K).

Only the first D changed. Thus x ⇒ᑫ Y, and x =β P without
using any list link. The actual arms are

    x ⇒⁸ F_d(Y) ⇐ᑫ F_c(x).                                       (6)

Here are all eight steps on the left.

1. The three supplies to the leading M select D_q.
2. Supply j with I, then r with M M. During this second
   round remove the identity guards inside the operator.
   In particular the key becomes d in both positions.
   Idle its dummy supplies.
3. Supply s with B, leaving the restored body alone.
   This creates a fresh P = B B in the old pair.
4. Discard D and I in the last two supplies. In those
   rounds do the two displayed head steps on that fresh P.
   The independent terminal P stays idle throughout.

For the right arm reduce both copies of c to d and both
dummy chains inside x to their original guarded keys, in
parallel. These four paths have length q. The target is
literally the same tree. At q = 0 this also proves
Y ⇒⁸ F_K(Y).

In the notation of [heights §5](heights.md#5-the-old-height-and-the-minimum),
a(x) = 1. First x reduces to Y, which can reach F_K(P) by
leaving the fresh P idle as well. A height-zero reading
would require x →* P. But the operator of x in its last
application reduces to Ω d V(d,Y), a zero, by the first
arm of (6) before the terminal is attached. It cannot
reduce to an abstraction by confluence. The last application
therefore persists and cannot acquire B as its operator.

Take q = i+18. Formula (5) gives 2q = 2i+36 against
i+16+q+1 = 2i+35. At i = 0 put this proposal first, all
ordinary proposals in the tail, N₀ = 0 and Nⱼ = 2 for j > 0.
Then (4) proves merger. Zero is the unique index minimizing
Nᵢ + a(xᵢ) over accepted proposals with cᵢ =β K. The value
is one, since every other delay alone costs two. Under
[the minimum formula](heights.md#1-the-question-and-the-bound),
L = a(b(K)) = 3. The [direct reading](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8092061540)
also gives the upper bound without that formula.

There is no demand to execute a list while constructing its
source. Fix the recipe for index zero, the tail and delays
before applying [the simultaneous self-reference](heights.md#2-one-link-per-trial).
Given the two program indices, the recipe constructs the
literal list syntax, D, P, F, then the four trial data and
the two scripts in (6) by finite operations. These operations
need no output of either program. Testing and building (3)
are total. Use the resulting fixed indices both in the
controller and in the terms just compared. Replacing an index
or controller after the comparison would invalidate this step.

## 3. Why seven rounds fail

Here is a short proof of the lower bound. Let i attain a
finite minimum m = Nᵢ + h, with h = a(xᵢ). Write x = xᵢ,
c = cᵢ. We only need the following two consequences of the
field argument.

    a(F_c(x)) > h,
    a(F_c(y)) ≤ h+1 implies a(y) ≤ h for every closed y.          (7)

Indeed [the field bound](heights.md#5-the-old-height-and-the-minimum)
gives a(F_c(y)) ≥ 1 + min(e,a(y)), with e = m+1 > h.
One can also avoid the upper ceiling argument entirely.
In a reading of F_c(y) of depth j+1 the old site gives a
reading of y of depth j, or some end of (3) at a key
convertible to K, or a default at such a key, has a reading
of depth j. This last alternative cannot occur for j ≤ m.
Induct on j. A default must open, exposing another field,
and any end with iterates must strip all Nᵣ+1 fields by the
strictly smaller cases. No field reads at zero. Thus a reading
of such an end at j would give Nᵣ+a(xᵣ) ≤ j−1, below the
minimum. This is the `splitField` premise and the
[`noCheap` argument](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8092061540), with the
[exterior repair](../../reviews/heights.md) in force.

Let Δ be complete development and H(t) = a(Δᵗx). From (1)
and the parallel triangle, F_c(x) →* Δᵖx. Since x =β P is
a zero, complete development commutes with filling the input
of the open field, developing the exterior as well. Applying
t developments to the reduction therefore gives

    F_c(Δᵗx) →* Δ^(t+p)x.                                         (8)

Indeed the first expression reaches the developed exterior
with the same filling. The zero condition excludes a new
redex across the substitution boundary at the start of
each round. The [growth estimate](heights.md) applied
to the **later spelling** gives

    H(t+s) ≤ H(t) + ceil(s/8).

Suppose p ≤ 7. We claim H(t) ≤ h for every t. This holds
at zero. If true at t, growth over p+1 rounds bounds
H(t+p+1) by h+1. Use (8) at t+1 and (7) to conclude
H(t+1) ≤ h. Taking t = p in the claim contradicts
F_c(x) →* Δᵖx and (7). Thus **p ≥ 8**, independently of q
and Nᵢ. No conclusion is drawn at an infinite minimum.

The equality case also gives an exact spacing under the full
height formula. Each jump of H is one by growth and forward
monotonicity. From one step before a jump to the next jump
there are at least nine rounds. Conversely (8) and the
field law force another jump within p while below L. Hence
at p = 8 the first jump is in rounds 1 through 8 and
successive jumps are eight rounds apart until saturation.
This leaves the initial height free.

## 4. Paying for many fields in one round

A larger threshold depending only on the index and the two
arm lengths still permits mergers for suitable complete
enumerations. Fix a position i and the total computable
threshold s first. For positive q we can keep any literal
abstraction K. Write E₀(u) = u and E_d(u) for d copies of I
followed by u, associated to the left. Here every supply
uses the identity. Again a single
round removes at most one copy.

Let kⱼ be input keys for j ≥ 1 and lⱼ be output keys for
j ≥ 0, with l₀ = K. Take

    X₀ = Y,                        T₀ = F_K(Y),
    Xⱼ₊₁ = F_(kⱼ₊₁)(Xⱼ),          Tⱼ₊₁ = F_(lⱼ₊₁)(Tⱼ).

If kⱼ₊₁ ⇒⁸ lⱼ₊₁ and kⱼ₊₁ ⇒ᑫ lⱼ, then for every n

    Xₙ ⇒⁸ Tₙ ⇐ᑫ F_(kₙ₊₁)(Xₙ).                                    (9)

The base is the eight-round return of Y and the right
change of k₁ to K. At a successor, combine the new outer
key change in both places with the previous arm inside
the old input. No step is spent on the terminal. If all
keys are convertible to K, induction gives Xₙ =β P
independently of (4).

Take kⱼ = lⱼ = E_(jq)(K) for j ≥ 1. Left keys idle.
Right keys lose q identities simultaneously. The key
cost at n is exactly (n+1)q by the abstraction argument
of (5). In particular put q = 1 and n = s(i,8,1). The
cost exceeds the threshold by one. Under (2) at index
zero this uses 18 fields and costs 19 against 18.

### Even the right arm can be empty

For this variant choose a tester T and wrap it **before**
installation, using a distinct binder w in the counter.

    g = λv.w (v v),        Jᵣ = λw.wʳ (g g),
    Kᵣ = λz.z T Jᵣ,        K = K₀.

Here wʳ means r nested applications of w. Apply the same
wrapper at r = 0 to tester outputs. Applying the pair to
λa b.a recovers T. The two halves of g g are normal, and
the surrounding w spine is neutral. One parallel round in
Jᵣ either idles or advances once. Distinct indices give
literally different counters. In a join of E_d(Kᵣ) with K
the former side needs at least d rounds to expose its
binder, and the K side needs at least r rounds to catch
up. Internal work on T cannot alter the pair spine. These
bounds are attained together at Kᵣ. Therefore

    j(E_d(Kᵣ),K) = d+r.

Use kⱼ₊₁ = E_((j+1)q)(K_(8j)) and lⱼ = E_(jq)(K_(8j)).
In (9) every left key advances its counter eight times
under the identities. Every right key strips q identities.
The cost is (n+1)q + 8n. At q = 0, n = 3 the keys in X₃
are 16, 8, 0 in counter units, outermost first. On the left
they become 24, 16, 8, and Y adds the innermost 0. This
is literally F_(K₂₄)(X₃). The threshold at i = 0 is 17.
At i = 7 it would be 24 and reject. For any s take
n = floor(s(i,8,0)/8)+1.

### Which trial minimizes?

In either construction, choose a complete enumeration with
(9) at the designated i and give that position delay Nᵢ = 0.
Give all other positions delay n+2, listing all ordinary
proposals away from i. The schedule and numbers precede
self-reference, as in §2. Here s is fixed before this
choice and takes only i,p,q. No trial is inserted into a
list that was already installed.

The n fields above Y give a reading at height n+1 by
joining each key with K, still using the same terminal.
Thus the designated trial uniquely minimizes. Under the
height laws, a(Xₙ) = min(L,n+1) by repeated field
stripping and the ceiling. Since L = 2+a(Xₙ), this forces
a(Xₙ) = n+1 and L = n+3. This also follows with the rule
Nⱼ = j at i = 0 if all other early positions through n+1
are malformed proposals and the complete tail starts at
n+2. The deadline (Nᵢ+2)pᵢ is 16 in these examples while
the initial height is unbounded across installations.

## 5. Fixing the enumeration independently

Now fix the enumeration first. The comparison at zero does
not entitle us to move an arbitrary proof to that position.
There are two distinct outcomes for the tests above.

### An enumeration that forces a merger

Use an effective enumeration of all primitive recursive
programs on natural numbers with finite strings as outputs.
At position i run program i on i. Decode its result as a
proposal, rejecting malformed text. Finite syntax checking
and interpretation give a total computable enumeration.
There is no assertion that its universal interpreter is
primitive recursive. Constants give every proposal. Every
primitive recursive proposal function g has some index i
whose output is g(i). This convention can be fixed without
knowing K, the controller, the threshold or the delay rule.

Suppose s(i,8,1) has a primitive recursive majorant B(i),
as it does for (2) with B(i) = i+18. Install the list with
that enumeration. Now, as constants of a **description**,
use the actual K, P, F and Y of this very list, with K an
abstraction. On input i produce (9) with q = 1 and
n = B(i). This is primitive recursive. Building a new
field, shifting a de Bruijn term, recording the two copies
of a key and carrying the earlier contractions into the
input are primitive recursive operations on finite trees.
Iterate them n times, without evaluating the list. One
can output either the four data or the actual scripts.

This description occurs at some i. At that very position
the test charges at most B(i) while the key comparison
costs B(i)+1. Therefore (4) identifies P with b(K),
where b(K) denotes the default as before. The same
program still covers every off-key solution. Hardcoding
the syntax in a description does not feed it back into
the controller. The controller already interprets **all**
such descriptions. The existence of this position is
enough. It need not be early or minimizing.

More generally, all that is needed is the following
property for the given majorant. For any constant key
and two-hole list text, the enumeration hits the row
just described for those constants at some position i
with parameter B(i). [`Listing.diagonal`](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8092061540)
uses this as an explicit hypothesis. The same proof
works for other description languages closed under the
required finite constructions and containing the majorant.

### Dropping the abstraction condition

There is also a version of this enumeration argument for
arbitrary closed K. For a given i put n = B(i). Choose a
closed normal term R larger than every reduct of K through
n parallel rounds. This choice is primitive recursive.
Enumerate the one-round successors by structural recursion
on each finite tree and iterate the finite-set operation
n times, then use a string of lambdas ending in the last
bound variable. Use **one** R throughout this proposal.

Replace E₀(K) by K and for m > 0 use

    E⁺ₘ(K) = E_(m−1)(λa.K) R

with a unused. These keys admit the same successive
one-round changes. In fewer than m rounds the final
operand R cannot have been discarded. It stays literally
present, as it is normal and the preceding spine needs
m−1 rounds to expose the binder. For m = n+1 no join of
total length at most n is possible by the choice of R.
The upper bound follows by stripping all m supplies.
This finite syntax argument is separate from the Lean
test for a literal abstraction.

### An enumeration that blocks these witnesses

Instead list all literal records in a fixed order. Issue
the m-th at a strictly increasing position iₘ at least as
large as the number of nodes of its written key. For
example take one plus the larger of that size and the
previous position, starting with previous value zero.
This is computable, using malformed proposals as padding.
The same construction can charge for the entire written
proof instead. It stays complete, and (4) still applies
off the exceptional row.

In §2 the key alone contains at least 2q nodes. In §4 it
contains at least (n+1)q nodes, and the counter variant
has at least (n+1)q+8n. The tagged version has at least
n+1. In every case the explicitly exhibited join now
costs at most the position, so (2) rejects. This is the
first failed implication. The two arms still work for
the terms rebuilt in the padded installation. There is
no reason that the enumeration will put one of them
at an index cheaper than its key.

No fixed total computable enumeration E of strings can
hit g(i) at i for **all** total computable g. Append a bit
to E(i) to obtain an everywhere different g. Thus the
primitive recursive argument cannot be upgraded just by
omitting the majorant hypothesis.

## 6. Evidence and limit

[Clock and growth](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8092055681) · [Arms and costs](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8092061107) · [List and enumeration](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8092061540) · [Direct β controls](../../experiments/resolution/payments.py).
The [review](../../reviews/payments.md) records which parts
are checked in Lean and which are ordinary arguments.

**Follow-up.** [The two binder histories](padded-minimum.md#3-two-histories-paid-by-the-written-arm)
give a polynomial index requirement for the entire case p ≤ 8.
They leave open the first switch to a print when p > 8.

**Original question.** For a complete enumeration charging for literal
text, can a short written certificate hide a long key
comparison in repeated computation, while attaining the
minimum? Charging the number of fields displayed in (9)
does not bound the number a different proof can generate.
Neither a merger nor separation is proved for every fixed
enumeration. Even a merger at K does not bound the number
of other closed solutions there.
