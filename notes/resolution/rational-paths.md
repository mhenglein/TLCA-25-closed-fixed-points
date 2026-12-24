# A single distance at all scales between fixed classes

24 December 2026. #149 and #150. Draft base 336a41f. Use finite
untyped terms and pure beta. Throughout a term used as a point or
as an operator is closed and may have no normal form.

## Question and first tests

The [finite path result](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dce106aa6728b43870783176c4d4f3ebb250bf59/notes/symmetric-pins.md#2-several-paths-at-once)
chooses the path anew for each length and the
[limit distance](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dce106aa6728b43870783176c4d4f3ebb250bf59/notes/deep-products.md#1-a-distance-for-an-arbitrary-theory)
can lose all intermediate witnesses when the terms move with the
scale. Can **one** compatible distance separate a whole proposed
finite list and allow arbitrarily fine subdivision of every finite
path, using actual closed terms? Include shortcuts using mixed
scales, arbitrary programs, and inputs at arbitrary points of an
entire backward history. A route to excluding the finite case
would force a return between two interior points or carry one
of them into that list. Check which distance estimates would
actually suffice.

Test a single attempted shortening by a rational factor. Can
several such attempts feed one another without assuming that
an equation observed at one tuple holds after changing the tuple?
Then test many pairs. For a common failure one needs to get back
to the **same pair** after enough reductions in the cost. Check
the path interpolation and the last conversion to an integer
distance separately in temporary Lean. As a limit test, examine
whether the constructed distance alone controls arbitrary
assignments of a fixed-point choice, or implies a fixed point at
an interior position.

## 1. Result

Let S be any finite list of distinct beta classes, with at least
two entries. Fix a positive rational η < 1. There are a,b in S,
a computable family W(q) of closed terms for rational 0 ≤ q ≤ 1,
and a pseudometric d on **all closed beta classes** with

    W(0) = a,   W(1) = b,   d(W(r),W(s)) ≤ |r−s|,
    d(x,y) ≥ 1−η              for distinct x,y in S.                    (1)

Here and below equations of terms use beta, including the endpoints
of a path. We allow distance infinity. The relation d(x,y) < t for
positive rational t is computably enumerable on written inputs.
Every closed program of any finite positive arity is nonexpansive
for the maximum of the input distances. The distance has the
following subdivision property.

* For any x,y with d(x,y) < t there is a computable path on the
  rational unit interval, from x to y, of Lipschitz constant less
  than t. It can be obtained from a finite certificate of the
  strict inequality. All the intermediate values are actual terms.

There is no uniform choice of the winning row asserted in (1). In
particular, making η small does not yield one family with η = 0.
The row can be enlarged to include independent instructions, real
parameters with only partial information and entire histories (§4).
We will also use this construction without an exact lower bound on
the infimum d(a,b). For example every pair at finite distance has
approximate midpoints in this very distance.

### Application to a finite exhaustive set

Take S to be all the fixed classes of a closed F. Define

    h(x) = inf { d(a,F^n x) | n ≥ 0 },
    k(x) = inf { d(F^n x,b) | n ≥ 0 }.

These two one-sided distances are invariant on the components
of F (meeting after possibly different times). Indeed the
sequences are nonincreasing, so dropping any finite prefix
preserves the infima. Both are nonexpansive in the two triangle
inequalities and their strict upper cuts at rational numbers
are c.e. Their sum is at least d(a,b), by taking the larger time
in any two approximations.

Let H be **any** m-ary closed program with H(a,…,a)=a and
H(b,…,b)=b. Set z = H(W(r₁),…,W(rₘ)). At any such occurrence one has

    min rᵢ − η  ≤  h(z)  ≤  max rᵢ,
    1−max rᵢ−η  ≤  k(z)  ≤  1−min rᵢ.                                   (2)

Use the paths from the two ends simultaneously and then the sum
bound. Indeed these upper bounds on distance already hold before
applying F. If all rᵢ are strictly between η and 1−η, the whole
orbit of z misses S. The distances to a and b are each strictly
less than 1−η and no point of S has both properties. This also
works at an arbitrary finite expression tree of such programs.

In particular, for s≥r, even using unrelated programs at the two
points and arbitrary numbers of iterations of F, outputs from
constant tuples at r and s are at distance at least s−r−η. And
the whole metric can be chosen to keep an entire sequence of
predecessors at each of these positions. To exclude finite counts
it would suffice, for one η below 1/2, to rule out (1) with these
intermediate terms outside all the fixed classes. We have no
such exclusion.

## 2. Interpolating a finite proof

Given a row of terms W at the rationals, allow a step at cost c
for any nonnegative rational c. Its endpoints are

    P(W(r₁),…,W(rₘ)),             P(W(s₁),…,W(sₘ)),

up to beta, with |rᵢ−sᵢ| ≤ c for every i. The closed program P
can have any constants, including the very terms being changed,
and can ignore arguments. Use finite chains of such steps and add
their prices. A chain from x to itself can be empty. Take the
infimum of the prices, infinity if there is no chain. This gives
symmetry, the triangle inequality and the c.e. upper cuts.

A step can be followed at unit speed over a rational time c.
In each slot move from r to s at unit speed until reaching s
and then hold still. Keep P fixed. Two times t,u on this step
therefore give a step of price |t−u|. Concatenate and rescale
the parameter. A chain of cost l gives a programmatically specified
row V from its initial to its final value satisfying

    V(r) can reach V(s) at cost at most l |r−s| on W.                    (3)

The bound is attained as a certificate, with no error from an
infimum. Partition at the intervening breakpoints. A zero cost
chain has equal endpoints and gives a constant row.

For several input chains pad each to a common time, using
the longest duration. Subdivide them all at the union of the
breakpoints. A simultaneous program applied along this motion
gives one step per interval by composition of programs and
concatenation of argument lists, costing at most the length
of the interval. This proves nonexpansiveness, taking arbitrarily
close upper bounds. It also proves a finite version. Substituting
the values V for the **designated** row entries of another chain
of price t costs at most lt on the first row provided those
values are beta equal to the entries used. The program and its
unmarked constants are left alone. There is no assumption that
an arbitrary equation at one set of inputs holds at another.

## 3. Why some row works

We use the following uniform part of the
[several paths argument](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dce106aa6728b43870783176c4d4f3ebb250bf59/notes/symmetric-pins.md#2-several-paths-at-once).
Given distinct A,B and an integer k ≥ 1, one can compute a path
of length 2k+1 between them for which the reflexive symmetric
application-compatible relation generated by its edges has
**no** path of length k between them. There is no need to find
a shortest path. Recall the single-row proof. Give the 2k inner
nodes waiting programs searching jointly for a shortcut, padding
to k steps. A step is one program applied to all the edges in
both orientations, with repetition or omission permitted. This
is the generated relation by composition.

On a hit let α be the array of pairs at the even edges numbered
from zero, and σ the interchange in every pair. Use one simultaneous
recursion Hⱼ(z) for the k programs. Supply as even edges the
corresponding pairs of z, and as odd edge number 2i−1 the pair
Hᵢ(z),Hᵢ(σz), along with reversals. Answer the two inner nodes
of that odd edge by Hᵢ(α),Hᵢ(σα). By unfolding, these are exactly
the two answers of shortcut step i, since σ²α=α. The endpoints
of each even edge are now equal, by the connections between the
shortcut steps and their endpoint equations. Thus α=σα, the odd
edges also collapse, and A=B. This rules out a hit. For k=0
use the single edge.

Here is a useful consequence. Given a **specific** chain from A
to B at price < 1/2 on a proposed row with endpoints A,B, we can
prescribe replies for all the internal entries of that row which
make that chain impossible. Clear denominators of every parameter
and cost used, with common denominator n, so the total price is
k/n and 2k+1 ≤ n. Use the preceding path, padded to n edges by
repeating B. Reply at i/n by vertex i. Then a step of cost j/n
gives a path of at most j edges in the generated relation by
walking the input slots in parallel, pausing as needed. This is
a forbidden path of length at most k. Other parameters can take
any fixed reply. We only use this with the finite parameters
known at the time of prescribing replies.

### A finite sequence of improvements

Put c=1−η, and choose a positive integer h with c^h < 1/2. List
the p ordered pairs of different members of S. Use ph layers,
with one separate row for each pair in each layer. Endpoints
are fixed as specified. Give all internal parameters separate
waiting programs with one common search. Look for a chain of
cost **less than c between some two different members of S**
on each row. Neither the two members nor the direction has to be
the one used to define that row.

Suppose every search succeeds. It suffices to do the following
when the last has succeeded. Start at any ordered pair in the
first layer. Its success supplies the ordered pair for the next
layer. Continue, recording also the last output pair. There are
ph+1 pairs in the walk, so some ordered pair occurs at least h+1
times. Take the segment from its first to its last occurrence.
This gives j ≥ h successive certificates, each on a distinct row,
from one ordered pair back to itself.

For each row of this segment except the first, prescribe for
its internal terms the interpolated row (3) of the preceding
certificate, matching the endpoints by construction. The expressions
so prescribed use the **actual original terms** of the preceding
row and the witnessed programs. They need no evaluation of the
other replies. By (3), the last certificate now gives a chain
on the first row between its own endpoints, of price at most
the product of the j prices, hence < 1/2. One computes the
actual finite chain by subdivision, starting with the last
certificate and working backwards. Use the integer construction
above to prescribe replies to that first row. No decision about
beta equality is used. Even constants in the witnesses that
refer to these same waiting programs still denote the original
texts. All the endpoint equalities were checked at those texts.
The computed chain now contradicts the integer construction.

There is just one finite rule for the entire search and the
answers. The usual recursion theorem on program indices supplies
the literal texts at the countably many parameters, as in
[the earlier waiting programs](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dce106aa6728b43870783176c4d4f3ebb250bf59/notes/binder-return.md#a-waiting-program-with-a-specified-failure-path).
A test checks finite beta proofs on these texts without running
the programs. Commands output syntax through an interpreter,
so circular references inside supplied programs cause no problem.
The integer construction uses a new, independent search on A,B.

Hence some row has no chain of price < c between any distinct
members of S. This proves (1), including the metric claims of §2.
For fixed S and η this argument supplies a finite computable list
of candidates one of which works. It does not certify which one.

## 4. Adding constraints and histories

Here is a general form of the construction. Start with **any** c.e.
undirected graph with two marked vertices 0,1. Vertices have natural
number names. Each edge has a nonnegative rational length. Assume
every finite path between the marked vertices has length at least
one. One can give all vertices computably specified terms Xᵢ with
X₀=a and X₁=b, and include each edge as an allowed move at its
length in the one metric of (1). All names need not be different.
The metric still has subdivision. For example, take the simultaneous
union of all such systems on disjoint internal names, identifying
the marked vertices. One can process arbitrary enumerations by
freezing before any finite violation of the length condition.
A finite path between the ends through several systems still has
cost at least one, since the only common vertices are the ends.

**Proof.** Include a copy of the complete rational interval from
0 to 1 and along every positive edge add a rational interval of
the indicated length. Use distinct internal vertices per occurrence,
and edges between all rational positions at their indicated
distances. Routing through a subdivision cannot shorten an original
edge between its ends. Use a step as in §2 with slots now allowed
to move along any single edges, up to the prescribed cost. Step
interpolation works as before, leaving zero edges at cost zero.
Specifically at a change of time zero across a zero edge the two
values need only be at distance zero. For positive target cost t
a finite chain can give its finitely many zero edges arbitrarily
small positive durations and still have total duration less than
t. A slot on a zero edge can then switch directly at its last time.
This gives the exact endpoint terms even for a chain of cost zero.

Use a working row W of §3. Give every internal vertex of the
enlarged graph a new wait. Search for a chain of price less than
1−η between distinct members of S in the enlarged construction.
On a hit consider just the finite edges involved and assign each
vertex its shortest distance from 0 there capped at one, assigning
one also to unreachable vertices. The values are rational, the
two ends have values 0,1 and each edge has endpoint difference
at most its length. Return W at these values. The same chain
works on W, an impossibility. Only this last step uses the choice
of a working row. It does not need a decision procedure for the
absence of shortcuts. Thus the enlarged metric works.

In particular for **all** decreasing sequences of nested nonempty
closed rational intervals in [0,1] given by successive updates,
add a vertex per sequence. At each finite joint stage give two
vertices an edge whose length is the largest possible absolute
difference between choices from the two current intervals. Include
the two endpoints as constant sequences. To verify the length
condition use any point from the last interval of each vertex
in a finite test. Invalid updates can be ignored. This includes
all computable reals via their names. If names converge to r,s,
the distance between their terms is at most |r−s| and at least
|r−s|−η by (1) and the two endpoint bounds. Equal reals need
only give terms at distance zero.

### Actual backward histories

One may use a computable sequence G₀,G₁,… fixing the members
of S and require, for every vertex, an entire sequence

    X(i,n) = Gₙ(X(i,n+1)),     X(0,n)=a,      X(1,n)=b.

Keep the edges of every single slice at their stated costs.
A step may mix edges from arbitrary slices. This works even for
many separate schedules with common endpoints and disjoint
interior names. Use a stage program at time n on each internal
vertex, normally returning the displayed expression. Schedule
every potential proof of a shortcut at some stage N at least
all its referenced slice numbers. On the first valid proof
return the preceding finite assignment through W at N. Endpoints
remain constant by the assumption on the G's. For a slot using
an earlier slice apply the corresponding finite product of G's
on **both** inputs. This is just an extra program on the slot.
Thus a violation would give one on W, including when many
different earlier slices occur in a step. Only earlier stage
equations and the reply at N are needed. Hence there is no hit
and all the equations hold. This is the history technique of
[the earlier finite test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dce106aa6728b43870783176c4d4f3ebb250bf59/notes/selector-comparisons.md#one-path-through-complete-histories).

Taking Gₙ=F at all times gives (2) also at independently chosen
times. In the range of parameters stated there, this is a family
of two-sided orbits avoiding all fixed classes, with the original
F on actual terms.

## 5. Checks and limits

On 336a41f in formal/, Lean 4.33.1 with the command
`lake env lean --stdin` and external ArcCheck.lean, SHA-256
aa67d1d89d3f2b66d8a78c3e0d0a3954822f79cc969dde2e3a1a58b8c2d1cea7,
checked concatenation for a relation with additive costs, the
rational rescaling, the stopped slot motion including reversed
endpoints, and the integer clipping inequalities. It did not
check the syntax of the waits, the metric construction or the
history argument. These are ordinary proofs.

An attempted shortcut in the proof itself was to return the
interpolation of a row's own improvement directly at those
same names. The induced upper bounds then iterate down to zero,
but there is no independent lower bound on that row after the
reply. The distinct layers and the integer test avoid this.
Taking a limit over η on the **values of the distances** does
not certify convergence of the intermediate terms. For this
reason (1) states the quantifiers in that order.

The positive separation is only on S. Neither arbitrary
nonexpansive maps nor choices of fixed points are required to
map the middle of the interval back into S. Even in elementary
geometry, reflection across a diameter on a circle with arc
distance has just the endpoints of the diameter fixed and
preserves the length of every subarc. This is a check on
distance-only reasoning, without any lambda operations. The
next test uses the extra multiplication of the candidate in
[Positive products](positive-products.md). Can algebraic
constraints force actual idempotence at an internal level?
