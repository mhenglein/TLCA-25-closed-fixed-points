# When can copying an argument change a replay?

2026-12-24. Ordinary argument for [#149](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149).
This strengthens [the two duplication tests](walk-words.md).
It does not settle the unrestricted cover question.

## 1. One contraction must pass both tests

Write I = λd.d. Consider three arguments to be copied under λy.

* In λu.u y there is an application and there is a use of y.
  In no reduct is y applied to anything.
* In (λd.d I) y the only y is again an operand. But one step
  gives y I.
* In (λd.y) I there is even an application above y, yet the
  only proper reduct is y alone.

Only the middle argument can witness the obstruction below.
We look at the argument **in isolation**, keeping y free. It
does not suffice that the surrounding program can pass it
more arguments.

Let P = Ω K₀ and Q = Ω K₁, with the two binary projections.
Take the same H(t) and paths H(P) →* S ←* H(Q) as in
[walk words §1](walk-words.md#1-two-necessary-duplications).
Suppose no reduct of H(t) covers all free t by root-active
subterms.

**Claim.** On at least one of the two paths there is a step

    (λz.M) N → M[z := N]

at which z has at least two free occurrences in M, and for
some y bound by a lambda strictly above this redex a reduct
of N contains an application y V with this y still free in
the reduct of N. The claim holds separately for the outgoing
comparison from S of [§2 there](walk-words.md#2-two-comparisons-with-the-same-property).
As there, omit internal stutters of the fillings.

In fact the step is used on the walk. There is a push at an
application of N which is still pending when this external
variable is consulted. Before reaching it the computation
from the push refers only to bindings with complete supporting
computations inside N. In the two histories the push goes to
different copies of N.

One consequence concerns paths that duplicate only normal
arguments. If no such argument literally applies a variable
bound above its redex, the collision gives a cover. This
allows duplication under lambdas, including duplication of
λu.u y. In the counting problem apply this to the free-label
term of [the cover test](cover-test.md#4-testing-the-free-label).
One would still need to handle arbitrary paths and count all
fixed points even after obtaining a cover.

**Route.** The two lifts of a signed decision reveal an
entire earlier lookup. Track the first change of its complete
record through a single contraction. Find a smallest interval
in the record where the copy matters for some visits and
does not matter for others. Finally simulate the initial
part of that interval in the open argument.

## 2. Why a whole lookup is available

Use either comparison of [walk words §2](walk-words.md#2-two-comparisons-with-the-same-property)
and the signed expansion of [§4](walk-words.md#4-a-word-with-backwards-traversals).
A segment consists of chronological visits ending in a stop.
A chronological lookup x contributes the unit

    x⁺ b⁻ inv(W) a<,

where a is its supplying push, b the pop of that push and W
the expanded visits strictly between them. Call the part
after x⁺ its replay. Even a lookup made with pending arguments
is a chronological visit. Inside a replay the same earlier
visit can occur many times.

By [§6](walk-words.md#6-the-decoding-argument) there are two
actual target segments with a common nonempty prefix and
different next letters. These are negative occurrences of a
variable. Hence the cut is inside the replay of a chronological
lookup x. This enclosing lookup starts at the same offset in
the two words. Indeed on a positive variable before the stop
there is a negative lambda and the stack first returns to
its old height at the closing turn. Thus one can split off
each complete chronological unit from the left. At the cut
there is just one unfinished chronological unit.

Under either expansion the unit of x becomes a prelude
followed by **one whole source lookup unit**. Only the part
before the positive anchor of x is omitted from this unit.
This is precisely the wait calculation of §4, iterated.
The two lifts of x are distinct chronological visits, at
offsets determined by the common prefix through x⁺. Name the
earlier expansion p and the later one q. The entire earlier
unit ends before the later lookup starts, since chronological
units are disjoint. Both source words agree through the later
anchor by q. Reading to the first closing turn at the required
height therefore gives the same complete earlier unit in the
two source words. No lower bound on the difference of the
two prefix lengths is required.

Equivalently, the negative frames in the two lifts open at
the same stack height. Every prelude is balanced. Two such
frames with different openings have disjoint interiors,
since the height stays strictly higher until the closing turn.
The unit argument specifies the outer chronological frame
to use. It avoids any identification of two copies of a
visit inside nested replays.

Follow p **forwards**. The two units start equal and end
different. Take a single step at which equality is lost.
At every intermediate term the address of the lookup itself
agrees in the two histories, by lifting the target x through
the remaining steps. Its lexical binder therefore agrees
too. From now on “old” and “new” refer to this one step, at
address r with operand N. We have two identical old replays
of a surviving lookup, and different new replays.

## 3. Comparing two copies of an interval

Unfold the old replay into a finite tree. Its root is the
chronological interval from the supplying push to its pop,
**inclusive**. At each lookup in that interval attach the
interval from its own supplying push to its own pop, again
inclusive. An attached interval ends before the lookup.
It can be in an earlier segment. There is no stop inside any
of the intervals.

This tree of addresses is the same in both histories.
Reverse the replay and restore its initial push from the
turn. Split the intervening visits into chronological units
as above and repeat on the smaller replays. Thus we pair
visits in the unfolded trees, without assuming that two
chronological indices agree or that sharing is reflected.

At this step the deleted visits are precisely the push at r,
its immediate lambda pop and the lookups of z bound there.
This test uses old addresses. Their flags are the same in
each pair. An attached interval lost with a deleted lookup
has only that redex's push and pop. The rest of the new tree
is obtained by keeping surviving visits with their new
addresses, preserving their links. This follows also by
deleting the bundles in the actual chronology before
unfolding the tree.

Give each paired visit a bit. Use 1 for two surviving visits
with **different new addresses**, and 0 in all other cases.
The last pop at the root has bit 0 since it binds the same
surviving lookup address. Some bit is 1, since otherwise the
new replays would agree. A 1 is possible only inside N, at
two distinct copies of the same relative position. In
particular the redex duplicates its argument.

Here are the local rules within each inclusive interval.

1. From a push to its operator, or a pop to its body, the bit
   stays the same. In the interior of a copy these edges stay
   in that copy. Neither is the edge from r to its operand.
   The deleted push and pop themselves are outside N.
2. At a lookup v let a′ and b′ be the first and last visits of
   the attached interval. The bit **after** v is the bit of a′,
   since the next visit enters its saved operand. For a lookup
   of z itself this needs care. It enters N, but at the same
   occurrence of z in both histories, hence at the same copy.
   Both bits in the rule are then 0.
3. If b′ has bit 1 so does v. If v has bit 1 and b′ has bit 0,
   the variable read at v is bound strictly above r. Indeed a
   binder in N binds only occurrences in that same copy,
   by lexical scope and the surviving binding links. A binder
   outside N of an occurrence in N must be above the redex.
   The parameter z does not bind in its own argument.

An interval is mixed if its **own chronological row** contains
both bits. Some interval is mixed. Otherwise the root row is
all 0, and a child row all 1 would force a 1 at the parent
lookup by rule 3. Induction would give only zeros.

Choose a mixed interval of least unfolded size. Each attached
interval has a constant row. The bit cannot go from 0 to 1.
That would require a lookup whose child starts with 1 by
rule 2, hence ends with 1, contradicting rule 3. So the row
starts with 1 and ends with 0. Its last 1 is a lookup of a
variable y bound above r, since the attached row there is
all 0. The push starting this mixed interval is in N and
has yet to pop at the lookup of y.

For **each earlier lookup in this row**, its successor has
bit 1, so its attached row is all 1. This holds recursively
throughout each such subtree by the same reasoning. Thus
all the support needed before y is inside N. This is stronger
than finding an application and a free occurrence somewhere
in the same argument.

## 4. Reducing the argument in isolation

Work in one old history. Treat the variables free in N as
fixed names, distinguishing their binders. We explain why
a saved binding from before this visit to N causes no gap
in the argument.

Call a popped push good if **every visit** of its inclusive
interval and its entire unfolded tree lies in N. This is a
condition on the actual finite past. A lookup inside such an
interval reads a good binding. A nested push popped inside
it is good too, since its interval is a subinterval and all
its attached trees are included.

For a closure at an address in N, interpret its subterm as
follows. Keep all names free in N. For references to binders
inside N but outside the subterm, use the interpreted saved
operand of the actual binding if it is good. Use one fresh
free symbol `*` otherwise, including for a binder opened at a
stop. The saved operand of a good binding is a child in N
with the environment at the earlier push. This recursion
uses strictly earlier allocations. Substitutions avoid capture.
The interpretation at the root of N is just N.

For a subterm of a reduct of N, its **projection** replaces
references to lambdas surrounding that subterm inside the
reduct by `*`. All original free names are kept distinct and
different from `*`. Any beta reduction inside the projection
lifts to the same positions in the subterm, with the indicated
projection of the result. Indeed this replacement just
renames some free variables of the subterm, possibly
identifying them. It neither creates nor removes redex
positions and it commutes with contraction. No differentiation
of the omitted binders will be needed.

We use two observations.

* During a good interval the interpretation performs the
  actual computation of its application through the pop.
  Start with the interpreted push and an empty auxiliary
  stack. A push splits an application. A lookup is already
  inlined because the supplying binding is good. A pop
  contracts the interpreted lambda against the interpreted
  operand saved at its matching push, giving the interpreted
  body. All nested pops are good and no lower stack entry
  is used. Reading the current term applied to the pending
  operands in stack order gives an ordinary beta reduction,
  with the push and lookup steps leaving this term unchanged.
  This calculation depends only on the definition of the
  interpretation, without assuming that it occurs in N.
* At every visit in N, the interpretation is the projection
  of a subterm of some reduct of N. Induct on visit time.
  The root case is immediate, no matter how N was entered.
  A direct operator or chosen application child comes by
  taking a child. Entering a saved operand uses the earlier
  push for this same argument, with exactly its saved
  environment. If the push was outside N the entered operand
  in N can only be N itself. Even at a lookup of a binding
  that is not good this gives a witness for the next visit.
  No equality across such a lookup is assumed.
  Opening a lambda at a stop or
  passing a pop that is not good takes a body and projects
  its parameter to `*`. At a good pop use the induction
  hypothesis at the **earlier push** and the first observation.
  Lift those contractions inside the chosen subterm. The
  result has the required projection of the body with the
  saved operand inlined. This covers all entries. Different
  visits need not use the same reduct of N.

Apply the second observation to the first push of the least
mixed interval. From there up to, but excluding, the lookup
of y, the same computation as in the first observation works.
Every earlier lookup has good support by §3. Every nested
push already popped has a good interval for the same reason.
The initial push itself need not be good. At the cut it is
still on the stack, so the resulting interpreted term is y
applied to **at least one** argument. Lift the reduction in
the projected subterm. The name y could not have arisen
from `*`, so the actual reduct of N contains y V as claimed.

The argument does not assert that a reduct containing y V
is reached by every reduction of N. Rearranging the original
two paths to eliminate all such applications would need
a new argument.

## 5. Checks and limits

The [parallel investigation of first differences](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-8046785118)
gave the separation of chronological units and the following
useful test. Let

    Y = λc k.f (c k)
    M = z (z I)
    T = (λy.(λz.M) N) Y.

Choose the operand of the displayed f applications. With
N = y I, the two visits to c have the same complete old
unit. Its supplying push in N applies y to I, then pops
at λc. Contract the redex for z under λy. The two visits to
c still have the same address, but the supplies now come
from different copies of N. The full units differ. Replacing
N by (λd.d I) y puts an internal lookup before the external
one. Using λc k.f ((c I) k) for Y also gives a change inside
an attached interval. These are one-step tests. None gives
two paths with all ordinary visits moved.

From the repository root with Python 3.12.5 run
`python3.12 -IB experiments/resolution/copied_arguments.py`.
The [script](../../experiments/resolution/copied_arguments.py)
uses the walk machine and compares the ordinary trees with
the complete signed units. It checks the three bit rules,
the least mixed interval, the interpretation on actual
prefixes and a separate search for an ordinary reduction of
the isolated operand. It also checks a lexical consequence
at the first unequal negative variables. Going to their
parents must reach a turn inside the copies before a regular
negative copy root. Otherwise the two different occurrences
of z in the inverse preludes at that root would already
distinguish the old words. This last test is not a premise
of §§3-4.

* Seven individual examples include the passive and head-only
  controls of §1, an opened parameter and a strict subinterval.
* In 240 constructed steps, 1,800 equal old pairs split,
  600 with a smaller mixed interval below the root. The
  independent search found head uses at distances 0 through
  5. It stops before depth 10 or at 2,000 distinct terms.
* With seed 2514926, 3,346 random scripts finished, giving
  7,274 steps and 2,750 equal old pairs, 36 of which split.
  There were 3,504 draws without steps and 8,150 unfinished
  runs. The depth bound for terms is 6, the path bound is 5,
  and the machine has the limits in
  [walk words §7](walk-words.md#7-checks-and-limits).
  Incomplete cases are unknown. Random stops test the
  structural implications only.

At base 33c5138 the two [external Lean inputs](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-8047223126)
pass in Lean 4.33.1 from `formal/` with
`LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true -j1 --stdin`.
The frame calculation checks separation and agreement on the
earlier interval assuming the stated height and prefix facts.
The mixed interval test checks the least-size argument from
the local rules. Neither formalizes the lambda machine or
the isolated reduction. Both use at most propext,
Classical.choice and Quot.sound. The SHA-256 digests in that order follow.

    a111f9f55f5a15e0d7b6b5fefc82d0bb60251baa1a67d0fa2b9ad0e4896cacd2
    a7adf3bc6862bdf72e0c717fb42a5a784ceeaee6e62bb6d70c39b26a2c10a224

## 6. Two checks from independent review

Both [reviews at b9bf90a](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-8047507480)
passed. Here are two additional examples included in the
script above. Write let for an applied lambda.

**There can be no spare letter.** Use

    let B = λb k.f (b k) in
    let A = λa.B a in
    let z = A I in z (z I).

Contract the bindings for A, a and z in order. Or contract
B, b and z. Both paths give

    let C = λx k.f (x k) in (C I) ((C I) I).

Choose the operand at each f. The two visits to x in the
result have different units. Each lifts to the read of b
by the first path and of a by the second. In both segments
the earlier unit has length six and starts at offset one
from zero. The later one starts at offset seven. Thus §2
really can use the entire available interval. Some other
ordinary visits are fixed in this example.

**Positions alone would be insufficient.** Put

    N = λd.d (λa.a I) y
    T = (λy.(λz.z I) N) (λs.λt.t).

The push at a I, the lookup of a and the resulting visit to
y are all in N. The supplying push and pop for a are also
in N. But that push waits through a visit to the identity
outside N. Indeed N itself is normal and y is only an operand.
This is the reason for requiring the whole support in §4.

The independent checks included 35 transfers through pairs of
paths, 18,935 checks of pruning an interval tree and a return to
an earlier activation of one binder. The linked comment gives
the two additional Lean inputs. At b9bf90a with the command in
§5 these checked existence of a mixed row and recursive support
from the local rules, and the substitution and lifting arguments
for the projection. Their stated dependencies use at most
propext, Classical.choice and Quot.sound. The hashes follow.

    e6d0802b678abf742d7a283efa599a6354c03c4d333e04b9be1d0ad41f5af5fd
    2b85e07bc42393cad6da2f21ef805c3cca53f4d280129cacacb64623012ea6a4

**Next question.** Can the two paths keep supplying such
external calls from earlier segments at unbounded depths?
The step found here can depend on the pair of histories.
Even many distinct signed positions need not be different
chronological allocations.
