# Ordered histories at a single binder

26 December 2026. [Question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8098976333) ·
[Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8099860803) ·
[Checks and review](../../reviews/ordered-histories.md).
Base d219e8e318d8fb9cc7533ada2df8a65033f20480.

At the end of one finite comparison there are six copies of P. The
histories on the two sides agree at every marked binder. Take the
same further steps on each side. Another P appears with three entries
in its history on the left and thirteen on the right. [Section 4](#4-why-the-continuation-matters)
gives the comparison.

What happens if we insist that the order of the prices survives
*every* continuation? **Each key whose β class satisfies the three
assumptions below has countably infinitely many closed fixed classes.**
A single binder suffices for the obstruction. Its history can record
the order and nesting of every result and argument transfer. The
construction places that binder in the right half of a literal P.

This is an ordinary proof for a class of modified admission and
delivery rules. It uses [Heights §§1–4](heights.md), the
[ordered substitution calculation](padded-minimum.md#3-two-histories-paid-by-the-written-arm)
and the [pending applications](hidden-state.md#2-pending-applications).
The [unrestricted trials](padded-minimum.md) and [Q001](../../research/questions/Q001.md)
remain open.

## 1. Histories and the comparison

Use the single list of [Weighted trials §1](weighted-trials.md).
In particular, for each key c,

    F_c(x) = Ω c List([c,x]) P,        P = B B,
    M = λi l d.d,                      B = λx.x M x D I (x x).

Here D is the guarded decoder of [Heights §2](heights.md#2-one-link-per-trial).
Mark the first binder of the displayed M in the **right** B. An
approved trial i gives closed d,x with a written comparison

    x →* T₀ ←* F_d(x).

The old pair in the right arm carries the reduct U of x in T₀.
Use the same free delivery of each approved front and back to
[d,F_d^(i+1)(x)] and [d,b(d)] respectively, allowing the additional
free steps in the front to depend on the certificate. Here b(d) is
the default. The ordinary link proof gives x =β b(d). Rejections
give I on both sides. A certificate may include initial histories
on x. Other restrictions on approvals are allowed.

**Rules for one step.** Place a word on every node. In a contraction
with application word a, binder word b and occurrence word v, prefix

    a R[b]   on the result root,
    v A[b]   on the root inserted at that occurrence.

If both affect one node, put the result prefix first. Keep other
histories, including interiors in copies. A ground run starts with
empty words. It gives ordered forests, finite lists of R or A
entries with a forest inside each entry. Extra initial letters
may carry private decorations. Erasing just the initial contributions
from a history gives the ground run of those same steps. For example
initial forests can be used as decorations and erased by their origins.

Order and nesting survive projection. For a common root contraction
use composition of substitutions, with concatenation in the indicated
order. A prefix on a whole subterm passes to its root after internal
reduction, including a root step. A surviving redex in a body or an
argument keeps its binder word through the surrounding contraction.
This gives the labelled parallel diamond and hence the finite
rectangles for the chosen steps. In particular a prefix on the root
of a subterm does not affect a proper interior observation after
steps **within** the subterm. This last assertion does not extend to
supplying that root as a binder across the boundary.

**Assumptions.** Fix one β class of keys. Use a single price function
of the marked history and a single preorder ≤ throughout the class,
including all spellings, approvals and prints. Every nonempty set
of prices must have a minimal member. Write p < q when p ≤ q and
q ≰ p. A pattern fits a forest if deleting whole entries, including
their children, at any levels leaves the pattern. Keep ordered
siblings and immediate parents. In particular `A[]` does not fit
`R[A[]]`.

1. If a ground forest fits the erased marked history, its price is
   at most the price of that history. This includes ground histories.
2. On each approved comparison at a key in the class, start the two
   copies of x with the same assigned histories and the right
   exterior at ground. Consider **every** finite continuation
   T₀ →* W, including zero steps. At any literal P in W inside
   the prescribed old operand on the right or within a raw payload
   of its list, the right price is at most the left price at that
   very position. Include descendants of pending templates and
   P occurrences first produced by the continuation.
3. For a front delivered from ground, take any further finite
   reduction inside its delivered x to a literal occurrence of P.
   The observed price must be strictly greater than for those
   same steps starting directly at x with its assigned histories.
   This includes an occurrence inside another argument of x.

These are properties of the rule. No decision procedure for (2) is
assumed. We compare only the stated marks, without asking for an
inequality at all variables, applications or other binders. A test
that compares marks solely at the end of uninterrupted old fields
would have a different scope. The proof here needs an observation
inside the argument of a pending application.

For a concrete order, count entries first, breaking ties by the
lexicographic order of a fixed bracket encoding with a kind on
each opening and one closing symbol per entry. Use finite ground
forests as the initial annotations. There are finitely many encodings
at each size. Deletion decreases size when it changes the forest.
Concatenation and enclosing in either kind of bracket preserve order
because equal sizes have equal encoding lengths. Checking domination
at all nodes of T₀ suffices for (2) by replay. The free wrappers of
[Weighted trials §1](weighted-trials.md#1-the-modified-enumeration)
can give each delivered node more entries than its assigned count.
On any later replay a surviving word contains at least one initial
node contribution when the initial positions are traced separately,
giving (3).

## 2. A source containing every ground forest

Let B(g) denote the normal half B with just its displayed M replaced
by g. Use a pair with a variable head h. Write

    L(t) = λh.h P t
    T = λs w g d h.h (d B(g)) (s s (w w) (w g) d)
    C = T T I M B.

These names are local. T is normal. Four supplies give
L(T T (I I) (I M) B). Two more steps give L(C). The observation at
order j≥1 is the designated M in the jth P. Follow P at its own
far right if that P opens. Indeed its sole initial step yields H P
with H a zero. Every reduct either is P or has a uniquely
readable right chain, ending in P. An application of a zero to
another such tail cannot be P since B is an abstraction. Only the roots
of the two new B copies receive added prefixes. Both contain the same
M history as the original right B. Thus the price, even its full history,
at an exposed observation is determined on every further reduct.
This uses the rightmost copy, independently of any wrapper choice.

Define the depth of the empty forest to be zero. The depth of
`R[x] y` or `A[x] y` is one plus the larger of the depths of x and y.
Both nesting and further siblings contribute.

Consider a canonical emission from C to L(C). Write u and t for the
ground forests on the supplied I and M roots. With b,c the actual
forests on the w,g binders at their uses set

    v = A[b] u,       z = A[c] t.

The emitted observation has history z. The next values are

    u' = R[v] A[v] v,                  t' = R[v] A[v] z.

These are exact from ground. The two results are the contractions
of I I and I M. In a reset some interior letters may have additional
decoration. Ignoring the initial decoration restores the calculation,
and for a reset at a different syntax followed by a return to C
there may be extra earlier entries even in the body of I or the
template T. These can only insert whole entries in the update. Equivalently
compare the resumed computation to the same sequence of steps from
an entirely fresh ground C. At every step the inclusion persists by
concatenation and by inserting the included child under R or A.

After i iterations *both* u and t contain every forest of depth i
or less. Start at depth zero. For R[x] y choose the first entry
of the update, embedding x in v, then use the final tail v or z for y.
For A[x] y use the second entry, skipping the first one. This proves
the claim and applies also to z in the following emission. There
is no requirement to erase an intervening parent.

From any reduct a of C with any allowed initial histories the price
g(a,j) of its jth observation therefore eventually dominates the
price of **any one** ground forest. To verify the reset assertion,
the only first redex of C is T T. Even though a previously exposed
P may open, any path of r parallel rounds from C can be continued
to r exposed pairs ending in intact C, with earlier heads possibly
reduced. The case r = 0 is immediate. From C one round
ends either at C or just past its first supply, each of which reaches
L(C). If a reduct after r rounds reaches r pairs with bottom C,
project the next round over this path. The earlier pairs survive.
The continuation out of the bottom C uses at most one round, so can
be completed to L(C). This proves the assertion. Lift the resulting
finite continuation with the reset histories and apply the update at the
bottom. Confluence and persistence identify each earlier observation
on any other continuation from a. The marker is internal even at
order one.

## 3. No coverage by changing representatives

Use S(t) = λk.k t and the installed F at any c. For e ≥ 1 put

    R = λs u.F_c(s s (S(L^e(u I))))
    X_e(a) = R R (S(a)).

The two controller steps and removal of S(a) I in its next state
give X_e(a) →* F_c(X_e(L^e(a))). Thus X_e(C) is fixed. Here L
is the pair frame from §2. Use the grammar of [Hidden state §2](hidden-state.md#2-pending-applications)
with each vacuous frame replaced by λh.h P′ t for any reduct P′
of P. The new head is a fresh neutral name. The tail t still occurs
once. The other frames are S(t) I and I t. Supplying the pending
operator with S(a) inserts one stack at a single site, adding the
frame counts. Internal reductions in a pair head stay in that head.
A stack tidied to k pair frames around a reduct of C is itself
obtainable from C by emitting k pairs and reducing separately.

As before an application of the pending operator with operand S(a)
cannot expose a field by a free step. In the supply which would
expose one, the operator has a single binder with field body, and
the operand a single binder with a variable applied to an argument.
Neither is I. The pending operator has an abstraction reduct, unlike
the operator in an exposed field. An intact default has a last
operand with a field for its body, unlike S(a).

**The observation.** A reading reaches h fields with their chosen
old sites, ending in a pending application Q (S(a)), where a is
a reduct of C. For order n ≥ 1 take the observation at n+eh of a.
One can expose the necessary pair before reading its mark. Work
within the state preserves this observation as in §2. If the
continuation exposes k−h more fields, there are e(k−h) new pair
frames, so the same observation is now at n+ek. Prefixes added to
the state root do not reach the interior mark. The two removable
frames change no such mark, since removing them prefixes only the
root of their result. Thus the price is unchanged. Removing one of
the original h fields increases the order by e. All continuations
needed to exhibit an observation are finite. The price is determined
even if the terminal can be reached with different unfinished stacks.

**Source minimum.** Fix e. Take the approved x with assigned histories
and all ground defaults at keys β-equal to c. If any represents
X_e(C), a common reduct supplies a reading. Choose a minimal price μ
among readings of *all* these sources and all n ≥ 1. A source price
at most μ is equivalent to μ in the preorder.

There is no reading priced at most μ from a ground default or inside
the second component of a raw print from a ground exterior with a
matching closed pair. We include the inherited histories in the
latter assertion. Here are the details needed for applying
[Weighted trials §3](weighted-trials.md#3-exclusion-of-prints-at-a-minimum).

* At a raw payload in an unfinished list, fill pending parameters by
  unreduced index iterates. At a supply choose such a witness for
  the argument and replay its reductions in each surviving copy.
  Concatenation and adding a parent of the same kind preserve forest
  inclusion. Extra prefixes can be dropped as whole entries. Thus the
  actual ground forests include those from the corresponding isolated
  raw program with its unreduced index. At a closed pair the extra
  fillings leave the syntax unchanged. Replay the **same** continuation,
  with the same depth, order and mark, to apply (1) of §1. The same
  inclusion allows restarting an enclosed default or field at ground.
* Induct on the depth, handling the default first. A default must
  expose at least one field. Factor the initial supply before internal
  work in the halves by the labelled square. The first chosen site
  leads to another default or a raw case at smaller depth. For a print
  compare the reading to free delivery. The continuation of the
  reading is free, so its depth and price persist. A filler is
  impossible at a pair, and a back is a default at this depth.
* In a front either a print is taken in one of the delivered fields
  at smaller remaining depth, or one reaches the delivered x. A
  pending application cannot itself be a field. In the latter case
  the same steps on assigned x give a strictly lower price by (3)
  of §1. Stripping the delivered fields only increases the order.
  A resulting source price strictly below μ is impossible. The
  component of the pair carrying the key ensures that each of these
  occurrences uses the chosen class.

**One written proof.** A minimizing reading therefore starts from a
particular approved x. Join it to that x's written left arm. Use (2)
of §1 to replay the same continuation on the right, extending to
expose the measured P if necessary. At least one field is exposed
and the selected first site must be the prescribed old one, by
print exclusion. Pull back the rest through U to x on the right.
This gives a reading of order n+e with price equivalent to μ.
Repeat to obtain unbounded orders.

Two such readings on one reduct of x carrying the same histories
must have identical field routes. Otherwise choose a pair with
as few agreeing initial sites as possible. Pending and exposed
shapes differ. Two different sites are disjoint closed wrappers,
so the difference persists through further reductions. Project both
readings over the written left arm by the same rectangle. Both
first choices on the right are forced to its one old site. If the
difference was later, pulling back both inside x moves it one
position earlier, again impossible.

There is a ground forest whose price is **not ≤ μ**. Use one of
these readings of order m > e(i+1) for the chosen approval i. From
the raw front at ground, take the free delivery, follow all its
prescribed fields and replay this reading inside its delivered x.
Even at the start of those fields the order m−e(i+1) is positive.
The resulting mark has a ground forest of price strictly greater
than the price on assigned x by (3) of §1.

Finally join the first reading at depth h to the readings of unbounded
orders. Their routes agree on each common endpoint and end in the
same state. The continuation rule puts the price class μ at unbounded
indices m+eh of the one state a in the initial reading. This
contradicts §2 applied to the ground forest just obtained.
There is no approved representative and no default of this class.

**Separation of speeds.** On comparing two speeds e,f at a common
reduct, a first change of site would identify an old child of one
speed with a matching raw print. The old child is still in the
original class by the pending grammar and C =β L(C). The print is
in the default class, already excluded. At the common pending
operator inspect the unique u inside its abstraction or the first
of its two remaining halves. The path to u determines the r ≥ 1
hidden fields as in [Hidden state §5](hidden-state.md#5-counting-the-whole-row).
The following er and fr pair frames have lambda roots, are distinct
from the two application frames, and have no u in P′. Hence er = fr,
so e = f. The separated speeds supply the lower bound. Countability
of finite syntax gives the upper bound on **all** closed solutions.

## 4. Why the continuation matters

Try to infer (2) of §1 from agreement at every P occurring literally
in T₀. Take e = 1, x = X₁(C). In the ground calculation the first
emitted mark has forest `z = A[R[R[]]]`. Use z as the initial annotation
on the designated M of the frame P in **both** R halves of x.
Put empty forests elsewhere.

On the left take the two controller supplies and remove S(C) I.
On the right use one emission inside the old x of F_c(x).
The endpoints are literally F_c(X₁(L(C))). In the unchanged
exterior all marked histories agree. In the two controller halves
the annotation z is preserved internally. In the added pair the
template on the left has z, and so does the first emission on the
right. The next C on the right has different histories inside it.
C has no literal P since T, I, M and B are normal and none of its
initial prefixes is P.

Emit once in that last C on both sides. The previous histories on
I and M now reach the new M on the right. Counting entries gives
3 on the left and 13 on the right. Two more emissions give 13
against 43 and 43 against 135. The [finite check](../../experiments/resolution/ordered_histories.py)
uses the field of the eight-round control and sees six literal P
positions at the first endpoint. This is a counterexample to the
endpoint implication for a written comparison. No assertion that
an installation approved that comparison is needed.

[Review and dependencies](../../reviews/ordered-histories.md) ·
[Remaining question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150)
