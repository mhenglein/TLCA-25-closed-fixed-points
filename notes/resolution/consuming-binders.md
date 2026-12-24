# A marked occurrence can supply the lambda

24 December 2026. [Question on #149](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-8033367057).
Base dde5707. Finite lambda terms, beta only. No restriction
on whether a solution or subterm has a weak head normal form.

## Question and test

The weakest case of [the cover test](cover-test.md) allows
unsolvables of order infinity, which can display arbitrarily
many lambdas. The earlier [overlap argument](overlapping-guards.md)
and [its extension to local binders](guards-under-binders.md)
stop at a marked term supplying a lambda to an exterior
contraction. Try to make the mark grow around the result
and keep the pending operand in the formal call. Test two
brackets surrounding the same lambda, with an operand whose
redexes are copied and later erased on just one side. Then
check which of the path comparisons need to change.

The point of doing this is to preserve **all** fixed
solutions and eliminate all solvable right sides from an
arbitrary candidate passing just the weakest test. An
infinite tree of leading lambdas should cause no exception.
It is still necessary to count solutions of the new system.

## 1. Statement

Suppose for some n ≥ 1 and free x that some reduct of Fⁿ(x)
has every x inside an unsolvable subterm. Equivalently a
beta-equal presentation suffices. Under a collision, by
[the previous test](cover-test.md), it suffices to cover
the free label of one U(t). In particular this applies if
the fixed call V of the collision has finite Böhm tree.

There are finite tuple operations D to tuples, B from tuples
and T on tuples such that, openly with L = 2n−1,

    B D = Fᴸ,          D B = Tᴸ,          F B = B T,         T D = D F.   (1)

Every Dᵢ(x) is unsolvable at the free x. There is also a
system of equations

    vᵢ = Sᵢ(v)

with each right hand side unsolvable at the independent
variables v, having the same closed solution tuples as the
fixed points of T. Thus (1) preserves all positive least
periods by [the two inverses](lifting-word-equations.md#4-recovering-the-other-composite),
and the last system separately preserves the full fixed
count. For empty tuples the count is one. As always any
nonempty finite simultaneous system is itself a single
instance via a Church tuple and its selectors.

In fact the construction of (1) works with **arbitrary**
disjoint marked subterms covering x at the chosen reduct,
with no presumption of unsolvability. They can mention
enclosing binders. One can use any class of marks closed
under reduction, substitution and application to more
operands, and retain membership of the marked bodies in
that class. The assertion about eliminating solvable rows
uses the unsolvability hypothesis. Arbitrary marks alone
would give a vacuous application by just marking x.

## 2. Carrying the arguments

Use [the two readings](guards-under-binders.md#2-two-readings).
At a selected occurrence A with enclosing binder list y put

    [ A | vᵢ y ],

writing a list of operands by juxtaposition. The actual
term takes the left branch, the formal term takes the right
branch. As before abstract y in A for Dᵢ. Keep ordinary
substitution in both branches. Interior steps are allowed
on the actual side. At an exterior redex with marked operator
add the rule, shown with one bracket,

    ([ λz.M | s ] N)    →    [ M[z:=N] | s N ].                         (2)

Use the operand N with its own decorations. In particular
on the formal side of (2) it gives its formal reading.
The formal application is retained even if the ordinary
substitution erases the entire argument. If the lambda is
surrounded at that site by a stack of brackets, retain all
of them, in order, surrounding the contractum, appending
N on the right of each stored expression. Only brackets
**around the lambda itself** do this. A bracket in its
body goes by ordinary substitution. A bracket at the whole
redex already contains the contraction and does not change
its stored expression.

The actual reading of (2) is beta. The formal reading
does not change. At the individual outermost marks restoration
of the original D values still gives the actual term up to
beta. At a growing site the old restored operator applies
to the restored operand, and both are beta equal to the
corresponding actual terms. All other cases are as before.
For unsolvable marks the new actual content is unsolvable
since an unsolvable applied to any argument is unsolvable.
No finite upper bound on the number of such steps is needed.

## 3. Why the two orders still agree

Here is a way to compute a square of developments in the
presence of (2). Take just the ordinary old redexes in the
union of the two selections. Include the label data for
any additional selection as in the residual cube, without
firing the latter's extra redexes. At each application in
the union whose lambda is behind one or more brackets,
temporarily move those brackets out over that very application.
For one bracket the change of bookkeeping is

    ([ λz.M | s ] N)    ↔    [ (λz.M) N | s N ].                         (3)

Do this inside first, including the redex labels in copied
operands. Both readings are unchanged. Keep the application
label on the actual redex inside the bracket. For a stack,
move the entire stack and append the operand to every stored
entry.

**The early move commutes with development up to the moment
of firing.** To verify this, pin the ordinary redex and its
stack. A reduction in its body does not change the stack
on that lambda. Work on its operand can be done in the
operand and all the stored copies on the right of (3).
Any additional work confined to stored copies is harmless
up to beta there. Exterior substitution commutes with (3),
substituting also in s and N, and exterior copying or
erasure takes the entire marked display with it. These are
all ways a different contraction can affect that redex.
In particular an already present redex has a literal lambda
at the operator and no work strictly below that lambda can
put a new outer bracket on it. If a distinct exterior redex
uses a bracketed lambda, its own bookkeeping duplicates
the operand also into stored sides. The same check applies
in every copy, or one can use labels in those copies too.
At the pinned contraction the right side of (3) gives
exactly (2). Induction on these cases justifies doing (3)
in advance for the whole union.

Now develop using the labelled calculus of
[the two readings §3](guards-under-binders.md#3-coherence-of-the-variable-reading).
All chosen redexes have their lambda directly at hand.
Firing in either order with residuals gives the same
decorated result. Every pre-moved position on the ordinary
side has by then fired or been erased. In stored branches
only beta equivalence matters. Labels outside the union
on the ordinary side have the same residuals as in ordinary
calculus, since (3) changes no ordinary address. If work
confined to stored branches was omitted, the actual positions
still agree and the formal readings at each outermost
bracket agree up to beta. In addition to the earlier cases
preserving this last equivalence, (2) applies two beta-equal
formal readings to beta-equal operands. This proves the
pointwise assertion for residual squares and hence rectangles.
It applies separately for every cut introduced at the start
of any of the paths being projected.

This argument does not grant (3) as a rule for choosing
larger marked occurrences in an arbitrary comparison.
Moving a mark out in advance without requiring the redex to
be consumed could change the relation between cuts.

## 4. Checking transfers with the larger rule

The condition P precedes Q still requires a common path
extension, **internal on Q** and with every surviving P
occurrence in a Q occurrence. Internal on Q means inside
its original positions, including their roots. In particular
a step using a Q lambda to consume an outside operand is
*not* internal. The Q positions at this witness are fixed,
as is their list of surrounding binders. Read the P formal
side at those positions and abstract the Q binder lists
as before. We check the arguments used in
[§§4–5 there](guards-under-binders.md#4-transfers).

* A mark inside another stays inside whenever it survives.
  If they coincide at a lambda which consumes an operand,
  both grow over it. If only the outer one is at that
  lambda, the inner one goes by ordinary substitution
  inside the new outer one. A step internal to an occurrence
  still has residuals only inside descendants of that
  occurrence. In the new case a contraction inside the
  body of a lambda projects inside its contractum.
  These facts also show that tracking only the outermost
  marks and then taking outermost positions agrees with
  taking outermost positions after tracking all marks.
* For two witnesses join the paths. The two transitions
  are still internal to Q. The P formal reading undergoes
  reductions there, potentially keeping an application in
  case (2). Outside the outermost P sites its syntax agrees
  with the ordinary reading. At the join apply §3 for
  pointwise agreement. This proves independence of the
  transfer and both equations of §4 there, by the same
  replay and restoration.
* For composition P before Q before R use the same square
  over q, with α internal to Q and γ unrestricted. Compare
  the Q reading with the first transfer substituted, along
  γ, to the P reading along γ/α. At each prefix of γ the
  intervening projection of α stays internal to the new Q
  positions. In particular a Q mark which supplies a lambda
  on the γ side supplies a lambda also after that internal
  work. The projected contraction uses the very same
  exterior application. The two β-equalities to check are
  agreement of the formal readings there and agreement in
  any other retained sites. At the growing Q site both
  readings before contraction have beta-equal operators
  and beta-equal operands by induction. On the first side
  the formal application remains. On the second side either
  a P bracket coincides with the operator and (2) retains
  the formal application, or the formal reading itself
  contracts at that application. Both give agreement at
  the new Q position. Other outside Q sites persist.
  The cases of an internal step or ordinary exterior
  substitution were already proved. Thus the original
  composition identity holds, including for different
  numbers of consumed arguments at different copies.
* The disjoint square between an inside and an outside
  block never contracts a redex requiring a lambda supplied
  by the inside block. It uses only reductions chosen at
  the free name in the outside proof, with that name
  replaced by the inside computation. Thus its projection
  of the inside proof is still entirely inside the
  outside marks. After projecting over intervening shifts
  it stays internal to their descendants, by the first
  item. The shared shifts have identical transports by §3.
  Substitution for x preserves the grids, since no newly
  enabled redex has been selected.

Consequently take the join of all n overlapping shifts on
L factors, mark afresh at the outermost surviving positions,
and transfer across one further shift as in
[Overlapping guards §§4–5](overlapping-guards.md#4-overlapping-copies-of-one-proof).
One transfer gives F B = B T and T D = D F. The marked
factorization gives B D = Fᴸ. A string of L transfers
agrees with the disjoint square for two L-blocks, giving
Tᴸ = D B on independent variables. All of these statements
precede any use of unsolvability.

## 5. Removing solvable right sides

Return to unsolvable starting marks. All Dᵢ are unsolvable,
since the bodies remain so and closing over local variables
does not give a head normal form. All Tᵢ(D(x)) are therefore
unsolvable by (1).

If Tᵢ(v) has a head normal form it must be

    λy₁…y₍ᵣ₎. vⱼ M₁ … Mₖ

for some j. A locally bound head would persist. Draw i → j.
There is no lower bound on k in terms of any declared
arity here. In composing two displayed heads, if there
are too few operands for the next lambda prefix, just
retain the remaining lambdas. The next head is a free
variable independent of them. If there are too many, carry
the surplus on its right. Thus a path of length L would
give a head normal form of the corresponding row of Tᴸ
at independent inputs. This contradicts D B.

Keep the rows without arrows. At the others replace just
the displayed head vⱼ by the new right side at j, from
the terminal rows outwards, leaving the arguments alone.
Unsolvability persists under application and abstraction,
so every new right side is unsolvable. Once the equations
at lesser distances hold, the old and new equations at
the next distance are equivalent. Induction therefore
preserves the full fixed count. No lambda prefix has
been removed by eta.

## 6. Check and residual question

Ordinary proof pending independent review. Temporary
OpenConsume.lean, SHA-256
239441b33be29826d6eeea56dbe30e1823eb9078eae987bf0150b3f58ab374d7.
Lean 4.33.1 from formal/ at dde5707, lake env lean --stdin,
outside the repository. PASS. OpenCube.opening checks both
readings in (3) for arbitrary finite stacks and uses no
axioms. carrySub and hold check substitution and the case
where the redex is held while the children develop, using
propext. consume checks the contractum with its complete
stack after two sets of developments, the second firing
the label, whether or not the first also selects it. It
uses propext and Quot.sound. These are calculations on
labelled syntax. The choice of the ordinary positions, the
identification of their transfers, the comparison of paths
and the application to fixed counts are informal.

In particular any finite nonunique example with even one
fixed point having finite Böhm tree would give the same
number of solutions for a finite system with unsolvable
right sides. Indeed finite count gives the two-label
collision and the common tree by
[C004](../../research/claims/C004.md). Equivalently one
can use the finite tree directly at any fixed point equal
to the collision value in tree. An example with no such
cover would need the label trace of
[the previous note §5](cover-test.md#5-consequences-and-limits)
staying out of **all unsolvable subterms**, including those
with infinitely many initial lambdas. The open problem
requires handling the unsolvable systems as well as deciding
whether the remaining trace is possible at finite count.
