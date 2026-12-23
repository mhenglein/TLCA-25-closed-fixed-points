# A change of operator on finding an equality

23 December 2026. #150 and #149. Base 3fb1b3e.
In the [single wait](stopping-test.md) one printed end still carried
the whole charge. Allow a program to change the operator itself, the
two answers and the auxiliary trials. One proposal would guarantee
finite count if a machine runs forever, and protect two fixed points
by giving them different finite observations if the machine stops.
Use for the machine the search for their equality. Success would give
the missing example, provided both are fixed also in the running case.
Check this first when **any** stop must suffice. The test below
permits arbitrary changes to the full beta behaviour at a stop and
does not require a fixed point to be normalizable. It also applies
when no answers have been named.

## One search on the actual operator

Let e ↦ F_e be any effective construction of a closed finite term
from a program index, with

    e never stops    implies    F_e has finite fixed count.              (1)

Use the ordinary diagonal halting set, with a fixed input convention.
Let C(e) be a c.e. condition guaranteed in the running case. For
example it could be the success of a finite adaptive battery of
searches terminating under (1). There is **a stopping index where C
holds**. Indeed use program recursion to stop just on seeing C on
the actual index. A permanent wait would satisfy C. Equivalently a
c.e. superset of the nonhalting set cannot be disjoint from the
halting set. One can insist on any specified minimum running time
computable from e, and any specified finite return value computable
from e. Put these operations after the successful search.

Here is a particular joint search C, using the checked definitions
of [C004](../../research/claims/C004.md),
[C005](../../research/claims/C005.md) and
[C006](../../research/claims/C006.md).

* Take the **one** universal generator U of
  [AllPoints](../../formal/FrontierResearch/AllPoints.lean). Compile
  (λz.F_e) U with z unused. Write D for that code.
* Given any total computable m(e), search for distinct i,j at least
  m(e) such that loop(D,i) and loop(D,j) agree by a finite beta
  comparison. These are solutions of the compiled operator later(D).
  Its fixed classes are in bijection with those of F_e. Thus (1)
  suffices for termination on every nonstopping index.

Choose a stopping index passing this search. At this very index:

1. All closed fixed points of F_e have the same finite views, even
   views descending under binders. Apply collisionViews to the packed
   solutions and use packedReads in both directions. The discarded
   U has no effect on fixedness.
2. If there are two classes, at least one of the tested indices is
   forced at **every** fixed point of later(D). Otherwise
   availableUnique and the bijection give uniqueness. Forced means
   there is a reduct beyond which every reduct contains the
   corresponding literal seed. The first reduct may depend on the
   point.
3. In this second case every reduct of every fixed point of F_e
   generates every closed term as a literal subterm of a further
   reduct. For if Y is one such reduct missing U, pack(Y) witnesses
   availability of that forced index, by seedGenerates and packAvoids.
   Once U can be generated we can do its own reductions inside its
   occurrence. Also no recurrent fixed point X with at most m(e)
   nodes in pack(X) is possible. Its packed recurrence would again
   give availability, by returning to that small term.

One can put a second search for agreement of any two different
normal tags of the bare calls of
[replication rate](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2bc131d9373a716dadbb27160c5318b5f3fa0674/notes/replication-rate.md#1-calls-and-two-ways-to-use-the-input)
in the same battery, searching over the whole sequence of tags.
Under nonuniqueness this removes even the size bound on recurrence.
Here is why. At the successful collision take the two open equations
of §1 there. Apply the live group construction of §§2–3 with H the
identity, X any fixed point and one full block. Its hypotheses only
need this collision, X deep and the identity varying. The latter
holds because every iterate fixes two different points. The resulting
term represents X and has a live group. Each iteration of the
two-history join doubles the disjoint live groups. Each group retains
at least one redex at **every** subsequent reduct. For a recurrent
X take more groups than nodes of X, join to X, then return to X.
This is impossible. No bound on how long it takes to obtain the
collision or to return is needed.

So a construction guaranteeing two classes on every stop cannot use
a difference of views, a nongenerator or recurrence as the reason
there are two, even allowing a different reason from this menu at
each index. This holds just as well when the two distinguished
answers are selected only after the stop. It does **not** preclude
a switch that works only for a particular search for equality, nor
a proof of separation by a different argument.

## How sharp is the search obstruction?

Even allowing a halting oracle for the search, every such test that
is necessary for a singleton is compatible with a single closed
operator having all the following at once:

* an injection of the entire closed beta quotient into the fixed
  classes,
* for each positive l ≥ 2, disjoint orbits of least period l indexed
  by that whole quotient.

This form uses a different switch. Let C(e,F) be any Σ₂ predicate
on actual syntax, meaning an existential numerical witness followed
by a universal decidable test, uniformly true whenever F has just
one periodic class. The tester need not respect changes of spelling.
A c.e. search relative to the halting set is of this form by guessing
a successful finite transcript with proofs for the positive oracle
answers and testing absence of each negative answer's witness.

Use the [stopping printers, §§3 and 5](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2bc131d9373a716dadbb27160c5318b5f3fa0674/notes/stopping-printers.md#3-a-prescribed-set-of-parameters-with-one-solution)
on the Π₂ condition that the c.e. set with index e is infinite.
Call the resulting actual syntax B_e. If infinite there is just
one periodic class. Otherwise it has the stated injections. Use
program recursion to enumerate a set infinite exactly when
C(e,B_e) fails. Explicitly at stage s, find the least candidate
witness ≤ s not refuted by tests ≤ s, using s+1 if none. Enumerate
all smaller integers. A correct witness gives a finite bound and
if none exists every fixed initial segment is eventually passed.
An infinite outcome now implies C and a contradiction. Hence the
set is finite and C holds on the promised example. This construction
does not require an oracle to make the syntax. The argument also
applies after any fixed effective transformation known to preserve
the periodic action.

In particular the preceding positive searches and failures of any
prescribed finite list of proposed uniform procedures for finding
inequivalent fixed points from F alone can be imposed simultaneously.
For one procedure ask that it diverge, give malformed evidence, fail
fixedness at some output or identify different positions, as applicable.
All these failures are Σ₂ and necessary on singletons. This reasoning
does not supply the procedure with a correct pair of inequivalent
fixed points on a singleton. The [pair-input question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2bc131d9373a716dadbb27160c5318b5f3fa0674/notes/open-clocks.md#6-the-exact-cost-of-choosing-two)
is separate.

## Evidence and limits

In formal/ at the base, Lean 4.33.1, lake env lean --stdin with
external StopCollision.lean, SHA-256
e2a22b0be92068363c524ed87e6569c9edaf021dc9b2c217e61f845f93480496.
StopCollision.finiteHit, views, forced, allGenerate and noSmallCycle
check the collision test and consequences 1–3. The dependency
reports list at most propext, Classical.choice and Quot.sound.
Here finiteHit assumes the absence of an infinite sequence of
pairwise inequivalent fixed points. The two diagonal arguments
and use of replication are ordinary mathematics. No conclusion
about attainment of a finite count greater than one follows.
