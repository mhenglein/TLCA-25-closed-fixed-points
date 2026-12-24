# Passing a finite reading through a two-sided join

24 December 2026, [issue 150](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8028644879).
Draft base 3909d2a. In [Return readers](return-readers.md) a
deterministic head reading has two closed outputs E and T. We
want a computable bound on the first short join of E(Tⁿ(U)) to
a key K. This time allow an actual comparison

    l : U →* W,                   r : T(U) →* W.                       (1)

Test a finite transfer through this very proof. A possible failure
is two differently decorated copies of one argument. A less obvious
one is a single copy moved under a new binder. Both matter. Allow
unbounded computation per reading and arbitrary head costs on all
intermediates.

## 1. A graph test

Fix a finite syntax algebra D as in [Short joins](late-reductions.md).
A description on an exact term M gives a table (Dᵛ → D) at each
position with v enclosing variables. Include even the ones not used
there. There are finitely many descriptions. The **literal** one
uses exactly the interpretation of each subterm in D.

Use the covering operations from [Return readers §2](return-readers.md#2-carrying-finite-information-about-an-expansion).
For a description a on U compute

* L(a) on W by changing the pattern along l, preserving actual roots.
* o(a) and B(a) by performing the actual reading against the pattern U.
  Here o(a) is the value of the E output and B(a) is the description
  over T(U). Include the closing substitutions.
* R(a) on W by changing B(a) along r.

There is one distinction at a contracted root. In changing a pattern
we keep the table of the application being contracted. In performing
a head operation we use the table of the exposed result. At an
individual substitution use the old variable's table with the
argument table supplied, then all strict children of the inserted
argument. These rules also define all three operations on *arbitrary*
tables. The realization in §2 proves that this freedom is legitimate.

Put one vertex for each description on U and the following edges.

    a → b    iff    R(a) = L(b) at every position and every assignment. (2)

If the literal vertex reaches a directed cycle, the D-values of
E(Tⁿ(U)) are ultimately periodic with transient plus period at most
the vertex count. All the tests are finite. The test only has to
succeed for the particular algebra chosen, for example the one
for the short-join bound [of §1 here](return-readers.md#1-the-setting-and-result).
In that case (1) of that note follows with the stated vertex count.
The construction never asks that l or r be empty. It is also
possible to take the union of edges from several choices of W,l,r.

**Proof.** Each description a determines an entire stream s(a) of
observed values, obtained on any expansion realizing it. First,
the reading of U continues forever. T(U) is convertible to U,
and the result of reading is convertible in each field at any
two convertible inputs when either reading succeeds. Indeed the
prescribed abstractions and neutral heads persist under reduction,
and factorization and uniqueness of weak head reduction bring
any reduct to the same exposed prefix with reduced fields. For
expansions follow the head steps to that prefix. Closing by
substitution preserves the conversions. Apply the same reasoning
to the successive T outputs.

Two realizations over U with equal tables give equal observations
at every finite time by following the reading on U, then on T(U),
then on T²(U), and so forth, using paired covers. These intermediate
patterns can grow without bound. The same holds for W. Now (2)
gives the exact equality of streams

    s(a) = o(a) :: s(b).

Indeed the actual continuation of the realization of a and the
whole realization of b have covers with equal descriptions on W.
Thus from the literal vertex **every** infinite walk gives the
actual stream. Use a simple path to a simple cycle. This proves
the assertion. It does not assert necessity of (2).

## 2. Arbitrary tables really can be used

Here is a way to make finite descriptions independently at every
node compatible with the rules of §1. The realizations are for
the proof only. Use ordinary beta with fresh free names disjoint
from the actual inputs. They will occur only in discarded arguments.
Keep their assignments fixed. The original conclusions concern only
the original closed terms.

Extend the algebra with plain values d for d in D, signals !d, and
codes for curried functions of prescribed arity returning a signal.
A code applied to plain arguments accumulates their values until
the prescribed arity, then returns the indicated signal. A zero-ary
code is already a signal. An application with a signal !d as operand
returns plain d, irrespective of operator. Two plain arguments use
the original application. For abstraction evaluate the body only
at plain assignments, project each result onto D and use the old
binder, returning a plain value. Projection forgets the plain tag
and can be arbitrary on unused cases. Fill remaining operations
arbitrarily. Only finitely many codes and their partial applications
are needed for the finitely many initial descriptions. On pure
syntax with plain assignments this preserves the original algebra
by induction.

For every requested table f at a node with variables x₁,...,xᵥ,
put a fresh name k with its code and wrap the actual node X by

    (λz.X) (k x₁ ... xᵥ),             z fresh.

Build from children upwards. At plain assignments this has plain
value f(x₁,...,xᵥ) whatever the inside, and a single head step
recovers X. At a variable the wrapper is used as well. Following
these steps gives exactly the desired cover. All assigned terms
at cover positions have plain values for all plain assignments.
This property persists in the operations of §1. In substitution
the old tables compose on plain assignments. Newly built spines
and the actual closing terms are interpreted on plain values as
well. No signal is used as an ordinary substitution value. The
new names never become a displayed variable, since the argument
containing them is discarded before that position is entered.
Thus the paired-cover proof needs equality just on the claimed
assignments. The extension requires no assumption that beta
preserves the value of an application.

## 3. A syntactic sufficient condition on just l

Suppose each individual contraction (λx.M) N on l has at least one
of the following properties.

* N is a variable.
* x has no free occurrence in M.
* x has exactly one free occurrence in M and that occurrence is
  under no further binder of M.

Then **every** vertex has an outgoing edge, with no restriction
on r. The claim includes erasing steps, arbitrary redeployment of
variables, and moving a compound argument through applications.
It is enough to order the steps of l to satisfy the condition.

**Proof.** For such a step the map on descriptions is onto. Keep
the requested root table at the old redex root. Outside preserve
all unaffected nodes including ancestors. At retained body nodes
the old table may ignore x and use the requested table on the
other variables. This works also at each replaced occurrence of
x, which supplies the table at the root of that copy. The root
of the entire result is already accounted for. A variable argument
has no strict children. For a compound argument that is used once
and under no new binder, the requested tables at strict children
can be assigned verbatim to the argument at its original scope,
renaming local binders. Unused tables are arbitrary. Composition
gives surjectivity of L. Now lift R(a) for each a.

The single-step condition is sharp for surjectivity when |D| ≥ 2.
If a compound N is used twice, the same strict child in two copies
has identical values when all corresponding assignments agree.
If N is inserted below a new binder, the table at a strict child
of the copy cannot use that binder. Indeed the tables there are
the argument's tables weakened by the additional variables. Neither
restriction holds for arbitrary requested tables. The two failures
are independent. For instance (λx.λy.x) I has a single use yet
the body table of the inserted I cannot depend on y.

## 4. An actual failed lift and its repair

Put I = λx.x and use the pair reading of [§1](return-readers.md#1-the-setting-and-result).
For any closed b fix

    C = λd p.λh.h p (d d b),          H(t) = C C t.

Thus E(H(t)) is literally t and T(H(t)) is literally H(b).
For a first genuinely two-sided example take t = I I and
b = (λx.I) I. Both return to I, but neither t nor b reduces
to the other. The fixed heads C C cannot reach another C C
by any proper head work, since that work exposes a binder, and
reductions of C preserve its number of initial binders. More
precisely a head step on C C removes its application root and
produces a binder which persists. Firing the application to t
or b also produces a permanent binder. Hence neither H(t) nor
H(b) reduces to the other. The comparison at H(I) passes §3.

Next use

    t = (λx.x x) I,      b = I (λz.I z),       W = H(I I).

On the left fire just the duplicating step in t. On the right
contract just the body I z in b. Use D = {0,1} with constant
zero application and binder. On the literal vertex the two body
tables of the two I occurrences in the final argument on the
right are d ↦ d and d ↦ 0. The latter is the retained table of
the former redex I z. On the left they must coincide, regardless
of the vertex. Thus there is **no** outgoing edge at the literal
vertex for this comparison. Closing the search under equality
of the two component terms modulo beta would lose this obstruction.

Even here changing W helps. Append I I → I in that last argument
on both arms. On the left the resulting map is onto. The root
of I inherits the free choice at the root of t, its body inherits
the free choice at the body of the original operand I, and the
surrounding tables stay put. Thus the new graph succeeds. The
actual stream in the example is constant after the first output,
so a failed lift for one comparison was never proof against the
period bound.

## 5. Checks and the outstanding question

Lean 4.33.1 on external SignalTables.lean, SHA-256
`a8d5feb9fade5d6980f605f6b3a05192fac093277502a3a6da7c001978b514e8`,
from formal/ at draft 3909d2a with `lake env lean --stdin`.
PASS. DevLift.plainTerm checks preservation, DevLift.assign checks
the prescribed value for arbitrary arity at plain assignments,
and DevLift.expose checks the actual head contraction. Axiom
reports are subsets of propext and Quot.sound. The stream and
graph results are ordinary arguments, using also the earlier
checks of paired covers.

A general coverage proof still has to produce usable comparisons
or bypass the table test. In particular there is no justification
for insisting on the conditions in §3 for every fixed class.
And a list occurrence specified by origin still requires its own
projection argument. The next test is whether allowing a family
of patterns and passing only selected observations around it
can remove all conflicting copies.

**Follow-up.** [Return machines](return-machines.md) shows that the
sufficient tests here cannot hold universally. A two-sided example
fails periodicity for a single fixed finite observation.
