# Changing recursive calls inside the condition of a selector

24 December 2026. Issue #149. Draft base 4d03c4a. Pure beta on
finite untyped terms. A class has a closed representative. Operations
on classes are given by closed terms unless stated otherwise.

## Question and test

In [Projection tables](projection-tables.md) we can feed the answer
of an arbitrary operator into a conditional, and get two different
labels on any two designated classes. For an infinitude proof by the
[two cuts](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dce106aa6728b43870783176c4d4f3ebb250bf59/notes/pin-interpolation.md#two-cuts-and-their-common-value),
those labels must also survive independent changes of marked
recursive calls. When do they?

First try a single instruction immediately after its argument is
duplicated. Then continue under the two copies separately. In
particular, changing a blank can destroy the **instruction text**
although the answer is still supposed to be the same. Check the
composition equations for this case in temporary Lean. If the
calculation works, look for a converse at the external conditions
and test for a return to the unrestricted count.

## 1. Result

Use any disjoint computably enumerable sets E₀,E₁ of classes,
enumerated by closed representatives. In other words, the test
need only print one representative of each class it accepts.
Use the binary choice with external key from Projection tables,

    B(e,x,y) = P T(e,x,y)
    B(e,x,y) = x for e in E₀,     B(e,x,y) = y for e in E₁,

with x,y from the image M of P. There is a single tag. Include
exactly those two sorts of rules at that tag. In particular B
on unaccepted keys is injective jointly in the three inputs
and avoids the named labels. There is an optional extension
with any finite consistent internal tables of that note. These include majority
and a conditional with the diagonal law.

We can make this implementation simultaneously satisfy the
following conclusions for **every** F, decoder and tag used
in the test below. No syntax of F need be available when
constructing P.

### A test on sets

Use a normal closed Q with Q I reducing to F. Recall the literal
[recursive calls](call-histories.md#2-pieces-and-reversible-proofs)

    J = λd q a v w b.q I,       U(r) = l(r) l(r),
    l(r) = λx.x J Q r (x x).

Fix any closed tag r and put V = U(r), a fixed point of F.
Write Dₙ for the image of the nth power of F on all classes,
starting with D₀ the whole set. Call a set O open for this test
if for every closed H,

    H V in O    implies    H(Dₙ) ⊆ O for some n.                        (1)

These sets form a topology since the Dₙ decrease. Every closed
unary program is continuous for it. Inverse images use composition
of programs. This is a topology on **beta-classes** and does not
identify any two terms. A singleton open for the test will also
be called an isolated point. No computability of O is required.

### The equivalence

The following three conditions are equivalent.

1. E₀,E₁ are both open for the test.
2. **Every** named label aᵢ of the construction is isolated.
3. At least one member of M is isolated.

In fact P preserves isolated points in the first case. With only
the two sorts of linear choice rule displayed above, P is then
an **open map**. More precisely, given H V = P s for any s,
there exist a closed H' and n ≥ 0 such that

    H' V = s,         H(Fⁿ z) = P(H' z)    for every closed z.           (2)

The preimage s may be specified in advance, not just chosen
somewhere in the right fibre. We do not assert (2) as an equation
at free z.

For another version take any collection Y of classes such that
each member has a predecessor in Y under F. It can consist of
periodic classes of arbitrary periods. Write x ↝ y if there is
a closed program taking a tuple of V's to x, and some tuple of
members of Y of the same length to y. Allow length zero. This
is the least reflexive application-compatible relation containing
V ↝ y for y in Y. We need no transitivity. Then the equivalence
also holds with open replaced by **closed under ↝** and isolated
by **has no outgoing edge except to itself**. In the linear
case, when the two sets are closed under ↝,

    {t | P s ↝ t} = {P w | s ↝ w}                                         (3)

for **each** s. On the other hand, if some edge goes from one
set of keys to the other, we have x ↝ y for **all** x,y in M.
In particular that happens when the two keys are the two
singleton classes V and a different periodic solution.

### Why these tests enter the count

If S(F) is finite, one cannot have disjoint open sets distinguishing
even two periodic inputs by a closed observation. Indeed the
tagged family is then constant by the
[finite range theorem](../../research/approaches/A006.md).
For two distinct normal tags use
[the two independent cuts](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dce106aa6728b43870783176c4d4f3ebb250bf59/notes/replication-rate.md#1-calls-and-two-ways-to-use-the-input)
to obtain B' with

    B'(x,V) = Fᵖ x = B'(V,x)

at free x. All tags, including the chosen r, have the same value.
If H(u),H(v) are in the two sets, take periodic predecessors
s,t with Fᵖ s = u, Fᵖ t = v. Applying (1) to H(B'(s,z))
at z = V puts H(B'(s,t)) in the first set since t belongs to
every Dₙ. Repeating on the other axis puts it in the second.
The same proof uses just ↝ with Y the periodic points.

In particular, choosing a table which recognizes two different
periodic inputs does give a closed observation with different
answers. If the count is finite it also destroys isolation
**everywhere on the resulting retract**. Picking a different
label as target, or using the same operations on arbitrary data
previously projected into M, cannot repair that step.

## 2. Necessity

Suppose E₀ is not open, witnessed by G with G V in E₀. Given
any m in M choose n in M different from m so that

    B(e,m,n) ≠ m     for every e outside E₀.

Indeed at E₁ the answer is n. Over the remaining keys there is
at most **one pair** e,n that could give m by the exact unmatched
tuple result. Infinitely many n are available. Thus the closed
observation B(G z,m,n) at V gives m but fails to be constantly
m on any Dⱼ. For nonclosure along an edge apply B to its ends
instead. Interchange the slots for E₁. If a single edge crosses
the two sets, plug arbitrary constant data into B, putting the
desired source in the selected slot on the first side.

## 3. Changing a letter under an arbitrary prefix

For sufficiency we use the letters of
[Projection tables §2](projection-tables.md#2-making-the-retraction).
Composition is used just in this section. Require every instruction
to recur unboundedly often, including Q₀ = C₀. Thus at later
indices Qⱼ may be the very program C₀. As before

    Cᵢ = Lᵢ Rᵢ,        Lᵢ = Cᵢ₊₁ Qᵢ Lᵢ,       Rᵢ = Rᵢ Cᵢ₊₁.

The key fact, without an ordering restriction on i,j,k, is

    Rₖ Qⱼ Lᵢ = Rₖ Lᵢ.                                                     (4)

Choose m ≥ k,i with Qₘ = Qⱼ. Iterating the right equation gives
Rₖ Cₘ₊₁ = Rₖ, by inserting Cₖ₊₁ and expanding its last R letter,
and so on. The left equation similarly gives Cₘ₊₁ Qₘ Lᵢ = Lᵢ.
Together these prove (4). In particular a change from one
instruction to **any** other instruction in Qᵢ Lᵢ is invisible
under every Rₖ. This works even for an instruction far earlier
in the enumeration than the first authorizing trial.

Here is the issue with duplication. Call alternative inputs
strongly equal if all are equal to the initial input. Call
them weakly equal if all agree with it after each Rₖ separately.
Perform any finite expansion of applied letters, unrolling C,L,R
by the three equations above. Upon unrolling Lᵢ, deliver Qᵢ
immediately. It gives C₀, the double Z, or Z on the indicated tuple
with a copy of Z applied to the operand in each answer field.
A delivered tuple can contain further letters in its named labels.
Permit further expansions inside each copy independently.
Allow changes of filled blanks and changes of an external key
**within the same accepted set**. No change of the specified
internal pins is allowed, but continue expanding the letters
inside them too. Treat a whole external key or blank as one
field, without tracking its interior program letters separately.

* Cᵢ and Rᵢ return strongly equal results from weakly equal
  inputs.
* Lᵢ returns strongly equal results from strongly equal inputs.

This holds when different copies of the input are given different
allowed alternatives. Induct on the expansion tree. An unexpanded
letter works by definition and Cᵢ = Lᵢ Rᵢ. In an expanded C use
first R and then L. In an expanded R use C on the inside, then R.
In an expanded L all copies of the recursive Lᵢ give the same
class by induction. So do the new named labels, which use C
on fixed inputs. Hence the resulting instruction on the common
argument is some Qⱼ applied to that argument. This includes
a delivered C₀ with any further expansions. By (4) the possible
results are weakly equal to the prescribed Qᵢ Lᵢ result. The
outer Cᵢ₊₁ now gives strong equality. This last application of
induction allows different choices of the **whole instruction**
in different copies. Comparing only the final products D Qᵢ D
would not have justified it.

## 4. A cofinal spelling

Here are implementation details to make sure that a marked call
cannot cross two of the fields just used. The result uses one
particular spelling, not all implementations of projections.
Take the fixed finite signature above, optionally including
the internal examples of §1 of Projection tables. We can
also include a uniform conditional on any two different
numbered labels by placing their two numerals in additional
header fields. The following proof needs only bounded arities
and finitely many row **shapes**, with the positions of X,
numbers and blanks known in each shape. Numeric pin values may
vary without bound. Keep other header terms closed normal.

Install the literal recursion W in
[Links §2](composition-links.md#2-a-programmable-equation-for-unary-compositions).
At free counter i the selector, the external key expression,
the pin numerals and each blank filling can all be made normal
expressions in i. As in
[Normal generators](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dce106aa6728b43870783176c4d4f3ebb250bf59/notes/finite-without-return.md#2-normal-generators),
prefix applications in the computing expressions recursively
by i I I. At a Church numeral this restores the application.
In the selector use an additional i I I at the front to make
its head neutral even before it is given the branches. Use
a finite choice of **literal** branch abstractions, including
the tuple fields, with Z = Ω spelled as usual. The required
C₀ uses the formal recursion variable d in d d o c. Thus in
W itself only occurrences of Ω need be redexes. Repetitions
use the usual enumeration of all pairs of trial numbers and
a spare natural. Repetition only requires equality of the
instruction on all inputs by beta, not identity of code.

Use expressions with fully supplied letters on normalized
numeral indices. Allow arbitrary reductions in the original
final argument s, the external keys and the blanks. All tuples
are delivered and all numerical data normalized, including
numbers inside labelled fields. At each wave expand each
existing applied letter once as in §3, developing each existing
unrestricted argument by one full parallel development too.
Inside a newly delivered instruction stop after the stated
expansion and numerical normalizations. In particular an
instruction for C₀ may be left as that letter on its input.

Each wave extends full development. Outside the unrestricted
arguments, the old redexes are the W W supplies at the letters
and Ω's which stutter. Contract supplies from inside out then
finish each to its stated expansion, normalizing new numbers.
This gives the wave, taking a developed operand to each of
its new copies. The iteration is cofinal by the parallel
triangle and monotonicity of full development, as in
[Projection tables' list precedent](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dce106aa6728b43870783176c4d4f3ebb250bf59/notes/finite-without-return.md#cofinal-finite-forests).
In a completed wave all occurrences of the marked two-half
redex U, even with independently reduced tags on its two sides,
are inside unrestricted arguments. W has more than one initial
binder and the half of Ω has a different normal body. There
are no other exterior redex operators to consider.

## 5. Reading changes

First use (1) and write H V = P s. Join the literal H(U(r))
to the displayed spelling of P s and continue to a completed
wave of §4. Mark the supplied call in H(U(r)) only. As in
[Changing arguments §2](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dce106aa6728b43870783176c4d4f3ebb250bf59/notes/changing-arguments.md#2-a-whole-recursive-call-with-normal-halves),
track the right recursive successor at a marked opening,
increasing its generation by one, and follow ordinary copying
and erasure elsewhere. At generation g interpret a surviving
call by F^(p−g) z for a fresh z, where p is at least the maximum
generation. The result is H(Fᵖ z) by beta, since the nonrecursive
part produced by an opening acts as F. Restoring V gives the
previous class of each marked subterm.

For each unrestricted argument in the wave this gives a closed
program K with K V the original argument class. Indeed the marks
are wholly inside the argument, which is itself closed. Applying
a further common power Fᵏ to z keeps **every** changed external
key in its own set, for all closed fillings, by (1) and the
finite number of fields. No test on the changed blanks is
required. If s is isolated also keep every changed copy of s
equal to s by increasing k. Section 3 now gives H(F^(p+k) z) = P s
on all closed z. For a numbered label the terminal s(i) is
isolated directly by the same marking argument, since with a
normal numeral it contains no such redex, even after reduction.
This proves the implication to every named label.

If each rule uses X exactly once there is exactly **one** copy of
the original terminal s in a completed wave, tracked from that
occurrence, regardless of other syntax coinciding with it. This
uses the linear letters, the actual expansion of each instruction,
and the fixed inputs in any numbered label. Apply §3 with that
one changed value K(Fᵏ z) as the common terminal. This gives
(2) with H' z = K(Fᵏ z). If s belongs to an open O, apply (1)
to H' and increase the power once more. This proves P(O) open
and hence the open map assertion.

For ↝ mark the supplied calls in the witnessing program on the
tuple. For each desired target choose a sequence starting there,
passing to a predecessor in Y at each increase of generation.
Only finitely many steps are needed. Read each occurrence by
the appropriate entry. Every changed external key is reached by
↝ from its original value, so the hypotheses of §3 hold again.
For an isolated s every copy is unchanged in the sense required
there. In the linear case the single modified copy witnesses the
right side of (3). The reverse inclusion is compatibility with P.
For a fixed finite collection of periodic targets one may use
one common multiple of the periods in place of p and read back
the changes by the indicated powers. In particular (2) on all
fixed arguments has **one** lift H' fixing the chosen preimage
at V, without a separate program for each fixed argument.

## 6. An exact boundary for the open map

Call an internal row **covered** if there is a row of the same
operation with just one X, at one of its X positions, and with
all prescribed numbers among its own prescriptions (same positions
and numbers). Count a linear row as covering itself. Here we may
use arbitrary finite consistent internal tables with the usual
independent blanks, at tags separate from the two external rules.

Unless some Dₙ is the singleton {V}, the following are equivalent.

* Both external sets are open and every internal row is covered.
* The lifting conclusion (2) holds at **every** preimage.
* P is open.

In the excluded case every subset is open, by (1). For ↝ when
Y contains a class different from V, the first condition with
closure in place of openness is equivalent to (3) at every s.
With no such class the relation is equality.

**Sufficiency.** The covering row need not be the instruction
printed at the current position. In each delivered internal tuple
retain the one X slot of a chosen covering row. Regard every
other field except its required pins as a blank. This works even
after all those fields have been changed independently. They are
still closed terms and hence can occur as the blank fillings
of an instruction for that covering row. The same reasoning
applies to the original unmodified fields. Thus each delivery
still gives some Qⱼ on the retained input, which is all (4)
needs. In the proof of §3 one can ignore the subtrees in those
additional blanks. There is just one retained occurrence of the
original terminal, including after any further expansions.
The linear proof in §5 applies. As before (2) implies openness.

**Necessity.** The original terminals s(i) are isolated, so by
§1 either the open map assertion or (3) in its respective test
already requires the corresponding property of each set of keys.
Here is what goes wrong at an uncovered internal row.

For W the set of all closed classes use the open set

    O = {s(u) | u in W},             P(O) = {A(u) | u in W}.

Indeed in a comparison with Z (λr.u), all the surviving marks
lie in the reduct of u. Replacing them by the powers from §5
leaves this shape with closed body independent of r. This also
proves closure of O under ↝.

Suppose the uncovered row has k ≥ 2 X's. Give the blanks different
values A(v) outside the named labels. Fill the prescribed numbers
with their labels. At the jth X position put

    A(uⱼ(z)),       uⱼ(z) = Z (λh.h V … V z V … V),

with k entries, z at position j. Choose blank parameters v so
that they cannot equal any uⱼ(z), for example v = Z (Z i) with
different numeral i. These v and all uⱼ(z) have no binder reduct,
so none gives a numbered label. At z = V the operation returns
A(u₁(V)), in P(O).

At any z different from V all k displayed values are distinct,
by injectivity and the rigid tuple. Now **no row matches**.
Its required numbers could only be among the original numbers.
Repeated X's could only be on equal original numbered positions.
Those would already have prescribed a numbered answer at V,
contradicting consistency. A single X outside the original
support likewise contradicts the answer at V. A single X on that
support would be a covering row. By the unmatched case the output
is outside P(O). The entire test as a function of z is one closed
program. Each Dₙ contains a z different from V, so P(O) is not
open. For the edge test take such a z in Y. This gives an edge
out of P(O), contradicting (3) since O is closed under ↝.

For example, even with no accepted external keys the majority
table makes P fail both lifting tests whenever the stated
nontriviality conditions hold. Each individual named label is
nevertheless isolated. The failure occurs on the image of the
whole family, which includes nonisolated points.

## 7. Check and boundary

Lean 4.33.1 on 4d03c4a from formal/, external LetterChanges.lean,
SHA-256 2c316e5193c503770b5ba570cb20a6931543847a204685a4cb5a4d411f662362,
`lake env lean --stdin < "$file"`, PASS. LetterChanges.ignore
checks (4). LetterChanges.one checks the simultaneous strong and
weak induction for equal-depth waves, allowing independent
copies via sets of possible outcomes. It assumes the diagonal
condition on delivered instructions and the letter equations.
Both report propext and Quot.sound. The implementation and
application to arbitrary reductions are ordinary arguments.

The external feedback question thus has a precise obstruction
for this method of isolating outputs. A test at V that separates
V from another periodic point makes a retraction with **no**
isolated members, even though its choices on the two keys are
exact. Is there a way to control the nonisolated outputs using
several different recursive tests at once? The
[unrestricted count](../../research/problem.md) is open.
