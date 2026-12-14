# One additional equation for a list of labels

14 December 2026 · [issue 121](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/121) · base `e1e1c6e0375402dc161f81149f4854e544c414ae`

## Route before implementation

Work on [C016](../research/claims/C016.md) for n = 1 in the
[original calculus](../research/problem.md). Start with an arbitrary
exact classifier and its first return on data. Test the
[two-label intersection](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/93ccb32c5cc929f0588e6a10b08834097d44d3e5/notes/theory-return.md#2-a-test-without-slot-encodings)
without assuming a list implementation, an algorithm choosing compatible
answers, or a second return. Compare the two distinguished labels with
four labels closed under reversal.

Try to prescribe arbitrary computably enumerable identifications of
answers with **one** added equation, while keeping raw arguments apart.
Use a stream of equations that can stop at the first unsupported proof.
Check whether a finite stop can be realized in β, including both
orientations, odd loops, old edges and proof searches with no answer.
Test the distinction between a failure in an extension and a failure
in β. Seek a contradiction for all classifiers or a closed realization.
Check the old positive and negative controls and all-input counts.
Separate ordinary proof, Lean statements with their assumptions and
bounded evidence. Bounded failures are UNKNOWN. Keep
[Q001](../research/questions/Q001.md) separate.

## 1. Result

**C016 at n = 1 is still open.** Here is a consequence for every
exact classifier with a first map. It does not use a list implementation
of the classifier. The proof is ordinary mathematics, with the
[Lean boundary in §8](#8-verification).

Take a sequence of inputs outside the data. At each input retain
**all** pairs that can pass the separate equations for the two
distinguished labels. No consistency between choices is required.
If the scalar test holds everywhere, these lists are nonempty.
Any computably enumerable equivalence on the indices can then be
realized on the chosen labels by adding **one equation** to β.
The same equation works for every choice from the lists. No raw
pair enters either exceptional block, and no two different chosen
pairs become equivalent under the raw formula for the kernel.
The argument with four test values also controls reversal.

The equation can be chosen even when some lists are empty. It has
exactly the prescribed effect on the inputs and on the values of the
first map there. Even if both maps only work on the data, the equation
can give the proposed function infinitely many fixed classes.
Thus this effect in an extension cannot distinguish a solution from
known failures in β.

This extends the [many-equation test](raw-change.md#6-exactly-which-identifications-are-forced-by-chosen-equations)
in three respects. We can use a single equation for a computably
enumerable pattern, work before choosing an answer and test the
first label alone. The new equation can be strictly stronger than
all the requested identifications together. There is no elimination
of the equation from a β-proof.

## 2. Inputs and separate proofs

Use finite closed untyped terms, with bound renaming, capture-free
substitution and β-conversion (=). Neither η nor the ω-rule is used.
All term quantifiers include unsolvables. Put

    eⱼ = λx.x(x(…x)) with j+1 copies of x,     I = e₀,     δ = e₁,
    K = λa b.a,     K′ = λa b.b,     ⟨a,b⟩ = λs.s a b,
    p = (u,v),      p* = (v,u),      c(p) = C ⟨u,v⟩,
    W = λu a b z.z (u u b a),       T(a,b) = W W a b,      L = λx z.z x,
    Z(p) = T(c(p),c(p*)),           D = {Z(p) | p closed}.

By [C016](../research/claims/C016.md), T reflects both coordinates
and L interchanges them. The kernel E identifies all diagonals,
identifies (I,δ) with (δ,I) and otherwise compares coordinates by β.
Fix **any** closed C,M with

    c(p) = c(q) ⇔ p E q,           M Z(p) = c(p) for every p.       (1)

Use the following four pairs. Write Hᵤᵥ for their labels and Dᵤᵥ
for their data. H and D in subscripts refer to these finite tables.

| uv | Pair | Label | Datum |
| --- | --- | --- | --- |
| 00 | (I,I) | α | A |
| 11 | (I,δ) | β₁ | B |
| 10 | (I,e₂) | H₁₀ | D₁₀ |
| 01 | (e₂,I) | H₀₁ | D₀₁ |

The labels are pairwise different, as are the data. L Dᵤᵥ = Dᵥᵤ.
A and B are exactly the L-fixed data. In particular A = T(α,α)
and B = T(β₁,β₁).

Write Θ(X,Y) for the least equivalence on closed terms containing
β and X = Y, closed under application in both arguments.
Use ≡ for its comparisons, specifying the equation or the relation.
We call such a one-equation extension principal. It has finite proof
trees by [Ground.Gen](../formal/FrontierResearch/RawChange/Ground.lean).
For any such relation r write Eᵣ for E with every coordinate comparison,
including tests against I and δ, made in r.

Use **two** tests (00,11) or **four** (all rows). A hit at X is a
single closed pair p with separate proofs

    c(p) ≡ Hᵤᵥ  in Θ(X,Dᵤᵥ) for every tested uv.                    (2)

In β, X = Dᵤᵥ now implies Z(p) = Dᵤᵥ. Indeed that theory is β,
and E respects reversal. We do **not** infer the reversed label
equation in Θ from the first equation in Θ. The distinction is
needed in the stopping argument below.

For two tests this is exactly Hit of
[#119 §2](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/93ccb32c5cc929f0588e6a10b08834097d44d3e5/notes/theory-return.md#2-a-test-without-slot-encodings).
Having hits at every X is equivalent under (1) to the following
scalar condition.

    For each x some p has c(p) ≡ α in Θ(x,α)
                       and c(p) ≡ β₁ in Θ(x,β₁).                (S)

From (S) use x = M X. For the reverse implication take X = T(x,x).
These implications use inclusion of the generated theories.
With either number of tests it suffices to have hits on all slot
terms T(a,b). Given X, put N X = M (L X) and X′ = T(M X,N X).
Each equation X = Dᵤᵥ implies X′ ≡ Dᵤᵥ, so a hit at X′ works at X.

Use a root z and normal Church numerals νᵢ to form

    Xᵢ = T(z νᵢ K, z νᵢ K′),          i = 0,1,…

Choosing z to be a function returning specified Church pairs on a
finite table sets those Xᵢ to arbitrary slot terms in β. Off the
table return ⟨I,I⟩. Fix the single sequence of zeros from
[A083 §3](zero-return.md#3-one-sequence-chosen-before-the-maps)
before C,M. On every sufficiently late root z in that sequence the
following hold, with a cutoff depending on C,M.

* All Xᵢ are outside D. They and their reversals are distinct.
* If some X lacks a hit, then **every** Xᵢ lacks a hit for that
  number of tests. If all X admit hits, every Xᵢ admits one.

For the first assertion the positive test “some Xᵢ belongs to D”
misses the constant table returning ⟨α,β₁⟩ by
[the mixed test](../formal/FrontierResearch/RawChange/Single.lean).
Because z has no abstraction reduct, the trailing numeral and
selector persist in a comparison. Distinctness follows by slot
recovery. For the second, “some Xᵢ admits a hit” misses the
constant table giving a missing slot term. Both tests are computably
enumerable (c.e.) and β-invariant on roots. Search for closed syntax
and finite proofs. A083 applies to the **single** existential test
over all i. There is no separate cutoff per i.

Consequently the nonempty case below is equivalent, on these late
roots, to the all-input test. A closed U with the first data law
and a label at every input would supply hits even for four tests,
by applying U to the respective equations. Both return laws are
stronger requirements than the premise used in this implication.

## 3. Exactly what one equation can prescribe

A position d is (i,b), where b is a bit. Its reverse d* is (i,1−b).
Write Xᵢ at (i,0) and L Xᵢ at (i,1). At each (i,0) also put all
the following terms, allowing β-equivalent presentations.

1. Each T(a,b) with T(a,b) ≡ Dᵤᵥ in Θ(Xᵢ,Dᵤᵥ) for every test.
   This includes Xᵢ.
2. Each Z(p) for a hit p at Xᵢ.

Put their L-images at (i,1). Call all the terms placed at d its
names. There are also four constant addresses, one for each Dᵤᵥ,
with just that datum up to β as its names. The four constants remain
available in the two-test case. Every name has a slot presentation.
The names are uniformly c.e. given z,C. Every admitted pair of a
name and address has a finite certificate. Names may contain z
or the equation below.

Assign bits f(d) to positions. The value of d is the two-bit word
(f(d),f(d*)). The value of a constant address is its own word.
In the two-test case require f(d) = f(d*). In the four-test case
there is no such restriction. Additionally allow any c.e. list Γ
of finite Boolean constraints on the bits. Each constraint uses
only a finite list of positions and a truth table on that list.
Assume at least one assignment satisfies all the restrictions.
It need not be computable. Write a ≈ b for equality of the two
addresses' values on **every** permitted assignment.

**Theorem.** For all sufficiently late roots z, simultaneously
for every such Γ, there are effectively obtained closed terms P,Q
such that r = Θ(P,Q) satisfies

    Y r Y′     ⇔     a ≈ b     ⇔     M Y r M Y′                     (3)

whenever Y is a name at a and Y′ at b. The two comparisons in (3)
are separate. Nothing is claimed about a comparison Y r M Y′.
All four constants and their labels remain distinct within their
respective lists. In particular this extension is consistent.

Choose **any** hit pᵢ at each index, when available. Write pᵢ₀ = pᵢ,
pᵢ₁ = pᵢ*. On these positions the same r satisfies

    Z(p_d) r Z(p_e)    ⇔    d ≈ e    ⇔    c(p_d) r c(p_e),
    p_d Eᵣ p_e         ⇔    d = e.                                  (4)

No chosen raw pair is diagonal or special even using r in these
tests. Here “special” means (I,δ) or (δ,I) up to the indicated
coordinate comparisons. In the second line a single choice per index is held fixed.
We do not assert raw equality or inequality between different hits
at one index. The equation is constructed **before** any choices.
Equation (3) still holds if no hits exist.

In particular let S be any c.e. equivalence of positions preserved
by simultaneous reversal. With two tests require also d S d*
for every d. Impose f(d) = f(e) for each d S e. Now ≈ on positions
is exactly S. One direction uses reversal. For the other use the
characteristic function of the S-class of d to separate d from an
unrelated e. So two tests suffice for any c.e. equivalence on indices.
Four tests allow even a component containing both orientations at
one index alongside a component with two distinct orientations.
These choices do not require deciding inequivalence.

The first line of (4) follows from (3) and (1), including at reversed
positions. We prove the second first, using a larger relation that
does not depend on Γ.

## 4. Protecting the raw pairs

Use [PairedReturn.Marks.Match](../formal/FrontierResearch/PairedReturn/Marks.lean).
It compares syntax structurally and can relate two complete slot
shapes where one side has both cells I. Open cells are allowed.
Let J be the least closed applicative congruence over β identifying
x,y whenever both match a common term. This is a c.e. relation.
A generator may occur through a match under a binder. For example,
for arbitrary open cells with just n free it includes

    λn.T(a(n),b(n))  J  λn.T(c(n),d(n)).

Use λn.T(I,I) in the middle. A normal observation k x = eⱼ is
invariant under J. For a match apply
[the reduction comparison](../formal/FrontierResearch/PairedReturn/Read.lean)
in the context k and then in the other direction for the second
match. Equality of all the observation results is a congruence by
[composition of contexts](../formal/FrontierResearch/RawChange/Ground.lean).
Taking k = I gives x J eⱼ only if x = eⱼ in β. In particular the
special pair cannot be diagonal in J.

For late roots the following tests cannot succeed. They search
through **all** hit certificates using either number of tests.

* A hit is diagonal in J. Set that Xᵢ to B. The hit must be special
  in β, contradicting the observation of I and δ.
* A hit is special in J. Set Xᵢ to A. The hit must be diagonal in β.
* Hits at different indices are related by E with comparisons in J,
  allowing one reversal. Set one input to B and
  the other to A. A β-special pair and a β-diagonal pair cannot be
  related by any of the three clauses of E with comparisons in J.

For precision, “set” in these arguments uses the following method.
To prove a positive test misses a root, make a closed z wait for a
certificate about its own syntax. On success return the finite table
just prescribed. This uses [closed β totalization and program
self-reference](../sources/README.md#simultaneous-labels-and-retraction)
as in [A074 §4](raw-change.md#4-one-sequence-for-every-proposed-return).
The program can form its own waiting syntax before seeing any answer.
Its output forces the table equations in β. Every certificate remains
valid, even if its terms include that same syntax. Each proposed first
success is therefore impossible. For a syntax-sensitive procedure,
allow the certificate to report success at any z′ with a supplied
β-proof z = z′. The same table works there, and the enlarged test
is β-invariant. Apply A083 to get absence on the final tail. A
finite list of such tests uses the maximum of its cutoffs.

The three exclusions give exactly the second line of (4) for any
r contained in J. At one index, comparing to the reverse requires
a diagonal or special pair. Across indices use symmetry of Eᵣ
and simultaneous reversal. The exclusions also apply in β, so the
chosen labels already give disjoint proper two-cycles of data there.
They make no claim of normalizability of a raw coordinate.

## 5. Building and checking the two streams

Here is the proof of (3). It is important that the test for an
unwanted equality can actually **stop both streams**. Merely finding
equal entries at all numerical indices would not prove equality of
the streams.

### Finite constraints

Run a program enumerating Γ for n steps. Keep the resulting finite
constraints Γₙ, ignoring malformed outputs. Always include the
two-test restriction when applicable. Deciding if two values must
agree uses only the indices mentioned by the constraints and the two
addresses. Include their reversals. All unmentioned bits can be set
to zero in a finite satisfiability test.

If a ≈ b, some Γₙ already forces agreement. Otherwise take successively
larger finite assignments witnessing disagreement, each long enough
to include the two addresses, the first n indices and the support
of Γₙ. Pass to an infinite subsequence constant on the first index,
then the next, and so on. The diagonal assignment satisfies every
constraint and witnesses disagreement. This proves the assertion
without requiring an effective subsequence.

### One step at an address

Fix z, the choice of tests and a program for Γ. At each numerical
stage n perform bounded calculations only. Two streams have the same
rule for stopping. At a continuing stage their cells are vₙ and wₙ.
Choose one possible request from an effective schedule repeating
every finite request at arbitrarily large n. A request specifies
two literal slot terms T(a,b), T(c,d), their addresses and finite
proofs of their being names there. Use those two terms if the
certificates check and Γₙ forces equality of their values. Otherwise
use the same constant D₀₀ on both sides. Thus every issued pair
is justified at that stage and every required pair will be issued
if the streams continue forever. Searching only literal slot terms
suffices because every name has such a β-presentation.

At stage n test also for a **violation**. Check finite certificates
of size at most n, with a fixed effective order to break ties.
A certificate contains two names Y,Y′ with their addresses a,b,
and one of the following proofs using the proposed whole stream
equation P = Q.

    Y ≡ Y′                   or                   M Y ≡ M Y′.

Require a finite assignment satisfying Γₙ and giving different
values at a,b. Compute it by truth table, including both orientations
of all involved indices. This last test is repeated against the
current constraints at every stage. It does not rely on permanent
failure of a later search. A violation **stops before** issuing
the cell for stage n. Both tails at that stage are I.

### Closed syntax and self-reference

For clarity use the following implementation. Compute the two
payload codes for n by the continuing-stage request calculation.
The two closed producers have the shapes

    F = λn.T(a(n),b(n)),          G = λn.T(c(n),d(n)).

The cells decode the corresponding syntax at that address.
For example a finite numerical calculation on Church numerals
can return the tree code of the bracket translation, then the
[forward decoder](../formal/FrontierResearch/Generator.lean)
supplies the closed term up to β. Arbitrarily large finite
computations can equivalently use an unbounded simulation by
a fixed point, stopping at the first halting configuration. All
the address programs here are total. No reduction of the decoded
term to a value is needed.

Use one closed context H taking a producer f. Starting at zero, a
fixed point on n returns I on a stop and otherwise the Church pair
of f νₙ and the recursive call at n+1. Take P = H F and Q = H G.
For each proposed numerical program index the syntax of H,F,G
can be compiled before evaluating that program, by putting its
index in a simulator. The numerical program with this proposed
index as parameter supplies the payload codes and stop decision,
on separate requests. The decision checks ordinary finite proof
trees with **that compiled syntax** for P and Q. It does not ask
whether the streams have already stopped and does not run the
numerical program recursively to check a proof. A β-proof
specifies finite steps. Use [Kleene's recursion theorem with
parameters](../sources/README.md#simultaneous-labels-and-retraction)
on this total compiler. The chosen program therefore performs
the stated calculations for the actual syntax, uniformly in the
root syntax, test choice and constraint program. This also gives
the finite assignment to use when the stop test succeeds.

The two producers are J-related by §4. Since H is literally common,
r = Θ(P,Q) is contained in J, including for non-numerical uses of
the equation. We did not abstract an infinite family of equations
valid just at Church numerals.

### Why a stop is impossible at late roots

Run one positive test over all program indices for Γ and both test
choices. Look for any stage n at which the stop test first succeeds
for that program and choice. All earlier decisions can be checked
by finite computation. Use the syntax-invariant version of §4
with a witness root z′ = z. There is no premise that the whole
program describes consistent constraints.

At a proposed success take the assignment found at n. Include
in the finite table also every index in the earlier n requests
and the two addresses in the offending comparison, extending by
zero bits at fresh indices when needed. All earlier constraints
occur in Γₙ. Set each input in this table to its assigned Dᵤᵥ.
Use the two *label* cells of that datum as the pair returned by z.
This implements the table simultaneously.

Every listed name now converts in β to its assigned datum. For
the first clause this follows by discharging the relevant input
equation. For the second use (1) after discharging it as in §2.
For a reversal apply L. No substitution into arbitrary proof terms
is presumed. The table itself holds in β. Thus the two cells at
each stage before n are β-equal, and the tails at n both equal I.
Backwards induction on the finite prefix gives P = Q in β, also
when n = 0. The offending proof is now a β-proof. Different values
would give different data in its first form and different labels
by (1) in its second. Both are impossible.

This proves that one positive test misses a root. By A083 its
failure holds eventually for every program at once. In particular
there is no dependence of the cutoff on Γ.

### Reading the result

The streams continue at all stages on these roots. From their one
equation take n second projections and one first projection.
It follows that vₙ r wₙ. Consequently a ≈ b gives Y r Y′ by coverage,
and then M Y r M Y′ by congruence. If a permitted assignment
separates the two addresses, its restriction supplies the finite
counterassignment at every sufficiently large stage. A proof of
either equality would have caused a stop. This proves both
converses and finishes (3).

## 6. Why simply adjoining the requested pairs is different

Take Γ to require just f(i,0) = f(i,1) at each i, with no
identifications across indices. This is the relation called
`forget` in [Patterns](../formal/FrontierResearch/RawChange/Patterns.lean).
Use either test choice. Let G be the least theory adjoining all
Y = Y′ for names whose addresses agree on every such f. Then

    G is strictly contained in Θ(P,Q).

Inclusion follows from (3). Here is a stronger finite obstruction.
For each n take **all** comparisons of names at indices below n
and constants whose values agree on the all-zero assignment.
Let Gₙ be the theory they generate. At late roots Gₙ cannot prove
L Xₙ = Xₙ, for any n. Otherwise implement the finite table with
A at every index below n and D₁₀ at n. Every generating equality
then holds in β, whereas D₀₁ differs from D₁₀. Use §4 with a
single positive search over n and finite proofs. This works even
for names whose syntax refers to indices much larger than n.

Every equality in G uses finitely many requests and so holds
in some Gₙ. If P = Q held in G, that Gₙ would contain Θ(P,Q),
which gives L Xₙ = Xₙ by (3). The same argument rules out **any**
finite set of equations from G giving all these reversals.
In particular the one equation in §5 did not turn the specified
infinite presentation into an equivalent finite one.

## 7. Controls and counts

Write R X = T(U X,V X) and F X = L (R X). The two full laws are
the first data law for U and, for each closed X, the existence
of one p with U X = c(p) and V X = c(p*).

* **Assume just the two data equations** U Z(p) = c(p),
  V Z(p) = c(p*). Then F interchanges Z(p) and Z(p*) and has
  exactly A,B fixed on D. Each R Xᵢ is a name at (i,0) by the
  direct clause. Apply U,V to the test equations. Hence by (3)

      F Xᵢ ≡ Xⱼ in r   ⇔   (i,1) ≈ (j,0).

  This holds for every such U,V with the same P,Q. With the
  constraints in §6 there are countably infinitely many fixed
  classes in r. The Xᵢ are different there and closed syntax is
  countable. With four tests and no constraints, all of these
  inputs instead belong to disjoint proper cycles in r. Indeed
  R Xᵢ r Xᵢ and L Xᵢ is a name at (i,1). Also
  T(V (L Xᵢ),U (L Xᵢ)) is a direct name at (i,0), using the
  swapped tests. Its reversal converts to R (L Xᵢ).
  Therefore F (L Xᵢ) r Xᵢ.
* **Assume the full laws.** Equality of the first labels of a
  returned pair and p forces E, hence the missing data equation
  for V. R retracts onto D. In β, F³ X = F X for all closed X,
  and any fixed point belongs to D since every F-value does.
  Thus there are exactly **two** fixed β-classes, A and B. This
  argument applies also to inputs with no abstraction reduct.
  None of the Xᵢ is a β-solution. No application of the count
  in the extension is used in this conclusion.
* **Witness controls.** On a datum Z(p), (1) supplies p as a hit.
  A constant first map cannot obey both data equations at A,B.
  The constant-classifier example of
  [Projection](../formal/FrontierResearch/Projection.lean)
  satisfies the laws without (1), and gives a single fixed class.
  Both [A076 constructions](suffix-return.md) satisfy (1) and the
  two data equations. Their displayed functions have two fixed
  classes on D and countably infinitely many outside in β.
  [The separate proof tests](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/93ccb32c5cc929f0588e6a10b08834097d44d3e5/notes/theory-return.md)
  exclude two-test hits at a mixed input for the first construction
  and at T(I,I) for the second. By §2 neither has *any* hits on
  the late inputs here. Both still have the principal equations
  of (3), including the infinitely many solutions in the extension.
  The existence of these equations for the inputs does not suffice
  to produce a hit.

### Bounded check of the bit argument

As a separate control I enumerated every partition on 2m positions
for m from one to four. For each reversal-invariant partition I
compared its equality matrix with the actual table of ordered
bit values over every assignment constant on its blocks.
Two tests cannot keep the two orientations of a single index
apart. Four suffice even for the discrete partition. The columns
are m, all partitions, reversal-invariant partitions and those
also identifying every position with its reverse.

    1     2     2    1
    2    15     7    2
    3   203    31    5
    4  4140   164   15

Exact check with Python 3.12.5, no randomness. This checks the
finite bit calculation only. No bounded failure can exclude a
λ-term. Such a result would be UNKNOWN.

```python
from itertools import product

def partitions(n, p=()):
    if len(p) == n:
        yield p
        return
    for j in range(2 + max(p, default=-1)):
        yield from partitions(n, p+(j,))

for m in range(1, 5):
    points = range(2*m)
    edges = list(product(points, repeat=2))
    total = signed = binary = 0
    for p in partitions(2*m):
        total += 1
        if any((p[i] == p[j]) != (p[i^1] == p[j^1]) for i,j in edges):
            continue
        signed += 1
        binary += all(p[i] == p[i^1] for i in points)
        rows = list(product((0,1), repeat=1+max(p)))
        words = [tuple((r[p[i]], r[p[i^1]]) for r in rows) for i in points]
        assert all((words[i] == words[j]) == (p[i] == p[j]) for i,j in edges)
        assert all(len(set(word)) > 1 for word in words)
    print(m, total, signed, binary)
```

## 8. Verification

Scoped [Lean sources at fde564c](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/fde564c1ace1b4bd5e097180d6d40e7dbd63ebaf)
passed a fresh one-worker build and individual kernel replay on
Lean 4.33.1. The theorem statements and axiom reports cover 58
theorems. Nine use no axioms, ten use only `propext`, 26 use
`propext` and `Quot.sound`, and 13 also use `Classical.choice`.

* [Stream](../formal/FrontierResearch/ScalarReturn/Stream.lean)
  checks the open-cell comparison, the observation of eⱼ, the
  common context, projection and the finite backwards argument.
* [Names](../formal/FrontierResearch/ScalarReturn/Names.lean)
  checks the two kinds of certificate, the orientation and both
  observations after a finite assignment holds in β.
* [Stop](../formal/FrontierResearch/ScalarReturn/Stop.lean)
  excludes a violation given the actual finite assignment and
  stream prefix. It obtains (3) from coverage and safety, and
  checks the equivalence-class instance.
* [Raw](../formal/FrontierResearch/ScalarReturn/Raw.lean)
  excludes the three positive events under their prescribed
  substitutions and proves separation from the resulting guard.
* [Trace](../formal/FrontierResearch/ScalarReturn/Trace.lean)
  proves (4) for equivalences in `withOneEquation` from (3),
  the first map, hits, guard and containment in the larger theory.
* [Count](../formal/FrontierResearch/ScalarReturn/Count.lean)
  separates the count under the two laws in β from the trace
  in the principal theory under the two equations on data.
* [Strict](../formal/FrontierResearch/ScalarReturn/Strict.lean)
  checks the finite support, substitution and strict inclusion
  under the freshness property proved by avoidance.

The choices of late roots, effective syntax, program recursion,
simulation, the finite-constraint compactness argument, and the
construction giving coverage, safety and the guards are ordinary
proofs. The Lean implications do not formalize those steps.
No new classifier or return is assumed to exist without a stated
premise. The shared audit and import lists are unchanged.

To repeat the scoped checks from [formal/](../formal/) run

```sh
set -e
export LEAN_NUM_THREADS=1
lake env lean --version
lake build +FrontierResearch.ScalarReturn.Strict
for unit in Stream Names Stop Raw Trace Count Strict
do
  mod="FrontierResearch.ScalarReturn.$unit"
  lake env leanchecker "$mod"
  { printf 'import %s\n' "$mod"
    awk -v m="$mod" '/^theorem / {print "#check " m "." $2; print "#print axioms " m "." $2}' "FrontierResearch/ScalarReturn/$unit.lean"
  } | lake env lean --stdin
  printf 'Verified %s\n' "$unit"
done
```

See [issue 121](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/121)
for the tip and clean reproduction. These checks do not constitute
independent review.

## 9. Remaining question

Can (1) hold with (S) on **every** closed x? The construction
in §5 imposes the requested label equations even on names with
only a finite proof of their behavior at the tested data. To make
a new hit one needs an actual pair meeting **both original**
equations of (2). Equality in the stronger common theory of §5
does not supply those two proofs.

One more specific obstruction would suffice. Find, for every
C,M in (1), a late root and an index such that the principal
theory in §6 still reflects E between a datum equated to Xᵢ and
its reversal, for every possible hit at that index. By (3) the
two data agree there. By (4) their raw pairs cannot. I do not
know how to obtain that reflection from (1). Even excluding
this route to a finite count would leave Q001 open.
