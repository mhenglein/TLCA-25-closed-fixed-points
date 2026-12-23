# A conditional cycle for a test of input dependence

23 December 2026. #149 and #150. Draft base 8d03726. Use beta only.
An expression needs b when no reduct omits free b.

## Target and falsification test

The [free truth web](erasure-counts.md) gives just one answer on
the nonconstant idempotents of the proposed square example. Could
it be enough to include a c.e. list of instructions capturing all
possible exceptions at recursive graph types, so that the count
remains finite across **all** graph models? This would address a
necessary semantic test, still short of a bound on beta classes.

Try a recursive arrow whose special domain can only be supplied
by one prescribed normal form. Its self-application always carries
a token at empty input. Make the actual loss of the input depend
on a numerical wait. The critical test is whether **every** term
admitted at that token loses the name when the wait halts. Check
the circular type in both directions, including open terms inside
abstractions, before using diagonalization. Test the exceptional
logical relation in temporary Lean. If successful, apply the
separation to the idempotents and distinguish separation of an
entire list in one model from pairwise separation in one model.

## Stronger target after the single-cycle test

The one-cycle test suggests a separate token for each position in
a finite word and one common race to activate just one exceptional
edge. Can we separate all finite products of the chosen fixed points
by the order of the letters? A single observation for the set of
letters cannot do this. Test the first missing transition at a cut
of the word, including arbitrarily many lower letters within a
single idempotent. Verify the argument also when the order relation
is only c.e. and a genuine positive pair has not been printed yet.
Use Lean to test the propagation at a cut and the iteration over
all words. A valid construction will describe the fixed points of
one operator, leaving the need to transport the argument to
arbitrary operators.

## 1. Result

There is one effectively presented graph model with the following
property. Use the same operator G and the same A for every choice
of relation, as in [Exact counts §3](erasure-counts.md#3-building-one-operator).
Let R be any c.e. reflexive transitive relation on the naturals.
There is an effective sequence Vᵢ of **actual closed beta fixed
points of G** with

    i R j   iff   Vᵢ Vⱼ Vᵢ = Vᵢ   iff   ⟦Vᵢ⟧ ⊇ ⟦Vⱼ⟧.                       (1)

Products in (1) and of the letters Vᵢ below denote **composition
on a free input**, with an abstraction around the result. The
first equality is beta. The last comparison can equivalently be
required in **all** the [multiple-arrow models](multiple-arrows.md#2-models).
All Vᵢ need their input and are in the same class for the tests
of [Exact counts §1](erasure-counts.md#1-result). They agree on
every closed argument in beta and as elements of all the indicated
stable models.

More precisely, for words u,v in these letters, write u ≥ v if
each letter i of u can be replaced by a possibly empty block of
letters j with i R j, giving v. Then

    ⟦Vᵤ⟧ ⊇ ⟦Vᵥ⟧    iff    u ≥ v.                                         (2)

Again one can use the single graph or all the multiple-arrow
models. For a word i₁…iₕ, Vᵤ means Vᵢ₁ … Vᵢₕ in composition order,
so the rightmost acts first. The empty word means A. Products
need not themselves be fixed points. With R equality, two
nonempty words give beta-equal products exactly when contracting
runs of each repeated letter gives the same word. Indeed mutual
domination then requires the same contracted word. Each run of
the proposed output needs a matching run in the input, in order,
so their run counts must be equal and the match uses every run.
The converse uses beta idempotence.

This is stronger than producing a different model for each pair.
In particular a single graph sees infinitely many fixed classes,
including an infinite antichain when R is equality. For any
c.e. binary relation one may use distinct row and column indices
and put its edges from rows to columns, with reflexivity. No new
edges are forced by transitivity. Even among the fixed classes
of this one operator the sandwich equality in (1) can therefore
express any such relation on indices.

In fact the construction only requires a nonconstant idempotent
abstraction E with E W E = E in place of A, where W is
[the common least term](common-output.md). Use the operator
λt b.E (t (t (E b))). Nonconstant means E b needs b, not that it
takes different values at two closed arguments. The general
result is (1)-(2) and the need of the inputs. The further
coincidences use E = A. Below any given nonconstant idempotent
E₀ one can obtain such an E by
[Simultaneous idempotents §1](simultaneous-idempotents.md#1-an-exact-criterion)
with the single test W. Indeed W (E₀ b) is a zero needing b,
so E₀ (W (E₀ b)) needs b by the guard lemma.

## 2. A finite path of tests

Use ordinary application notation in this section. Put I = λx.x.
Take any finite nonempty sequence of closed normal programs Nᵣ,
1 ≤ r ≤ n, without restrictions on Nᵣ I. Set

    mᵣ = λx k b.x x k (k Nᵣ I b),         Mᵣ = mᵣ mᵣ I.

In particular mᵣ is normal. We will use the weak head steps

    Mᵣ v →* Mᵣ (I Nᵣ I v).                                              (3)

If Nᵣ I reduces to λu.I, Mᵣ v reduces to a closed term for
every v. If Nᵣ I has no abstraction reduct then Mᵣ b needs b.
In the latter case every iterate of I Nᵣ I on b needs b since
the operator is a zero. Every weak head prefix of (3) and its
iterations ends in an application with such an iterate last.
Use weak head factorization to see the last operand in every
reduct. Mᵣ v is a zero in either case.

Make a finite graph core for the sequence. A token [D]q sends a
set containing the finite domain D to a result containing q.
Use the ordinary single-arrow semantics and free completion of
[Graph recursion §1](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dce106aa6728b43870783176c4d4f3ebb250bf59/notes/graph-recursion.md#1-the-models).
Use distinct truth tokens θ₀,…,θₙ with θᵢ = [{θᵢ}]θᵢ. For each
step r make fresh exact normal tests μᵣ for mᵣ and κᵣ for I, as
in [Graph list §2](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dce106aa6728b43870783176c4d4f3ebb250bf59/notes/graph-list.md#2-exact-tests-for-normal-forms).
Add

    Bᵣ = {κᵣ, θᵣ₋₁},                   σᵣ = [{θᵣ₋₁}]θᵣ,
    dᵣ = [Bᵣ]σᵣ,                       zᵣ = [{zᵣ, μᵣ}]dᵣ.                 (4)

No two different tokens specify the same code. Normal tests use
private atoms. None of the added result chains reaches those
atoms. The exact tests still work with extra free names assigned
arbitrary sets of truth tokens. In the proof of exactness their
variable heads cannot supply any of the required tokens, since
every application of a set of truth tokens again gives only
truth tokens. The well-founded test for a weak head form at
types ending in the private atoms is unchanged.

**One graph.** Take the disjoint union of these cores for **all**
finite sequences of closed normal programs and complete freely.
Use a separate copy of the core for each sequence. It is also
fine to index copies by an extra natural number. The disjoint
cores cause no duplication of an arrow because the result is in
the same component. Finite token records and their decoding are
effective. A new token of positive rank is specified by a finite
set and result at smaller ranks, using an old code when present.
To test for a core code one only needs the finite component of
the specified output. Membership of a particular token in a
term at a computable assignment is c.e. by finite positive
derivations. The construction of the graph itself is independent
of both R and E.

Let T be the set of all truth tokens in the graph. Every closed
term contains T by the truth-token induction. In fact Σ, the
intersection of all closed interpretations, equals T. To see the
reverse inclusion, take q in Ω = δ δ with δ = λx.x x and a
minimal finite D ⊆ ⟦δ⟧ with [D]q in δ. Then q ∈ D · D, so some
[C]q in D has C ⊆ D. By minimality C = D. Only truth tokens
and the z's in (4) can be in their own domains. So q is a truth
token or one of the d's. The latter are absent from I since
σᵣ is not in Bᵣ. This proves the assertion. Consequently W acts
by intersection with T in this graph.

**An unconditional transition.** We have zᵣ in mᵣ. Indeed give x
the set {zᵣ, μᵣ}, give k the set Bᵣ and b the set {θᵣ₋₁}.
Then x x contains dᵣ. The expression x x k contains σᵣ, and
k Nᵣ I b contains θᵣ₋₁ by the truth-token calculation. This
types the three binders as in (4). Since μᵣ is in mᵣ and I
has both tokens of Bᵣ, the result is

    σᵣ ∈ ⟦Mᵣ⟧                                                            (5)

without any condition on the computation Nᵣ I.

## 3. Activating just one cut

Fix one component and l with 1 ≤ l ≤ n. Call just its θₗ,…,θₙ
high. All other truth tokens are low, including every token of T
in the other components. Put L = T minus the high tokens.

**Cut lemma.** If Nₗ I reduces to λu.I, then for every closed X
with X b needing b,

    ⟦X⟧ · L    contains no high token.                                    (6)

In particular there is **no** condition on any other Nᵣ I.

Give b the assignment L and every other free name T. Write
t ∈ X for membership at this ambient assignment. Define predicates
Rₜ on terms, always including membership t ∈ X, as follows.

* For a truth token add just the requirement that X loses b if
  the token is high. For atoms and the finite normal tests use
  membership alone.
* For an ordinary arrow t = [D]q add the requirement

      for every Y satisfying all Rᵤ for u in D, R_q(X Y).                 (7)

  In particular use it at σᵣ and dᵣ. At zᵣ add instead

      R_{dᵣ}(X mᵣ).                                                      (8)

Here and below the same rules apply to all components. They
are well founded, since (8) uses the predicate at dᵣ, which
does not depend on zᵣ. For the finite normal tests, (7) would
give the same predicate by application and induction up from
their atoms. All predicates are invariant under beta.

**Checking the exceptional recursion.** We claim (8) is
equivalent to (7) in the presence of membership at zᵣ. First,
mᵣ satisfies R_{zᵣ}. Membership was proved in §2. For (8),
mᵣ mᵣ has dᵣ. Every realizer of Bᵣ is beta-equal to I by
exactness of κᵣ, and I itself realizes Bᵣ. It remains to check
R_{σᵣ}(Mᵣ). Membership is (5). For any V realizing θᵣ₋₁ we
already have θᵣ in Mᵣ V. If θᵣ is low there is nothing to add.
If both truth tokens are high, V already loses b, hence so does
Mᵣ V. The only other case is **this component at r = l**, where
(3) and the hypothesis give loss regardless of V.

Thus mᵣ realizes both zᵣ and μᵣ. Every common realizer of these
two tokens is beta-equal to mᵣ by exactness of μᵣ. Testing on mᵣ
therefore proves the equivalence in both directions. In particular
we have not used a circular assumption that the only possible
argument is actually a realizer.

The ordinary substitution induction now works. From a membership
derivation substitute terms realizing the tokens assigned to each
free variable. The resulting term realizes the conclusion.
Membership follows by semantic substitution and monotonicity.
Application uses (7), with the exceptional case now justified.
For a high truth token put together the two losses by congruence.
At an abstraction use the induction on the body for arbitrary
realizers of the domain. For a high truth token supply a fresh
variable other than b, which realizes that token at the ambient
assignment, and abstract it again. Renaming avoids capture.
Finally b itself realizes every token in L. Apply the result to
X b with only that variable to prove (6).

## 4. Programs indexed by a printed relation

The next two sections specify a single effective construction
including its self-reference. First take any computable stage
process printing increasingly many edges on the naturals. Use
reflexive transitive closure of what is printed so far, denoted
by Rₛ at stage s. This is decidable since there are finitely many
printed edges at each stage. The process may freeze permanently.
Write R* for the union. For every nonempty pattern p of letters
in **application order** p₁,…,pₙ we have a computable prescription
of N_{p,r}, one for each step. Use the component of that sequence
with an extra index coding p, and abbreviate M_{p,r} to Mᵣ when
p is understood.

Construct Vᵢ as follows, in product notation,

    Vᵢ = E Pᵢ E,

where each Pᵢ is the program of
[Simultaneous idempotents §2](simultaneous-idempotents.md#2-passing-through-arbitrary-operands).
Its list of instructions contains

* I and E,
* M_{p,r} whenever i R* pᵣ,
* Vⱼ whenever i R* j.

The self-reference in the final kind is **literal**. Here are
implementation and dependence details to justify using the
construction even with mutually dependent lists.

Use a row number i as an extra numeral argument to each of the
C, L and R letters in [Links §3](composition-links.md#3-finite-implementation).
Use the same self-application for all rows, with the original
counter and three projections in addition. Use the zeroth
instruction selecting the leading C of that row. For positive
positions use an enumeration of all requests with a finite
stage bound s, padding failures by I. Use the bounded numerical
tests to select one of the four kinds before consuming the
operand, carrying the computed indices without evaluating the
actual program Mᵣ. Boolean selection works by weak head steps.
Indeed an expression giving a projection on fresh names by beta
must reach that name with no arguments by weak head steps.
Substitution of the alternatives preserves this path.

In ordinary application notation let Dᵢ = λv.Cᵢ (Cᵢ v), where
Cᵢ here denotes the **leading** C in row i. Put

    Pᵢ = λv.Ω (Dᵢ (Ω v)),               U = λv.Ω (E (Ω v)).

For an ordinary instruction B the selected letter is
λv.Ω (B (Ω v)). For a reference to Vⱼ select instead

    λv.U (Dⱼ (U v)).

This is beta-equal on a free operand to Ω (Vⱼ (Ω v)).
Use the row expression for Dⱼ from the same self-application
parameter, exactly as with a reference to the leading C.
There is no need to run an interpreter on the text of the
currently running program. Row indices here may be any of the
computed expressions beta-equal to the numerals concerned.

The algebraic calculation gives idempotence of Pᵢ and

    Pᵢ E Pᵢ = Pᵢ,        Pᵢ B Pᵢ = Pᵢ

for **every** selected instruction in the row, including Vⱼ.
Thus Vᵢ is idempotent, E Vᵢ = Vᵢ E = Vᵢ, and

    i R* j   implies   Vᵢ Vⱼ Vᵢ = Vᵢ.                                   (9)

Indeed E Vⱼ E = Vⱼ. No dependence hypothesis is needed so far.

**Need in a closed group of rows.** Suppose a set J of rows
contains every row referenced by a member. Suppose every Mᵣ
selected anywhere in J needs its argument. Then each Vᵢ b for
i ∈ J needs b. To check this use the words of the guard proof
simultaneously for all rows in J and their numeral spellings,
and include the letter U. The selected reference acts by weak
head steps to U (Dⱼ (U v)), another word on the input. For U
itself the exceptional last operand is E (Ω v), to which the
guard lemma applies by need of b in E b. The other instructions
use that same lemma with I, E or Mᵣ. This is exactly the
least-size descent there over one family of words, without
assuming need separately at a referenced row. Thus Pᵢ b needs b
and Pᵢ preserves need at arbitrary arguments since it has the
inner Ω. Now Pᵢ (E b) is a zero needing b. Use the guard lemma
with E once more.

## 5. One race, including edges that print late

For an abstraction X let X̂ be the composition W X W, interpreted
as a function of its input. It maps into T in our graph.
We claim that one can have R* = R, all rows needing their
argument, and simultaneously for every pattern and every step r
with L the low set at that cut,

    Ê(L) contains no high token,
    V̂ᵢ(L) contains no high token if i R pᵣ fails.                         (10)

Begin printing the given enumeration of R. After each stage of
printing, search up to that stage's bound for any of the following
finite witnesses, in a fixed effective order.

1. A pattern, a cut r in it and a high hit at Ê(L).
2. A pattern, a cut r in it, a row i with i Rₛ pᵣ **not** yet
   true, and a high hit at V̂ᵢ(L).

The hits concern the **actual program texts** of §4, not programs
built with truncated lists. Test finite positive derivation codes
and all their numerical data by a growing bound. L is computable
from the chosen component and cut. On the first witness freeze
all printing after the edges so far, announce just its (p,r)
as the winner and never choose another winner.

N_{p,r} I runs this common process and returns λu.I on that win
alone. In every other case it continues the search forever or
switches to a permanent loop, with no abstraction reduct. A
head computation running bounded numerical tests with branches
selected before the next recursive call has this property by
weak head standardization. Make N normal by prefixing a fresh
variable to every application in the program syntax and
abstracting it, so that supplying I restores the program up to
beta. The zero property respects beta. On success confluence
gives reduction to the normal result.

For clarity about effective self-reference, the stage procedure
on input s is finite. It computes the events through stage s,
treating the programs in the candidate derivations solely as
**syntax**. From a proposed numerical program index e one can
effectively write the templates for N_{p,r} calling e, the
bounded tests Rₛ calling e, and the row program with the selected
E. In producing a particular N one hardcodes the pattern and
cut. The rows can synthesize and evaluate the finite normal
codes for the requested M on numerals by the same enumeration
method as in the simultaneous proof. A bounded simulation of
printing need only recover the reported stop through that stage.
Take the ordinary numerical recursion theorem for this stage
procedure, with these templates using its own index. Its body
constructs the required syntax from that number, and inspects
finite derivations in the one graph. It does **not** evaluate e
to recognize any of the program texts. In particular it always
finishes on finite s. Iterating over s for N and calling it once
for the bounded tests implement the same stage decisions.

Suppose there is a winner. Apply the cut lemma at that component
and r. In case 1 the hit is impossible since W (E (W b)) needs
b. Here W b is a zero needing b, and the outer W is a zero.
In case 2 take J to be all rows reachable from i in the frozen
reflexive transitive closure. The number pᵣ is absent from J.
No member references a row outside J, and no member selects
the winning M as a requested instruction. All selected M's in
these rows therefore need their argument by (3). Section 4
gives need at Vᵢ b. Then W (Vᵢ (W b)) needs b, contradicting
the cut lemma again.

Thus there is no winner. Every printed edge is genuine and
every genuine edge eventually prints. Applying §4 to all rows
gives need for all Vᵢ, and every violation of (10) would have
a finite witness. This also explains the two provisions of the
race. Merely waiting for an edge never to print is ineffective.
Letting several cuts win could erase an argument in a row being
used to refute another violation.

## 6. Reading the entire order

For all the multiple-arrow models, compare abstractions
pointwise by inclusion of outputs at arbitrary inputs. This is
equivalent to comparing their interpretations by the abstraction
and application rules. Each Vᵢ is above E since Vᵢ = E Vᵢ E,
W is below every closed term and E W E = E. Thus by (9),

    Vᵢ = Vᵢ Vⱼ Vᵢ ≥ E Vⱼ E = Vⱼ              if i R j.

Idempotence and monotonicity now let each letter dominate the
product of any block of letters it dominates. An empty block is
allowed since E acts as the unit. This proves one direction of
(2) in all the models.

For the other direction use the single graph of §2. Here W acts
by intersection with T, an idempotent operation. Since
Vᵢ W Vⱼ = Vᵢ E W E Vⱼ = Vᵢ Vⱼ, putting hats on all letters of
a nonempty word gives exactly the operation obtained by putting
a hat on the whole product. In particular V̂ᵢ is idempotent.
It preserves each truth token present in its input by closedness.
If i R pᵣ then V̂ᵢ also sends presence of θᵣ₋₁ to presence of θᵣ.
Indeed Pᵢ = Pᵢ Mᵣ Pᵢ, so (5) applies between closed programs
preserving the corresponding tokens.

Start at {θ₀}. For a nonempty word u the output after its hatted
letters contains θₙ exactly when u can cover the pattern in
application order, assigning consecutive blocks to its letters,
with empty blocks allowed. For sufficiency, repeat a letter as
often as its block requires by idempotence. For necessity keep
the highest position reached in this component. It cannot
decrease. To move from a to b > a, the input to that letter
lies in L at every cut a < r ≤ b, since it is contained in T.
The output is high at each of those cuts. By monotonicity and
(10) the letter must therefore be related to each of those
pᵣ. These are precisely the required blocks. For the empty word,
Ê cannot cross even the first cut by (10).

Given v nonempty use its letters as the pattern, rightmost first.
Its hatted product reaches the last position by reflexivity.
An inclusion of the original interpretations is preserved by
placing W on both sides. Therefore an inclusion as on the left
of (2) forces the covering condition for u. When v is empty
there is nothing to cover. This proves (2). Single letters now
give (1), including the reverse direction for beta by the same
monotonicity comparison used after (9).

If E = A, all these Vᵢ are fixed points by the square calculation
and §4 gives their dependence. The additional coincidences
follow from [Exact counts §4](erasure-counts.md#4-every-solution-of-the-square-equation).
For unrelated i,j in both directions there is not even a common
nonconstant postcomposition of Vᵢ b and Vⱼ b. Their results
are zeros. The [comparison of two factors](common-factors.md#2-right-factors-of-an-open-expression)
would give Vᵢ = H Vⱼ or the reverse, hence Vᵢ Vⱼ = Vᵢ or the
reverse by idempotence. This implies one of the two relations
in (1).

## 7. Scope and checks

In contrast, fixing **any one** completion of a finite core with
free nonrecursive additions gives only finitely many closed fixed
interpretations for G. Indeed all members of Ω must be in the
core. At a clause witnessing membership, the next witness may be
taken in its domain as in [Exact counts §2](erasure-counts.md#2-a-truth-token).
Outside the core rank decreases, and the core is closed under
the indicated dependencies. Thus Σ is finite. As every solution
has form A X A, and A first projects by W into Σ and returns
inside Σ, only finitely many functions on subsets of Σ are
needed. The infinite graph above uses no single bound on the
size of all the components. Each individual failure of inclusion
is witnessed already in a finite-core completion by keeping a
finite positive derivation and using the
[finite projection](multiple-arrows.md#no-finiteness-assumption-on-the-original-web)
to preserve the miss.

From formal/ at base 8d03726, Lean 4.33.1, lake env lean --stdin,
external inputs and SHA-256 below.

* TruthLoop.lean
  fbaad084dd4a454be6f42384bc2994dafe541454dd3f65ada2d58ece2f4f8b85
  checks the initial one-step version with empty domain at σ.
  TruthLoop.law uses no axioms.
* TruthStep.lean
  01061ee2790512c3cc42bcdfdac05eaff22019cf5d08129b360aa2441686f20e
  checks the exceptional equivalence in §3 on the project terms
  with names in Nat. Low and high threshold flags on the incoming
  and outgoing truth tokens are arbitrary. Only the crossing case
  requires loss for all inputs. TruthStep.law assumes the stated
  membership, exactness and application facts and reports propext,
  choice and Quot.sound.
* TruthOrder.lean
  084dfca0f5d95f87bee297844a93ec910d4f2b0b1e58c9a753374237ff15f4eb
  checks the passage from one-step cuts, preservation, individual
  transitions and idempotence to the two implications for words.
  The state type can be all subsets of T. TruthOrder.negative
  and positive report propext and Quot.sound.

These checks do not formalize the programs, the entire logical
relation, the diagonal construction or the resulting theorem.
The argument is an ordinary proof on the draft without independent
review. It demonstrates considerable freedom **within** an
infinite fixed set. For the original question can a parameter
with the same ability to activate just one exceptional cut be
introduced at solutions of an arbitrary F, outside the square
equation?
