# One context for a chain between data

14 December 2026 · [Issue 133](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/133) · base `f5db3b5a664d4cc836ae257094bc1d00fe4c83d9`

## Route before implementation

Work with [C016](../research/claims/C016.md) at n = 1 for **any** exact classifier, under [closed untyped β](../research/problem.md). Use both laws. Keep [Q001](../research/questions/Q001.md) separate. A counterexample to a necessary property for all classifiers would exclude this route only.

1. Examine an arbitrary directed change s to t in closed contexts. Allow β and application and chains of changes. Can all steps of any such derivation between data be made by one closed function at s and t? Use the return on every intermediate term, including off-image and unsolvable terms. Try to combine two changes using an operation with identity at the common answer as in [A062](open-labels.md#7-consequences-and-controls). Check whether the identity and the function can be chosen simultaneously for different inputs.
2. Compare with reversible equations, including an interchange of s,t by a closed term and the two separate anchor equations of [A087](theory-return.md). Check the consequences for simultaneous tests, iterated changes of raw arguments and extraction of actual representatives. Use [A074](raw-change.md) and the [universal sequence](zero-return.md) to test any proposed uniform strengthening.
3. Try to find an unavoidable failure of a single change on the data or a classifier supporting all the changes and the laws. Start with Ω changing to Ω I twice. Compare what one application can do on raw terms with what it must do on the classified pair. Test rigid endpoints, the diagonal, proper pairs, reversed orientations and constant examples. Record proof, failed inferences, exact hypotheses and the remaining question.
4. Formalize stable implications with one Lean worker, separate outputs, statement and axiom readback and kernel replay. Distinguish the ordinary existence of the A062 operations, conditional Lean results and any bounded computation. A bounded miss is UNKNOWN.

## 1. A local test equivalent to both laws

**The general case remains open.** I get an equivalent cover problem, an
exact criterion for finite trees of equations under the laws, and a
separation between testing raw pairs and testing actual data. In particular
one exact classifier passes every finite test certified on the raw pairs
as in §6, yet fails a one-edge test on its own data.

Use finite closed untyped λ-terms. Write = for β-conversion alone, with
capture-free substitution. Use Church pairing ⟨a,b⟩ = λz.z a b and its
usual projections. Put

    I = λx.x,   δ = λx.x x,   Ω = δ δ,   p = (u,v),   p* = (v,u),
    W = λu a b z.z(u u b a),   T(a,b) = W W a b,   L = λx z.z x,
    c(p) = C ⟨u,v⟩,   Z(p) = T(c(p),c(p*)),   P w = Z(π₁ w,π₂ w),
    D = range P,        A = Z(I,I),   B = Z(I,δ).

On pairs, E compares coordinates up to β, joins all diagonals, and
separately joins (I,δ) with its reverse. Fix any closed C that is exact,
meaning c(p) = c(q) iff p E q. By [C016](../research/claims/C016.md),
T reflects both entries, L interchanges them and Z has kernel E. In
particular P ⟨u,v⟩ = Z(u,v). The return laws for closed U,V are

    ∀ closed X, ∃ p, U X = c(p) and V X = c(p*),
    ∀ p, U Z(p) = c(p).

By reversal invariance of E, V Z(p) = c(p*). Thus R X = T(U X,V X)
maps every input into D and fixes D pointwise. We call such a closed
R a retraction. Conversely the Ω argument of C016 splits any retraction
into these two maps. It does not project arbitrary T terms.

Call w a **zero** if it has no abstraction reduct. Test a closed h at w by

    h w ∈ D,             h (P w) = P w.                           (1)

Both conditions have finite positive certificates. The same argument
w plays two roles. For zero w, its two projections are distinct zeros
by [the projection test](../formal/FrontierResearch/ZeroReturn/Probes.lean).
So P w belongs to a proper cycle, and w itself is outside D.

**Theorem.** The return laws are possible for this C iff there is a
computably enumerable set S of closed programs such that

* every zero w passes (1) for some h in S,
* at **one** closed x, only finitely many programs of S pass (1).

Count written terms up to bound renaming here. Ignore repetitions of
the same code. There is no first-label hypothesis, no requirement that
a given candidate already have range D, and no effective procedure
needed to find x or the finite set. In fact **one of the programs
passing at x is a retraction**.

**Proof.** Passing (1) everywhere is exactly retraction. For the
nontrivial direction let l list the successful programs at x. Consider
the predicate Q(w) that some program of S outside l passes at w.
The finite list can be built into the test. Dovetail enumeration of S
and proof search, excluding the finitely many codes by literal
comparison. This is a computably enumerable, β-invariant predicate
missing x. If no program of l is a retraction, the separate predicate
(1) for each member of l also misses some closed argument. They need
not miss the same one.

Apply [the finite avoidance argument](../formal/FrontierResearch/ZeroReturn/Search.lean)
to Q and the finitely many individual predicates. Briefly, choose one
failed input per predicate. A self-referential search on its own term
w returns the chosen failed input of the first predicate certified at w.
It also watches for an abstraction reduct and returns Ω if that wins.
The first kind of win contradicts β-invariance, the second confluence.
The resulting zero misses every predicate. This contradicts coverage
even when l is empty. Conversely S consisting of one retraction works.

[Local](../formal/FrontierResearch/OneContext/Local.lean) checks the
argument with the exact search premise on Q. Lean even allows arbitrary
S given such a search. The translation of enumeration into that search
is ordinary mathematics. The case of a finite S is included. Compared
with [A083](zero-return.md#4-infinitely-many-hits-suffice), (1) tests
the data equation locally too, and the list may be infinite. Compared
with [known failures](general-return.md#5-why-the-tag-choice-cannot-be-replaced-by-a-computable-schedule),
only the remainder needs a common miss. One can also test the reversed
datum L(P w) for fixation at the same time. The same proof works since
the extra equation has a positive β-invariant test, and a retraction
passes it.

**Why counting program classes would be wrong.** Take all constants
λt.P y as y ranges over the closed terms. At every w, the choice
y = w passes. Every successful constant at w is β-equal to λt.P w.
This gives only one program class there even for the classifier in §6
which admits no retraction. Each such constant has exactly one closed
fixed class, its value. There are infinitely many successful written
terms, for instance using iterated applications of I to w for y.


## 2. One change between data

For §§2–5 assume both laws. A second ingredient is the ordinary
[A062 consequence](open-labels.md#7-consequences-and-controls).
For each z in D there is a closed m_z with

    m_z x z = x = m_z z x      for every x in D.                 (2)

For clarity, take two groups at the same raw pair for z in the A062
diagrams, one diagram for each output. Substitute a single variable X
for blocks T(a,b) of the first group and L X for its reversed blocks.
Do likewise with Y for the second group. At X,Y in D these substitutions
agree with the slot instances. At either default z the two outputs
are the two return coordinates of the other input. Combine with T to
get (2). We need no simultaneous-change equation, no value constraint
away from the two axes, and no term choosing m_z from z. In Lean,
[Units](../formal/FrontierResearch/OneContext/Paths.lean) is an explicit
hypothesis. Existence of these terms from the laws uses the ordinary
part of A062.

Fix closed s,t. Write x → y for a **single** change if one closed g
has g s = x and g t = y. Let x ⇝ y be the least relation containing β
and s ⇝ t, closed under transitivity and application in both positions.
No converse rule is included. These are relations in the full closed
calculus.

**Theorem.** At x,y in D the following are equivalent.

1. x ⇝ y.
2. x → y.
3. x → y by a g with g w in D for **every** closed w.

**Proof.** A single change gives a derivation by applying the same
g on each side. Conversely carry an arbitrary closed observer f.
For each derivation a ⇝ b prove by induction

    R(f a) → R(f b).

A constant or the composite with R handles the initial cases. To
join two steps with common value z and witnesses g,h use

    λw.m_z (g w) (h w).

At s and t the two different parts of (2) apply. In particular the
middle value is R(f c), even if the intermediate c lies outside D.
For a u ⇝ b v split at b u, applying induction with observers
λj.f(j u) and λj.f(b j). Now take f = I and use fixation of x,y.
Postcomposition by R gives the all-input range. This proves the
[directed criterion](../formal/FrontierResearch/OneContext/Directed.lean).
The proof also works for s = t, when all three conditions reduce to
x = y.

Let Θ(s,t) be the least equivalence containing β and (s,t) closed
under application. It consists of the finite derivations allowing the
additional converse rule. For x,y in D,

    x Θ(s,t) y    iff    g ⟨s,t⟩ = x and g ⟨t,s⟩ = y
                         for a closed g into D.                   (3)

Projection supplies a single change in either direction of the
generator using the ordered pair as input. Induction translates every
equation and its converse into directed paths. Apply the theorem.
In the other direction the ordered inputs agree in Θ(s,t), so apply
g. If some closed j interchanges s,t, use w ↦ ⟨w,j w⟩ and the two
original inputs alone. This works with j = L at s in D, t = L s.
See [Reversible](../formal/FrontierResearch/OneContext/Reversible.lean).
The proof uses only the return and (2) for the sufficiency direction.

## 3. Holding many answers fixed

Let S,T′ be any sets of closed arguments. Take as generating edges
a → b all pairs with a **single** closed witness g satisfying g w = a
throughout S and g w = b throughout T′. Close under β, transitivity
and application as before. [The same induction](../formal/FrontierResearch/OneContext/Families.lean)
gives the same equivalence for endpoints in D. At each generator
compose its witness with the observer and R. The rest of the proof
combines witnesses at all inputs of the two sets at once. This makes
no enumeration or disjointness assumption.

Suppose f maps all terms into D and has a common value x in D on T′.
Given a path from x to y in D in this last sense, choose the resulting
single witness g. Then

    λw.R(m_x (f w) (g w))

keeps **all** values of f on S, even when they differ, and gives y on
T′. With S = D and f a retraction this is another retraction. This
also explains a limit on trying to force an anchor. If A,B belong to
S and z to T′, every edge, hence every path, is an equation in each of
Θ(z,A) and Θ(z,B). Suppose both keep A and B separate. Starting at R z
preserves equality to A in the first and to B in the second. Neither
A nor B is then reachable. See [Move](../formal/FrontierResearch/OneContext/Move.lean)
and [the protected inputs](raw-change.md#2-which-raw-changes-are-valid).


## 4. One function for a finite tree of separate equations

Make a table of inputs and desired data. Begin with (I,d) at a root,
for any d in D. Each time we add a leaf, choose an old vertex (x,a),
a child output b in D, and closed terms s,t. Add a coordinate to every
input as follows.

    old (w,c)        becomes   (⟨⟨s,t⟩,w⟩,c)
    new leaf                   (⟨⟨t,s⟩,x⟩,b)

**Theorem.** One closed function into D realizes the whole table iff
at every added edge, separately, a Θ(s,t) b. Coincident inputs and
repeated data are allowed.

Necessity follows at the last edge because the parent and child inputs
are equal in that theory. Fix the first coordinate to ⟨s,t⟩ to recover
a function for the earlier table, then repeat. For sufficiency begin
with the constant d. Given a previous function f, get g from (3) for
the new edge. Use

    λw.R(m_a (f (π₂ w)) (g (π₁ w))).

At every old vertex g supplies a, preserving its previous answer.
At the new leaf f supplies a, so the result is b. All other inputs
land in D by R. [Tree](../formal/FrontierResearch/OneContext/Tree.lean)
checks both inductions including the all-input range.

For example, for any closed X and any d in D, the separate
comparisons d Θ(X,A) A and d Θ(X,B) B are equivalent to one such table
with root output d and leaves A,B. This uses **both entries** of
the outputs. [A087](theory-return.md#2-a-test-without-slot-encodings)
asks only for first labels. The function here receives the constructed
tuples. This does not give one map on the original X,A,B by merely
forgetting the extra coordinates, or one choice for infinitely many
trees.

## 5. The cost on raw pairs can be arbitrarily high

Put r₀ = Ω and rᵢ₊₁ = rᵢ I. Use the single change at Ω, Ω I throughout.
Set pᵢ = (rᵢ,I), dᵢ = Z(pᵢ). The rᵢ have only themselves as reducts.
Their sizes differ. They differ from every eⱼ = λx.x(x(…x)) with
j+1 occurrences of x. Thus the pᵢ have singleton blocks, and the dᵢ
belong to distinct proper cycles, including at i = 0.

Charge one move to change the two raw coordinates by separate single
changes, allowing either to stay put. Changing representatives by E
is free. **The cost from p₀ to pₙ is exactly n.**

Indeed if f Ω = rᵢ, confluence gives a reduction to rᵢ. Lift through
Ω by [pullRed](../formal/FrontierResearch/Probes.lean). No copy of Ω
can expose a binder. In the lifted result the only possible occurrence
of the input variable is at the initial Ω. The final I arguments and
the proper pieces of Ω are normal. Thus f (Ω I) is rᵢ or rᵢ₊₁. The
same lifting at f Ω = I forces f (Ω I) = I. Inductively all raw
intermediates after k moves represent some pᵢ with i ≤ k, regardless
of intermediate choices. Appending i copies of I to the input takes
rᵢ to rᵢ₊₁ as a single change. Constants give padding. See
[Spine](../formal/FrontierResearch/OneContext/Spine.lean) and
[Distance](../formal/FrontierResearch/OneContext/Distance.lean).

But applying the context u ↦ Z(u,I) along the n steps gives a path
d₀ ⇝ dₙ. Thus under the laws for each n one closed gₙ into D gives

    gₙ Ω = d₀,           gₙ (Ω I) = dₙ.

For n ≥ 2, even the first raw coordinate cannot be given by one
closed function of these two inputs. That would be a single change
from r₀ to rₙ. This rules out lifting these two prescribed outputs
to actual representatives in that manner. It gives no contradiction
for λ-terms producing labels.


## 6. A single exact classifier passes every raw certificate

Without assuming the laws, define p ∼[s,t] q by finite chains of E
and coordinatewise Θ(s,t), in either direction. Do not close E under
application. A finite table of requests (xᵢ,pᵢ) is certified if for each
i,j there is a proof of

    pᵢ ∼[xᵢ,xⱼ] pⱼ.                                             (4)

This definition precedes the choice of C. Two simple checks are crucial.

* If xᵢ = xⱼ in β then Θ(xᵢ,xⱼ) is just β. Thus pᵢ E pⱼ.
* For **any** exact C, (4) implies Z(pᵢ) Θ(xᵢ,xⱼ) Z(pⱼ).
  Use equality of the data on each E link and put the two coordinate
  comparisons into the two labels and T on each other link.

In particular §5 gives certified requests (Ω,p₀),(Ω I,pₙ) for every n.
The tables also include every tree in §4 with outputs presented by raw
pairs and **raw** edge proofs p ∼[s,t] q. Indeed, for any two final
vertices, each edge on their unique connecting path has opposite
orders in their two inputs at that edge's coordinate. The coordinate
was prepended on adding the edge and inherited by every later descendant.
Projecting through the nested pairs proves s Θ(xᵢ,xⱼ) t. Thus every
edge proof along that path works in the single theory of those inputs.
Concatenate them to obtain (4).

Now enumerate all finite such tables with finite certificates. Syntax,
β-derivations, E cases and the congruence rules all have positive
checks. Give each certificate its own partial row in the sense of
[A076](suffix-return.md#1-result), assigning the requested raw
outputs to the indicated inputs. The first check above is exactly
the required compatibility. A076 extends these partial rows and
supplies **one** exact C supporting all of them. Each row has one
closed function into D, on the full calculus, answering every
request xᵢ with Z(pᵢ). The enumeration never needs the resulting C.
It already includes certificates about any particular finite terms,
even terms in which that C is written out.

Nevertheless let s = Z(p) and t = Z(q) be distinct data of this C.
No closed map into D fixes them both. Indeed its value at Ω is a slot
term, so [uniform](../formal/FrontierResearch/Slots.lean) splits its
outputs on every argument. The first component is correct at s,t
and gives a label at T(c(p),c(q*)). This contradicts the
[A076 mixed comparison](suffix-return.md#5-all-replacements-fail-at-a-mixed-input).
Hence

    p ∼[Z(p),Z(q)] q    iff    p E q

for this C. A raw proof would have certified the two requested
fixations. The actual equation s Θ(s,t) t, of course, is a generator.
When q = p* and p is proper, even the signed test (3) with x = s,
y = t fails. Otherwise w ↦ g ⟨w,L w⟩ would fix both. This also
defeats the tree with one edge by fixing the trailing argument to I.
For coincident data the constant works.

[Certificate](../formal/FrontierResearch/OneContext/Certificate.lean)
checks both implications about (4) and table realization under
the row hypotheses. [Control](../formal/FrontierResearch/OneContext/Control.lean)
checks all the distances and the two failures under the corresponding
A076 hypotheses. Enumeration, totalization and existence of this
particular list remain ordinary proofs. No claim that every C has the
A076 presentation is needed or proved.

## 7. Counts, evidence and remaining question

Under the criterion of §1 let R be the extracted retraction and
F X = L(R X). For every closed input the result is in D. On D it
reverses the raw pair. Thus F² X = R X and F³ X = F X, pointwise.
The fixed classes are exactly A and B by E. This argument covers all
closed inputs, including unsolvables and inputs outside D. See
[Projection](../formal/FrontierResearch/Projection.lean).

For the classifier in §6 the **prescribed** row functions, in either
orientation, have exactly one closed fixed class each by
[A076 §6](suffix-return.md#6-counting-feedback-solutions).
The different proposal using the two direct data readers followed
by slot reversal has two fixed classes on D and countably infinitely
many outside D by [A076 §7](suffix-return.md#7-counting-the-direct-proposal).
The checked controls are
[Maps.unique](../formal/FrontierResearch/SuffixReturn/Maps.lean)
and [onImage and infiniteOutside](../formal/FrontierResearch/SuffixReturn/Controls.lean).
Finally, dropping exactness admits constant C,U,V all returning I,
with a singleton D and one fixed class. These controls give no
unconditional two-class example.

### Checks

[Proof revision](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/af062a5f599251c7c49f4cd1007e173821193c39)
on the base at the top of the note. To replay from a clean checkout,
run in `formal/` with one worker.

```sh
set -e
export LEAN_NUM_THREADS=1
lake env lean --version
lake build +FrontierResearch.OneContext.Control +FrontierResearch.OneContext.Move +FrontierResearch.OneContext.Local
for unit in Paths Directed Reversible Families Move Tree Spine Distance Certificate Control Local
do
  mod="FrontierResearch.OneContext.$unit"
  lake env leanchecker "$mod"
  { printf 'import %s\n' "$mod"
    awk -v m="$mod" '/^theorem / {print "#check " m "." $2; print "#print axioms " m "." $2}' "FrontierResearch/OneContext/$unit.lean"
  } | lake env lean --stdin
  printf 'Verified %s\n' "$unit"
done
```

Lean 4.33.1 on arm64 macOS built and replayed all eleven scoped
modules in a clean clone. I checked the statements and axiom output
for all 87 named theorems.

| Reported axioms | Theorems |
| --- | ---: |
| None | 18 |
| propext | 3 |
| propext, Quot.sound | 53 |
| propext, Classical.choice, Quot.sound | 13 |

No added axioms or admitted proofs. The formal checks are separate
from the repository default `python3.12 scripts/reproduce.py --output`
with a fresh output directory, which leaves formal checks NOT_RUN.
There was no bounded search. No failed search is used as a negative
result.

**Remaining question.** Can an exact C admit a computably enumerable
set of programs covering (1) on all zeros with only finitely many
successful codes at Ω? The choice of Ω here costs nothing for
existence by §1. Neither the finite tree criterion nor the ability to
meet all raw certificates supplies that set. Failure for every C
would exclude this retraction at n = 1. It would leave Q001 open.
