# Changing raw coordinates at a returned datum

13 December 2026 · [issue 104](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/104) · base `4595fc7d607adf03aaa7402d338b57180c827ef6`

## Route before implementation

Assume [C016](../research/claims/C016.md) at n = 1 with an arbitrary
classifier in the [original calculus](../research/problem.md).
[The open diagrams](../research/approaches/A062.md) allow a raw pair to
be changed at one input while retaining other values. Use the diagrams
with the full range law to change a third output of an observation
preserving two fixed anchors. Try to reach a fixed class by iterated
changes and reversal, including changes using the entire set of prior
outputs. A hit at a suitably chosen input would give a contradiction.

Test necessity with no assumption about syntax of the classifier.
Look for an obstruction to the changes by adjoining equations to β as
in [A018](../research/approaches/A018.md). Include reflection of the
kernel in the tests, keeping its disjunctions. Check whether one
waiting input can keep different substitutions consistent at once,
and what can be proved in actual β rather than in extended theories.
Test the two special blocks and proper pairs, a constant, and a case
where a raw change really succeeds. Distinguish ordinary proof, any
Lean implications and bounded tests. Check compatibility with the
[recent direct links](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/32fd50afe0836d1d42d860ea79f05c48b0b1db6c/notes/literal-return.md).
Keep the C016 goal separate from [Q001](../research/questions/Q001.md).

## 1. Result and scope

**No contradiction by these coordinate changes.** For every exact C
one can construct a computable sequence of closed inputs Xᵢ outside
the data. At each Xᵢ all the changes in §2, including backwards ones,
miss both fixed data. This holds for every observation at the two
anchors. It even holds if there is no return.

**A restriction in β.** If the return exists, its values at the
Xᵢ must be distinct. No closed term can recover the original inputs
at even two indices, given both labels at each. A partial algorithm
on syntax can invert this sequence. See §7.

**What a full return would imply.** Suppose one exists. Search for a
raw pair indexing the response at each Xᵢ. All coordinates are zeros
(no abstraction reduct). They remain pairwise different even in the
least congruence identifying **all** slot terms. Nevertheless a single
slot equation at one Xᵢ forces the kernel to fail in that extension.
More generally one can impose **any** equivalence on the returned data
and their reversals that respects reversal. Its least congruence has
exactly that effect on these data and their first labels. It makes
no new identifications between the raw pairs under the specified kernel.
One choice gives infinitely many new fixed classes. None of the
displayed new points is fixed in β.

These are necessary conditions on an arbitrary realization, with no
assumption about lists, order of generation or a syntactic decoder.
They exclude a return if the kernel survives the single equation in §5.
There is no proof that every realization has this extra property.
C016 at n = 1 and Q001 remain open here.

Write = for β-conversion of finite untyped terms up to bound renaming.
Use closed arguments, capture-free substitution, ordinary application
and no η or extensional rule. Set

    eⱼ = λx.x(x(…x)) with j+1 copies of x,    I = e₀,    δ = e₁,
    ⟨x,y⟩ = λs.s x y,   (x,y)* = (y,x),     c(x,y) = C ⟨x,y⟩,
    W = λu a b z.z (u u b a),    T(a,b) = W W a b,    L = λx z.z x,
    Z(p) = T(c(p),c(p*)),        A = Z(I,I),          B = Z(I,δ).

E on pairs identifies all diagonals, identifies (I,δ) with (δ,I),
and otherwise compares both coordinates. Fix **any** closed C with
c(p) = c(q) iff p E q. By [C016](../research/claims/C016.md), T
reflects equality of both slots, L T(a,b) = T(b,a), and on the data
Z(p) the only L-fixed classes are A,B. In particular they differ.

The laws for closed U,V are U Z(p) = c(p) for all p, and for every
closed X some q satisfies U X = c(q) and V X = c(q*). They imply
V Z(p) = c(p*) by reversal invariance of E. Then R X = T(U X,V X)
retracts onto the data and F X = L (R X) has exactly A,B fixed in β.
All statements about such U,V,R,F below are conditional.

## 2. Which raw changes are valid

Say H observes z when H A = A, H B = B and H X = z, at one specified
closed X. Define a step u → v if some closed g satisfies

    g A = g B = u,      g X = v.

The g for two coordinates can be different. They may use the original
observation, any prior observations and any other closed terms.

Suppose both laws hold. Given an observed Z(p), p = (u,v), one can
observe Z(x,y) after one step u → x and one step v → y. Either may
stay put by a constant. Indeed take the two open diagrams for one
group at p in [A062 §1](open-labels.md#1-necessary-open-equations).
Combine their outputs with T. Replace the marked T(a,b) blocks by
a fresh input s and the reversed ones by L s. For slot inputs this
gives the same term up to β. Abstraction supplies a closed J with

    J Z(p) x y = Z(x,y),     J Z(x,y) u v = Z(x,y).

In the second equation the two outputs are U Z(x,y), V Z(x,y).
For observations H and step witnesses g,h take
λt.J (H t) (g t) (h t). The second equation applies at both anchors,
the first at X. Also L after an observation reverses any observed
datum since it fixes A and B. No inference uses simultaneous changes
of two groups in the open diagrams.

**Stronger test.** Start with any observed z. Allow any finite
sequence of the following operations.

* Replace a term by any β-equivalent term. This includes choosing
  any raw presentation of the same datum.
* Apply L.
* At Z(u,v) replace u,v separately using the entire congruence
  generated by the steps, in either direction.

Here a congruence on closed terms is an equivalence containing β
and closed under application. This includes all closed contexts
by abstraction of the hole. We use the least such relation containing
the displayed equations. It has finite derivations. The last test
allows more than we proved realizable by observations.

If there are two such congruences r,l with

    X r A,      X l B,      A and B separate in each,

every reachable z satisfies z r A and z l B. This holds initially
by applying H. Every step holds in both relations by applying g.
L preserves the two conditions. Application congruence thus proves
the assertion by induction. Neither A nor B can occur, even up to β.
This argument does not need kernel reflection in either congruence.
It also applies to any other two inputs sent to A and B, replacing
the two input anchors throughout. The output anchors stay A,B.

## 3. A congruence that forgets the slots

Let P be the least congruence containing T(a,b) = T(d,e) for all
closed a,b,d,e. P is computably enumerable (c.e.). For every j,

    u P eⱼ   implies   u = eⱼ in β.

In fact for any closed k the test k u = eⱼ gives the same answer
on P-equivalent terms. Equality of all these test results is a
congruence by composition with closed contexts. At one generator
compare each side via T(I,I). The [marked comparison](paired-return.md)
replays the reduction to the normal witness on the other side.
A whole slot shape cannot occur in a normal term. Hence the matched
term is literally the same witness. Apply this twice, then take k = I.
The proof does not assume transitivity of the structural match.
See [Ground](../formal/FrontierResearch/RawChange/Ground.lean).

P may identify all labels. Indeed the data equation alone gives
c(p) P c(q) by application of U to Z(p) P Z(q). In §§4–6 we will
use **smaller** congruences for more precise results.

## 4. One sequence for every proposed return

Here and below "every" is after fixing C. We use two types of positive
certificates in addition to tests for an abstraction and for a datum.
The construction strengthens [A057 §6](general-return.md#6-a-necessary-condition-for-arbitrary-classifiers)
by allowing joint tests and by preserving distinctions in specified
congruences. It uses no compactness theorem.

Use [precompleteness for β on codes](../sources/README.md#computable-maps-of-β-classes)
and [Kleene's recursion theorem](../sources/README.md#simultaneous-labels-and-retraction)
as in [A018](../research/approaches/A018.md). In detail let h be a
total computable map taking a program index e to closed syntax such
that h(e) converts to the closed term output by e on e if defined.
From e compile the following program ignoring its input with D = h(e)
substituted as syntax. Choose e computing that program by the
recursion theorem. The program can thus form any needed term

    bⱼ = D (Church numeral j),     Xᵢ = T(b₂ᵢ,b₂ᵢ₊₁).

An instruction to set finitely many Xᵢ to T(sᵢ,tᵢ) returns the code
of a closed function on numerals with those entries in the corresponding
positions and I elsewhere. This is just a finite case distinction on
numerals. It makes the instructed slot equations true **in β**.
All searches run fairly with a deterministic choice of the first win.
They use ordinary finite proof certificates on the original syntax.

1. If D reaches an abstraction, return Ω = δ δ. This is impossible
   by confluence since Ω has only itself as a reduct.
2. If Xᵢ = Z(p) for any i,p, set Xᵢ to T(c(I,I),c(I,δ)).
   Slot recovery would identify c(p) with c(I,I) and c(p*) with
   c(I,δ). The first forces a diagonal, contradicting the second.
3. Use the four data

        D₀₀ = A,     D₁₁ = B,     D₁₀ = Z(I,e₂),     D₀₁ = Z(e₂,I).

   Their labels in the first slot are distinct by E. The four data
   are distinct by recovery. L interchanges the two bits, including
   on the equal-bit choices. For each finite assignment Xᵢ = Dᵤᵥ,
   one value per listed i, enumerate the least congruence with these
   equations. If two differently indexed D's or their first labels
   become equal, implement this finite assignment. All its equations
   would hold in β, so the congruence would be β itself, impossible.
   The D with no subscripts denotes the program term above.
   In parallel allow any finite assignment of mixed slots
   M = T(c(I,I),c(I,δ)) and data Z(p) for arbitrary closed p.
   In the least congruence of each assignment look for an equation
   M = Z(t) for any closed pair t. Implement the assignment on
   success. The proof of 2 rules this out, again even if terms in
   the assignment or t contain the waiting syntax. This extra test
   also extends to infinite assignments by finite use.
4. Search over closed M and any position i for M Xᵢ = c(q) and
   an abstraction reduct of a particular coordinate of q. Require
   also M Z(p) = c(p), with p = (Ω,I) for the first coordinate or
   (I,Ω) for the second. Set Xᵢ = Z(p). E forces agreement with
   this singleton p coordinate by coordinate. This contradicts
   the specified abstraction reduct.
5. For two different positions (i,k),(j,l), where the second index
   selects a coordinate 0 or 1, look for M Xᵢ = c(q), M Xⱼ = c(t)
   with qₖ P tₗ. Allow i = j. Set pᵣ = (e₂ᵣ₊₂,e₂ᵣ₊₃) for r = i,j.
   Require the data certificates M Z(pᵣ) = c(pᵣ) and implement
   Xᵣ = Z(pᵣ) at these indices. When i = j the two instructions
   agree. Both raw pairs must agree with their assigned singleton
   pairs. The P-proof would equate distinct witnesses, contrary to §3.

Each putative first win is impossible. In particular D has no
abstraction reduct and neither does any bⱼ. Every Xᵢ is outside the
data. In step 3 one can even prescribe a noncomputable assignment
to the whole sequence and retain the stated separations in the
least congruence. Any failure would use just a finite part. The
all-00 and all-11 assignments supply §2's two congruences at
**every** Xᵢ. The argument for §2 still works when a step g is
chosen after any finite number of other observations.

Now assume the return laws. For each i search for a raw pair
qᵢ = (xᵢ,yᵢ) with U Xᵢ = c(qᵢ) and V Xᵢ = c(qᵢ*). This is a terminating
computation on syntax under the laws, by enumeration of finite proofs.
It is not a λ-term selecting raw representatives. By 4 and 5 with M = U,
all the raw coordinates are zeros and distinct even modulo P. In
particular step 5 with i = j excludes the diagonal and step 4
excludes any witness eⱼ by confluence. Thus all qᵢ and qᵢ* are
singleton E-classes. None of these conclusions depends on the order of the successful witness search.

## 5. One equation forces a failure of kernel reflection

For any congruence r let Eᵣ be the displayed formula for E with r
in every coordinate comparison, including the tests against I and δ.
Say C reflects E in r if c(p) r c(q) implies p Eᵣ q.

Let p = (e₂,I). Under the laws, for each i **every** congruence r
contained in P with Xᵢ r Z(p) fails reflection. Applying U gives
c(qᵢ) r c(p). The diagonal case needs e₂ r e₀.
The selected transposition needs e₂ r e₀ or e₂ r e₁. All are
impossible by r contained in P and §3. Coordinatewise comparison
would give xᵢ r e₂, hence xᵢ = e₂ in β by §3, impossible for a zero.
The least congruence generated by the single equation qualifies.
The same proof works for (eₘ,eₙ) whenever m ≥ 2 and n ≠ m.

Consequently, for any given realization it suffices for impossibility
to exhibit **one** such Xᵢ and one such congruence preserving reflection.
This is a test on C only. The sequence is obtained from C before
any maps are supplied. There is no basis for assuming reflection
merely because the congruence preserves normal witnesses.

## 6. Exactly which identifications are forced by chosen equations

Keep the laws. On positions d = (i,k) with i natural and k a bit
write d* = (i,1−k). Take pᵢ₀ = qᵢ and pᵢ₁ = qᵢ*. Put

    Y_d = Z(p_d),     z_d = c(p_d).

Thus Yᵢ₀ = R Xᵢ and Yᵢ₁ = L (R Xᵢ). For **any** equivalence S
on these positions satisfying d S e ⇒ d* S e*, take rₛ to be
the least congruence generated by Y_d = Y_e for d S e. Then

    Y_d rₛ Y_e    iff    d S e    iff    z_d rₛ z_e,
    p_d Eᵣₛ p_e   iff    d = e.

The second line follows from rₛ contained in P, §4 and §3.
For the forward construction of equalities use the generators and
apply U. In fact the corresponding label equations alone generate
the same congruence. A requested data equality follows by inserting
its label equality and the reversed one into T.

For separation suppose d,e are unrelated. Choose f on positions
equal to 1 on the S-class of d and 0 elsewhere. In step 3 of §4 assign

    Xᵢ = D(f(i,0), f(i,1)),

writing D(u,v) for the corresponding subscripted datum.
Let r be the resulting congruence. It contains

    Y_j r D(f(j), f(j*))    for every position j.

Indeed R fixes the assigned datum. For the reversed position apply
L and use its action on the four data. The corresponding first labels
agree in r by U. Since f is constant on each class and S respects
reversal, all generators of rₛ hold in r. But in r the colors of d,e
and their first labels are distinguished by step 3. Thus rₛ cannot
identify either pair. This proves both directions. No effect on
other, unlisted terms is claimed.

For example, equate just the two orientations at one i and leave
all other positions separate. A single equation creates a new
F-fixed point Yᵢ₀ since F Yᵢ₀ = Yᵢ₁. It cannot have been fixed in β.
It is also separate from A and B in this extension. Use the constant
11 assignment to separate it from A and 00 to separate it from B.
Alternatively equate both orientations within every index, keeping
distinct indices separate. This gives countably infinitely many
closed fixed classes in a c.e. extension. Countability gives the
upper bound. In β the same F still has just the two conditional
fixed classes from §1. This is a restricted comparison with
[A018](../research/approaches/A018.md). Here we control which listed
terms are identified, and all equations lie in P.

## 7. A consequence in β about two inputs

For a return R and any two distinct indices i,j, the two outputs
R Xᵢ and R Xⱼ differ by §6. Even with both labels available there
is **no** closed H satisfying both equations in β

    H (U Xᵢ) (V Xᵢ) = Xᵢ,     H (U Xⱼ) (V Xⱼ) = Xⱼ.

This concerns recovery of the **original inputs**. The two labels do
of course give their returned data by T. The indices and H can be
chosen after the sequence and the maps. For one index a constant
works.

Here is a stronger description. Let S ⊆ J be any two equivalences
on the natural numbers. Add to β just

    Xᵢ = Xⱼ       if i S j,
    R Xᵢ = R Xⱼ   if i J j.

The least congruence gives exactly S on the inputs, exactly J on
the outputs, and keeps each Xᵢ outside the data. Every generator
lies in P because Xᵢ is a slot term and R Xᵢ = Z(qᵢ) by the laws.
The inclusion S ⊆ J is necessary by application of R.

For output separation choose an arbitrary J-class. In §4 assign
A to indices in it and B to the rest. All the equations hold in
that congruence and the colors remain distinct. For input separation
let M = T(c(I,I),c(I,δ)) and write R M = Z(p) by the range law.
Assign M to a chosen S-class and Z(p) everywhere else. Now **all**
outputs are equated, even if J was smaller, since R fixes Z(p).
Every input equation holds. By the mixed test in §4 the chosen
class is still disjoint from **every** datum, including Z(p).
This proves the description by varying the chosen class.

Take S equality and J universal. An inverse on two of these outputs
would preserve their new equality and equate the two inputs, a
contradiction. For the version with two labels, U (R X) = U X and
V (R X) = V X by idempotence of R and slot recovery in β. Thus
λt.H (U t) (V t) would be such an inverse. The exclusion is an
ordinary statement in β obtained by testing the consequences of
two hypothetical β-equations. It requires no reflection of E in
an extension.

For comparison, on just these returned data a partial algorithm on
codes can invert the sequence. Enumerate i and β-proofs that the
given code equals R Xᵢ. Output the code of Xᵢ at a hit. Uniqueness
on this domain follows from §6. Thus a search on codes cannot be
used as the missing closed observer.

A related syntactic check needs just one input, with evidence about
origin. In H (U T(a,b)) (V T(a,b)), mark only the two displayed input
encodings. Follow them by the [single-history rule](open-labels.md#3-two-histories)
through finite reduction. A surviving marked slot shape cannot be the
whole endpoint. Otherwise replay with any T(s,t) in both places gives
an endpoint converting to that slot term or its reverse, with the same
choice of orientation for every s,t. Internal reductions do not affect
the replacement. Each consumption of a wrapper exchanges the slots.
After composing with L if necessary, H would recover all Xᵢ, contrary
to the two-input result. This argument also excludes recovery up to
a fixed number of wrappers on the marked endpoint, by applying L to
adjust parity. A constant H can of course reproduce a term equal to
one given input. Its occurrence need not descend from either marked
site.

## 8. Controls and limits

* At ordinary boxed inputs the raw change can succeed. Take
  ⟨A,e₂⟩, ⟨B,e₂⟩, ⟨Z(I,e₂),I⟩ as the three inputs. The first
  projection observes the proper datum. Keep I constant and use
  the second projection for e₂ → I. With the corresponding two
  equations for J this gives the diagonal. In fact the constant I
  and the two projections already verify the three initial tests.
* A constant first map cannot satisfy both data tests at A and B.
  The mixed slot of §4 is genuinely outside the data for any exact C.
  Taking S to be equality adds no equations beyond β. Forgetting
  orientation at every index changes the kernel at every index.
* The coloring conclusion by itself is too weak. One can repeat
  it on **data** by taking Xᵢ = Z(qᵢ) from the outset, using a
  waiting term for the raw coordinates. Keep step 1 and only the
  four colors from step 3. Return the raw pairs of the assigned
  colors. Test raw separation under P directly on the raw coordinates
  by assigning distinct eⱼ as in step 5. Omit steps 2 and 4 and the
  mixed test. No U,V are needed to prove separation of those data
  or first labels in the coloring argument.
  The labels are congruent under assignment of the raw arguments.
  For the assertion that the data equations imply the label equations
  use the data law for U as before. The
  [direct links](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/32fd50afe0836d1d42d860ea79f05c48b0b1db6c/notes/literal-return.md)
  have that law and the open diagrams while missing the full range.
  Their proposed F has infinitely many β-fixed classes.
* Merely finding a kernel failure after adding equations cannot
  settle C016. The single test in §5 and the pattern theorem in §6
  use Xᵢ **outside** the data and refer to the actual values of R
  there. No choice of representative, proof on codes or extension
  above supplies the required maps.

Can a classifier satisfying the data equations hide **every** retained
input mark from all closed observers as in §7, while still failing
reflection at all the single equations of §5? Proving these two
necessary properties incompatible would rule out the return.

## 9. Evidence

The [six modules](../formal/FrontierResearch/RawChange/) at
[1c9b2f9](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/1c9b2f98900286eedc0c6c8530b9013934d9988f)
passed a fresh one-worker build and individual kernel replay in Lean
4.33.1. All 76 theorems had type and axiom reports.
Twenty use no axioms, three only `propext`, 40 only `propext` and
`Quot.sound`, and 13 those two plus `Classical.choice`. These scoped
modules are outside the base revision's shared audit.

* [Ground](../formal/FrontierResearch/RawChange/Ground.lean)
  checks the least congruence, application and pair contexts, and
  preservation of every eⱼ under all slot equations.
* [Action](../formal/FrontierResearch/RawChange/Action.lean)
  checks the forward change given `Faces`, the obstruction for
  `Moves` given `Both`, and the boxed positive control.
* [Colors](../formal/FrontierResearch/RawChange/Colors.lean)
  checks the colors in β, the two specializations, and `exactData`
  for a retraction given `Free` and the response equations.
* [Patterns](../formal/FrontierResearch/RawChange/Patterns.lean)
  proves `exactLabels` with the laws, the comparison of generators,
  `rawKernel` given `Separate`, and the infinite family and failure
  of original fixedness given the indicated response hypotheses.
* [Single](../formal/FrontierResearch/RawChange/Single.lean)
  checks the mixed and constant controls. Its `obstruction` only
  needs the displayed equations at the probe and the test input
  with a zero first coordinate, plus the congruence assumptions.
* [Inputs](../formal/FrontierResearch/RawChange/Inputs.lean)
  checks both partitions and the outside condition. In
  `twoLabels` the additional hypothesis beyond the kernel, laws
  and two recovery equations is `Mix` from the mixed test.

The derivation of `Faces` from A062, the waiting argument supplying
`Free`, `Mix` and the separation and zero conclusions, the search
on syntax, and the last marked-origin test in §7 are ordinary
proofs. There is no bounded inference about a missing return.
From `formal/` repeat the scoped checks with

```sh
set -e
export LEAN_NUM_THREADS=1
lake env lean --version
lake build +FrontierResearch.RawChange.Inputs
for unit in Ground Action Colors Patterns Single Inputs
do
  mod="FrontierResearch.RawChange.$unit"
  lake env leanchecker "$mod"
  {
    printf 'import %s\n' "$mod"
    awk -v m="$mod" '/^theorem / {print "#check " m "." $2; print "#print axioms " m "." $2}' "FrontierResearch/RawChange/$unit.lean"
  } | lake env lean --stdin
  printf 'Verified %s\n' "$unit"
done
```

See [issue 104](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/104)
for the branch revision, clean source reproduction and limits.
