# Testing the selected feedback rule with two entries

14 December 2026 · [issue 130](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/130) · base `f5db3b5a664d4cc836ae257094bc1d00fe4c83d9`

## Plan before implementation

For [C016](../research/claims/C016.md) at n = 1 consider the [A095 construction](anchor-rows.md) and arbitrary priorities, first at its two symmetric blocks and then with every input selected. Use [closed untyped λβ](../research/problem.md). Keep [Q001](../research/questions/Q001.md) separate.

1. Vary a parameter t at two different anchors. Insert a second entry comparing t on the current datum and on the chosen anchor. Use the [two-entry calculation](../research/approaches/A054.md) or an integer weight on the literal stages. Check both one-entry reductions and exclusion from the ordinary image when both entries differ from the diagonal label.
2. Apply [the feedback test](../formal/FrontierResearch/AnchorRows/Feedback.lean) to the two families. Determine every selected solution, including arbitrary inputs with no normal form. Test identical and distinct parameters and the intersection at a constant. Check whether extra solutions off the selected data are required. Compare with [the two-map test](../research/approaches/A095.md#varying-two-maps-separately).
3. Separate the list hypotheses from those of the general problem. Test controls with one selected anchor, a collapsed kernel and arbitrary closed operations. Seek an extension to every exact classifier or an alternative construction. Record any remaining gap.
4. Formalize the stable argument with a separate build, one Lean worker, statement and axiom checks and kernel replay. Separate ordinary and Lean results. Any bounded failure is UNKNOWN.

## 1. Result and scope

**No priority order in [A095](../research/approaches/A095.md) works for C016.**
For each choice of the selected pairs S, the list gives the exact
kernel if and only if S lies in at most one required block. Selecting
the two distinguished blocks always merges them. For this two-block selection the resulting map F
has **one** closed fixed class. With every pair selected the construction
does satisfy both return laws, but infinitely many different blocks of
unequal zeros get the diagonal label.

This resolves the priority question in [the original count](anchor-rows.md#5-a-smallest-incorrect-join-and-a-failed-priority-rule).
The argument uses a stronger rule for feedback specific to A095.
It leaves [A017](../research/approaches/A017.md) without that rule and
**general C016 at n = 1 open**. Section 6 gives a necessary condition on
*any* solution, without using the list or the rule. None of these
obstructions settles Q001.

### Terms and hypotheses

Use finite untyped terms. All arguments range over closed terms,
including terms without head normal forms. Equality is β-conversion
up to renaming, with no η. Write →* for forward β-reduction. A zero
has no abstraction reduct. Put

    eᵢ = λx.x(x(…x)) with i+1 copies of x,    I = e₀,    δ = e₁,    Ω = δ δ,
    ⟨u,v⟩ = λs.s u v,    p = (u,v),    p* = (v,u),    c(p) = C ⟨u,v⟩,
    W = λu a b z.z (u u b a),    T(a,b) = W W a b,    L = λx z.z x,
    Z(p) = T(c(p),c(p*)),    D = {Z(p)},    α = c(I,I),    A = Z(I,I),    B = Z(I,δ).

The relation E compares coordinates separately, groups all diagonal
pairs together, and groups (I,δ) with its reverse. No other pairs are
identified. Exactness means c(p) = c(q) iff p E q. The two C016 laws
ask for closed U,V with

* U X = c(p) and V X = c(p*) for some **common** p at every X,
* U Z(p) = c(p) at every p.

Under exactness, reversal preserves label equality. Hence V Z(p) = c(p*).
The [slot theorem](../formal/FrontierResearch/Slots.lean) recovers both
entries from equality of two T terms. For every X,

    R X = T(U X,V X),    F X = L(R X) = T(V X,U X).

The last equality uses L T(a,b) = T(b,a) for all a,b. With exactness and
both laws, R retracts onto D and F reverses every datum. Any fixed X
belongs to D by the joint law. The only fixed classes are A and B by
E, and F³ = F pointwise. These are the [conditional conclusions](../formal/FrontierResearch/Projection.lean).

### The extra rule

For each computably enumerable S closed under E and reversal, take the
[construction of A095](anchor-rows.md#2-the-ordinary-construction). It
makes a fresh list J and maps for this S. Use tags

    Bⱼ(X) = ⟨X,eⱼ⟩,    D₀(p) = B₀(⟨u,v⟩),    c(p) = J(D₀(p)),
    M X = J(B₁(X)),    N X = J(B₂(X)),    U X = J(B₃(X)),    V X = J(B₄(X)).

The [basic links](../formal/FrontierResearch/LiteralReturn/Kernel.lean)
include D₀(y,y) to D₀(I,I) for every y, the special E link, and
B₁(Z(p)), B₂(Z(p*)) each to D₀(p). They give E preservation and
M Z(p) = c(p), N Z(p) = c(p*) for all p. The extra links give the
joint law for U,V and both correct answers on all selected data,
those Z(p) with p in S.

Here is the stronger [feedback rule](../formal/FrontierResearch/AnchorRows/Feedback.lean).
For any closed H, if H c(p) c(p*) = Z(p) for **one** selected p, then

    X = H (U X) (V X)   iff   X = Z(q) for some q in S with H c(q) c(q*) = Z(q).    (1)

Indeed, at the least index representing a solution X, a successful
feedback test is available. A pointer to an earlier equal input is
impossible. The search cannot stay idle. Either successful nonpointer
choice gives a selected answer q. The unconditional links give U X,V X
as its labels. In the feedback case the test itself now gives X = Z(q).
Conversely use the two correct answers on selected data. This uses no
reflection of E or particular tie rule.

For sufficiency and some of the counts we will also use the
[printed list comparison](../formal/FrontierResearch/AnchorRows/Table.lean)
from [A095 §3](anchor-rows.md#3-why-the-computations-have-the-stated-effect).

    c(p) = c(q)   iff   p E q   or   (p,q ∈ S and Z(p) = Z(q)).                    (2)

The negative direction of the selection criterion will not need (2).

## 2. A test inside the literal list

We need a term that can insert a comparison into an ordinary label.
When it leaves the label unchanged the comparison must have succeeded.
We only need cancellation against the **same** first payload. This
avoids a full normal form for [two entries](../research/approaches/A054.md).

Use [the literal stages](../formal/FrontierResearch/Stages.lean) of J.
In the body with variable a, write Pᵢ,Qᵢ for the actual left and right
endpoint programs at level i. Let

    Hᵢ(m,R) = fᵢ (a m) R,    itemᵢ(m) = Hᵢ(m,gᵢ),    J(m) = λa.item₀(m).

All payloads m are closed. By [the link calculation](../formal/FrontierResearch/Links.lean),

    Hᵢ(m,R) →* Hᵢ(Pᵢ,itemᵢ₊₁(m) R),       gᵢ →* itemᵢ₊₁(Qᵢ) gᵢ.

In particular itemᵢ(Pᵢ) = itemᵢ(Qᵢ), and an equality of items at
i+1 descends to i. Choose the least k such that for some u,

    Pₖ = D₀(u,u),    Qₖ = D₀(I,I).

The diagonal links give existence. If y ≠ u, any such link for y must
come strictly later, since projecting Pₖ twice recovers u. Descend
from that later link to obtain

    itemₖ₊₁(D₀(y,y)) = itemₖ₊₁(Qₖ).

No assumption on repeated printing is needed. Define

    raise₀(R) = R,
    raiseᵢ₊₁(R) = raiseᵢ(Hᵢ(Pᵢ,R gᵢ)),
    Jₖ(m,n) = λa.raiseₖ(Hₖ(m,itemₖ₊₁(n) gₖ)).

For this fixed k it is a finite closed operation on two payloads.
The [implementation](../formal/FrontierResearch/AxisWeight/Term.lean)
takes their Church pair. We have

    y ≠ u  ⇒  Jₖ(m,D₀(y,y)) = J(m),                                            (3)
    Jₖ(m,D₀(s,t)) = J(m)  ⇒  c(s,t) = α.                                         (4)

For (3) replace the inserted item by the one at Qₖ and fold gₖ.
Each successive outer stage then folds by the first reduction above.

### Proof of cancellation

Give each closed payload n weight w(n) = 1 if J(n) = J(Pₖ), and 0
otherwise. This is an integer in the proof. No term needs to compute
it. It respects β and w(Pᵢ) = w(Qᵢ) for every i by the links. Use
these scores at each level i, with |·| denoting the score.

    |gᵢ| = 0,
    |Hᵢ(m,R)| = w(m) + |R|,
    |Hᵢ₊₁(m,R) S| = |Hᵢ₊₁(m,R)| − w(Pᵢ) + |S|.

Here R in the last line is a tail at i+1, S a tail at i. The child
stage can itself have a nonempty tail. This is the extension needed
when raising from k. Each completed stage step preserves its score.
Unfolding gᵢ adds zero.

Compare two stages at the same level, or two tails at the same level,
that reach a common reduct. Induct simultaneously on its node count.

* For stages, [stageCases](../formal/FrontierResearch/Stages.lean)
  gives the completed steps followed by an operator and a remaining
  tail reducing to the two parts of a common application V U. The
  remaining tails have equal score by induction on U. The operator
  determines the weight of its current payload by Links.readOp. This
  comparison is independent of the outer tail. For clarity, apply it
  at V a with bound one more than the size of V a, allowing all
  payloads. Visible operators give a common reduct of the payloads.
  Two pending binders use the original Links.compare on the smaller
  body after renaming. The old tail is still outside that binder.
  One visible and one pending operator cannot coincide.
* An early reduct of gᵢ is an application whose operator can reach an
  abstraction. A child stage cannot reach an abstraction by the same
  stage decomposition. Two early stops have score zero. Every other
  stop of gᵢ comes from the expansion with Qᵢ. Thus in the remaining
  case both tails expose child applications. Neither application can
  contract at the root. Compare the two children and the two remaining
  tails by induction on the two strict subterms.

This proves [score preservation at joins](../formal/FrontierResearch/AxisWeight/Nested.lean)
including under pending binders. Raising preserves the score by
cancelling w(Pᵢ). Apply confluence under the outer abstraction of
Jₖ(m,n) = J(m). The scores give

    w(m) + w(n) − w(Pₖ) = w(m).

Hence J(n) = J(Pₖ) = α. Taking n = D₀(s,t) gives (4).
The same score also checks the stronger off-image control from the
plan. If J(m) ≠ α and J(n) ≠ α then Jₖ(m,n) has score −1, whereas
every J(p) has score 0 or 1. Thus it is outside the entire image of
J. This last computation is an ordinary consequence of Insert.weight.
See [Insert](../formal/FrontierResearch/AxisWeight/Insert.lean) and
[Diagonal](../formal/FrontierResearch/AxisWeight/Diagonal.lean).

## 3. Two incompatible targets

Let d and e be distinct selected data. We need one zero t with
t d ≠ u and t e ≠ u for which no single closed reader can send
t d to d and t e to e.

Use [Equations.shield](../formal/FrontierResearch/Equations.lean)
for the two inequalities d ≠ e and Ω ≠ λv.Ω v. The second holds by
confluence since the only reduct of Ω is Ω. It gives a closed z such
that adjoining z = y to the closed applicative congruence, for any y,
preserves both inequalities. This z is a zero. If it reduced to an
abstraction, β alone would give z = λv.z v by applying that abstraction
to a fresh v. Adjoining z = Ω and using the closed context
λx v.x v would contradict the second inequality.

Every tᵢ = z eᵢ is a zero. For any zeros h,k, equality h X = k Y
implies h = k and X = Y. No head contraction can occur, so use
confluence and split the common application. Consequently tᵢ X = tⱼ Y
implies i = j and X = Y. In each pair of indices 2n,2n+1 choose one i
such that tᵢ X ≠ u for all X. At most one index can fail. Put t = tᵢ.

In the extension by z = λx y.I we have t d = t e but still d ≠ e.
Thus no closed reader can give the two answers above. This argument
only uses the extension to refute the existence of the reader.
All equations in the construction and in the fixed class count remain
β equations. See [Guard](../formal/FrontierResearch/AxisWeight/Guard.lean).

For this t form the following closed term with parameter r and two
label inputs a,b. The second output is unchanged.

    Hₜ r a b = T(Jₖ(B₁(Y), D₀(t Y,r)), b)       where Y = T(a,b).

For d = Z(p), substitution of r = t d gives
Hₜ r c(p) c(p*) = d by (3) and M d = c(p). The same holds at e
with r = t e. Conversely, for any datum X = Z(q),

    Hₜ r c(q) c(q*) = X   ⇒   c(t X,r) = α.                                        (5)

Indeed slot recovery gives equality of the changed first output with
c(q) = J(B₁(X)). Now apply (4).

For **any** closed U,V let

    P r = Θ (λx.Hₜ r (U x) (V x)),    Θ = G G,    G = λs f.f (s s f).

Unrolling gives P r = Hₜ r (U (P r)) (V (P r)). The two equalities
P (t d) = d and P (t e) = e cannot both hold, since P would be the
forbidden reader. Write b for a target among d,e where the answer
X = P (t b) differs from b. See [Escape](../formal/FrontierResearch/AxisWeight/Escape.lean).

Two conclusions follow.

1. Assume only the basic list links, correct U,V on selected data and
   diagonal reflection, meaning c(x,y) = α implies x = y. Then X lies
   **outside** the selected data. Otherwise correctness gives the
   premise of (5). Reflection would give t X = t b, hence X = b by
   cancellation. This produces an extra solution even though b itself
   is a solution. This is [Test.extra](../formal/FrontierResearch/AxisWeight/Test.lean).
2. For the actual search, (1) forces X to be selected. Equation (5)
   then gives c(t X,t b) = α without assuming reflection. The two
   arguments are unequal zeros since X ≠ b. This works for every n.
   They cannot be any eⱼ by confluence. Thus E compares these pairs
   just by their coordinates. Equality across two index pairs, even
   after reversing either raw pair, would force their indices to
   agree. This proves [Leak.infinite](../formal/FrontierResearch/AxisWeight/Leak.lean).

In particular the stronger feedback rule already forces **all selected
data to coincide** if the diagonal is reflected. This implication needs
neither (2) nor reflection of any other block.

## 4. Exactness and the fixed classes

Under exactness the diagonal is reflected, so selected data coincide.
Recover the first slot and apply exactness. Any two selected pairs
are E-related. Conversely if any two selected pairs are E-related,
(2) gives exactness. This proves the criterion, including the empty
selection. For proper S, [A095 §7](anchor-rows.md#7-application-to-every-proper-choice-of-s)
already excludes a different pair of return maps for the same C.
The new obstruction for full S is failure of exactness of C itself.

We can count even without exactness in the following cases. If two
selected data are different, every pair produced in §3 has label α.
By (2) each such pair and the diagonal must then belong to S, and
each such datum equals A. Thus if S omits the diagonal or contains
only finitely many E-blocks of **unequal zeros**, all selected data
coincide. This includes every finite selection modulo E. The finite
argument just removes at most one index for each listed block.

If S is nonempty and all selected data coincide at d, reversal preserves
S and fixes d. Take H = λa b.T(b,a) in (1). This has a target even
when no selected raw pair is E-related to its own reverse. The equation
on the left of (1) is exactly F X = X on **every closed input**.
Consequently F X = X iff X = d. This proves the count in
[Selection](../formal/FrontierResearch/AxisWeight/Selection.lean) and
[Main](../formal/FrontierResearch/AxisWeight/Main.lean).

| Selection in its own list | Kernel | Fixed classes of F |
| --- | --- | --- |
| One distinguished block | Exact | One, its datum |
| Both distinguished blocks only | Just those two blocks joined beyond E | One, A = B |
| Nonempty, finitely many blocks of unequal zeros, or nonempty with diagonal omitted | Selected blocks all joined, no other mergers beyond E | One, the common datum |
| All pairs | Both return laws, inexact kernel | Exactly the distinct Z(p) with Z(p) = Z(p*) |

For the last row (1) applies since the diagonal is selected. The
infinite family of unequal zero pairs with label α follows from §3
if two data differ. If every datum is the same, take
(Ω e₂ₙ I, Ω e₂ₙ δ) instead. Slot recovery gives the label equality,
and zero cancellation again distinguishes the pairs up to reversal.
These are **infinitely many original blocks**, not infinitely many
fixed classes. If all data coincide the count is one. We have no
general numerical count for the full selection after the mergers.
In particular the proof that A = B for the two-block selection does
not transfer to a differently generated list.

For every selection the joint law excludes fixed points off D. A slot
has a head normal form after unfolding, so no unsolvable is fixed.
For empty S there is no instance of (1). The criterion still gives
exactness. We do not infer a count from (1) in that case.

## 5. Controls and failed inferences

* The positive case with one selected block gives (3) and (4) and
  has the joint law. There are no two different selected data for
  §3. The data law fails at the other distinguished block.
* Selecting both blocks was previously conditional on A ≠ B.
  [The earlier failed priority](anchor-rows.md#5-a-smallest-incorrect-join-and-a-failed-priority-rule)
  is consistent with the new result. Every order satisfying the
  search rules forces A = B for this S. Full selection gives a
  separate negative control for inferring exactness from the laws.
* With the same list, the old pair M,N gives both data answers even
  off S. Its joint law holds exactly on D. Its reversed map
  X ↦ T(N X,M X) still has countably infinitely many fixed classes
  outside D by [A095 §4](anchor-rows.md#4-the-count-and-the-controls).
  Indeed for P₀ x = T(N x,M x) and h = λs t.P₀(s s t), each h h eᵢ
  is fixed by unfolding. The earlier minimum-join argument uses only
  literal printing at tags 1,2, unchanged here. The pending last
  normal form eᵢ distinguishes indices. Comparing two exposed slots
  would give a smaller comparison of the inputs at tag 2, or a
  smaller comparison to a printed datum. That excludes both
  coincidences. The new count for U,V never uses M,N as a joint
  return on all inputs.
* A constant H giving one target for every r cannot test the other
  target in §3. Its first target still solves the equation at the
  second parameter. More generally (5) controls equality **at a
  datum**. The modified output need not be a datum. Applying a
  retraction to that output can undo the change. This is exactly
  where using (1) for arbitrary return maps would fail.

## 6. What every solution would have to do

Now discard the list and (1). Assume any exact C and retraction R
onto D, in particular any solution of C016. Fix a closed binary
operation m with m X Y in D whenever X,Y are in D. No condition is
placed on its other inputs. Let w be the [universal sequence](zero-return.md#3-one-sequence-chosen-before-the-maps)
of A083. It can be fixed **before** C,R,m. Its members are distinct
zeros. Every computably enumerable test missing an entire β-class
fails at all sufficiently late members. The choice need not be
effective.

**Necessary condition.** There is a single a₀ in D such that for
every closed b ≠ a₀ and all sufficiently large i there are Xᵢ in D
with

    Xᵢ ≠ b,    Yᵢ = Z(wᵢ Xᵢ, wᵢ b),    m Xᵢ Yᵢ = Xᵢ.                               (6)

For fixed b the Yᵢ lie in pairwise disjoint proper two-cycles under
L. The cutoff can depend on b. There is no assumption that b belongs
to D. If m A Y = Y on D then Xᵢ ≠ A as well. If m X A = X on D
and b belongs to D, b itself solves the same equation with Xᵢ
replaced by b. So (6) is an additional solution in this case.

**Proof.** Use the same fixed point term Θ. With t and r supplied
separately form

    Q(t,r) = Θ (λx.m (R x) (Z(t (R x),r))).

Thus Q is a closed operation. Unrolling shows its value is in D.
Since R fixes D, this value X satisfies m X (Z(t X,r)) = X. Put
a₀ = Q(λx.I,I). For each b the test Q(t,t b) = b is computably
enumerable by searching for a β join. If b ≠ a₀, it misses the
entire class of λx.I. The use of a separate r ensures the constant
case by direct conversion, without assuming any uniqueness of fixed
points. Apply the [sequence theorem](../formal/FrontierResearch/ZeroReturn/Sequence.lean)
and take Xᵢ = Q(wᵢ,wᵢ b).

The two arguments of Z in (6) are different by zero cancellation.
Neither can be I or δ. Exactness and slot recovery therefore compare
this raw pair only by coordinates. In particular L Yᵢ ≠ Yᵢ and
comparison at i,j in either order recovers wᵢ = wⱼ, hence i = j.
If Xᵢ = A and A is a left identity then (6) would give Yᵢ = A,
contrary to L A = A. The right identity assertion uses the diagonal.

[Responses](../formal/FrontierResearch/AxisWeight/Responses.lean)
implements Q by passing two identity maps to the earlier fixed point
term, ignoring the second argument. The statement with a retraction
is General.allExcept and the version with the two laws is
[General.required](../formal/FrontierResearch/AxisWeight/General.lean).
The existence of an m with both identities at A follows under C016
by the separate [ordinary argument of A062](open-labels.md#7-consequences-and-controls).
That argument chooses two copies of the same anchor. It does not
supply an operation with two different identities.

As a control the first projection m X Y = X maps D × D into D.
For it one may reuse any X in D different from b at **every** i in
(6). It lacks the left identity when D has more than one element.
Disjoint cycles of the second arguments do not, on their own,
separate the Xᵢ. Neither (6) nor the identity laws prove the
cancellation used in §2.

## 7. Evidence and next question

The [proof revision](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/899af0eefa159af2200db2a6ecebce4f1e8d3215)
contains 12 modules in [AxisWeight](../formal/FrontierResearch/AxisWeight/).
Clean clone on Lean 4.33.1, one worker. Build and kernel replay
passed. I read the statements and checked all 90 theorem reports.
Five use no axioms, one uses only propext, 58 use propext and
Quot.sound, and 26 use those two and Classical.choice. No placeholders
or custom axioms. These are checks by the author.

* Main.atMostOne, Test.collapse, Leak.infinite and Main.every use the
  [Search hypotheses](../formal/FrontierResearch/AnchorRows/Feedback.lean)
  for the relevant selection. Test.extra uses basic links, diagonal
  reflection, answers on selected data and two distinct selected
  data. Main.criterion, Main.two, Main.one and Main.singleCount also
  use Table.Tape and Table.Subrow for the printing argument (2).
  The ordinary A095 program construction supplies the search and
  printing hypotheses. Its existence is outside these Lean checks.
* General.required has no list hypothesis. It assumes exactness,
  the two laws, a universal sequence and the range property of m.
  The imported sequence theorem supplies the sequence. The unit
  construction from A062 is not a premise of General.required.
  The fixed classes for the earlier M,N control use the ordinary
  argument cited in §5. No bounded computation decides an inequality.

To repeat the Lean checks from the formal directory of a fresh clone,
run the following in a shell.

```sh
set -e
export LEAN_NUM_THREADS=1
lake env lean --version
lake build +FrontierResearch.AxisWeight.Main +FrontierResearch.AxisWeight.General
for unit in Guard Nested Insert Diagonal Term Escape Test Leak Selection Responses General Main
do
  mod="FrontierResearch.AxisWeight.$unit"
  lake env leanchecker "$mod"
  { printf 'import %s\n' "$mod"
    awk -v m="$mod" '/^theorem / {print "#check " m "." $2; print "#print axioms " m "." $2}' "FrontierResearch/AxisWeight/$unit.lean"
  } | lake env lean --stdin
  printf 'Verified %s\n' "$unit"
done
```

From a clean committed repository root use
`python3.12 scripts/reproduce.py --output "$fresh_output_directory"`
for the separate repository checks. Its default formal status is
NOT_RUN. The issue records the exact head, reproduction and handoff.

**Next question.** Under the arbitrary return laws, can one construct
a single m mapping D × D into D for which (6) has no solution for
infinitely many i at each of two distinct targets b? This would
contradict the single exception in §6. Applying R after the insertion
in §2 gives no such guarantee. A different classifier or an argument
about what R can erase is still needed.
