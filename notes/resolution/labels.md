# Recovering labels under a single decoder

26 December 2026 · [Question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-8070462587) · [Initial test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-8070597633)

## 1. Statement

Consider the [one-class example](distance.md). Write H for the
inlined H₀ and d for the recovery depth of that note. Keep the
same normal Q, D′, and for **each closed normal t** set

    B(t) = λx.x D′ Q t (x x)          V(t) = B(t) B(t).

These have one initial redex. The same reduction as for V = V(I)
gives V(t) →* H(V(t)) leaving the label untouched. Every V(t)
belongs to the unique closed fixed class.

**Claim.** For every fixed X in this class and every h ≥ 0,

    { t closed normal | ∃ k ≥ 0, d(Hᵏ(X), V(t)) ≤ h } is finite.    (1)

The assertion remains true for all reducts of the indicated
sources by monotonicity. Hence even allowing arbitrarily many
fresh applications, and even with labels that all unfold at the
same speed, the required depths are unbounded. The [priced
selector](reverse.md) uses different initial decoders and gives
a computable estimate for that family. Here we only need finitude.

[Section 7](#7-arbitrary-programs-as-labels) removes the
normality and fixedness assumptions and gives an exact equality
test for the calls over a context of free names.
[Section 8](#8-the-exact-cost-of-a-change) computes the cost
of a switch in terms of the entries. [Section 9](#9-there-is-no-effective-choice-of-expensive-labels)
shows why the many labels of high cost do not yield an
algorithm for selecting even one above a given threshold.
[Section 10](#10-why-listing-every-label-still-misses-solutions)
shows what goes wrong when the table lists just one family.

**Route.** Read the label through a sequence of list fields. Strip
a field by choosing the old input or a print. This may introduce
an arbitrarily large table index. We will preserve the width of
the remaining display at that switch. The extra fields printed
with a large index will then limit which indices can be reached
without any fields left. The base case must handle arbitrary
terms at bounded width.

## 2. Finite displays

Use f,g,t₀,S, the old wrapper a x and the two prints U(t), W
from [the construction](distance.md#2-a-table-inside-a-list).
The letter t used as a parameter in a print denotes an iteration
index, unrelated to a label in (1). Open the list binder at a.
Call the following presentations finished. The templates in
different positions may each have been reduced internally.
In f and g this only affects the raw prints. The free name a
occurs once in each template, at the head of its print wrapper.
Indices and payloads at the nodes contain no free a. They can
have arbitrary internal reductions. For the open exteriors used
below also allow a fresh name z distinct from a in payloads.

    Stage = f′ f″ g′ s (a u) Tail
    Tail  = g′ f′ g″ s   or   Stage Tail
    Field = Ω (λa.Stage).

Here primes allow independent reducts of the indicated templates,
s is a reduct of an index tᵢ, and u can be any closed term
or the indicated open payload. In a display require closed
payloads, including at the selected nodes.
Every stage has exactly one wrapper at its own node. Its tail
lists its children and ends in one terminal g′ f′ g″ s. Width w
counts **all** nodes. A stage with its whole tail therefore has
7w free occurrences of a, four at the node and three at the end
of its child list for each node. Matching a field requires at
least one node.

A front uses the five head supplies of a stage, and a back uses
the three supplies of a terminal. The former adds a child with
the old wrapper, the latter appends a child to the list. In
particular each adds one node. Neither requires work in a payload.
A stage has no abstraction reduct. Its deterministic weak head
path never runs out of arguments and returns to five after each
front. Thus a nonempty tail has a permanent outer application,
meaning that its operator has no abstraction reduct.

We use two consequences.

* In any reduction from a finished stage to a finished stage the
  width cannot fall. Factor the reduction by [weak head
  factorization](../../formal/FrontierResearch/WeakHead.lean#L284).
  The initial weak head prefix must end with five arguments.
  It therefore performs complete fronts. The suffix contracts
  inside the head abstraction and its arguments. The tail of
  a nonempty child list remains a permanent application at its
  root and its parts reduce separately. A terminal either stays
  a terminal or takes a whole back before it can have the latter
  shape. Indeed at each earlier stop its immediate operator has
  an abstraction reduct, which cannot reduce to an operator
  with none by confluence. Conversely the nonempty list cannot
  become a terminal. Recursion over the target child lists proves
  the assertion. This argument factors supplies before work under
  partially supplied binders.
* One **wave** extends a full parallel development. Develop the
  children of every initial redex and contract that redex. Conclude
  the partly executed front of each old stage and back of each old
  terminal, doing inner completions first. This gives another
  finished field of width 3w. The templates themselves still have
  the same exterior. Their payloads may change. The old wrappers
  each persist once. No new front or back has to be started.

An (h,c) display of t consists of h finished fields of unrestricted
width followed by zero or more finished fields of total width at
most c, then the literal V(t). Each field specifies a node with
the rest of the display in its payload. There is no condition on
its position among the children. A hit from A means A reduces
to such a display.

A depth h reading of V(t) gives an (h,0) hit. For each open
exterior in the reading, continue its reduction from H(z) to
finitely many waves of H(z), keeping the hole z free. This is
possible by cofinality of full developments since each wave
extends one, or directly by projecting the remaining steps
over successive waves. The old z persists at one node.
Fill it by the next reading and repeat. No work is needed
inside V(t).

For later use take a wave through a whole display. In each
selected payload perform the wave for the rest. At the bottom,
ΔV(t) is just its first head step, so continue this to H(V(t)).
This adds a last field of width one. The result extends the full
development of the display and has parameters (h,3c+1). Thus
from any p-round advance of a display one may reach the result
of p such waves. Indeed a first parallel step can be continued
to the first full development and then the first wave. Project
that continuation over the remaining p−1 steps and induct.

## 3. Switching without increasing width

We need a narrower kind of free work than in the table proof.
Call a term risky when either

* it starts with one lambda and the head of the body is that
  bound variable applied to zero or more arguments, or
* it starts with at least three lambdas and after all its initial
  lambdas the head is the first bound variable, again with any
  number of arguments.

Call a side safe if no substitution for its free names followed
by any reduction can produce a risky term. A free contraction
here requires a safe operator or a safe operand. Safety is closed
under substitution, renaming and reduction by construction.
Thus if P reduces freely to Q and arbitrarily to R, then R
reduces freely to a reduct of Q. Use the residual square on
parallel steps and then the rectangle, exactly as for [free
delivery](heights.md#3-printing-without-opening-the-bottom).
This is a sufficient condition on the steps we take. We never
need a decision procedure for safety.

The deliveries from the unprepared table remain free.

* Any box with two unused binders is safe, whatever is inside.
  The two selectors π, σ are safe. They have two binders and a
  fixed variable head. The same test applies to E, tᵢ and the
  translated Scott numerals. Reducing inside the arguments of
  their head variables cannot add a binder ahead of that head.
* In tr, the argument for each translated supply is boxed. To
  remove boxes use π twice. At a handler in the code fold use
  the two boxed children for an application or the boxed
  abstraction for the first argument of D₀. In the latter
  case the second argument is the newly bound variable of the
  **result**, never supplied during the fold. The final supply
  for j has argument E. The two supplies to E in restoration
  have boxed arguments.
* In G G nᵢ the stream maker G has three binders and a fixed
  head at its **third** variable. Use its safety, then that of
  nᵢ. The iteration maker D has two binders followed by a box
  with head Ω applied to a list. No reduction there produces
  a head at its first variable. Thus D D is allowed. Supply
  the resulting iteration map and Tail only with boxes.
  For tᵢ M box(y) use safety of tᵢ and then of the box.
  In a cell use π or σ to choose, followed by two supplies
  to that selector. The selector itself is safe initially
  and the last argument is the boxed tail.

Consequently U(tⱼ) delivers Hʲ(xⱼ) and W delivers x₀ freely.

In contrast both sides of each stage start f′ f″ and each
terminal start g′ f′ are risky, even with arbitrary internal
work. So are both halves of V(t), and these halves are normal.
The stutter of Ω is harmless. Hence **free reductions preserve
the displayed parameters (h,c) and the literal bottom label**.
They cannot start any front or back. All other work in a field
is inside templates, indices or payloads. At a selected payload
apply the same argument recursively.

Suppose H(Y) reaches a display with a first field. At the selected
node of that field the wrapper contains a closed payload u.
By the [unfinished bracket argument](distance.md#5-preparing-finitely-many-entries-at-once)
either Y →* u or a raw print reduces to u. In the latter case
project the free delivery over this very reduction. Thus for
some j ≥ 0, Hʲ(xⱼ) reaches a free reduct of u, still displaying
the same remainder. Use j = 0 for W. This step does not depend
on the width of the field removed or on having recognized all
the other prints.

## 4. One source at bounded width

For **any fixed term A**, possibly open, and each c, only
finitely many t have a (0,c) hit from A. We give the argument
since the templates here have live payloads and a different
number of arguments from [the earlier width test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dce106aa6728b43870783176c4d4f3ebb250bf59/notes/moving-stop.md#3-arbitrary-sources-at-bounded-depth).

First, there are only finitely many literal V(t) reachable
without fields. If there is even one, A reaches a permanent
application Ω L by unfolding it. By weak head factorization
a finite prefix of the deterministic head path reaches a
permanent application. Indeed at the factoring stop the
operator must reduce to Ω. If it had an abstraction reduct,
confluence would give one for Ω. All later head steps stay
inside this operator, which still has no abstraction reduct.
A factorization to V(t) must therefore stop **earlier**, as
its operator is an abstraction. At each earlier application
stop the right argument can reach at most one B(t), by
normality and confluence. This also covers c = 0.

A hit with a field has a permanent outer application. At the
first such stop the two parts reduce independently, so the
right argument there must reach a list abstraction. Its first
weak head abstraction is determined. Open it at a. We show
that from the resulting stage input M only finitely many
early payloads can supply the next selection at width ≤ c.
An early payload need only **reduce to** the selected payload.

If M has no finished completion we have nothing to count.
Otherwise choose one path M ⇒ᵖ S to a finished stage, with
no bound on its width. Set N = c·3ᵖ. Take a finite weak head
path from S through N fronts to S⁺. It ends at width greater
than N. Lift that path back to M, preserving the p rounds.
Indeed for one parallel round from M to S, [WeakHead.split
and Inside.postpone](../../formal/FrontierResearch/WeakHead.lean#L262-L282)
give a weak head path from M to a stop T followed by one
internal parallel step to S⁺. First split the original round
into its head path and an internal step, then postpone the
internal step past the chosen head path. Repeat backwards
through all p rounds to obtain M →head* T ⇒ᵖ S⁺.

If T reached a finished S′ of width ≤ c, the [parallel
rectangle](../../formal/FrontierResearch/Directed/Budget.lean#L45-L56)
would give a p-round advance of S′ that is also a reduct
of S⁺. Continue it to p waves from S′. This yields a finished
reduct of S⁺ of width at most N, impossible by §2.
By determinism, every successful factorization must stop
strictly before T.

It suffices now to factor any successful path from M. Only
finitely many five-argument stops precede the bound. At each,
use the fourth argument for the root wrapper. Its deterministic
head path to a variable head a with one argument gives one
early payload. For a selection below the root, the last
argument must reach a nonempty tail. Take its first permanent
application, just as above. Its two parts give one child stage
input and the rest of the tail. Repeat along the tail or in
the child with the reduced width budget, reserving a node
for the root and one for each skipped child. This recursion
is finite. The stage argument reserves its root before
recursing on the tail, and the tail argument can use the
same remaining budget on its first child but less on the
rest. Only inputs admitting the required completion matter.
This proves finitude of the early payloads, without deciding
which inputs succeed.

Any selected payload in the first field leaves total width
at most c−1. Apply induction on c to each of the finitely many
early payloads, prepending the path to the selected one.
Together with the case without fields this proves the assertion.

## 5. An infinite table and arbitrary switches

Set Z₀ = X and Zⱼ₊₁ = xⱼ for j ≥ 0. For every h,c,r ≥ 0
we prove that only finitely many labels have an (h,c) hit
from **any** of the sources

    Hᵏ(Zᵢ)           with k ≥ 0 and i ≤ k+r+1.                     (2)

The finite slack r avoids putting any fixed bound on the table
index at a switch. Induct on h allowing arbitrary c and r.

For h = 0 induct also on c, allowing arbitrary r. At k = 0
there are at most r+2 sources, so §4 applies. For k > 0 no
literal V(t) can occur at depth zero, since the outer operator
Ω has no abstraction reduct. A field therefore has to be
removed and c ≥ 1. By §3 the remaining display is reached from

    Hᵏ⁻¹(Zᵢ)        or        Hʲ(Zⱼ₊₁) for some j ≥ 0.             (3)

Each is allowed by (2) with slack r+1. Apply the smaller
width bound c−1.

For h > 0 and k > 0 use (3) and apply induction with h−1,
c and r+1. For k = 0 fix one of the finitely many i ≤ r+1.
By fixedness choose p and a comparison

    Zᵢ ⇒ᵖ W ←* H(Zᵢ).

Project the given path from Zᵢ to a display over these p
parallel rounds. Thus H(Zᵢ) reaches a p-round advance of
the display. Continue to p waves by §2. This gives an (h,d)
hit from H(Zᵢ), where d is obtained from c by p iterations
of b ↦ 3b+1. Now remove the first unrestricted field by §3.
Use induction at h−1 with width allowance d and slack i,
which admits both Zᵢ and all the switched sources Hʲ(Zⱼ₊₁).
The comparison and d were fixed before varying the label.

This proves (2). Take c = r = i = 0 and union over the
finitely many exact reading depths from zero to h to obtain (1).

The same finiteness holds for k still uncontracted applications
of λx.H(x) to X. One parallel round inlines all of them.
Project the reduction to an (h,0) display over this round
and finish one wave as in §2. This gives an (h,1) hit from
the inlined source, already covered by (2). Again take the
finite union over the permitted reading depths.

## 6. Checks and limits

The [two Lean inputs](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-8070597633)
test whether a narrower projection still admits arbitrary boxed
payloads and whether switches to unbounded indices invalidate
the induction. From `formal/` build
`lake build FrontierResearch.Recurrence`, then pipe the two
fenced inputs separately to
`LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true -j1 --stdin`.
The SHA-256 values with final newline are

* `a8ecbe67c51c5bf841db2ddb2dbc52d000f8384869871629f71f7168dac49b77`
  for `BudgetLookup.project` and `boxOK` on lambda terms.
* `cac69734c5968365dbdb8d3d7e65bb027a2a0eb41128b4a0f063d5a9cefab970`
  for `LabelBudget.targets` on a relation of hits satisfying
  the stated hypotheses. Use label size for its last index.
  Only finitely many closed terms up to bound renaming have
  bounded size.

Run `python3.12 -B experiments/resolution/label_width.py`
from the root. This checks 30 lookups, six iteration depths,
widths 1,3,9,27,81 and 8,640 finite index cases. The Lean
and Python tests do not establish the entire argument about
arbitrary sources, lists or labels.

**Limit.** Each depth to an individual target is finite by
[the one-class argument](distance.md). The bound obtained by
fixing one target in [the shift test](shift.md) is consistent
with (1). For a separation proof one would need a reason to
recover infinitely many labels at **one bounded depth**, or a
different obstruction. Varying the depth after seeing a label
can never give that contradiction here.

## 7. Arbitrary programs as labels

The argument admits two strengthenings. Neither needs a
normalization test on the label. Work also over a fixed set
of free names Γ, opening each binder in a disjoint extension
Γ + 1 and lifting the surrounding terms. Write [t]
for the β-class of a possibly open term. Call it a **closed
class** if it has a closed representative. This is equivalent
by confluence to t having a closed reduct.

1. For any given starting term X and h, only finitely many
   classes [t] can occur in (1). Here X need not be a fixed point,
   and t can diverge.
2. There is a finite set Eₕ of closed classes **independent
   of s** such that, for arbitrary s,t and k ≥ 0,

       d(Hᵏ(V(s)), V(t)) ≤ h   implies   [s] = [t] or [t] ∈ Eₕ.   (4)

   For open terms in d, allow the common free names, still
   requiring the open equation at an additional fresh variable.
   Use the inlined fields in (4).

The second assertion says that at fixed depth the same finite
set catches every change to a different label class, regardless
of which label was present at the start. In particular we get
the following **exact kernel** on open terms.

    V(s) =β V(t)    iff    s =β t or both classes are closed.       (5)

The reverse implication follows immediately from substitution
and the singleton theorem. For the forward implication it
suffices to prove the switch bound for **displays of a class**
and obtain one such display of [t] from V(s) whenever the calls
are convertible. This allows the two copies of t to change.

A common reduct need not give a literal reading of an open
target. Take s = I and t = (λx.I) z. Then V(t) reduces to V(s).
Yet every open reduct of Hⁿ(w), with w fresh, keeps w once
by [the exterior argument](distance.md#4-reading-a-literal-term).
Filling this hole by V(t) would leave z free. V(s) is closed,
so d(V(s), V(t)) is infinite.

### Independent work in the two halves

Use a more general bottom B(u) B(v) where u =β v =β t.
A display with this bottom records the **class** [t].
Change the first clause of the risky shape in §3 to require
at least one argument at the bound head variable. Thus I is
now safe. The box and lookup proofs still apply. The stage
starts and the new bottoms still have both sides risky.
Under free work, a bottom can only change its two labels by
reduction, independently. When a full development is required,
it contracts the root and develops both labels. The resulting
term continues to H(V(Δv)), by exactly the decoder computation
in [distance §3](distance.md#3-exhausting-the-fixed-class).
The label from the operator half is discarded and the operand
half supplies both new copies. Thus the wave statement persists,
including the width 3c+1.

In §4 the right argument at an early application stop can reach
B(v) for at most one **class** of v. Two such reducts must
join by confluence, and the head under B's binder is the bound
variable, retaining v in its third argument. This replaces
normality. The bound on early stops and the rest of §4 are
unchanged. All assertions about a closed payload now mean
closed relative to the fixed free names. The labels of the
list binders and every pending parameter are fresh for them.

### Arbitrary sources

For displays using general bottoms, prove the following
statements together by induction on h, allowing every c,r.

* Each **one** term A has only finitely many classes of (h,c)
  hits.
* The sources in (2), for any fixed X, have only finitely many
  such classes altogether.

At h = 0 use §4 and the subsidiary induction on c of §5.
For positive h and a fixed A, take any one hit from A in
p rounds with result D, if a hit exists. Project the path
to a competing display over these p rounds. By §2, D
therefore reaches a display of the competing class, with
h unrestricted fields followed by total width at most d,
where d depends only on c and p.

A selected node in the first field of that new display is
either descended from a node in D's first field or from a new
print. To see the precise direction, repeat the mutual
induction of §2 on the target stage and its tail. In factoring
to a stage, complete fronts produce a new payload from U at
the level index. The old payload moves into a child. The
fourth operand of the last five-argument stop then reduces to
the observed wrapper. At a terminal a complete back introduces
a payload from W. A nonempty tail splits into two independent
reductions. This proves that each observed payload is reached
by **forward** reduction from a prior payload, U(tⱼ), or W.
Internal work in a template or index is allowed. At a supply
use the original index first and reduce it in the copies.
No branch is required to remain in its original position.

Consequently the remaining (h−1,d) hit is from one of
finitely many earlier payloads or, by free projection,
from Hʲ(xⱼ) for arbitrary j. The two induction hypotheses
cover these alternatives, using slack zero for the latter.
This proves the first assertion. For (2), k = 0 now uses
this first assertion on finitely many terms. For k > 0
remove a field and use the argument of §5. This proves the
second assertion. In particular X need not have a fixedness
certificate. Taking c = 0 and the union over exact depths
proves strengthening 1.

### A uniform bound on changes

We check one extra detail of the decoder. From B(u) B(v)
the first root contraction gives B(v) D′ Q u (B(v) B(v)).
The remaining path to H(V(v)) can be taken **free** in the
modified convention. Use D′ as the safe argument to B(v)
and to D′. In the next supply Q is safe. Indeed Q starts with
exactly the guard binder and the binder of the field argument,
with the guard at the variable head. After Q is supplied, the
remaining four binders of D′ are unused. The outer one is
therefore safe even when it is the last one. Use the safe I
in Q I and in each step removing a guard. Finally λx.H(x)
is safe since its body has the permanent operator Ω under
every substitution and reduction. This gives the last supply
without touching the new call. An unused binder alone is
sufficient here because neither risky shape can ever have
an unused first binder.

We show that every (m,0) hit from Hᵏ(V(s)) with a label
class different from [s] is a hit at some **strictly smaller**
number of fields from one of

    Hʲ(xⱼ),   j ≥ 0.                                               (6)

Indeed for k > 0 the outer field rules out a bare bottom.
At its selected node, §3 either gives (6) or removes one
field from both the display and the source. Continue in the
latter case. At k = 0, before the first root step one can
only work in the two labels. This cannot produce an outer
field or a different label class. Thus the root has fired
on some B(u) B(v) with both labels reducts of the current
one. Project the free continuation just proved over the
path from that step to the display. H(V(v)) now reaches a
free reduct of the display with all parameters preserved.
Again we must remove one field. If the switch has still
not occurred we are back at a call for the same class and
a strictly smaller display. At zero fields a switchless
change is impossible.

More precisely, let R(i,d) be the classes of (d,0) hits
from the bare xᵢ. We can take

    Eₕ = ⋃ { R(i,d) | i+d < h }.

Starting from (6) with at most h−1 fields remaining, strip
fields until the outer exponent first reaches zero. Either
it decreases by one or a new print resets it to its index.
A positive exponent precludes a bare bottom. After the last
reset to i, including the initial print if necessary, reaching
xᵢ therefore consumes i fields. At most h−1−i remain. This
proves the bound, even though a previous index may have been
arbitrarily large. Each R(i,d) is finite by the single-source
argument. The proof supplies no algorithm for deciding when
all classes in R(i,d) have been found.

The classes in Eₕ have closed representatives.
Every source in (6) is closed, and all selected subterms sit
under binders chosen fresh for the label names. Thus a name
free in either bottom label would still be free in the entire
display. This proves the bound for display hits. A literal reading
can be completed to such a hit at the same depth as in §2,
yielding (4).

Finally, if V(s) and V(t) join in p rounds on the t side,
continue from the join to p waves starting at V(t), inlining
one new field on each wave as in §2. This gives a (p,0) hit
from V(s) of class [t], even if neither original label has
a normal form. Interchanging the two arms gives a hit for
[s] as well. If the classes differ, the preceding paragraph
puts both in closed classes. This proves (5).

For example, V(z A) and V(z B) at a fresh name z agree
precisely when the closed arguments A and B agree. Yet
for each **closed** substitution for z, the two results
always agree. In particular λz.V(z A) gives an injection
of all closed classes into the fixed points of
λf z.H(f z). No rule inferring an open equation from its
closed instances has been used. The original closed H still
has just one fixed class.

The [additional Lean checks](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-8091409548)
cover the prefix bound given the stage laws, the revised free
projection, the decoder after the first root step, and marked
subterms lifted through fresh binders. The final index bound
assumes the two field-stripping rules. They leave the stage
laws and the full argument above to ordinary proof.
The Python control in §6 also tests both orders of two distinct
reducts of one open label containing Ω.

## 8. The exact cost of a change

Fix a closed target label t. At depth n require the bottom to
be at the **old site** in an actual open reduct of Hⁿ(z), as
in [distance §4](distance.md#4-reading-a-literal-term). Permit
the bottom B(u) B(v) with u =β v =β t. Call this a reading
of the class of t. Let ρ(A) be the least depth of such a
reading reachable from A, or ∞ if none. For normal t we have
ρ(A) = d(A,V(t)), since both u and v can be reduced to t.
A choice of an arbitrary node of a display in §2 would not
justify this identity.

Put

    C = 1 + minⱼ (j + ρ(xⱼ)).                                        (7)

For every X in the unique fixed class and every k ≥ 1,

    ρ(Hᵏ(X)) = min(k+ρ(X), C).                                      (8)

For any closed s with s ≠β t we also have

    ρ(V(s)) = C.                                                     (9)

Thus the cost of changing labels is independent of the old
label, even when it diverges. Starting already at the target
class instead gives cost zero at k = 0 and min(k,C) for
positive k. The complete table includes V(t) literally, so
C is finite here. Its computation from t is a separate issue.

**Preserving the site.** Under the modified rule in §7 a
free reduct of a reading is a reading of the same class and
depth. At the marked pair only the labels can change. Outside
it, carry the free steps back to the open exterior as ordinary
steps, by induction under the binders. A new redex across
the boundary would require the current marked pair to be an
abstraction. A contraction above it substitutes normally in
the open term, with all copies marked. The open exterior of
the table keeps exactly one such site. There is no need to
prove that the exterior steps are still free after replacing
the marked pair with a variable. In particular this argument
works before a list is finished.

**Lower bounds.** H(Y) cannot reach a bare pair since Ω does
not reach an abstraction. Suppose it reaches a reading at
depth n+1. At the old wrapper of the **target** exterior the
payload is a depth n reading. On the source side that occurrence
has a forward path from Y or a raw print, by the
[bracket argument](distance.md#5-preparing-finitely-many-entries-at-once).
In the print case project the free delivery over this path.
By preservation we obtain a depth n reading from Hʲ(xⱼ)
for some j. The back print uses j = 0.

Strip the k fields of (8). If no switch occurs the depth
is at least k+ρ(X). At a switch the remaining source is
Hʲ(xⱼ). As in §7, strip until the exponent first reaches
zero. After the last switch before this stop, the remaining
source xᵢ with depth d satisfies i+d less than the original
depth. Hence the original depth is at least C.

For (9), before the first root step V(s) cannot yield a
different label class or an outer field. Project the free
continuation of §7 over the path after that root step. This
gives a reading of the same depth from H(V(v)) for a reduct
v of s. Strip a field. In the absence of a switch we are back
at a call for the same old class with one fewer field. Thus a
switch is forced. In particular any change at depth n gives

    a reading at depth d from some xᵢ with i+d < n.                  (10)

Neither this implication nor the lower bound in (8) needs
exhaustiveness of the table.

**Upper bounds.** Keeping all the old sites gives k+ρ(X)
when finite. To attain the other bound, start at Hᵏ(X) with
k ≥ 1. Follow j successive fronts into the new first children,
on the source and on H(z). At level j take one more front
on the source and one back on the open side. As in the
[lookup calculation](distance.md#4-reading-a-literal-term),
the incoming Hᵏ⁻¹(X) and W can be joined in the new child,
since they are convertible. Deliver Hʲ(xⱼ) at the site
opposite z and take any reading from xⱼ at depth d. This
realizes 1+j+d. It proves (8) and gives the upper bound
in (9) by first unfolding V(s) to H(V(s)).

The upper argument uses X =β W. In particular (8) does not
assert an upper bound C for every spelling X **before**
the first application. [Distance §6](distance.md#6-every-base-point-and-every-depth)
gives arbitrarily high initial values for the target I.

## 9. There is no effective choice of expensive labels

A procedure which, given h, always finds a closed normal t
with d(X,V(t)) > h would look weaker than an effective
estimate on **all** labels. In fact even that procedure is
impossible for the table. The obstruction holds for any
operator with the same agreement on closed labels.

Here F is any closed operator. Fix closed normal Q with
Q I →* F and use D′, B(t), V(t) of §1 with this Q.
Allow all closed t. Fix **one** closed source X. Say R
is a set of correct lower bounds if each (h,t) in R has
h a natural number, t a closed term, and

    d_F(X,V(t)) > h.

There is no requirement that t normalize. Infinite prices
are permitted. The following three conditions are equivalent.

1. V(t) =β X for all closed t.
2. d_F(X,V(t)) is finite for all closed t.
3. For each computably enumerable set R of correct lower
   bounds the first coordinates are bounded.

To deduce (1) from (2), use fixedness of each target. A
reading gives X =β Fⁿ(V(t)) =β V(t).
If (2) fails, pick such a t and enumerate all pairs (h,t).
Thus (3) implies (2). The work is (1) implies (3).

### Finishing with a label that has moved

Let Δ denote full development, with Δ⁰ the identity. We have

    ΔV(t) →* F(V(Δt)).

Both labels develop, the root fires, and the remaining
decoder steps use neither label. Consequently a comparison

    V(t) ⇒ᵖ W ←* X

gives a literal reading of V(Δᵖt) from X at depth p.
Use [completion in a context](shift.md#2-completing-a-path-to-a-literal-call)
with the changed label at each induction step. The new
call is still an application, so the substitution identity
at the next step still applies. No bound on the other arm
of the comparison is needed.

This need not be a reading of V(t). The following construction
keeps the result of a program protected until after the p
rounds, even though p will be computed using that very program.

### A program that inspects its own finite comparison

Suppose (1), and suppose R as in (3) has unbounded first
coordinates. For a program number e, form a closed term Sₑ
simulating program e on input e. Allow two answer types.

* A stop flag makes Sₑ reduce to Ω = (λx.x x)(λx.x x).
* A return flag with the syntax of a closed t makes Sₑ
  reduce to a **normal** G(t) with G(t) I →* t literally.

Use an ordinary universal interpreter on numbers with the
[syntax fold](heights.md#3-printing-without-opening-the-bottom).
Take G(t) to be λj with every application of t prefixed by j.
On receiving code(t), reduce λj.code(t) (λa b.j a b) I under
the binder to get G(t). This is normal even for divergent t.
Removing only the inserted I guards restores the exact t.
The map from e to the **text** of Sₑ is total computable.
No behavior is required of Sₑ on a nonterminating computation.

Use the following program on input e.

1. Form the syntax of Sₑ. Search by dovetailing for a finite
   comparison V(Sₑ I) ⇒ᵖ W ←* X. Fix the first one found.
2. If Δᵖ Sₑ starts with an abstraction, return the stop flag.
3. Otherwise enumerate R until some (h,t) has h ≥ p. Return t.

Let b be the index of this program and run it at b. The
search terminates by (1) and confluence. It needs no prior
evaluation of Sᵦ. Step 2 cannot return the stop flag. That
would give Sᵦ both an abstraction reduct and a reduction to Ω,
contradicting confluence since Ω reduces only to itself.
Thus the program returns a t as in step 3. No development
through p has exposed an abstraction
of Sᵦ since such a binder would persist. It follows that

    Δᵖ(Sᵦ I) = (Δᵖ Sᵦ) I →* G(t) I →* t.

Here the first reduction uses confluence and normality of
G(t). The finishing argument applied to step 1 now gives a
reading at p, by reducing inside every copy of the label.
This contradicts d_F(X,V(t)) > h ≥ p and proves (3).

### Consequences for the count

If F has finitely many closed fixed classes, all V(t) agree by
the [closed range argument](nested-guards.md#2-a-source-of-changes-in-each-late-image).
Thus for X = V(I), **any** computably enumerable family of
valid strict lower bounds with unbounded heights would prove
infinitude. The same holds for any X in that class. A source
in a different fixed class would give infinite prices
automatically and would not support this conclusion.

For the table, choose **any** closed fixed source X. By (1)
of §1 all but finitely many normal labels work at each h,
even against all Hᵏ(X) simultaneously. Nevertheless, no
algorithm can always supply even one such label against X
alone. Its outputs would enumerate a forbidden R. In
particular, along a computable sequence of distinct normal
labels the prices tend to infinity yet have no computable
unbounded pointwise lower bound. In [the effective example](reverse.md)
the selector itself varies. It is essential here that D′ and
Q stay fixed.

To apply this test to Q001 one still needs to derive such
effective lower bounds, or a different separation, from two
distinct fixed classes. The table shows why finitude of each
set of cheap labels is insufficient.

There is a useful uniform version. If the source S may vary
but d_F(S,V(I)) ≤ b throughout, any true bound
d_F(S,V(t)) > h with h ≥ b gives d_F(V(I),V(t)) > h−b
by the triangle inequality. Thus the same obstruction applies,
even if the list varies the sources. Under finite count the
[shift bound](shift.md#3-two-open-equations-give-one-uniform-depth)
supplies such a b after a fixed number of fresh applications
to every X =β V(I). Arbitrarily advanced reducts need not
keep that bound.

## 10. Why listing every label still misses solutions

Change the operator **only for this test**. In the
[installation](distance.md#3-exhausting-the-fixed-class)
take a total computable sequence a₀,a₁,… of closed terms
and print exactly xⱼ = V₀(aⱼ), using the guard decoder Q₀
for this new F. The program can form Q₀ from the text of
F without executing it. Each entry is fixed by unfolding.
All entries agree by the two list expansions of distance §2
and fixedness. No completeness assumption is used here.

For closed s,t we get

    V₀(s) =β V₀(t)   iff   s =β t or both label classes are listed.

In fact a join using p parallel rounds on the t arm gives
a class reading from the s arm at depth p by the finishing
argument of §9. The resulting label Δᵖt is in [t]. If the
classes differ, (10) gives an entry xᵢ with a reading at
depth d and i+d < p. If its label still differs, repeat.
As d decreases strictly, some index less than p must match
the target class. Interchange the two arms. The converse
uses congruence and agreement of all entries. For a listed
class first seen at m, (7) now has value m+1. A matching
entry has a reading at depth zero, and every reading from
a nonmatching entry must pay for a match by the same descent.

Even listing all closed terms misses infinitely many fixed
classes. Let Gⱼ guard applications using j, so
Gⱼ(M N) = j Gⱼ(M) Gⱼ(N), commuting with variables and
abstractions. Keep the **same** F = λx.H(x) and use

    Q₀ = λj x.Gⱼ(H(x))             Q₁ = λj x.j I (Gⱼ(H(x))).

Both are closed normal terms decoding F. They differ in the
first operand of the body head j, which is an application in
Q₀ and I in Q₁. Q₁ remains safe by its two binders and fixed
variable head. In the free continuation after the root, the
extra I in Q₁ costs one free contraction. Thus (10) applies
to a change of **decoder or label class**. Before the root
fires the normal decoder cannot change, and both sides of
the new bottom remain risky.

Write V₁ for the call with Q₁. A join with target V₁(t)
from a different pair of decoder and label class would
force a matching entry by the same descent. There is no
Q₁ entry. Consequently the V₁(t) distinguish all closed
label classes and are disjoint from all V₀(s). This gives
infinitely many solutions outside the enumerated family.
In the exhaustive installation of §1, rebuild Q₁ with
that installation's own F. Each resulting call is fixed
and therefore appears in its table by certificate coverage.
These rebuilt calls all belong to its one closed fixed class.

### Evidence for §§8–10

The [four further Lean checks](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-8091586842)
test open projection, the last switch with its upper bounds,
the alternative decoder, and the development of an arbitrary
program inside a label. `Moving.wait` assumes the behavior
of the two flag branches for the comparison selected by the
program. The arithmetic assumes the stripping and construction
laws. The self-reference, the exterior proof for this table
and the overall results are ordinary arguments. See the
[review](../../reviews/recovery.md) for scope and checks.
