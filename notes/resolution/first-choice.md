# Which choice separated two visits?

24 December 2026. Ordinary argument on [#149](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-8049303307).
Base 7236910. We use either [comparison of walks](walk-words.md#2-two-comparisons-with-the-same-property).
The lexical records and a finite family in §6 come from the parallel
work on marked histories. Here we track the first difference through
reductions, including at marks that do not survive.

## 1. Statement

Consider the obstruction to an open cover by root-active subterms.
For H at the two inert inputs assume a common reduct and no such
cover of H(t). Take the walks from [binding order §2](binding-order.md#2-one-walk-with-no-fixed-bundles),
on the original pair of paths or on the outgoing pair. Write X for
the source, Y for the target, p and q for the two fixed scripts.
Use the common addresses and chronology of each walk. Every
ordinary binding that survives p matches a **different** binding
surviving q, in order. Stops match themselves.

The following must happen on this one pair of walks.

* An actual lookup of a binding in X and **another lookup of
  that very binding at the same variable position** arrive at
  different positions along one of the scripts. Both have a
  pending argument from which a varying binding can be reached
  by zero or more reads. In particular both lookups have positive
  height.
* At the first step separating the positions, say (λz.M) N, the
  variable y is in N, bound above the redex. The two visits take
  copies at different occurrences of z in M. Each lookup has a
  counterpart at a later birth in its row. On each reading
  this counterpart is **earlier** in time, in the same segment
  with a different bottom argument.
* There are arbitrarily many such choices for **one marked
  occurrence**, with bindings born in different segments.
  Each compares the selected use for this mark with an alternative
  for a different mark. The step, y and the two positions of z
  can be the same throughout. In fact there is an eventual
  lower bound tending to infinity on the number, for the marks
  specified in §4. The step can depend on the mark.

The reads here are actual lookups while an argument is pending.
The links to varying bindings are on X. This is stronger than
having external names in a duplicated operand or simply entering
two copies. We do not conclude that the allocation at the
duplicating redex is the same on the two readings, or that each
script supplies these duplications on its own.

**Route.** Two visits to one address first differ by entering an
operand at different times. This difference can be earlier in the
history than the first use of different variable positions. The
chain between them shortens in a comparison. The earlier lift of
the last difference must acquire different variable positions.
To require a pending read we move the marks to pushes. They need
not match, so we protect a sufficiently long chain before doing
this comparison. A bound on the resulting choices would give the
cover in this setting. Counting all solutions even after a cover
is a separate step, as in [the free-label test](cover-test.md#4-testing-the-free-label).

## 2. Two kinds of difference

Use the [tree of visits](binding-suppliers.md#1-two-facts-about-syntax).
A visit after a lookup is attached to the supplying push. All
other noninitial visits are attached to the immediately preceding
visit. Each edge descends one edge in the syntax. Use p(b), l(b)
for push and pop times of b, distinguishing p(b) from the script p.
The label of a lookup is the raw address of its variable.

On the path to a visit t record each operand entry made through
a lookup x, with its owner b. Give this entry the list of such
entries on the path from the pop of b to x, recursively. Direct
choices at inspections need no entry. The pop is an actual
ancestor of x and the recursion decreases lookup time. As in
[binding suppliers §1](binding-suppliers.md#1-two-facts-about-syntax),
this forest lists exactly the selected uses for t. At a supplied
operand the backwards traversal goes to its push. The path skipped
inside that transfer is recorded by the entries from its pop to
its variable. The children give the immediate nestings. A later
sibling starts after the use of the earlier one. Thus preorder
is increasing push order and each owner occurs at most once.
The same description applies to a mark **on** a variable, before
the lookup, by [keeping its position](binding-choices.md#1-keeping-the-positions-of-variables).

Take distinct visits t and u at one raw address. Follow the
two actual tree paths until they differ. This is necessarily
at an ordinary push b where different lookups x and x' enter
its operand. Indeed the syntax edges agree, only operand entries
can be multiple and an inspection gives only one child. If their
labels differ, stop. Otherwise compare the paths from their common
pop to these two visits and repeat. The result is a nonempty
finite chain

    b₁, …, bₛ = c,      with lookup pairs (xᵢ,x'ᵢ).

Consecutive entries satisfy, on both readings,

    p(bᵢ) < l(bᵢ) < p(bᵢ₊₁) < l(bᵢ₊₁) < xᵢ₊₁ < xᵢ.

The two uses at each entry are distinct. Their labels agree
except at c. Each xᵢ is inside the operand of the push bᵢ₊₁,
and likewise on the other reading. All previous sibling entries
at each comparison use identical actual lookups, so have identical
subtrees. This proves two equivalent ways to find the ends.

* List the selected uses in push order, with the owner and
  the actual lookup. The first difference is at b₁.
* List the owner and just the label, in the same order. The
  first difference is at c. Both lists reach c with the
  same owners through c. The entries through c with different
  actual uses give exactly the chain.

In particular the distinction at c is always between labels of
one owner. No extra case where one word just ends is needed.

## 3. Shortening a chain

Follow one script first, without requiring the marks to survive.
Keep the entries whose bindings survive. We give the projection
argument for arbitrary nested entries, including when a pop moves
into a copy.

Let F(i) be the forest just before visit i with the actual pushes
and lookup times as identifiers. Set the raw labels aside. At a
continuing step other than a lookup the forest stays unchanged.
At a lookup x supplied by b the paths in §2 give

    F(x)   = F(l(b)) ++ C
    F(x+1) = F(p(b)) ++ [node(b,x,C)].

Here ++ joins lists. C records just the path from the pop to x.
Its entries have pushes after the pop. The earlier prefix has
pushes before the pop. These formulas also give the forward
[selection rule](binding-choices.md#1-keeping-the-positions-of-variables)
on forgetting nesting.

For one reduction, align the walks by standing still at each
deleted action and keep the original identifiers. The new
forest at any aligned cut is obtained by removing the brackets
of each deleted node, leaving its children in order. Prove this
by induction on the old time. At a retained lookup, cancel
the projected prefix for the pop from the projected list at x.
This identifies the new children as exactly the projection
of C. Apply the second equation at the retained push. At a
deleted lookup the original push and pop were adjacent, so
F(p(b)) = F(l(b)). Removing the brackets of its node in the
second equation gives the projected first list again. The
other actions preserve the lists.

Iterate. For consecutive remaining entries d,e on the original
chain, e is an immediate child of d in both projected records.
In particular both surviving uses of d are inside the operand
of e. This holds even after losing the original marks. Use the
relative list C at **each lookup of d** itself, which persists
and has just been shown to project independently of the marks.

Two adjacent entries cannot both disappear at one step. If d
is contracted at r, its pop is at r0 and the next push e lies
below this pop, so cannot be at r. A chain of length a reduced
to b entries in one step therefore has a+1 ≤ 2(b+1). In
particular a chain of length at least 2^k has a survivor after
k steps.

**The last remaining entry, if any, has different labels.**
This is true initially. Distinct addresses of surviving visits
cannot merge since each target address has one old origin. If
the last entry is deleted and has a predecessor, that predecessor
survives. Its uses lie in the removed operand N on both readings.
They now go into copies at different occurrences of the removed
parameter, by the differing labels of the last entry. They are
therefore distinct in address. This proves the assertion by
induction, including when the original marks are gone.

Suppose now that t,u survive and their final addresses agree.
All intermediate addresses then agree in pairs. A sole remaining
entry of the chain cannot be removed at the top. That entry
is on both lexical paths to the marks, and different labels would
put the two marks in different copies. Here we use the same path
calculation for the full forest of each mark, which promotes
children of deleted roots. Thus the chain has a survivor. By
the last-entry assertion and restriction of selected lookups,
the first label difference after projection comes from at or
before the old c. By the two descriptions in §2 the new chain
is precisely **a prefix of the surviving chain**, using the same
lookup pairs. In particular the first difference can move inward
and the last can move outward.

For a pair of stops at the same Y address both lifts of this
new chain lie in one original chain on X. They are increasing
lists of the same length and at each place use distinct births.
Their union has at least one more element than either list.
Thus the chain shortens strictly. Through k successive comparisons
ending with two stops at the same address the initial length is
at least k+1. More precisely the last choice at that level lifts
to k+1 successive births of a single original row, all on the
same chain, by the [residual square](binding-order.md#2-one-walk-with-no-fixed-bundles).

At the final choice in Y take the earlier birth m of its two
lifts, and call the other n. Then m precedes n which is at
or before the old c. The uses of m therefore have the **same**
old label. They have different final labels. The first step
separating them has to copy the variable in an operand N at
different occurrences of z. Its binder is above the redex.
Indeed a binder inside N would put the two uses in the same
copy, since they descend from the very same pop. Capture
avoidance excludes the parameter itself and the binders in M.

## 4. Marks with two positive readings

Take a thinned sequence of the original stops and its varying
bindings B as in [binding order §3](binding-order.md#3-infinitely-many-transfers-of-the-same-occurrences).
These have selected uses tending to infinity on this sequence.
On both walks use the same sequence of stops. Let R consist of
B and the bindings from which a read path reaches B. A read
a → b is a lookup of a in the wait of b. Let Γ consist of
lookups with an R frame pending. Their owners are in R.
Use the following facts from [opposite blocks §2](opposite-blocks.md#2-which-transfers-can-go-across-a-cut).
They use no hypothesis about failing a duplication test.

1. At a push in R, all selected lookups belong to Γ or O.
   Here O consists of the eventually constant selected uses
   for the thinned stops that are outside Γ. Their owners are
   outside R and each such owner has just one O use.
2. On Γ the selection recursion for an R push t restricts to

       1[x<t] = S(x,t) + Σ S(y,t),

   over Γ lookups y of frames pending at x, with S denoting
   selection. Indeed an O interval cannot contain a Γ lookup.
   Only y before t contribute. As for an R pop, this is a
   finite backwards recursion.
3. On surviving visits either projection preserves and reflects
   B, R and Γ. For B use the filtered selections on the original
   stops. For R a read starting at a surviving binding keeps the
   pending recipient, so entire forward paths survive. Conversely
   the target paths lift. The same argument preserves the whole
   stack at a retained lookup.

There are infinitely many segments containing a Y birth in B.
At each such segment j mark the **first R push** in it, separately
on X and Y. Both exist by lifting a B birth. Neither projection
has to identify the two marks. Yet the list of Γ selections
at the Y mark is exactly the restriction of the X list through
either projection. Indeed there are no Γ visits in the segment
before either mark since the stack started empty. For x in Γ,
the cutoff x < t says precisely that the segment of x is
strictly earlier than j. The two cutoffs therefore agree on
corresponding Γ visits.
For a surviving x the matching of successor lookups y is exact,
since all its pending frames survive with all their uses.
Apply backwards induction.

At two of these marks in one walk with equal addresses, the
whole chain of §2 belongs to Γ on both readings. At any entry
the two selected uses are different. They cannot both belong to
O, and an O owner cannot supply a Γ lookup. This is the reason
for using these particular marks. At arbitrary stops only the
earlier of two distinct lookups of one binding is necessarily
positive.

**Protecting the chain.** Let k be the larger number of steps
in p and q. Give j the following finite colour.

* Take the two raw addresses of its X and Y marks.
* For its X mark take the forest of §2 through depth 2^k
  inclusive, roots at depth one, keeping just the ordered
  shape and raw lookup labels.

Every list in such a forest has length bounded by the fixed
syntax depth, so there are finitely many colours. Compare two
different j of the same colour. The X chain has length greater
than 2^k. Otherwise the first label difference would be visible
in the truncated forest, at successive positions after identical
siblings. For each script at least one entry survives. Its last
surviving entry gives two different labels at Y, by §3. These
are selected for the two Y marks by the Γ recursion, so the
first Y label difference lifts at or before c. All entries of
the Y chain lift to different actual uses selected for the two
X marks. By §2 these entries must lie on the X chain.

Consequently the two-lift argument of §3 still works. In
particular m and n are on the X chain and the two different
uses of m with the same label acquire different labels along
the script retaining m at this choice. Each is in Γ. On either
reading n's use is before m's, by nesting. The two corresponding
uses are in the same segment. Their stacks match slot by slot
and have distinct bottoms since each bottom push moves. The
R frame witnessing membership in Γ need not be the bottom.
When we reach the first step separating the two labels of m, the
uses and their pending frames still survive.

## 5. How many different decisions?

In one colour class list the Γ selections of each Y mark in
push order with owner and label. Any two words first disagree
on labels of the same owner. Indeed §2 gives this in the full
lists and the first label difference belongs to Γ. The earlier
entries that are dropped belong to O and are identical on both
sides. Membership in Γ on the common prefix can also be read
from membership of the owner in R.

Call a position of a word a decision if another word of this
colour has the same previous entries but a different label at
this position. Each decision has a comparison mark witnessing
it. Each gives the birth m of §4 on the X side, carrying the
one X mark being considered. In particular the alternative
is at the **same actual earlier binding**, even though the
comparison mark can vary with the decision. Both lifts preserve
birth segments, so this binding is born in the segment of
the Y decision. It is an earlier segment than j.

In each colour class **only finitely many words can have at
most h distinct birth segments of decisions**, for any fixed h.
Suppose there were infinitely many. Fix one of them. Every
other one disagrees with it at a decision of the fixed word.
Thin to an infinite subset using the same such decision.
They have all spent one of their h segments there. Thin further
to agree on the entire list of owner and label pairs in that
segment. There are finitely many visits in it and finite
syntax. No first difference within the remaining subset can
now be there. Repeat. After h such restrictions no two
remaining words could disagree. This includes the case h = 0.

There are only finitely many colours. For all sufficiently
late j, choose one decision in each of as many distinct segments
as desired. For each choose its alternative and the earlier
lift m. There are finitely many choices of script, separating
step, variable position in N and ordered pair of occurrences
in M. Pigeonholing gives §1. We can discard any fixed finite
prefix of birth segments before making the choices. Neither
the numbers of bindings per segment nor their lookup counts
are assumed uniformly bounded.

## 6. Controls and limits

**Why a prefix matters.** Bind b = λk.f k, then
c = λa.(λe.a e e) b, and run c K (c K' v), with K,K' the
two binary projections and f,v free. A binding w = A in M
means (λw.M) A. At the two f applications choose the operand.
The lookup pairs for the two visits to this f application,
counting from zero, are

    owner push     first use     second use
         0             17            34
         2              6            23

Contract the displayed e redex under the lambda. Both owners
survive. Now the two b uses at 14 and 28 have different labels.
The new chain stops at b, even though c survives. This also
illustrates why the two executions at the separating redex
need not be one allocation.

Run `python3.12 -IB experiments/resolution/first_choice.py`
from the repository root, tested with Python 3.12.5. The
[script](../../experiments/resolution/first_choice.py) compares
actual parents with selection by pending frames. In a finite
family of 15 pairs of scripts, each group has a principal
function, n forwarders λv.b v and m calls of the previous
group separated by f displays. The initial function is λk.f k.
One path removes each principal and reduces under the first
forwarder. The other removes each last forwarder and reduces
the calls to it. Later groups go first. Both give the family
with one fewer forwarder per group.

* Among 264 equal-address pairs of stops the strict bound was
  tight 189 times. There were 42 comparisons at first pushes
  in segments, using all frames and testing the restriction
  directly. No such push was its own match on both sides.
  The original walks grow with the parameters.
* Across the two scripts there were 5,208 cases of a nonempty
  surviving chain, including 1,320 losing at least one of the
  original targets. The full scripts need not preserve a mark
  to preserve the distinction at the last remaining entry.
* Of 5,000 random trials with seed 2514928 and input depth six,
  1,102 completed nonempty scripts gave 2,442 steps. There were
  1,505 nonempty surviving chains across whole paths, 69 losing
  a target. Trials with no reduction were omitted. The 2,662
  unfinished cases, including the 400-visit cutoff and unsupported
  controls, are UNKNOWN. No bounded experiment decides the
  infinite claim.

[External Lean checks](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-8049685224) test
the prefix implication, order of the two lifts, loss bound
and transfer of the boundary. From `formal/` at 7236910 run
`LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true -j1 --stdin`
on the two inputs. Lean 4.33.1 reports at most propext and
Quot.sound. They assume the indicated order, label and deletion
properties. The machine argument is informal. Input SHA-256

    ed9165201d41e03753e4b2df40f33e3b0f576dffa64076c3531ffdbea7613c67
    faaa886ca201b0778e49043a3d208cb4f7dfa97b6db4b34d12d25badc3369d6e

Two [independent reviews](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-8064005293)
at bc8adfe checked the projection and the marks. The link gives
the two further Lean inputs for the forest update and the
restricted recursion. An independent named-term test included
731 cases losing both marks and 78 proper prefixes. A separate
test with marked substitutions checked 2,192 pairs in 31 finite
families, 1,783 losing both marks on both paths. It checked the
relevant selections and survival directly, without assuming
the full colour agreement. The tests include pending arguments
outside R below an R frame.

Two small cautions concern the choice of marks.

* In (λb.b b) (λk.f k) choose the operand at the first f
  application and open the displayed lambda. At the two f
  applications the b uses have heights one and zero. This
  is why §3 alone cannot give the two positive readings.
* At a later R push in the same segment a new Γ lookup can
  intervene. Take one group, n = 1, m = 2, using all frames
  in this finite test. Bind b₀ = λk.f k, b₁ = λv.b₀ v and
  run b₁ (f (b₁ v)) with v free. On the first path the target
  push at 0 lifts to 2. The original and projected first pushes
  at 0 both have empty selections. If we replace only the
  original mark by the push at 7, lookup 5 is now selected,
  has a pending frame and survives the path.

**Next question.** Can arbitrarily many distinctions of §5
involve one and the same activated redex on both readings,
or how must the intervening allocations change when they do not?
