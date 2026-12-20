# One closed action with programmable sets of choice values

[Route C](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/151#issuecomment-7896730648) · [Problem](../research/problem.md) · [Controls](../experiments/route-c/presentations.py)

**Ordinary proof sketch.** There is a computable sequence of closed
programs Cᵢ with the **same injective action on all closed β-classes**,
and a computable list of distinct fixed classes b₀,b₁,… for that action.
For every computably enumerable set S there is a presentation Cᵢ
whose values W Cᵢ over **all** fixed-point combinators W are exactly

    {b₀} ∪ {bₙ₊₁ : n ∈ S}.

The index i is uniform from an enumerator. This works whether the
choice law W f = f(W f) is required at free f or at every closed f.
In particular the same equation on closed inputs can show any positive
finite count or infinity to this test. Its actual count is always infinite.
Even a proof that all choices give just two answers, both with singleton
fibres, leaves the upper bound on arbitrary closed solutions open.

## Stronger construction

Take any computably enumerable equivalence D on pairs (i,k) of naturals,
identifying all (i,0). Use the [arity test](route-c-transversals.md#a-computable-label-on-a-larger-promise)
and its cited [decision argument](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/83d5310ea676564fa7422bd1820ae8c744f4da10/notes/rewired-proofs.md#3-the-depth-bound).
For every p(f) passing the fixedness tests at Ω and Ω Ω give p(Cᵢ)
label (i,k) for numerical arity k and (0,0) for ∗. I claim that all
are fixed and two agree **iff** their labels are D-equivalent.
In particular every numerical label is attained by the open choice

    Yₖ f = (λd.f(d I … I d)) (λt₁ … tₖ d.f(d I … I d))

with k copies of I on each side. The first display of the note follows
by using D = equality of outputs of the following total computable table.
Row i has value 0 at k = 0. At k > 0 report n+1 if the kth step of
enumerator i emits n, otherwise 0. Use machines emitting at most one
number per step. Take bⱼ from a row enumerating all numbers.

### The mark

Use Church pairs ⟨x,y⟩ = λr.r x y. Let J be an independent
[list](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/83d5310ea676564fa7422bd1820ae8c744f4da10/notes/printed-answers.md#2-syntax-and-realization)
with every closed term on the left up to β and I always on the right.
It gives J X = J I at every closed X. But if U has a free variable
in every reduct then J U = J V implies U = V. Indeed assign weight
one to [U] and zero elsewhere. Every print has weight zero by confluence.
The [forest comparison](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/83d5310ea676564fa7422bd1820ae8c744f4da10/notes/printed-answers.md#3-balancing-an-unfinished-comparison)
applies with fresh observation and tail names disjoint from all external
names. Its only payload comparison strips the same free observation
head. Use ordinary tree size throughout, since no contraction at the
common endpoint is needed.

Write L for a second, outer list with closed prints specified below.
For any closed index i, initially a Church numeral, put

    Pᵢ(x) = ⟨x,J ⟨i,x⟩⟩,     P(x) = ⟨x,J I⟩,
    Cᵢ = λx.L(Pᵢ(x)),        F x = L(P(x)).

Here L(T) is the literal one-binder list expression. The programs
agree with F on every closed input. For d free and T = d U₁ … Uₖ d,

    L(Pᵢ(T)) = L(Pⱼ(V))  implies  T = V and i = j.               (1)

Indeed Pᵢ(T) retains d in every reduct. Apply the same weight
argument to the outer list. Project both fields, then use the inner
argument on ⟨i,T⟩ and project again. This also works with T = d.
Using J i alone would lose the index even at a free d.

### The prints

Use the two block formulas of [Printed answers §2](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/83d5310ea676564fa7422bd1820ae8c744f4da10/notes/printed-answers.md#2-syntax-and-realization)
with three phases cycling 0,1,2 instead of parity. The environment e
contains the six separate front and tail variables, no extra generator.
Use the next phase in place of the opposite phase. The blocks now take
10 and 8 steps. They still move an old input to the next level or
supply the other print. Thus the same links and forest comparison hold.
In detail the two last operands stay visible down to arity two, and
at arity one the body at a fresh tail name gives the expanded forest.
A tail generator must finish its block before meeting a forest applied
to a tail, since the latter operator has no binder reduct.
The proof needs no normality of installed generators with ordinary size.

At free e write Lₑ(T) = λa.f₀ e a 0 (a T) (g₀ e a 0), and use this
same expression to write Cᵢ(e). Install the six generators only after
writing the templates. At every level wrap **each** of the following
raw prints T as P(T), with no projection or dispatcher around T.

* Phase 0 links every open ready pair of arity k at Cᵢ to the standard
  one Yₖ at Cᵢ. Also link standard pairs across all D-related labels.
* Phase 1 links each tested ∗ expression p(Cᵢ) to Θ C₀.
* Phase 2 links the standard pair at (0,0) to Θ C₀.

Use bounded certificate trials from the level, with reflexive standard
or Θ defaults in the first two phases. Repeat every request. Obtain
indices as numeral computations. In phase 1 use a decoded program
applied to Cᵢ(e), so before decoding it is still p′(Cᵢ) of the same
label, by conversion at free f. Θ is Turing's choice of label ∗.

For clarity, use the [raw numerical templates](route-c-transversals.md#a-list-which-keeps-the-last-argument-separate)
without normality guards. For the requested entries decode U and G
representing λd.d U₁ … Uₖ and λt₁ … tₖ d.d V₁ … Vₖ, with f supplied
as Cᵢ(e). For m computing k use

    S = λr g t.r (g t),       Z = λg d.Lₑ(Pᵢ(g d d)),
    B = m S Z G,              A = λd.Lₑ(Pᵢ(U d d)),      raw = A B.

All binders are fresh. The free e in these finite texts supplies the
recursion. The observation variable never controls a head step. As in
the raw template argument, consuming k arguments of B reaches the
last binder d. Every raw source and successive input has form R B,
R convertible to the first ready half. The last B is untouched until
its consumption **immediately** exposes L(Pᵢ(R′ B)). In fact R′ is U B
or G with the k consumed arguments and B supplied. The duplicated
expression in the second field is under the exposed binder throughout.

For closed T the wrapper P(T) suffices since F T = Cᵢ T. Phase 0
therefore gives equality after applying F. Opening once gives another
ready pair of the same label under Cᵢ, so even a nonstandard ready pair
equals the standard fixed value. A tested numerical expression reaches
one under finitely many such layers. For ∗ peel p(f) to f q(f), with q
again tested and ∗, and use the link on q. Phase 2 identifies the two
base answers. Thus all raw sources are fixed and each linked pair
already agrees. In particular F is injective on closed classes by
the forest comparison with the indicator of any payload β-class,
followed by projection of the first field.

### Separation

Colour raw numerical sources and their indicated successors by their
D-classes. Include all tested ∗ specializations in the base colour.
Minimize ordinary common reduct size over conflicts. At a binder the
two first binders are L of packets of the original colours. Weight
packets by the colour of their **first** field, using the indicator
of the first side's colour. All raw packets at one level have equal
weight independent of the spelling of the level. Any smaller packet
join gives a strictly smaller first-field join by stripping the Church
pair binder and free head. Thus the forest comparison applies and
excludes this conflict. No reduction through a projection is charged.

At an application at least one source is numerical. Factor at the
pending R B. Against another such source the final operands force the
same k by their k+2 leading binders followed by perpetual head steps.
Open their binders through the last d, leaving the observation binder.
Equation (1) forces the same i as well.

Against a tested ∗ source p(Cⱼ), use the [naked redex argument](route-c-transversals.md#why-the-labels-cannot-merge-further).
Here are the checks for different indices. At the last open stop f q,
Cⱼ cannot equal R since applying both to free d would equate d and
d U₁ … Uₖ d by (1). Earlier, continue the immediate operator to its
first binder. This is possible since it equals R. The left head steps
still precede the whole contraction on the open path, as f with one
argument was excluded. The resulting open redex has halves specializing
to the numerical halves.

For either half with r preliminary binders including d, productivity
after r supplies forces the open shape λx₁ … xᵣ.f(d V₁ … Vₖ d).
Indeed a bound head or divergence through r cannot supply the required
binder at Cⱼ. An earlier f would have to be bare with one missing
binder, again excluded by (1). An extra binder contradicts productivity.
At r, the f has one operand. Apply (1), then lift the d spine and its
last bare d since Cⱼ cannot give a variable head at any arity.
Use this first on the left with the right half as argument. Peeling
the resulting f gives productivity of the right half on k entries and
itself, so the second use is justified. This displays a numerical
ready pair in p(f), impossible for ∗. This proves separation.

### What the numeral presentations miss

In fact **every** D above gives infinitely many fixed classes outside
the union of the choice sets of *all numeral presentations*. For each
closed t not convertible to a numeral, include the standard Yₖ Cₜ for
every k. Give it a new colour ([t],k), disjoint from the original
colours. Use the literal numerical templates with m the actual numeral
k, all entries I and t in place of i. They require no new prints.
Include their successors with the same colour. They have the same
pending property, and (1) forces equality of the index terms up to β
without any numeral premise. The binder and ∗ arguments are unchanged.
This proves separation of all the new colours. The map

    u ↦ Y₀ C_(Ω u)

is therefore a closed injection from all closed classes into the
missed set. Indeed Ω u never reaches a binder and Ω cancels. In
particular a single closed family t ↦ Cₜ presents the **same** action
even at the indices giving the extra solutions. Restricting to numerals
can hide all of them.

**Limit.** This refutes using the choice count as a bound on the full
count even with injectivity and agreement on every closed input. The
construction itself always has infinitely many solutions in the
enumerator example. The argument depends on the cited informal arity
decision theorem for the ∗ menu. Run
`python3.12 -B -W error experiments/route-c/presentations.py` for finite
checks of the mark and pending steps with two reducers. These checks
do not prove nonconversion or the decision theorem.
