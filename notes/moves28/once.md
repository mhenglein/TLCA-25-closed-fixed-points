# One exceptional print forces infinitely many fixed points

29 December 2026 · [Plan](once-plan.md) · [Lean fragment](Once3.md) · [Limits](once-limits.md) · [Replay](once-replay.md) · [Review](../../reviews/moves28/once.md)

## Result

Let h be any closed selector. Thus X(h X) =β h X for all closed X. Choose **any** closed z. Use the actual [C021 list](../../research/claims/C021.md) with the following fields. A pair ⟨a,z⟩ is λp.p a z, K = λx y.x, I = λx.x and Ω = (λx.x x)(λx.x x).

    E p    = p K               s p = λk.p K
    d p    = λk.p (K I)        t₀  = ⟨a,z⟩
    L(a,x) = the literal row for these fields, starting at old value x
    W(x)   = λa.Ω a L(a,x)     F   = λX.W(h X).

Here (K I) denotes the second projection, written directly as λ_.I in the Lean input. The table stores z once as part of the initial pair. Its front outputs are a at every index. Its back outputs are z at zero and a at every positive index. In particular L(a,a) =β L(a,z) holds even with a free. This is the same listed equation as in [the repeated construction](twin.md).

For this implementation every F above has **countably infinitely many closed fixed classes**. In fact there is an explicit closed U with

    F(U t) =β U t                       for every closed t
    U t =β U s   iff   t =β s           for every closed t,s.

There is no anchor equation or exception. The argument does not enumerate every fixed point. The injection suffices for the total count since finite syntax is countable. See `Once.link`, `Once.injection` and `Once.all`.

## Reading one endpoint

Count applications by | · |. Use the [stage definitions](../../formal/FrontierResearch/FixedTraces/Stage.lean) and [two-list result](fresh.md). Two stage data sets c and e may differ. The relevant restriction on e and the opposite value x is

    x differs from the front of e at zero
    x differs from every front and back of e at positive levels.

All differences are modulo β. Call this condition Away(e,x). In particular x **may equal the back at zero**. Assume Away(e,x) and Away(c,y).

**Reading lemma.** Any given common reduct r of the two literal lists at old values x and y gives a common reduct v of x and y with |v| < |r|.

To see why the zero-level back is dispensable, begin with a pair of items at level one. Resetting the initial index to the old first successor gives precisely the same items at zero for the shifted data. At every level on the right, a literal now differs from x. In the two-list comparison the old x must therefore meet the old y, at smaller size. This is `read1`.

At level zero a stage consists of an operator acting on a tail. Its head path either takes no advance or takes one or more. An advance replaces the current value by the front and prepends a level-one item carrying the old value to the tail. After any positive number of advances the resulting tail is

    item₁(front) · ( ... · (item₁(old) · R) ... ).

Here · is ordinary application and R is the previous tail. The [stage factorization](../../formal/FrontierResearch/FixedTraces/Stage.lean#L194) keeps the reduct of this tail separate from the final operator view. An item cannot reduce to a lambda. Therefore applications in this display can reduce only in their two components. Neither rigidity of the entire item nor normalization is needed.

### When both operators are waiting

If both operator views are visible, their surviving arguments meet directly. A visible view cannot equal a lambda. In the remaining case open both waiting lambdas at the same name. The two bodies have the same reduct as stages whose tails start as

    item₁(current) · free.

Further advances can put more items in front. Their exact number need not be known. Compare the reducts of the two resulting tails down their right sides. If one ends before the other, the variable would equal an application, which is impossible. Consequently the last pair of items immediately above the variable has a common reduct. These items contain precisely the two values from before opening the lambdas. Apply `read1` when the left value is x. The renaming that opens the lambdas preserves application count. This is the step missed by a direct appeal to the old two-list test. See `lastItem`, `pendingTail` and `readView`.

### Returning to the original tails

* Neither side advanced. Compare the views of x and y as above.
* Exactly one advanced. The other old value would have to meet the opposite front by the same view argument. Away forbids this.
* Both advanced. Compare their outside tails in order. Discard a pair of extra front items whenever both have one. Unequal positive lengths put an original item opposite an extra front item at level one. The shifted comparison and Away forbid this. Equal lengths compare the two original items at level one.

In all cases yielding a contact, it is strictly below the given endpoint. No join with the printed z was taken. This proves `Last.stageLess` and `Last.listLess`. For the table above, the only exclusion required on each side is the opposite front.

## A general criterion for selectors

The intervening proof `Line` takes any row L(a,x) commuting with simultaneous substitution in both arguments. No list structure is assumed here. Set W and F as above. Define

    p(x)  = h(W(x))
    Q     = λl w.(first w) p(l l w) L(p(l l w),l l w)
    B(t)  = Q Q ⟨Ω,t⟩
    U     = λt.W(B(t)).

By the selector law p(x) =β Ω p(x) L(p(x),x). Two head steps and the first projection give B(t) =β p(B(t)), hence F(U t) =β U t. Conversely U t =β U s implies B(t) =β B(s) by applying h to both sides. No injectivity of W on arbitrary classes is assumed.

For x = B(t), y = B(s) assume the following property, called Sync.

    If b differs from y and c differs from x, every common reduct
    of L(b,x) and L(c,y) gives a strictly smaller common reduct of x and y.

The [open-call proof](twin.md) uses only substitution compatibility to transport its marked rows. The generalized `Line.Paint` and `Line.shrink` check this explicitly. Both B values have Ω spines of arbitrary finite depth, by the two selector probes. At any common reduct of p(x) and p(y), the two live projected streams have to meet at a marked Ω node. If a closing of its first argument lacks arbitrary depth, both row indices there differ from x and y. Sync applies to the actual second argument. Closing by constant lambdas of zero application count preserves the bound. Otherwise the two projected arguments would themselves remain live and permit descent. The finite syntax rules out this last alternative continuing forever.

Finally compare B(t) and B(s) at any common reduct. Early endpoints retain tags up to β. A mixed endpoint fails the packet test. At a late pair, compare the two first arguments with `shrink` and continue at a strictly smaller B endpoint. This proves equality of the tags. Congruence proves the converse. Thus `Line.kernel` uses Sync only for this pair of raw terms, and `Line.many` uses it for all pairs of those terms.

The literal one-print table satisfies Sync for **all** old x,y by the reading lemma. Substitution compatibility holds for open as well as closed arguments. The specialization therefore requires nothing beyond the stated selector law.
