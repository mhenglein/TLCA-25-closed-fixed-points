# Selecting tags outside a finite price bound

28 December 2026 · [Singleton construction](finite.md) · [Lean sources](finite-replay.md) · [Independent checks](../../reviews/commands28/finite.md)

Fix the operator and actual list of [§2](finite.md#2-a-table-inside-one-singleton). Code all closed terms by finite syntax, with decidable valid codes and computable operations. All computability statements below are about these ordinary indices. Quantification over tags always permits terms with no normal form. A selector returns a valid finite spelling t at each h such that μ(t)>h.

## 1. Negative information

Write B(h,t) for Below F c h t, so B(h,t) is μ(t)≤h. This is increasing in h and invariant under conversion in t. Indeed, the source may use any spelling of the tag. A common closing substitution witnessing a forbidden pair for t also works for a convertible tag. Thus the permitted free rounds agree. See sameFee and absolute in [Positive](Positive.md).

At fixed h the set B(h,−) is a finite union of β-classes, including the identity I. Each class can be enumerated by pairs of reductions, so B(h,−) is computably enumerable **individually**. This argument makes no uniform selection of the finite list as h varies. A purported enumeration by guessing an exact free path has a negative premise in its free contractions. A successful substitution is detectable. Its nonexistence was not supplied by that procedure.

At each h its complement is not even searchable in the sense of Histories.Search. If it were, the room theorem applied to this test missing I would give a single zero g all of whose values g x lie in B(h,−). As g is cancellative this contradicts finite support. See [the underlying proof](absence.md) and noChoice.

## 2. A uniformly enumerable overestimate

For each spelling y search deterministically for an ordinary comparison

    y ⇒ᵏ z ←* F y.

Enumerate finite diagrams in a fixed computable order and stop at the first valid one. Use the actual number k of left parallel rounds in it. All these rounds can be paid. This gives a partial computable **single-valued** bill P(y,k) on spellings, total on fixed ones. There is no minimization over an infinite set and no requirement of invariance in y.

Let S(n) consist of both raw endpoints at every index strictly below n. Form the following sets of tags.

    A(0,p,y)     = {t | Tight F p y t}
    A(h+1,p,y)   = ⋃ { A(h,p+k,x) | P(y,k), x ∈ {y} ∪ S(h+p+k+1) }
    M(h)         = ⋃ { A(h,0,x) | x ∈ S(h+1) }.

The first line allows two halves whose tags are both β-equal to t, including when those spellings differ. Its comparison uses a word in Last p. That word has **no original free round**. Paid rounds allow any ordinary parallel step. The other rounds have exactly the positive two-lambda test from [§3](finite.md#3-a-stricter-suffix). Its witnesses are finite. Guess a box body or the designated projection or translated numeral together with its β proof, and check the two initial binders. Any finite product of these tests and the unrestricted right certificate can be enumerated. Hence all three definitions are uniformly c.e. No decision procedure for the original free relation is needed.

Bottom gives finite support for the first line. Single-valuedness of the bill gives only finitely many children per node even without a computable bound on k. Induction gives finite β-support at each line. For containment, first shorten any raw hit at h to an endpoint in S(h+1). For a probe with positive first budget h+1 at y, extend the second budget by the bill at y. This bill exists because the comparison already implies y fixed. Strip one layer and truncate any switch. The new source is y itself or belongs to S(h+p+k+1), with budgets h,p+k. At zero first budget the probe gives Tight. This proves

    B(h,t) → t ∈ M(h).

See Bill, finiteEnvelope, enclose and majorant in [Positive](Positive.md). The checked proof takes the abstract bill, Frame, Ramp and Bottom as inputs. Choosing the actual bill and enumerating these relations are ordinary computability arguments. The independent MajControl and CumControl checks give β-invariance and finite support also for the cumulative union of M(j) for j≤h. No monotonicity of M itself is required.

Consequently the halting oracle can compute a selector. Take any computable sequence N(n) of pairwise distinct closed β-normal forms, for example Church numerals. For each h use the oracle to find the first n with N(n) outside M(h). This terminates by finite support. The sequences of choices n avoiding the uniformly c.e. forbidden pairs (h,n) form a nonempty effectively closed subset of Baire space consisting of successful choices. It is not asserted to contain **all** successful choices.

## 3. Every selector computes a diagonally noncomputable function

Fix a usual effective enumeration φₑ of the partial recursive functions. Given e, effectively build one closed term Tₑ which if φₑ(e) halts with a valid code for v satisfies Tₑ =β v. Compile the numerical computation, validate its result and interpret the tree. A standard lambda interpreter on the inductive syntax restores a variable by environment lookup, an application by applying the two results, and a lambda by extending the environment with the fresh variable. This last assertion uses reduction under a binder. Induction on the finite tree therefore suffices even for a divergent v. See also [the worker check](../../reviews/commands28/surface-compiler.md). No condition is imposed on Tₑ in the remaining cases.

Independently of convergence, X(Tₑ) is a fixed point and the zeroth left raw endpoint y₀ is fixed. Uniqueness supplies their β equality. Search for a finite ordinary comparison

    X(Tₑ) ⇒ᵃ z ←* y₀.

As before an all-paid comparison works. The resulting integer a(e) is total computable, even on divergent indices. It gives B(a(e),Tₑ). In particular, if φₑ(e) is a valid returned syntax code then its decoded tag is in B(a(e),−), by β-invariance.

For any selector s define d(e) to be the syntax code of s(a(e)). It can never equal φₑ(e) when defined. An invalid output cannot coincide with a valid code, and a valid one would give a cheap spelling where the selector has supplied an expensive one. Thus d is diagonally noncomputable. This proof includes selectors of arbitrary closed spellings. No computable selector exists, since an index for d would contradict the diagonal condition.

More generally, any c.e. set of **sound strict lower bounds** (j,t), meaning μ(t)>j, has bounded first coordinates. Otherwise on h wait for a pair with j≥h and output t. This gives a computable selector by monotonicity. The same argument applies to a uniformly listed collection of candidate certificates with a partial confirming procedure. No completeness of the collection is assumed.

## 4. Limits

The lower bound uses the all-paid comparison to one endpoint. It never needs a uniform listing of exact B. The majorant is used for the upper bound. These arguments do not identify the least oracle power of a selector or prove that diagonal noncomputability suffices. Nor does an inequality for the price of reaching a **particular** term automatically give one for the minimum over the whole list. This distinction matters in comparisons with [labels §9](../resolution/labels.md). To exploit the obstruction for Q001 one needs some fresh information from the presence of two different solutions. The singleton alone already displays every cost divergence proved here.
