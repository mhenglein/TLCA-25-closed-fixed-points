# Two recursive calls test every row at the same solution

[Route C](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/151#issuecomment-7919449865) · [Problem](../research/problem.md) · [Controls](../experiments/route-c/feedback_rows.py)

**Conditional spectrum result.** Suppose A ≠ B and the reversed rows of
[C028](../research/claims/C028.md) hold on all closed λβ classes,

    S(Q A) = {A,B},             S(Q B) = {A}.

If the equation Q x x = x has no solution outside A,B, **every positive
finite count occurs**. In fact unless all counts occur there must be a
single outside self-loop, spoiling *every* cycle length in the
[cycle construction](../research/approaches/A079.md#a-four-cycle).

More generally, under the same missing-count assumption, for every
nonempty finite system with arbitrary closed controls fᵢ on Church tuples,

    xᵢ = Q(fᵢ(x)) xᵢ,                                                    (1)

there is a closed solution satisfying **simultaneously** at all positions

    fᵢ(x) = A  implies  xᵢ = B,        fᵢ(x) = B  implies  xᵢ = A.        (2)

The controls can inspect the whole tuple, including the output they
control. They need not map letters to letters. This gives an exit test
even without the support assumptions of [Selector centres §5](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2a0daa4e073276a6cf443b102d9da8e6663eb57b/notes/selector-centres.md#5-a-limit-on-simultaneous-letter-controls).
It does not realize the reversed rows or exclude the outside solution.

## An unconditional test for an arbitrary closed operator

Work modulo β only. Take a closed binary K and D x = K x x. If S(D)
is finite, there is one c in S(D) with the following property.
Form the three maps

    L x = K x c,            R x = K c x,             D x = K x x.

For every finite nonempty list of closed observations Pᵢ agreeing at c,
there is N ≥ 1 such that, for **any** words Wᵢ of length N in those maps,
one closed program U satisfies

    U(c,…,c,z,c,…,c) = Pᵢ(Wᵢ z)       openly at position i.               (3)

U may depend on the words. N precedes their choice. In particular failure
at every fixed point proves infinitude of the full fixed set. To apply
this to a general F, split occurrences of its input into two groups to
form K, or use any other binary presentation with the same closed diagonal.
The choice of c can depend on that presentation.

In [Switch perturbation §5](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2a0daa4e073276a6cf443b102d9da8e6663eb57b/notes/switch-perturbation.md)
the seed has one recursive call. A cut there gives powers of the whole
operator. Here a second call lets us keep either argument at c, even
when K uses or discards its inputs differently at successive steps.

## Construction and replay

Put J = λa b.a b. Choose a closed normal E with E J →* K. Abstract over
a fresh j after guarding every application M N recursively as j M′ N′.
For a closed normal tag t use

    W = λs z k.k J s z
    V = λv p f.f (v v t W E) (v v t W E)
    Z = V V,                 S = Z t W E.

Only the root of Z can fire. It gives λp f.f S S. Hence S reduces to
W S S E and then to K S S. Two seeds Z with distinct tags cannot
coincide, even when comparing different programs K. Their normal
halves cannot contain each other's redexes.

Take infinitely many distinct normal tags. Under finiteness some c
occurs infinitely often as the class of S. Use a different such tag for
each Pᵢ. Join the Pᵢ(Sᵢ) at a common reduct. In each history follow the
initial Z through copying and erasing. Its root step supplies two new
seeds at the next generation, starting at generation zero. An uncontracted
seed cannot act as a lambda. The terminal groups from different histories
are disjoint by normality and the tags, also under arbitrary binders.

Choose N bigger than every generation encountered. Write a selected word
in outermost-first order. In each history activate the initial seed. At
a root step in generation g activate just the left, just the right, or
both successors according to letter g of the word. Other descendants
stay inactive. Give an active Z at generation g the reading

    λp f.f u v,

where the active slots contain the suffix after letter g applied to
the fresh input zᵢ, and an inactive slot contains the literal Sᵢ.
Reading this seed applied to t,W,E gives the suffix *starting* at g,
since Sᵢ = c. Thus each active root step preserves the reading modulo β.
Inactive steps need no marking. For external steps the substitution
lemma applies, with all new free variables fresh. Setting zᵢ = c restores
every reading to the original seed up to β since all three maps fix c.
At the common endpoint replace all active groups together, then abstract
over the zᵢ. Restoring all but one group proves (3).

## Simultaneous rows and the exception bound

Pack tuples by λh.h x₁ … xᵣ and write πᵢ for projection. Use the update

    K(u,v) = tupleᵢ Q(fᵢ(u)) (πᵢ v).

For any seed answer S of this update the tuple equations follow by
projection. The tuple is its own repacking because it equals the output.
Holding the first input fixed at S, the ith projection after n applications
of R is (Q(fᵢ(S)))ⁿ applied to the original ith projection.

Suppose two **different normal tags** give a bad occurrence each,
meaning fᵢ(S) = A and πᵢ S = A. Even the systems, tuple lengths and
positions may differ. Join the two projections at their common value A.
Use the replay above with all letters R. Finiteness of either solution
set is unnecessary. The first history is restored by its own S, the
second by its own S′. As input for each group use its tuple with only
the offending coordinate replaced by a fresh variable. When that variable
is A the original tuple is restored. We get a binary T with

    T(z,A) = (Q A)ᴺ z = T(A,z).

This is a unit at A on A,B. By C028, starting with the constant singleton
family and prepending Q at each step with next parameter T(parameter,head)
increases the count at A by one and keeps the count at B equal to one.
Indeed A allows heads A,B leading to A,B, and B allows only A leading
to B. Tuple projections and repacking count every solution. This
contradicts a missing positive count.

Thus at most one normal tag can ever be bad across all these systems.
Any other tag gives (2) by the two row hypotheses. The choice need not
be effective from Q,A,B. In particular, take one coordinate with control
π₁. Neither letter can meet (2). The projection is the outside self-loop.

## Checks and limits

Run `python3 -B experiments/route-c/feedback_rows.py`. Of 144 three-element
tables with the two rows and no outside self-loop, two cannot express a
unit at A by Q, constants and composition alone. For example take rows
ABB, ACB, ABB in order A,B,C. Close the evaluation triples on AA,AB,BA
under Q. The vector ABB is absent. This is a finite algebra control only.
The script also checks nine seed shapes, both recursive calls, the
normal decoder and a single active right slot under a fresh binder with
the named and de Bruijn reducers. The unbounded marking proof is informal.
