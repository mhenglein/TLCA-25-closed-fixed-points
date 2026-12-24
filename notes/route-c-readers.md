# A sharp bound for incompatible input readings

[Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/151#issuecomment-7893757316) · [Problem](../research/problem.md) · Ordinary argument in λβ

The [branch test](route-c-branches.md) cannot descend inside a
root-active computation. Here is a restriction on the open equations
there. It allows several incompatible readings at the same state.
For m readers and d layers **at most mᵈ inputs can independently
reproduce the d-th power**. The exact bound for unequal depths is
Kraft's inequality. It is attained in pure β by an injection passing
the branch list requirement at every history, with a bottom tree
and infinitely many fixed classes. Thus even sharpness at every
depth plus that requirement does not settle the count.

## The bound

Use the hypotheses and notation of [Return phases §1](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/1a587026281e2a3f1621f5f2bf5bfb11d1d99406/notes/return-phases.md#1-matching-two-readings).
F z at a fresh z is root-active. No reduct is a binder, variable
or application whose operator has no binder reduct. This persists
under substitution: its infinite deterministic weak head run
contracts at the root infinitely often, unchanged by filling z.
Take the pairs Cᵢ(z) of immediate children just before those root
contractions. One may start with any open presentation of F z.
Write = for β throughout.

Fix V with F V = V. A reader at i is a closed D with D Cᵢ(z) = z
openly, supplying both children. Suppose for any finite list of
sufficiently late indices with Cᵢ(V) all equal componentwise, **m
readers cover the list**. Each works on its own subset of indices.
The readers may depend on this list. Here m ≥ 1.

Let T be a closed program of arity k ≥ 1. For nonnegative dⱼ assume

    T(V,…,V,z,V,…,V) = F^(dⱼ) z        with z free at position j.

Then

    Σⱼ m^(−dⱼ) ≤ 1.                                                   (1)

In fact m may be any real number ≥ 1 under the following weaker
hypothesis. Weight the matched indices arbitrarily by positive
weights. One reader must work on a subset with at least 1/m of
the total weight. A cover by m readers suffices by averaging.

**Proof.** Induct on the largest depth. A single row is immediate.
If a depth is zero the corresponding expression reduces to z.
Replacing the other V inputs by fresh names still gives that
projection. Indeed V is a closed zero (no abstraction reduct).
Copies can be erased or duplicated but cannot supply a binder or
become z. Mark the substituted copies. Skip steps internal to a
mark. At every other step the redex is already present before
filling, since no marked term supplies the leading lambda. Ordinary
substitution copies or erases whole marks because their contents
are closed. At the target z no mark remains. Any second row would
then be constant V. This is impossible: every Fⁿ z needs z.
Otherwise join to a closed representative from a late stage at
F^(n−1) z. The two children at that join agree with some late pair,
so applying its reader makes F^(n−1) z closed up to β. Repeat down
to z. Here and below the pair assertion follows by
[head factorization](../formal/FrontierResearch/WeakHead.lean#L284):
after the head prefix, internal steps preserve both child classes.
So do the head steps up to, but excluding, the next root contraction.

All depths now positive, take distinct variables for all k arguments
of T. On row j substitute z at j and V elsewhere. Join each such
expression to a sufficiently late stage of F(F^(dⱼ−1) z).
Project its reduction to the open template as above. Join the
finitely many resulting **open** reducts. The template cannot reach
a variable or binder: one row would then give z or a binder, contrary
to root activity. Write the resulting common application as L R.

On each row the open continuation replays at the actual join,
keeping independent reducts of V in the copies. Each open redex
remains a redex. Since the final open term is an application,
each child of the replayed endpoint is a reduct of the corresponding
filled child L or R. Factor the entire path from the chosen late
stage to this endpoint. Internal steps after the head prefix act
within the two children. Extending that prefix to just before the
next root contraction changes only the operator by reduction.
Consequently the filled L,R agree componentwise up to β with Cᵢⱼ(F^(dⱼ−1) z) for some late iⱼ. Substituting
V for z shows these indices match at V. Choose a reader D for
at least 1/m of the weight with weights m^(−dⱼ). In D L R fill
unselected variables by V and abstract the others. This gives
the selected rows with depths decreased by one. Induction bounds
m times their original weight by one, proving (1).

## What a finite count would force

Take one normal code Q with Q I = F. Use the [bare calls](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/1a587026281e2a3f1621f5f2bf5bfb11d1d99406/notes/replication-rate.md#1-calls-and-two-ways-to-use-the-input)

    L = λd q a v w b.q I,    Pₜ = λr.r L Q t (r r),     Uₜ = Pₜ Pₜ.

Here Uₜ → Pₜ L Q t Uₜ → L L Q t (L L) Q t Uₜ →* Q I Uₜ.
The six arguments of L end just before the intact successor.
At finite count all closed tags give one V by the [finite range
argument](route-c-composition.md#two-facts-used-below). Apply (1)
at this V. Take any common reduct of any finite list of different
normal tags' calls. For tag j follow its initial call at generation
zero, copying and erasing marks and following the successor at the
next generation on unfolding. Let dⱼ be the largest generation ever
used on that path, including discarded marks.

**These actual dⱼ satisfy (1)**, independently of the chosen paths.
At the common endpoint groups from different tags cannot coincide
or nest since their redexes have distinct normal halves. Replace
each remaining generation g of group j by F^(dⱼ−g) xⱼ. This is
one open template. Filling any other group at V restores the
original calls by β. The reading on group j gives F^(dⱼ) xⱼ,
since one unfolding installs the coefficient Pₜ L Q t = F.
Ordinary steps commute with replacement. This is exactly the
hypothesis of (1), with no uniform padding of the different paths.

In particular excessive total weight excludes such a merger.
For m = 1 even one pair is impossible, recovering the common-reader
case. For larger m, producing a large number of calls alone does
not violate the inequality. Their individual opening depths matter.

## Attaining the entire region

Fix any integer m ≥ 2. For the universal [stack tree](route-c-payloads.md)
L M put U = Ω (L M) (L M), where δ = λd.d d and Ω = δ δ. Use
Q = λi.i δ δ (i L M) (i L M), normal with Q I →* U (new Q). Write
[u;x₁,…,xₘ] = λk.k u x₁ … xₘ and put

    K = λu x₁ … xₘ.[u;x₂,…,xₘ,x₁]
    D = λd s.d d (s K)                P(s) = D D s
    J = λj f q.f f [q I;j j f q,…,j j f q]
    V = J J D Q
    F = λx.P([U;x,V,…,V]).

P(s) repeats two head contractions rotating its state. Every
pending argument is consumed, so F z is root-active. V opens to
F V. Each phase has a reader selecting the current position of
z from the right child. At V all phases agree componentwise.
For every input the common left child before contraction is
λs.D D (s K), up to renaming.

Two outputs can agree only if their tuples agree after rotations:
join, factor the head steps and compare the right children.
Each next state is the preceding tuple applied to K. The rotations
therefore suffice too. If the two variable slots do not align,
both inputs must equal V by projection. Thus F is injective.

The operation P([U;x₁,…,xₘ]) gives F z openly whenever only one
input changes to z from V. This attains m at depth one, so the
weighted reader bound cannot be lowered. For every finite list
satisfying (1) take prefix-free words of lengths dⱼ on m letters.
To see existence, assign in increasing order of length. At length
d the earlier words exclude exactly the sum of m^(d−dᵢ) descendants,
leaving a slot by (1). Use this operation at every internal node,
put the corresponding variable at each word and V at every unused
child. A subtree on all V's returns V. The selected path thus gives
exactly F^(dⱼ) z. This realizes even the unequal-depth boundary.

## Checking the control against all solutions

For any closed normal tag t use

    Jₜ = λj f q a p.f f [q I;j j f q a t,a a f q,…,a a f q]
    Xₜ = Jₜ Jₜ D Q J t.

Opening gives F Xₜ. Pass the normal J, rebuilding each V afresh.
Passing V directly fails the literal recurrence if it reduces before
substitution. For separation choose the following cofinal displays
from Xₜ. Open each old Xₜ or literal V once. Fully develop each old
decoration. In old P nodes advance once and complete the rotation. The resulting trees have internal
nodes
P([u;…]) with u a reduct of U and exactly one distinguished leaf
Xₜ, with possible V leaves elsewhere. At each new node finish
Q I to U. These rounds extend full development: the halves and
the tuple constructor have no redex and the old D D opens once.
For clarity, if R reaches S in n parallel rounds and the first
wave ends at R′, S reduces to the n-fold full development of R.
That development reduces to the (n−1)-fold full development of R′
by monotonicity, since R′ extends the first development. Repeating
gives cofinality (the zero-round case needs no wave).

At a join with Xₛ continue to such a display on the t side.
To reach a displayed P node, the other seed must consume all
its head binders. Before this the only stop with two operands
still has a normal last operand (t or s for a tagged call, Q
for V), whereas the target tuple contains redexes. After opening,
head steps rotate the state. By head factorization its right
operand must reduce to the displayed tuple. In reducing an iterated
rotation to a lambda, the head steps first expose the preceding
tuple, then pass its fields to K. Induction gives the rotated list
of original fields with only internal reductions. Thus along the
distinguished path the other side must continue with a reduct of
Xₛ or V, never the universal field, which is always first. To
reach literal Xₜ requires five operands. This is possible only at
the initial tagged stop with unchanged normal tag. Therefore s = t.
The binder count is on the head spine, allowing arbitrary internal
reductions before the next head contraction.

Nevertheless the [branch test](route-c-branches.md) holds for **every**
history pair and every observer. Each entry is in im F. Represent
it with the requested list already exposed permanently inside U.
The whole input is a closed root-active term. In P([h;x,V,…,V])
with h fresh, no reduct loses h. Indeed at every head stop the
last operand still reduces to a rotated tuple with first field h,
by factorization and confluence. A loss could not be undone.
Filling h by the displayed U preserves at least one whole copy up
to reduction: U is a closed zero, so any erasing path would replay
with h free. Hence every reduct still has the list.

Track the whole input in the observation. A stable descent cannot
enter it, since root activity excludes a displayed root. Thus a
stopped subterm lacking the list contains no copy. Replay with
any other entry, which is a zero too. The displayed splits stay
stable: a binder after changing zeros would lift to a binder with
the copies replaced by variables, hence at the original filling.
The stopped subterm is unchanged.

[Checks](../experiments/route-c/readers.py) compare finite prefix
packing to the inequality and replay the displayed openings and
rotations with two reducers. No finite search proves the bound.
In fact [no finite-count operator can fix two of these seeds](route-c-rotation.md).
The remaining question is whether genuine exhaustion forces
an overweight family when there are several incompatible readers,
or how to exclude an operator with no such readers.
