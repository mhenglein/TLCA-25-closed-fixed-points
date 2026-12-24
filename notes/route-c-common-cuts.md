# A single sequence tests every open presentation

[Route C](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/151#issuecomment-7919968113) · [Problem](../research/problem.md) · [Finite controls](../experiments/route-c/common_cuts.py)

For **any** closed F there is a computable sequence Sₖ of actual closed
β-fixed points of F with this property. Every class c occurring infinitely
often passes the simultaneous test below for **all** open presentations.
In particular a finite exhaustive list must contain such a c. If every
fixed class fails some test, this one sequence eventually leaves every
finite set. This criterion does not assume the reversed rows.

An open presentation is a closed r-ary K, r ≥ 1, with

    K z … z =β F z        at one fresh free z.

Take any finite nonempty menu of these, any positive m and closed unary
P₁,…,Pₘ agreeing at c. There is N ≥ 1 such that the following holds.
Choose m finite ordered trees. Every leaf has depth at least N. Each
internal vertex independently uses a menu entry on its children, with
the indicated arity. Give every leaf its **own** fresh variable. Write
Tᵢ for the resulting open expression and Xᵢ for its block of variables.
There is one closed program U on all the blocks with

    U(c,…,c,Xᵢ,c,…,c) =β Pᵢ(Tᵢ)       openly, for every i.               (1)

Here every variable outside block i gets c. The depth N precedes the
choice of trees, while U may depend on them. One can tie variables
afterwards or set any of them to c. This strengthens the
[two-call test](route-c-feedback-rows.md#an-unconditional-test-for-an-arbitrary-closed-operator).
It keeps one centre across presentations, and even siblings can now use
different terms and change different descendants.

**Finite escape bound.** Suppose each entry cⱼ of a proposed list fails
one test using mⱼ observers and a specified finite menu. Then among any

    1 + ∑ⱼ (mⱼ − 1)

different indices sufficiently far out, some Sₖ is outside the list.
The threshold can be computed given the menus with their open equality
proofs. This does not decide failure or identify which output escapes.

## Preparing the sequence

Enumerate presentations with finite open conversion proofs, with
repetition, including the unary F. Start at F z. At stage k join the
preceding term and the next diagonal by searching for finite reductions
to a common term Mₖ(z). Confluence ensures termination. Keep the paths.
For each earlier presentation the diagonal still reduces to Mₖ.

Give each occurrence of z in Mₖ its own slot and abstract to get Hₖ of
arity rₖ. Use a single ignored slot when z disappears. For every earlier
K there is a map σ from these slots to the arguments of K with

    K x₁ … xᵣ =β Hₖ x_{σ(1)} … x_{σ(rₖ)}.                               (2)

Indeed replay the diagonal reduction after distinguishing the inputs.
Changing variable names cannot remove a redex. A contraction transports
each surviving variable from its body or from a copied argument. Use
fresh binders throughout. Every surviving free occurrence has a unique
input label along this particular replay. No independence of the path
is needed. If no variable survives, use any σ.

Choose pairwise different closed normal tags tₖ. At stage k, writing
r = rₖ, take normal E with E J →* Hₖ for J = λa b.a b, by guarding
each application with an abstracted variable. Use

    W = λs₁ … sᵣ q.q J s₁ … sᵣ
    V = λv p h.h (v v tₖ W E) … (v v tₖ W E)      with r calls
    Z = V V,             Sₖ = Z tₖ W E.

Z has just one redex, and Sₖ →* Hₖ Sₖ … Sₖ =β F Sₖ. Different tags
prevent equality of the literal marked redexes even at different
arities. Their proper subterms are normal.

## Reading different trees at a join

Suppose m different stages after the whole menu has appeared have
answer c. Use one per observer. Join their observed answers at a
common reduct. Start at the Z inside each observed answer. As in
[the two-call replay](route-c-feedback-rows.md#construction-and-replay)
keep track of copying, erasure and root openings. Each root opening
creates rₖ successor marks in the history from stage k. Let N exceed all generations encountered
in the finite histories, counting the original as zero.

For history i, assign Tᵢ to the initial mark. At a root opening of a
mark assigned a tree T with children T₁′,…,Tₛ′, assign child σ(j) to
successor j using (2) for the root of T at this stage. Copies keep the
same assignment. A leaf is never needed as the root of an assigned
tree at a surviving mark. Read each such mark as

    λp h.h T′_{σ(1)} … T′_{σ(rₖ)}.

Applied to tₖ,W,E this gives T by (2). Thus a marked root opening
respects the reading, and exterior steps respect it by substitution.
At the all-c assignment every subtree gives c by induction, so the
reading restores Z up to β by one opening. The terminal groups from
different histories cannot intersect by the normal halves. Read all
groups together and abstract the variables to get (1). In particular
the m chosen indices suffice regardless of any later indices. Counting
how many can hit a failing class gives the escape bound.

## A finite certificate of failure

Put δ = λx.x x, a = δ δ and b = a I. No binary term has unit a
on a,b. Indeed a reduction of U(a,a) to a exists since a reduces
only to itself. Replay with the two inserted arguments as fresh
variables. Skip their internal steps, since they cannot supply a
binder. The end a has no proper occurrence of a, so the open answer
is a constant or one variable. Neither gives b on both mixed inputs.

For an entry c supply a nonempty finite directed graph, allowing cycles.
At each vertex v specify a closed dᵥ, a closed Hᵥ and a presentation Kᵥ.
The ordered list of children w₁,…,wᵣ has the arity of Kᵥ. Require

    Hᵥ a = c,       Hᵥ b = dᵥ,       Kᵥ d_{w₁} … d_{wᵣ} = dᵥ.

For a root o supply a closed P with P c = a and P dₒ = b.
These and the open diagonal identities need only finite positive
β proofs. Unroll the graph from o to any depth. Use two copies of
this tree with both observations P. In each block substitute Hᵥ z
at a leaf labelled v, using a separate z per block. At a this
restores the block to c. At b the tree computes dₒ by induction.
Thus (1) would give the impossible unit. This certifies failure
with m = 2. A list of k candidates with certificates misses some
answer among k+1 sufficiently late terms of the sequence.

For example, F = I and c = a use one loop with H, K and P all I
and d = b. The certificate is only sufficient. The same proof works
with any pair known to admit no such unit. It requires the whole
graph, including the maps Hᵥ from the chosen pair.

## Two checks on scope

* With K x y = λp.p x y, a binary tree of depth two can give
  ⟨⟨z,c⟩,⟨c,z⟩⟩. No two uniform layers from the earlier test give this
  pattern. Both halves need z, so the outer layer must duplicate a
  single inner value, whereas these halves differ by projection. For
  this operator the fixed count is infinite. This check compares the
  allowed trees, not the strength of the two infinitude criteria.
* In [Closed arguments §1](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2a0daa4e073276a6cf443b102d9da8e6663eb57b/notes/closed-arguments.md#1-the-coding)
  the different codes E(I), E(Ω) give the same answer on every closed
  argument. A common refinement as in (2) for these two unary codes
  would make them agree at a free variable, hence equal after abstraction
  since both have lambda representatives. Thus closed agreement cannot
  justify this step.

Run `python3 -B experiments/route-c/common_cuts.py`. Both reducers check
1,411 three-colour assignments over 21 diagonal paths including erasure,
duplication and binders, and the seed openings at arities 1 through 6.
The unrestricted argument is informal. No failure at every fixed class
of an arbitrary operator with two solutions has been established.
