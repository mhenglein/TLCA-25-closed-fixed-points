# A necessary infinite path can have no computable choice of edges

[Route C](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/151#issuecomment-7894449691) · [Test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/151#issuecomment-7894551229) · Ordinary proof sketch in finite λβ

Two solutions of any finite system require an infinite path through
its input positions. On this path **no finite segment can shorten
all paths of some fixed length**. The statement allows the other
inputs to change with the chosen position, and even new presentations
at every visit. Unlike the [width test](route-c-strands.md) it needs
no bound on copying, no zero and no law between powers.

The path need not be computable, even for one binary expression
with an explicit computable infinity of fixed points. We determine
the full count for a family controlled by arbitrary computably
enumerable sets of forbidden words.

## Elimination in the general problem

An arrow relation is any reflexive relation on closed β-classes
preserved by application. Call a closed unary J shortening if, for
some l ≥ 2, every such R satisfies

    x Rˡ y   implies   J x R^(l−1) J y.

Constants qualify. So does J if for every pin w there is a binary M
with M(x,w) = J x and M(w,y) = J y on closed inputs. Take w to be
the middle vertex of a two-step path. The class is closed under
arbitrary closed pre- and postcomposition.

Use the [joint separation theorem §4](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/4628bf958200d4b14d37ffe16bc9a3df71e80013/notes/selector-comparisons.md#4-a-separating-test-with-no-fixed-bound-on-the-proof).
For distinct closed P,Q the theory generated over β by

    J(h P) = J(h Q)    for all shortening J and all closed h

still separates P,Q. A theory is an equivalence compatible with
application. The joint conclusion matters because intermediate values
can be unrelated to the fixed set and different J can use different l.

Pack two distinct solutions of the same system as Church tuples P,Q.
At some coordinate i the projections pᵢ,qᵢ still differ in that theory.
Start with observer H = I. Whenever H pᵢ and H qᵢ still differ,
write the i-th row as a program on a list of coordinate inputs,
allowing repetitions. Only its values at the two tuples are needed.
Change its arguments from the P setting to the Q setting one at
a time, in **any** order. At some change, of coordinate j, the two
successive outputs under H still differ. Let C be this unary section,
freezing every other argument at its current value. Continue at j
with observer H ∘ C. All choices of row and order may depend on the
path already taken.

This continues forever. If any nonempty consecutive segment were
shortening, the prefix ending there would be shortening. Apply a
generating equation with h the current projection. This contradicts
the maintained difference. In particular a finite segment of any
length must transmit arbitrarily long distances without any loss,
in the following precise sense. For each l ≥ 2 some R and endpoints
give directed distance l both before and after the segment, by
failure of shortening and nonexpansion. R and the endpoints can vary.

**Removing unknowns.** Freeze some coordinates at arbitrary parameters.
If every path in the remaining subsystem meets a shortening segment
for every such freezing and every candidate pair, the remaining
solution is unique. Existence and a closed program for it follow by
ordinary tuple recursion with the parameters free. Substitute that
program in the frozen rows. Projection and reattachment give a
bijection of all closed solutions, since the eliminated coordinates
are uniquely determined. A uniform bound on segment length is not
needed. With fixed finite choices of sections for a given pair,
arbitrarily long paths avoiding all losses would give an infinite
one by finite branching.

## Why repeating one path is insufficient

For n ≥ 2 use Church n-tuples with projections πᵢ, indices modulo n.
Let D(x₀,…,xₙ₋₁) have field i equal to πᵢ₊₁ xᵢ. A section at i
followed inside by one at j loses the entire input unless j = i+1.
Thus repeating any word of length less than n eventually loses
the input, regardless of the other arguments. Yet the diagonal
fixes exactly all constant tuples, by projecting its equation.
Here a period n works. Next we exclude **every computable path**.

## A binary equation with an exact count

Fix a computably enumerable list W of nonempty finite binary words.
A legal word has no contiguous factor from W. Store the state s
as a Scott list, newest letter first. Nil selects its first argument,
and i:s selects argument i+2 applied to s, using three arguments.
Use I = λx.x. Define a program G by this recursion.

* After reading r bits, reverse those bits to chronological order.
  If a factor has appeared by stage r of W, return λx.I immediately,
  before inspecting the remaining tail.
* Otherwise inspect the next constructor. At nil return I. At a
  bit continue with it recorded and r incremented.

This is an ordinary closed program. Use self-application for the
scan, storing a finite list and numeral, and bounded simulation on
that data. Each finite stage terminates on the recorded bits.
No behavior on a malformed tail is assumed. With Church pairs put

    D(x₀,x₁) = λs.⟨G(0:s)(x₀(0:s)), G(1:s)(x₁(1:s))⟩
    F x = D(x,x).

Along any word i₁…iᵣ compose the corresponding sections, first
letter outermost. All frozen siblings can be arbitrary closed terms.
Here a section has **one** unknown child. By induction on the
length, expanding the state binders leaves a single occurrence of
the free input. The sibling is closed and the selected child is
written once, as an argument to a guard. Before reducing the guards,
the final call is guarded on the list
iᵣ:…:i₁:s. If the chronological word contains a factor enumerated by
stage r, that guard rejects before reaching s, or an earlier rejection
already discarded this call. Indeed we may reduce inside the guarded
branches before evaluating enclosing tests. Thus the entire composition
loses its free input. An early rejection in the final scan itself is
also sufficient.

**No infinite legal word.** At some finite level every word is
illegal by finite branching of the static tree of legal words.
For each of the finitely many words at that level choose a factor
and its enumeration time. Take N at least the level and all these
times. In the full diagonal Fᴺ z both children can contain z.
Expand the state binders first. Every one of the 2ᴺ final calls
now has its own rejecting guard, since every extension retains
its prefix factor. Reduce all of these disjoint guarded calls
to I even under the outer binder. Thus Fᴺ z
equals a closed term and there is exactly one closed fixed class,
including any candidates outside the intended list representation.

**An infinite legal word.** For each d use any legal prefix of
length d. Apply Fᵈ z to nil, then project along those d bits. This
observer C gives C(Fᵈ z) = z w openly, where w is the final list.
Indeed at the j-th step project the actual Church pair by selector
iⱼ. This discards the entire sibling. The selected guard passes
since the list now contains only the first j legal bits in reverse.
The result is F^(d−j) z applied to this new list. For each finite
d, C contains only nil and d ordinary projections besides its input.
No single program for the infinite sequence is claimed or required.

Use the [bare calls](route-c-readers.md#what-a-finite-count-would-force)
with a common normal code for F. These are fixed. If two different
normal tags gave one class V, cutting the two paths of a join at
one common depth d ≥ 1 would give M with

    M(z,V) = Fᵈ z = M(V,z)    openly.

Run weak head reduction on C(M(x,y)). It must reach a variable
head. An infinite run would persist on both fillings and a binder
would persist too, whereas each axis gives z w. If the head is x,
the axis leaving x free forces exactly one operand, by confluence.
On the other axis V applied to that operand reaches a binder,
since V = F V and F V applied to **anything** gives a pair. This
contradicts the free head y. The one-argument binder property is
essential here. For instance V = I would allow x(y I) to give
z I on both axes, but I applied to an arbitrary term need not
reach a binder. Exchange the axes for head y. Thus
all distinct normal tags give different solutions. The count is ℵ₀.

## Defeating computable choices

Enumerate the partial computable binary sequences. For each index
e ≥ 0 put its first e+6 bits into W if all those computations finish
with bits. Dovetail. Every computable infinite word therefore has
a forbidden prefix. At a sufficiently long extension the stage
bound detects it. This works even with noncomputable frozen siblings.

Let aₙ count legal words of length n for the final W, a₀ = 1.
Extending by one bit only newly fails at a forbidden suffix, and
there is at most one forbidden word per length. Consequently

    aₙ ≥ 2aₙ₋₁ − Σ_{6≤j≤n} aₙ₋ⱼ ≥ (3/2)aₙ₋₁.

For the induction the cost relative to aₙ₋₁ is at most
Σ_{j≥6}(2/3)^(j−1) = 32/81 < 1/2. So there is an infinite legal
word. The operator has infinitely many fixed classes although
every computable path eventually loses even the open input.

[Tests](../experiments/route-c/elimination.py) check finite path choices,
rotation, a bounded Scott scan including unknown tails and direct
word counts. The first scan test caught a missing binder consuming
the remaining tail at a terminal branch. The corrected terminal
ignores it. The unbounded results above are ordinary arguments.

For TLCA 25, finding a surviving path alone still gives no general
projection like C. The projection here is supplied by the actual
pair constructors. Whether finite exhaustion forces a stronger
form of survival or permits a finite example remains open.
