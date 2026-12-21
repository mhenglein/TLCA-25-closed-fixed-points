# When one print gives all the needed values

[Route C](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/151#issuecomment-7911766044) · [Problem](../research/problem.md) · [Controls](../experiments/route-c/normal_lists.py)

Can a list of normal terms on arbitrary data select just a few fixed
classes? Here is a family where the count is exactly one or countably
infinite. Neither the state nor a program on that state has to be
marked in the list. One usable print implies that **every** required
value is linked. The obstruction for arbitrary lists is stated below.

## Construction in pure λβ

Use the [stream and window theorem](route-c-windows-cost.md#a-window-test)
with pairs ⟨x,y⟩ = λk.k x y, identity I and stream classifier J. Write
= for β throughout. Fix a state update s(z). Use a visible infinite
sequence W = h h with h = λd.⟨I,d d⟩. Put

    B(z,x) = ⟨z,⟨W,J_{r(z)}(x)⟩⟩,       F X = λz.B(z,X s(z)).

Take a computable sequence of arbitrary finite tuples t(z), with only
z possibly free. For each tuple of length k use **all** β-normal terms
N in the k parameter names. The tail L(z) of the list prints

    N[t(z)]   linked to   I

by simultaneous capture-free substitution. Interleave all tuples and
terms. No normalization of an input is required. The stream can emit
the closed abstraction of N applied to the tuple, evaluating codes as
in the [target lists](route-c-windows-cost.md#exact-dichotomy-for-lists-targeting-states).
Include the same two initial copies of the default as there. Explicitly
take V = λd z.⟨z,⟨W,J_{[u,u,L(z)]}(u)⟩⟩ with u abbreviating d d s(z)
and brackets denoting a triple. Then D(z) = V V z, with

    r(z) = [D(s(z)),D(s(z)),L(z)],       D(z) →² B(z,D(s(z))).

## The test at one state

Call a tuple active at z when **both** conditions hold for that tuple.

1. Some component has a head normal form λx₁…xₘ.xᵢ A₁…Aₗ with
   1 ≤ i ≤ m. A free head does not qualify.
2. Some closed program R on its k inputs satisfies R t₁ … tₖ = s(z).

The following are equivalent, even at open states.

* Some tail print equals B(s(z),v) for some v.
* Some tuple is active at z.
* For every closed unary X, the tail links X s(z) to I.

Prove the first implication in the stronger form needed below.
A tail print equal to ⟨s(z),⟨W,Q⟩⟩ for **any** Q forces activity.
It cannot be I by head shape. Project the first field of the
template N on its parameter names and abstract them to obtain R.
Suppose no component of its tuple has a bound head.
Such a component, applied to any operands,
cannot provide a new bound head. An unsolvable head keeps reducing
without exposing a variable, even if initial binders are consumed.
A free head stays free. Freshen all surrounding binders away from
the data. In particular at a node of N headed by a parameter, even
under local lambdas, substitution cannot give the pair head λk.k A B.
At a node headed by a local binder the head and arity are unchanged.
Thus reading pairs right, left, then right forever, as required by
the outer pair, inner pair and W, would already be possible in N.
This contradicts finiteness of the normal term. A free head may
have W as an argument, so mere infinitude of its tree would not work.

In fact one can add any effectively listed templates N on the same
tuples if the **open** head tree of each such N fails that one
infinite pair path. This includes finite Böhm trees. Read each node by head
reduction before substitution. At an unsolvable node substitution
cannot help, since head reduction never demands a free variable.
At a head normal form apply the preceding two cases and descend
into the indicated child. This proves transfer for every finite
prefix, which suffices. No test deciding membership is assumed.

Conversely, from item 1 build a neutral normal expression e headed
by the corresponding parameter. Supply m arguments, choosing I except
at i, where we choose λy₁…yₗ.I. After substitution e reduces to I.
Take the expression X (R u₁ … uₖ) on parameter names u. Recursively
replace each application P Q by e P′ Q′. Induct on the expression.
Variables stay unchanged. At an abstraction freshen its binder away
from the data and parameters, then use the induction under it.
At an application both translated operands are normal and e has a
variable head, so no redex is introduced. After substitution reduce
the operands by induction and e to I, then I P to P. This recovers
the instantiated application and proves the third claim.
Finally take X = λw.B(w,I) to recover the first claim.

## Exact count and threshold

Starting at z, let q be the first i ≥ 1 with an active tuple at
sⁱ⁻¹(z), or infinity if none. For every n ≥ q and every closed X,

    (Fⁿ X) z = D(z).

At the preceding state the tail links both remaining values to I,
including the default. Use the stream identity and work backwards.
There need be no F layer left at the linked inputs.

For 0 ≤ n < q put Xₜ = λw.⟨w,⟨W,⟨t,I⟩⟩⟩. Then t ↦ (Fⁿ Xₜ) z
is injective on closed classes. At each layer cancel pairs and
read the two old wrappers at a finished join of J. If not at the
same slot, both inputs match prints. Each has the required pair
path and first field, even at the last layer with Xₜ. So a tail
match would already imply activity by the first implication above.
Both inputs can only equal the default in this case. Continue down
to Xₜ sⁿ(z), where ordinary pair cancellation recovers t.

Test q at **one fresh variable**. Finite q makes F^q constant on
closed inputs by abstracting the equality of binder bodies. Thus
there is exactly one periodic class. Otherwise there are windows of
every length. The only eligible literal prints are the first two.
Use them and D at the next state as the menu, paying four steps
for the projection and two to unfold D. The proof of the window
theorem applies verbatim with one extra pair cancellation before
reading J. Its delayed probe still supplies k to an outer pair,
and the code for the new B has fixed decoding cost. Thus for every
closed T a closed E satisfies

    E t = F(E(T t)),        E t = E u  iff  ∃j ≥ 0, Tʲ t = Tʲ u.

Taking T = I gives countably infinitely many fixed classes.

## Removing W from the operator

For **normal** N the same conclusions hold for the original
B(z,x) = ⟨z,J_{r(z)}(x)⟩ under the following condition along the
tested orbit. At each step before activity, in every tuple from which
the next state is definable, each component either has a head normal
form or reduces to λx₁…xₘ.Ω A₁ … Aₗ, allowing m,l = 0. Here
Ω = (λx.x x)(λx.x x). Keep W only in the terminal probes Xₜ.

Suppose a tail print matches B(s(z),v) **before activity**.
Projection gives item 2 for its tuple. Consequently no component
of this tuple has a bound head. Every component with a head normal
form therefore has a free head, which stays free after application.
The remaining components have the stated Ω form. Neither kind can
supply the outer pair, so N must supply it. In its second
field a local binder head or a free head gives a head normal form,
whereas J has none. A parameter with the displayed Ω form,
even under lambdas and applied to other terms, retains a prefix of
binders followed by Ω with some operands. Only one binder could
match J. Open it. With positive operand count the operator just
before the last operand can never expose a binder. In every reduct
of the body of J it can. By [exact head factorization](../research/claims/C019.md)
the stop has between five and one pending operands of the front
call. Its operator before the last operand still reaches the final
binder by confluence. With zero operands the only reduct is Ω.
A join there would require a one-operand stop whose final binder
reduces to λx.x x. Its body instead begins another fully supplied
front call, which has no head normal form. This proves exclusion.
For the terminal probes use the earlier infinite path argument
unchanged. No restriction is needed at or after activity.

## Limits

With s(z) = z and just the tuple (I), the tail links every closed
term to I. All fixed points agree at every closed argument, yet
the fresh state cannot be recovered and the count is infinite.
With just (z) the fresh state is recoverable but has a free head.
With (z,I) both tests pass and F is constant on closed inputs.

The visible path matters. Without W an opaque input Jᵣ(I) can
supply the second field of ⟨I,Jᵣ(I)⟩ by the normal template ⟨I,u⟩.
This is a local failure of the extraction argument. It does not
give a finite counterexample. Arbitrary selective links can omit
the normal programs constructed above. No reduction of an arbitrary
operator to this family is known here.

Run `python3.12 -B experiments/route-c/normal_lists.py`. Two reducers
replay substitution on normal bodies through size seven with five
choices per argument, and reconstruction of every closed program
through size seven. The bounded observations and shortcut controls
do not certify the unbounded proof.
