# A single visit in the second image

[Route C](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/151#issuecomment-7890426799)
· [Problem](../research/problem.md) · [Controls](../experiments/route-c/entry.py)

**Ordinary argument in λβ.** Use any of the embeddings E of
[the application construction](route-c-algebra.md). Let H be any closed
operator. Suppose H(H X) = E(i) for **one arbitrary closed X**. Then
either H is constant on closed inputs, or there is a closed injection of
all closed β-classes into its fixed classes. In particular the whole
second image of a finite nontrivial example must avoid every such E.
No hypothesis on X, a return, or preservation of the algebra is needed.

We prove the same conclusion for H S = E(i) when S has infinite order,
meaning it exposes arbitrarily many leading binders. This suffices.
In the open head computation of H v a bound head persists on every
filling. Divergence after just finitely many binders persists too.
Neither allows H(H X) of infinite order. A head v after any binders
already gives the injection [by absorbing arguments](route-c-algebra.md#recovering-an-open-expression).
Otherwise every H X has infinite order.

## A comparison that remembers order

Use the [normal implementation and facts 1–3](route-c-algebra.md#a-normal-implementation).
Read a forest in preorder, root payload followed by each child forest
in tail order. Do not enter states inside a payload. A join is an
actual common reduct and size counts syntax nodes.

At a join of two forests at the same level, insert some raw prints
into both lists so that corresponding entries have **strictly smaller
joins**. Allow all closed index spellings of the scheduled prints.
In particular every old payload meets an opposite payload or a print.
After deleting on both lists every term β-equal to any possible print,
the remaining lists match in order with these same smaller joins.

Here are the details for unfinished joins. Follow the induction of
fact 1 on endpoint size with lists instead of scores. Give each list
position a separate index, even for identical terms. On the exact
head path a front block sends [M] ++ V to [P,M] ++ V, since the
wrapper parameter y occurs once in the new first child and the tail
parameter z once after that child. A base block sends [] to [Q].
These insertions compose without losing or copying any old index.
At remaining arity at least two, split the last wrapper and tail.
The rigid wrapper h M gives the smaller payload join. At arity one,
split the tail and open the common operator binder at fresh z.
Its two bodies are reducts of the front expansions with tail z,
so induction there gives the match for the old roots with insertions.
Append the match on the original tails. At tails, terminal variables
contribute nothing. Two base sources have empty lists. Applied children
split since their operators cannot reach binders. A base against an
applied child must first complete a base block, since before completion
its immediate operator can reach a binder. Split as for applied children.
All recursive comparisons use proper parts of the endpoint. The
external h stays the same throughout, including inside old payloads.
Only z needs to be fresh for them. Concatenating the submatches uses
each index once because the split source lists are disjoint. This is
an alignment along chosen factorizations. No uniqueness of origins
in the unlabelled endpoint or appeal to fact 3 is needed.

## Restore only the head of each call

Join H S with E(i) and continue to a finished display by
[cofinality](route-c-algebra.md#reading-every-supplied-argument).
Mark S and restore v as in [open recovery](route-c-algebra.md#recovering-an-open-expression).
In particular when a marked operator supplies a binder, save the
restored operand and absorb that application. Internal contractions
leave the saved reading alone, outside substitutions act on it.
A surviving mark reads v applied to some operands and has infinite
order. Indeed its current contents are a reduct of S applied to the
saved operands filled at S. Induct over the path, substituting into
the saved operands too when an outer binder fires. At an absorbed
step this just appends one more operand before contracting. At a copy
each copy inherits the assertion. Given k operands, expose k+n
binders of S and consume k. Confluence gives n binders from **every**
reduct of that application, for every n.

There is **no** restriction on the saved operands. For example
S = λz.E(j) loses its operand entirely. A mark may even cover a
prefix of w* D* in T(p). In this case take the entire T(p) as a
call, appending the restored remaining arguments to the saved list.
The other possible locations are whole subdisplays ending in T,
including leading binders. Indeed the generator interiors and numeral
fields are normal, the front and base prefixes have finite order,
and the other spines have rigid heads or permanent head divergence.
In particular no mark can cover a state, a pair or a variable.
A state exposes just one binder h. Its front cycles forever even
with a projection substituted for h, as h M is passed on as an
argument and never heads that computation. A pair exposes just one
binder with rigid body head. This test concerns the entire marked
term at the endpoint, independent of the context that produced it.
Use only outermost calls, treating their operands as opaque. These may
mention the local h or the pair binders. When comparing payloads or
stripping pairs always open the corresponding binders with the same
fresh names. Those names may occur inside the opaque operands.

A call at the top under leading binders gives the head v case. With
no calls we have a constant. Otherwise the restored expression has
the form L(v) = λx₁…xᵣ.T(p(v)), with calls in p. Expand the last T
until r exceeds the maximum arity K of the outermost calls. No new
call is added. The following property of this particular template
will matter after substitution.

* At each state, among its preorder payloads at most one **original**
  position can depend on surrounding names. Initially d(i) has none.
  Each T block makes a new state with the single C(p,x). Front and
  base expansions insert closed prints and move the old root once.
  The same assertion holds inside new printed states. Advancing a
  closed payload internally keeps it closed.
* Freeze the endpoint **before** restoration, after all copying.
  At each state outside calls, restoration preserves its whole
  forest skeleton. It only replaces subdisplays, never an A or C
  constructor or a first state field as a whole. In two copies
  after restoration and filling, each position is
  either unchanged between copies, contains a corresponding explicit
  call on both sides, or is the one possible exception. This applies
  recursively at every state outside the opaque operands. If a position
  contains a call in one field, the other field is unrestricted.
  Substituting arbitrary terms for the first k of the xᵢ cannot erase
  an explicit call. Its path runs only through abstractions, the
  state slot of T, a forest payload and C fields. Each step retains
  the indicated child under substitution, by the displayed syntax.
  Stop at the head v of an outermost call. Nothing inside its operands
  or a newly supplied term counts as an explicit call.

## Two descents

For Ω = (λx.x x)(λx.x x) put

    R = λu b.L(u u b),     Y(t) = R R (Ω t).

Each Y(t) is H-fixed. Mark as red the explicit calls Y(t) A₁…Aₖ
with k ≤ K and everything containing such a call along the indicated
constructors (abstractions, T of a state, states with C entries).
No conditions on siblings or operands are needed. The head path
through 2+k steps exposes

    λxₖ₊₁…xᵣ.T(p(Y(t))[Aᵢ/xᵢ]ᵢ₌₁…ₖ).

There is at least one binder and an explicit call remains. Use
[exact head factorization](../research/claims/C019.md) for this path.

**First descent.** No red display or state equals a clean one, allowing
open terms and raw prints as in the application construction. Otherwise
minimize join size over such conflicts. In a state a red payload must
meet a clean payload or print at smaller size, by the list comparison.
A and C have different tags. Stripping a C pair gives the smaller
conflict in the field containing the call. In particular a red C
cannot meet any print, by the same field argument once this descent
is proved.

For displays a binder endpoint gives a smaller body comparison.
Open T by one block if necessary, obtaining the red state inside a
new C. For a call use the head path above. A variable cannot meet a
red display. At an application endpoint two T terms descend to the
states by fact 2. Against T a call of arity zero still ends in a
reduct of Ω t, which cannot meet a state. For positive arity the
last operand must still be pending since consuming it exposes a
binder. The operator would then equal w* D*, excluded by the
[prefix test](route-c-algebra.md#reading-every-supplied-argument):
unfolding Y once gives L(Y) applied to the earlier operands. The
test only uses that the body is T of a state and that the first
fields of C are states. Both persist under filling, even if second
fields are arbitrary. This exhausts the comparisons with clean terms.

**Second descent.** For t ≠β u minimize join size for paired red
displays or states. Start with Y(t), Y(u). Allow paired calls of
the same arity ≤ K with arbitrary, unrelated operands. On opening
a pair of calls use the two copies above, with the same k. Include
their corresponding red parts, and the new red parts formed by
opening T. Thus the one-exception property applies at each paired
state, including newly wrapped states with just one payload.

At a state delete print-equivalent entries as above. The two lengths
agree. Each red position stays by the first descent, and identical
positions agree on deletion. Hence even the single possible exception
agrees on deletion. Each red position therefore meets its mate at a
smaller join. Strip pairs to the corresponding red field to contradict
minimality. This step needs order. Two exceptional positions could
already shift the middle match, as in (empty,a,b) and (a,b,empty).

The binder and T cases descend as before. For an application endpoint
of two positive-arity calls the pending operators give a smaller pair
of calls of equal arity. At arity zero the last arguments Ω t and Ω u
cannot meet since Ω only reduces to itself. This proves injectivity.

**Limits and checks.** Run `python3.12 -B experiments/route-c/entry.py`.
It checks 37,456 deletion patterns, the two failed relaxations, a
literal erasing entry using two local binders, three projections through
four front blocks, and twelve stacks with two reducers.
In the erasing test the input also occurs inside the
discarded operand, so the test contracts the outer copy. These are
finite controls. The argument does not put a code in the second
image of an arbitrary H. Can every hypothetical finite example be
transformed to one with such an entry while preserving its count?
