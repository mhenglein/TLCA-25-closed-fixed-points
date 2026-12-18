# When can two surviving inputs give another fixed point?

18 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7845490641) · [First obstruction](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7845609158) · [Split test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7845765131) · [Private names](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7845799209) · [Cancellation](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7846013139) · [Products](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7846082742) · [Order](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7846160953) · [Duplication](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7846521842) · [Two covers](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7846886160) · [Review and replay](../reviews/mixed-arguments.md)

Consider a λ-term M with a fixed point A as a unit on two lines,

    M(x,A) = H^p x = M(A,x)                           (p ≥ 1).          (1)

Keep x **free**. Under a finite fixed count greater than one there are such
terms by the collision argument. Assume H x needs x and has no
abstraction reduct, and A is a closed fixed point with no abstraction
reduct. The construction in §2 supplies such an A under the finite
hypothesis on H. Feed M two independent generic fixed points X and Y.
Can the result even
repeat under H?

* **Finite bound on copying.** Count individually live occurrences of x
  in reducts of H x. If their supremum b is finite, any repetition
  forces b=1 and a power image on which H has a λ-definable two-sided
  inverse. In particular if H is injective on closed classes, every such
  M gives a nonrepeating orbit. At the collision centre of §2, finite
  count makes all its closed specializations at the tag variables agree. Each member of the
  orbit can still realize every closed fixed class by assignment to the
  formal solutions. This separates the two meanings of specialization.
* **Unlimited copying.** There is an explicit closed G, injective on the
  entire β quotient, with no abstraction in its range and a single M
  satisfying (1) at p=1. On arbitrary open inputs **M(x,y) is fixed if
  and only if x and y are both fixed**. Away from A the result recovers
  both inputs in order, even if neither is fixed. Here the stationary
  image conclusion is false.
* **Infinitude by duplication.** For this G, choose just one fixed
  point B as in §7. The sequence B, M(B,B), M(M(B,B),M(B,B)), … has
  pairwise different β-classes. No label is varied. In fact every
  ordered binary tree on arbitrary closed β-classes is encoded by a
  fixed point. All these terms have infinite weak head computations.

The bounded result and its application to finite count are ordinary proofs.
The [Lean stdin experiment](../experiments/captured-arguments/mixed_lean.py)
checks the projection (2) and the actual unbounded example, including
cancellation, recovery, and infinitude by duplication. Its proof of infinitude is about this
particular G. [TLCA 25](../research/problem.md) remains open. Neither
the existence of a mixer on solutions nor recovery away from A follows
here from two closed fixed points.

## 1. Inputs that cannot supply a binder

All terms are finite, all equations use pure β, and all positions are
in trees, including below binders. Use fresh names and avoid capture.
A zero has no abstraction reduct. This includes an open neutral term.
A name is needed if no reduct omits it. A position is live if replacing
just that occurrence by a fresh name makes the name needed. A group
uses one common name. The operational question concerns all reducts,
with no test of termination or successful access.

We will use four elementary facts. Here and below a marked filling has
no dependence on the binders surrounding its site.

1. If Z is a zero, each step from T[Z] either reduces inside a whole
   marked copy or projects to a step of the open template. The latter
   carries copies, possibly none, by the usual substitution. A boundary
   redex would need a marked copy to supply an abstraction, impossible.
   Use disjoint private letters for different sites. A reduction of
   the template also replays after any fillings by substitution.
   This works for several zeros and extra free parameters. In particular
   a zero template filled by zeros stays a zero. If the result were
   an abstraction, the projected template would be one, or a surviving
   filling itself would give one. Conversely, if even one filling gives
   a zero, the unfilled template cannot reduce to an abstraction.
2. A live finite group of letters contains an individually live letter.
   Give each occurrence its own name. Any single erasure with other
   occurrences left as letters replays on these separate names, since
   distinguishing variables changes no redex. Join all the erasures
   by confluence. The joint loss would contradict group liveness.
   The same proof works for zeros by projection. A live group retains
   a live group of descendants along any further reduction, by
   concatenation. For several disjoint groups these descendant sets
   remain disjoint. This makes no choice of a permanent single branch.
3. With a needed name y in Z, a live group of Z slots in T gives
   a needed y when no other source is present. Loss would require
   dropping the entire group or losing y inside one surviving copy.
   The individual version follows by changing the chosen y to a fresh
   letter. A filled site made dead in the outer template can instead be
   erased by replay. Similarly an internally dead occurrence is dead
   in the whole. Changing a subterm of Z to a fresh letter leaves a zero,
   by specialization. Thus liveness composes through these boundaries.
   In particular filling some slots by zeros does not affect the
   liveness of separate variable positions in the template.
4. Write w_x(T) for the supremum of the number of individually live x
   positions in any one reduct, allowing infinity. This is a β-invariant.
   Join to another spelling and continue the disjoint live groups of
   item 2. For unary zero contexts needing the argument,
   w(H J) = w(H) w(J), writing juxtaposition for composition here.
   Indeed all current copies of J are independent reducts in a reduct
   of the template H. Item 3 bounds the contribution of each surviving
   slot and kills the others. Conversely realize finite witnesses
   outside, then at each of the live slots inside. This also proves the
   formula for every finite lower bound when one factor is infinite.

Only whole zeros or letters have been used for this projection.
It never sends a supplier backwards through a conversion. See
[zero projection](primitive-arguments.md#2-zero-projection-and-two-streams)
and the [five-step obstruction](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/8743c016b6c7dbbb9f01adf308d9d18506f9424b/notes/returning-supplies.md#6-why-not-align-an-incoming-supplier-directly).

## 2. Two independent solutions

Take closed H such that H z is a zero needing z. Thus every H^j z has
these two properties by §1, including j=0. For a closed operator with
two fixed classes the need condition is automatic, since loss of the
input would identify them. Use I₀=λx.x and a closed normal Q with
Q I₀ →* H. For example abstract h over the code replacing each
application a b by h a′ b′ recursively. Use the [normal driver](primitive-arguments.md#3-the-driver-and-its-marked-paths)

    P = λs v h.h Q I₀ (h s s v h)
    S(u) = I₀ P P u I₀     →* I₀ Q I₀ (S(u)) →* H(S(u)).

For a free u the four pending forms before the release at step four are

    I₀ P P u I₀,     P P u I₀,
    (λv h.h Q I₀ (h P P v h)) u I₀,     (λh.h Q I₀ (h P P u h)) I₀.

Track the whole pending call and at release transfer the mark to the
one displayed successor. Exterior steps copy or erase. In the four
forms the only redex is the indicated head step. Each has just one u.
No proper subterm is another pending form. This follows also from the
normal components and the head and arity at the four stops.
For a finite path choose a cut depth k at least the greatest number of
releases on **any** chain, including erased ones. Read the terminal
pendings at generation i as H^(k−i) z. Starting at S(u) gives H^k z
up to β. An ordinary step replays, a pending step before release is
ignored, and a release respects this reading by Q I₀ = H.
Consequently S(u) needs u and is a zero. Loss of u would leave no
pending calls. A root abstraction would still be an abstraction at
the cut. Both conclusions contradict the corresponding property of
H^k z. The zero assertion works also with a closed normal tag, allowing
the same call tracking even when the name test is unavailable.

Use X=S(u), Y=S(v), with **one common private name per colour**
throughout both arms of a comparison. If an equation of contexts holds
at X,Y openly, it holds at every pair of open or closed H-solutions.
Indeed join the two terms using the pending rules separately on each
arm. Every u or v is inside one pending of its colour on each arm.
No proper nesting is possible by the four formats. Thus the pendings
coincide, including their colours, at the joint endpoint.

Take one k above all generations on both paths, even on branches
lost before the end. Use H^(k−i) a and H^(k−i) b at generation
i in the two colours. The reading is a β-equation at each step. For an
exterior contraction it is the same substitution of whole readings,
including any copies or losses. Before release both readings agree.
At release the new reading is I₀ Q I₀ applied to the next reading,
β-equal to the old one. Now substitute the prescribed solutions for
a,b. Their powers all agree with them, so generation numbers need
not match at the common endpoint. The two readings agree there, and
at the start give exactly the desired equation up to β. Extra redexes
created by this substitution need never be contracted. Other free
parameters can be kept fresh throughout.
This gives the required analogue of
[A140](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/1c31db190e629a9cdbd044d6e100b61daac419a1/notes/open-fixed-equations.md#2-one-free-tag-for-several-operators)
for this particular driver. No identification of two different
generic programs by β is needed.

Under finite fixed count take two distinct normal tags giving the
same closed class A at S. Pendings of these tags are disjoint across
the two histories at any joint endpoint. Normal tags contain no
pending redex, and coincident calls would have the same tag.
Use p≥1 bounding both paths and put H^(p−i) x and H^(p−j) y
at the two terminal groups. Restoring the second colour to A by
substitution of A for y gives H^p x, and conversely. This is (1)
with a closed fixed zero A. Compare
[the open axes](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/1c31db190e629a9cdbd044d6e100b61daac419a1/notes/paired-inputs.md#1-keeping-the-input-free).
In fact any such axes with a zero A imply H z has no weak head
normal form. The only remaining case is a neutral head z, which would
give head x on the first line and head y on the other. Project those
two displays through A. A closed zero cannot supply a free head.
Confluence excludes the two different neutral heads on M(x,y).
Consequently **every** H value has no abstraction reduct. The
infinite open weak head computation is reproduced before it could
reach its input, and weak head factorization excludes a binder.

## 3. What a mixed return forces

Assume (1) at a closed fixed zero A. Assume M(X,Y)=H^r M(X,Y)
for some r>0. No finite count is needed in this section.
The template M(x,y) is a zero by the first line and needs both
letters by the two lines. Hence M(X,Y) is a zero needing both u and v.

**A forward decomposition.** For each positive multiple n of r there
is a literal reduct

    M(x,y) →* W[N₁(x,y), …, Nₘ(x,y)],      H^n z →* W[z,…,z].           (2)

Each Nᵢ is a zero needing both x,y and gives M on all pairs of solutions.
For the proof join M(X,Y) with H^n M(X,Y). Mark whole X and Y copies
on the left, and whole M(X,Y) copies on the right. This time keep
each entire zero boundary throughout, even when a pending call would
release internally. Here is the support argument. At each point on either path,
every free occurrence of u,v is inside a whole mark on that path.
This holds initially by freshness. Internal reduction cannot introduce
a colour or a surrounding binder dependency. An external step acts
only on the outer template with the marks as letters, by §1. It
carries every surviving name inside such a letter's whole filling.
There are no other steps. Every surviving left filling therefore has
exactly its own colour by need. Every right one is a reduct of the
original mixed field, hence contains **both** u and v.

At the endpoint take the address of any u or v in the common term.
There is a prefix of that address in each of the two disjoint covers,
by the invariant just proved separately on each path. Two prefixes
of one address are comparable. The left prefix must strictly extend
the right one, since its region lacks the other colour. Thus every
left region lies in a right one. Choosing one u and one v **inside
each** right region gives it at least one whole left region of each
colour. Distinct right regions use disjoint groups. This argument
compares addresses only at the final syntax tree. It identifies no
earlier suppliers and no reduction order between paths.

Contract no additional redex. Replace just the left regions by their
respective letters x,y. Projection gives the first literal path in
(2). The right field with these replacements is Nᵢ. It has no local
binder dependency, since the original right field had none and the
replacements have none. Restoring X,Y gives the original right field
up to reductions of the restored terms, so Nᵢ(X,Y)=M(X,Y). This
proves both needs and the zero assertion by substitution, and gives
the universal assertion by §2. On a live right slot, the group of
each colour within that slot is live by §1. This is a per-slot
conclusion. Existence of two global colour occurrences alone would
not prove it.

The Lean experiment `Covers.twoCovers` tests (2) with arbitrary
single-colour fillings, an arbitrary mixed zero Q retaining both
colours, and arbitrary outer templates. Take Q=M(X,Y) and the initial
right template H^n z, with one of the Bool letters for z. The output
relation `Cover (Field X Q) id` gives the literal replacements under
all binders. Its field witnesses include the left cover inside each
right field and the common reduct after restoring X,Y. The need
and universal claims then use the preceding ordinary argument.

**Width.** Put b=w_z(H z). For the first axis, any reduct after
filling y by A projects to a reduct with y free. No x can come
from A. The live x positions are exactly the same by §1, since
any erasure projects and any template erasure replays. Conversely
every template reduct replays with A and retains those positions.
Thus w_x(M)=w_x(M(x,A))=b^p. The other axis gives w_y(M)=b^p.
If b is finite, advance W with a
common letter to exhibit b^n live positions by §1. Replay this
extension in (2), carrying the Nᵢ as opaque units. Every live
position has at least one live x inside it. Thus

    b^p ≥ b^n.

Taking n>p forces b=1. Now there is exactly one live position
already in W[z,…,z]. Give its other holes different names and
simultaneously erase them by §1. This is pruning at one finite
display. No uniform choice of one surviving ancestry through every
reduction is assumed. Let N be the **original** Nᵢ at the one live
slot. The pruned template can still copy that slot. Write C[z]
for the pruned result with all its copies labelled z. We have
C[z]=H^n z and C[N]=M(x,y) by replay, hence in β

    M(x,y) = H^n N(x,y),     H^p x = H^n R(x),     R(x)=N(x,A).         (3)

For any solution B, (2) gives R(B)=N(B,A)=M(B,A)=B directly. Its live width is one by
(3) and §1, as it is a zero needing x by projection through A. Here
and in (4), an open equation for a unary context gives an equation
for an actual closed program by abstracting its one input. No η
step is used.

**Phases.** Here is the needed extra equation, which does not follow
from agreement on the closed fixed set. In a join of R(X) and X
with u free, track pending calls as in §2. The terminal pendings
coincide by that proof. In the skeleton obtained by removing them
there is exactly one live hole. Indeed each cut on the X side has
width one, and none of its zero fillings H^j z can lose its letter.
No live hole would make the cut independent of z. Give the live
pending generations i,j on the two sides. Take cuts at g=i+t,
h=j+t, with t large enough to cover **all** generations used on the
respective paths. Ignoring the jointly dead holes now leaves H^t z
in the same one place on either side. Thus

    R(H^g z) = H^h z.                                                    (4)

In particular no backward removal of the t layers is needed.

Let D be the image of H^p, on β-classes of terms with any fixed
alphabet of free variables, including the empty alphabet.
Use (3) for n>p. The image of H^n is D, so every late image is D.
If p+g ≠ n+h, the equality H^(p+g) = H^(n+h) from (3)–(4) gives
a positive power acting as identity on D. Its predecessor is an
inverse there. If p+g=n+h, (4) gives the inverse H^(n−p−1) R on D.
Indeed on an arbitrarily late input H^k z, R acts by lowering k by
n−p, so the displayed inverse lowers it by one and stays in D. In
both cases D is a retract, by following H^p with p inverse steps.
The restriction of H to D is a permutation. Its use here is confined to D.

For a contradiction, assume **additionally** that H is injective on
all closed classes. Then H^p is injective there by induction. Cancel H^p
in (3) at the closed identity I₀. This yields I₀=H^(n−p)(R I₀),
impossible by §2. This contradiction uses the extra hypothesis.

**The operation on D.** Equation (3) puts every output of M in D.
In the comparison M(X,Y)=H^r M(X,Y) use the cut argument for (4)
on both colours. There is one live hole per colour in the common
skeleton since the cuts of M on the left have width one for each
letter. Choose the common extra depth t separately for each colour.
For some a,b,c,d≥0 this gives

    M(H^a x,H^b y) = H^r M(H^c x,H^d y).

On setting y=A, cancel the invertible H^p on D to get H^a=H^(r+c)
there. Similarly H^b=H^(r+d). By surjectivity on D we have
M(H^r x,H^r y) = H^r M(x,y) on D. Postcomposing M by p inverse
steps gives a binary operation on D with unit A and the same law.
The phase conclusion needs neither associativity nor commutativity.

**Consequence under the original finite hypothesis.** A repetition
at times a,a+r of the mixed orbit would give a positive return
for H^a M, with (1) at p+a. Thus for finite b, if b>1, if the power
images never stabilize with an inverse there, or if H is injective on
closed classes, then **all** H^j M(X,Y) are pairwise different.
Nonrepetition holds for every such choice of axes. Now choose
**the centre of the collision in §2**. At finite fixed count the
[range theorem](../sources/README.md) applied to S makes every closed
tag give that same A. All closed substitutions for u,v therefore
give A, at every j. Assigning any fixed B to X and A to Y in the
formal solution calculation gives B at every j, by (1). This gives
a family of invisible differences and pinpoints the missing step.
Assignment to the solution variables need not be specialized by actual
closed substitutions for their private tags.

## 4. A counterexample with unbounded copying

Use fresh notation. We construct G, playing the role of H in (1).
In particular F below is an auxiliary half of G. All definitions
with free arguments denote literal expressions, or their abstractions
when a closed operator is needed.

    S(g,i) = g g i g i g i g
    I = λa u d h v r f.u a a a (d d h v r f h d)
    T(u,a,z) = u a (u a z a z) a (u a z a z)
    J = λa u w x y z.u a (u x w x w) a (u T(u,a,z) y T(u,a,z) y)
    D = λd b.b S(d,I) (d d J)
    A = S(D,I)
    U(a,b,c,d) = D D J a b c d
    K(x,y) = U(A,x,A,y)                C(x,y) = U(x,y,x,y)
    F x = K(x,x)                        G x = F(F x)
    M(x,y) = C(x,F y).

I, J, D are normal. Here I is the seven-binder code above, **not**
the identity. Two weak head calculations give

    A →* U(A,A,A,A) = F A,
    U(a,b,c,d) →* K(C(b,a), C(G d,c)).                                  (5)

The first takes nine steps and the second eight. For instance D D
releases λb.b A (D D J). In the first path the last five arguments
D,I,D,I,D reconstruct A in the last field. They let us distinguish
the two starts by arity without an unused binder. Call a completed
calculation in (5) a turn. At its end the new U is ready for another
turn. Every U has an infinite weak head computation consisting of
whole turns. Thus no output has an abstraction reduct, even at
arbitrary fillings.

From (5),

    C(A,x) = F x,      C(x,A) = G x,       K(x,y) = K(G x,G² y).           (6)

For example C(x,A) goes to K(C(A,x),C(G A,x)) which equals F(F x).
These are β-equations, with no claim that this last simplification
is a forward step. Thus M(x,A)=G x=M(A,x). If G y=y then

    C(x,y) = F C(y,x).                                                  (7)

So G fixes C(x,y) whenever it fixes both inputs. Since F preserves
the solutions of G, the same holds for M.

Copying here is unbounded already on F x. After k successive root
turns in (5), with no further work on the fields, there are
2^k + 8^k occurrences of x. Each new second field doubles its old
count and each new fourth field multiplies it by eight. All are
individually live, since every binder of F x is used and this remains
true after giving the variables separate names. The nonerasing
property is preserved by β, including the survival of each free
name. See [Relevant.preserve](../formal/FrontierResearch/Relevant.lean).
Thus w(G) is infinite as well. No assumption on a bound for a
dynamically growing expression follows from its finite source.

### Reading a common reduct

We give the details of the method used several times below.

* On one side choose a cofinal display, a family of terms containing
  the start and permitting a step past one full development from
  each member. A path of q parallel rounds can be extended to such
  a member. In fact if T→*U and T→*V with V displayed, strip the
  first parallel step towards U past the path to V. The result at V
  reaches its full development by the triangle property. Advance to
  a new display and induct on the remaining rounds to U. This is
  `cofinal` in the experiment. For a U node first advance its four
  fields as required by this rule, then complete the root turn. This
  extends the full development, since the only initial redex outside
  its fields is D D. The same holds for the turn of A.
* On the other side factor the actual reduction to that display
  into a weak head prefix and separate reductions in the head body
  and arguments, using [factor](../formal/FrontierResearch/WeakHead.lean#L284).
  Such a suffix preserves the number of arguments on the exposed
  spine. A head path from U has arities 6,5,6,5,4,3,2,1 per turn.
  Only the start can give a literal U by such a suffix. At the second
  6 the head is J, with at least three consecutive binders, while
  D has just two before an application. No such prefix and suffix can
  give the literal A, with arity 7. Thus if a path from U ends at
  a literal U, stop after some whole turns, including possibly none.
  Each of the four fields at that stop reduces to its respective
  field at the specified endpoint. This uses the original endpoint,
  even if the given path reduced inside pending binders.

The displays are finite trees. Whenever a class of display trees is
closed under a whole turn and permits the simultaneous field advances,
the first item applies. Whenever the followed source type at a U is
closed under the whole turn, the second item permits us to follow
that type to the last head stop. These arguments do not assume two
arbitrary reductions can be aligned backwards.

## 5. Cancellation without choosing the same turn

**Claim.** For arbitrary terms X,Y, even open, and nonnegative indices,

    F^i X = F^j Y   implies   F^r X = F^s Y whenever r+j=s+i.             (8)

In particular F and G are injective. The image of no power of G
stabilizes. Otherwise cancel to obtain surjectivity, impossible by §4.

A pure tree is A or a U of four pure trees. They all equal A.
Use the following finite trees of degree n based at X. Every leaf
of degree zero is an arbitrary term equal by β to X. For positive
degrees allow two shapes. Indices below are actual integers subject
to the stated bounds.

* In degree n+1, n≥0, positions 1,3 are pure. Positions 2,4 are
  based at X with degrees n+2k and n+4k for **one** k≥0.
* In degree n+2, n≥0, positions 2,4 are pure. Positions 1,3 are
  based at X with degree n.

Every such tree equals F to its degree on X, by (6). Conversely
F^i X has such a display at degree i. A U turn in the first case
increases k by one. Indeed C of an active child with a pure second
argument uses the second shape, adding two degrees. In the fourth
field there are two extra F layers before that. A turn in the second
case gives the first with k=0. The rules allow a full development on
any zero-degree leaf. Thus §4 applies to the pure and degree trees.

**Pure comparison.** If F^i X=A, then X=A. Choose a pure display
at the end of the A arm, after extending the join. Compare a degree
tree reducing to it. At a degree-zero leaf equality gives the claim.
At positive degree the endpoint must be U. At the head stop keep
either active field, which now reduces to a strictly smaller pure
display. Induction finishes. This argument excludes entry into A
before using cancellation.

**Two orbits.** Let E be the set of signed integers d for which
F^r X=F^s Y at some r,s≥0 with r−s=d and at least one of r,s zero.
Let E′ be its affine closure, the smallest set closed under a−b+c
containing it. The empty set stays empty. We prove i−j belongs
to E′ in (8). Use a cofinal degree-i display at X and a path to it
from the degree-j term at Y. Induct on the first display.

If either degree is zero we are done by equality of the terms.
Otherwise compare the two U shapes after the head stop. Different
shapes give a pure comparison on **each** side, forcing X=Y=A.
Equal second shapes reduce the two degrees by two. For two first
shapes, with turns k and l, induction gives

    d₁ = (i−j) + 2(k−l),        d₂ = (i−j) + 4(k−l).

Therefore i−j = 2d₁−d₂ belongs to E′. Just comparing one child
would leave the unknown turn difference in this calculation.

Apply this first at X=Y. The direct signed returns already form
a subgroup, by subtraction of any two positive return times and
composition. Thus a point with a repetition has a return to the
point itself. No proper tail enters a cycle. For general X,Y the
direct differences E are now either empty, a singleton, or the coset
of the period subgroup on a common cycle. Indeed two different
differences would give a repetition on both orbits by composing to
a common time. Thus E=E′. Applying further common powers proves (8).
The Lean experiment instead proves the analogous statement for the
two offsets directly, using the same-orbit result first in
`selfCombine`, `diff` and `cancelAll`.

## 6. Recovering the pair and recognizing a fixed product

Call a term outside if it differs from A modulo β. This is an
equality condition, not an effective decision procedure.
For any outside x,y define a reading of the ordered pair (x,y) by
these finite rules for U(a,b,c,d). There are **no tests on c,d**.

1. a=x and b=y by β.
2. a is pure and b reads (y,x).
3. a reads (x,y) and b is pure.

The turn in (5) preserves the reading. The new second field
C(b,a) gets the swapped reading by rule 1, 3 or 2 respectively.
The rules also permit §4's cofinal advance. In rule 1 just develop
the fields. In rules 2 and 3 advance the pure and recursively read
fields. Comparison with a pure display fails. It would reach the
first rule at a pure node, forcing x=A. Thus every read term is
outside. When two read terms agree, take a cofinal reading display
on one arm and compare the other at whole turns. Their rules must
agree, since their first two fields have respectively no pure
value, just the first pure value, or just the second. In rule 1
read off the classes from those two fields. Otherwise descend to
a strictly smaller display with the same choice on both arms.
This proves equality of the two ordered readings.

Consequently C and M both preserve outsideness of two inputs and
are injective on the ordered pairs of outside terms. For M, use
F y outside by (8) and cancel F. This works on nonfixed inputs
too. It is a theorem about β, with no λ-definable decoder asserted.

**Using the fourth field.** In a comparison K(a,b)=K(c,d) there
are i,j≥0 with

    G^i a = G^j c,                G^(2i) b = G^(2j) d.                    (9)

Indeed take the display of a U with fields 1,3 equal to A by β and
2,4 equal to the two indicated powers on the first arm, with one
common i. A turn increases i by one by (5)–(6). Arbitrary field
developments preserve the equations. Apply §4 to the second arm
and compare fields. The converse follows from (6).

F switches the two components of a reading, so G preserves them.
For outside x,y we have

    C(x,y) is in im F    iff   G y=y.                                   (10)

The reverse implication is (7). In the forward direction compare
K(C(y,x), C(G y,x)) with K(t,t) by (9). Applying G^j to the
first field equality gives on the right the same G^(2j) t as in
the second. On the left the two readings are (y,x) and (G y,x).
They must agree. This proves (10).

For outside x,y, M(x,y) belongs to the image of G exactly when
**both** inputs are fixed by G. Indeed apply (10) to C(x,F y)
and cancel F to obtain G y=y. By (7) the result is F C(F y,x).
Cancel F from its membership in im G and apply (10) again,
obtaining G x=x. Conversely the two fixed inputs give a fixed
output by §4. In particular every G-periodic product is fixed.
For two such inputs the product is already F-fixed just when
x=F y, by (7) and ordered recovery. On either axis the image
test need not hold, since M(x,A)=G x always. **Fixedness** still
reflects both inputs by cancellation, so on all terms

    G M(x,y) = M(x,y)    iff    G x=x and G y=y.

## 7. An injection by repeated duplication

A fixed atom, meaning here a fixed point outside A that is not
a product of two outside terms, is enough. Use the following
normal half L with five unused binders. A tag t is arbitrary,
including reducible and divergent terms.

    Hold(l,g,t) = l l g I I I I I t
    L = λl g p q r s h t.g g J S(g,I) Hold(l,g,t) S(g,I) Hold(l,g,t)
    Z(t) = Hold(L,D,t)     →*     F Z(t).

The eight head steps give the literal right side. Hence
F Z(t)=Z(t) by symmetry of the conversion (`zRed.sound.symm`).
Applying F to this equation and composing gives G Z(t)=Z(t)
(`zFixed` for the closed operator). A display carrying a tag x is

* Z(t) with t=x by β,
* U with pure first field and a display carrying x in the second,
* U with a display carrying x in the first and pure second field.

Again the two other fields are unrestricted. This family admits
cofinal advance. In the first case fully develop the tag and finish
the eight steps. Once released, a U turn preserves the display by
the rules for C(b,a) in (5). The tag start has arity eight.
Before release the shorter stops have arities 7 down to 1. At 7
and 6 the pending abstraction has at least three binders, excluding
D. Thus on a path to any display root A, U or Z there can be no
such intermediate stop. Conversely a U can never end at the
eight-argument head of Z.

As in §6, comparison against a pure tree fails by descending through
the indicated positions until the tag, which cannot arise in a pure
endpoint. Two equal tag displays must choose the same active field
at each comparison, or one would meet a pure tree. Reaching Z on
one side forces the other to be at its tag start as well. The last
arguments agree by β. Comparing a tag display with a reading of
two outside terms would have to follow the same successive choices
until either reaching Z against U or requiring two outside fields
at a node with a pure one. This proves

    Z(x)≠A,        Z(x)=Z(y) ⇒ x=y,        Z(x)≠M(r,s)  for outside r,s.

The converse of the middle implication is congruence. Abstract the
tag for the closed injection. We can now **keep the tag fixed**:

    B₀ = Z(A),                  Bₙ₊₁ = M(Bₙ,Bₙ).

All these terms are outside and fixed. If two agree, strip equal
pairs by §6 until reaching the first index zero. A remaining pair
is impossible by the last exclusion. This gives a computable
infinite sequence by duplication alone. More generally the rules
leaf x ↦ Z(x) and internal node ↦ M give an injection of the finite
ordered binary trees labelled at their leaves by β-classes. It is
also a closed program on the usual fold encoding of finite trees.
No effective test of the complement of A is used in this construction.

## 8. The one-copy alternative can have infinite order

Here is a separate control for §3. In this section only, define

    I₁ = λa c.c a a
    T₀(a,c,x) = c (c a x) a
    J₁ = λa c x y.T₀(a,c,c T₀(a,c,x) T₀(a,c,y))
    D₁ = λd b.b (d d I₁) (d d J₁)
    A = D₁ D₁ I₁,          C(x,y) = D₁ D₁ J₁ x y
    L x=C(A,x),            V x=C(x,A),            H=V L.

The operations L,V,H denote composition on a free argument. Use
the literal T₀ macro inside J₁. These normal templates give

    A →* C(A,A),                C(x,y) →* H C(H x,H y).

Thus A is H-fixed, both V=H V H and L=H L H, and C sends independent
H-fixed inputs to H-fixed outputs. Put e=V H L and K=V H² L.
Then e H=H=H e, hence e acts as identity on both sides of V and L
by their equations. In particular e²=e and H K=K H=e. The image
of H is the image of e. Put W=L K, so V W=e. The operation

    M(x,y) = V C(W(W(H x)),y)

has M(x,A)=V V W W H x=H x and M(A,y)=V L y=H y since W A=A.
For H x=x we have e x=x and H(K x)=x. Also K x=K H x=e x=x.
The equations of L and V show both take H-solutions to H-solutions,
as does W=L K. Hence M maps independent solutions to solutions.
No equation between different powers was used to construct K.

Indeed the powers do **not** repeat openly. Use the cofinal displays
on trees of C, A and the leaf x obtained by completing the two
turns above after the advances of the fields. As in §4 the only
redex outside the fields at either kind of node is D₁ D₁. Its
contraction, followed by the rest of the displayed turn, thus
extends a full development after advancing every field. A complete
C turn uses each of its two input fields once. All terms supplied
to the duplicated parameters a,c at this turn are closed, namely
A and D₁ D₁ J₁. The A turn contains no x. Thus these displays
each have just one x.

For an arbitrary reduct, extend to such a display by §4. All
binders are used in the starting power. They remain used by
the nonerasing property. If some intermediate reduct had two x
occurrences, give them separate names there and replay the suffix
to the display. Both names must survive by nonerasure, impossible.
The lone x is live for the same reason. This proves width one
without imposing any evaluation order under binders. It suffices
to define the following integer only on the displays.

On the path from the sole x
give it value zero, then moving upwards send t to 1−t for a first
child of C and to −t for a second. H adds one. A C turn preserves
the value, since 1 + i − (t+1) = i−t for i=0,1.
To compare two powers, advance one arm to a display. On the other
arm a head path from C can end at a literal C only at a whole turn.
The successive arities before release are 4,3,4,3,2,1. At the
second 4 the normal J₁ is different from the normal D₁. In the
matching display the field containing x is forced on both sides,
by survival and absence of x in the other field. Descend there.
At an x leaf the other path cannot still start at C, which has
infinite head reduction. Thus the readings agree and the exponents
are equal. This control has infinitely many fixed classes already
by the [nonerasing theorem](../formal/FrontierResearch/Relevant.lean#L272).
It separates actual invertibility on an image from a finite order
there.

## 9. What would suffice at finite count?

For an arbitrary operator with a unit law on its fixed classes,
suppose just that products of nonunit fixed classes are again
nonunit fixed classes, and equality of two such products recovers
the two inputs in order. If there is even one nonunit fixed class
outside these products, §7 gives infinitude. If there are two
distinct nonunit fixed classes, one can instead encode an infinite
prefix-free set of finite binary words by repeated products.
For instance fix two different first letters B,C and take
t₀=M(B,B), tₙ₊₁=M(C,tₙ). Distinctness follows by peeling equal
products until the two first letters differ. At a finite count
greater than one the only remaining case under these algebraic
hypotheses is a single nonunit B with M(B,B)=B.

The problem is to force such a product with separation and an
initial value, or to get variation without assuming closure.
In §3 finite count can force (1) while the nonrepeating open
orbit, when it occurs, specializes to a single closed point. In
§§4–7 even global injectivity and a successful two-input law
coexist with arbitrarily many independent surviving copies.
The extra information in the example is the placement of the
input fields and how they advance at **different** rates.
There is no upper bound on the number of suppliers in a general
computation here, nor a substitution of β-equality for agreement
of observable behavior.
