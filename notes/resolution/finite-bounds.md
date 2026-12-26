# What any proposed upper bound must miss

26 December 2026. [Question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-8101665415) · [Review and checks](../../reviews/list-commands.md).
Use [finite closed terms modulo β](../../research/problem.md). Write
N(Q) for the number of fixed classes of Q.

Suppose for example that Q has exactly two. The construction below then
gives counts 1, 2, 4, 8, … by changing one argument. At a waiting
program in that position it gives infinitely many. A partial computable
procedure that gives upper bounds correct whenever the count is finite
has to leave a whole family of such infinite inputs unanswered. If
it answers at every finite count, then its domain is Σ₁-complete.

This is conditional on **some** finite count above one. The argument
works with any such count, and even with a common finite tree down to
the root-active subterms. First check whether the product counts all
solutions and whether a computation that never returns can invalidate
the proposed bound. The remaining question is whether such a partial
procedure exists.

## 1. All finite Cartesian powers with the same outer program

Let Q be closed and I the identity. Define

    D(v) = λz.Q(z v),       L_R(x) = D(R x).

The notation for L_R also denotes the abstraction in x. Put
[a_0,...,a_(m-1)] = a right nested Church pair ending at I, so [] = I.
Let s_i be λt.first(second^i(t)), with first and second the ordinary
Church pair projections, applied by supplying K and K′. Take

    r_m = λx.[x s_0,...,x s_(m-1)].

The equation for an arbitrary closed X fixed by L_(r_m) gives

    v_i = X s_i = Q v_i,     X = D([v_0,...,v_(m-1)]).                (1)

Conversely this reconstructed X works for every tuple of Q-fixed v_i
and returns exactly this tuple. This uses the whole equation on X.
It needs no inference from equality at all closed arguments. Thus the
count is N(Q)^m including the empty power one.

More generally for period dividing d>0 one takes the same v_i and
reconstructs from Q^(d-1) v_i in the list. Indeed application of L
advances each projection by Q. After any k+1 applications to any X
one has D of the list of Q^k(X s_i) as an equation on the whole term.
Consequently the finite Cartesian power of the periodic action of Q is
exactly that of L. Projections commute and their inverse on the periodic
part is independent of the chosen common multiple of the periods. This
also follows by taking a common multiple for any two proposed inverse
images. The least period is the lcm of the coordinate periods, one for
the empty tuple. Trays.lean checks the finite syntax and the inverse
argument for each d, without needing Q to be nonconstant.

## 2. A directed cancellation

Suppose Q U and Q V are not convertible for some closed U,V.
Every common reduct of D(a),D(b) for arbitrary closed a,b contains
a strictly smaller common reduct of a,b. Inside λz, track the first
operand of each z. Initially z occurs only in z a, respectively z b.
Under arbitrary beta steps including steps below binders this mark
is copied or erased as a unit except for work in the closed operand,
which gives a reduct of that operand. An application of z is never
itself a redex. Erase that first operand of each marked z, retaining
z and any later operands. Each step becomes a step or no change.
This is also a projection of the two reductions from Q z.

If no z survives, the projected reduct ignores z and substituting U,V
in the projected path equates Q U and Q V. Otherwise read the first
operand of any surviving z on both sides. The marked z has to be the
same on both sides since nested fresh binders cannot supply this free
name. The operand is closed in its own right and occurs strictly inside
the common reduct. In particular D is injective on all closed classes.

If R is a zero, i.e. has no abstraction reduct, L_R has countably
infinitely many closed fixed classes. Apply the previous argument to
a=R x,b=R y. Every reduct of R x still consists of a reduct of R
applied to a reduct of x. The last operand yields another strict
descent. Apply [C019](../../research/claims/C019.md) to the body λz.Q(z(R x)). This gives the actual
sequence of distinct tagged fixed points for every such R. No
normalization is assumed for the inputs or Q. Cut.lean proves these
steps up to and including Infinite, using the directed version of
the mark argument of [OpenProbe/Cancel](../../formal/FrontierResearch/OpenProbe/Cancel.lean).

A joint observation is useful. If T is a zero, W(t,x)=D(T t x)
is injective on pairs of closed classes. Apply directed cancellation
and then strip two final operands. In particular the entire ranges
of W(t,-) and W(u,-) are disjoint whenever t and u are inequivalent.

## 3. What an upper bound must miss

Assume 1 < N(Q) < infinity. This implies the nonconstancy in §2 by
taking two fixed classes. Let b be any partial computable numerical
function of closed operator syntax. Require only

    b(A) defined and N(A) finite implies N(A) <= b(A).                (2)

It may also be a uniformly enumerable family of such bounds, or a c.e.
relation proposing possibly several bounds at each input, with every
proposal sound on the finite rows. We do not assume semantic invariance.

There is one closed zero T such that b fails to halt on **every
spelling of every operator W(t,-)** as t ranges over all closed terms.
Thus b misses a whole lambda-definable family with an injective joint
application map and a uniform infinite list of pairwise different
fixed points on each row. This is stronger than missing one infinite
operator or missing a computable sequence of them.

Indeed produce T by the [totalizer for closed terms](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dce106aa6728b43870783176c4d4f3ebb250bf59/notes/binder-return.md) on a partial
program whose own index supplies the finite text of T. In deterministic
dovetail order do the following.

1. On a proposed bound k at any A with a witness
   A =β λx.λz.Q(z(T t x)) for some closed t, output the text
   of K r_(k+1), with K the first selector.
2. On evidence that T reduces to an abstraction, output Ω.

These are positive searches on finite texts, including closed t and
finite beta proofs. The first possible choice would give N(A)=N(Q)^(k+1)
> k, finite, contradicting (2). The second would give T=Ω in conflict
with confluence. Hence neither fires. This proves the claim without any
assumption about the behaviour of the totalizer when the program waits.

If b is also defined for every finite row, one obtains a many-one
reduction from the halting problem to its domain. Add a third event
that a supplied program e halts. On that event answer K r_m for any
prescribed effective positive m, allowed to depend on the halting time.
The other two first choices are impossible as before, including if
e might halt later. Hence on divergence the entire family is missed.
On halting all its operators are convertible to the same L_(r_m)
and b must be defined on every spelling. Taking t=I gives the reduction.
The domain is c.e., so this proves completeness. Existence of a
partial b defined at every finite row remains open. Such a b would
put the finite index set in Π₂ by requiring termination and the test
N(A) <= k whenever k is returned. Each latter test is uniformly Π₂,
using the search for some beta equality among any k+1 certified solutions.

## 4. A single finite tree, independent of the waiting program

If any finite count above one occurs, take an operator B with that
count. By [Root cover §1](root-cover.md), B has a positive power covered by root-active
subterms. Otherwise the tags would be injective. By [Cover test §5](cover-test.md)
and [Guards under binders §1](guards-under-binders.md), the full fixed count is that of a finite
system v_i = λy_i.G_i(v,y_i), with root-active G_i in all the displayed
free variables. Here y_i is the list of local binders of that row,
possibly empty. The number of rows s is positive, as the empty system
has one solution. Put

    Q u = λk.k (λy_1.G_1((u p_j)_j,y_1)) ... (λy_s.G_s((u p_j)_j,y_s)),

with p_j the s-ary selectors. All right sides are ordinary finite
templates. Taking the projections of a Q-fixed u gives a solution of
the system. Conversely the tuple of any solution is Q-fixed. The
composite on u is identity by the fixed equation, without eta.

Use this one Q in §§1-3. In a reduct of L_R x with x free, inline the displayed expansion at
u=z(R x). Every use of x and the whole supplied program R are inside
the same designated root-active bodies for every R. More precisely
the copies are made by substituting u p_j for the free slots of each
fixed G_i. Root activity is stable under arbitrary substitutions by
cover-test §1. The weak-head root computations on those open bodies
do not inspect the substitutions, since a first head variable would
end the open computation. There is a fixed finite displayed tree
λz k.k (λy_1.⊥) ... (λy_s.⊥) down to the root-active bodies, even at
a fresh input. This also applies to every positive power, with the
inner input enlarged. No decision procedure for root activity is used.

Consequently even a bound defined on all one-step covered operators,
required correct only on their finite counts, would rule out a finite
count above one. The same holds for a bound calculated separately
for each fixed list G_i under these substitutions only. A proof may
fix the list first and use a different terminating algorithm for each
list. It must still halt for the divergent choices in §3. One may
also take the syntactically inlined form throughout §3. An operator
with the same finite tree on the divergence branch actually has the
infinite family of §2. Thus simply recognizing or bounding that tree
does not by itself give a bound on all fixed classes.


## 5. The missing implication

To disprove even a partial bound defined on every finite input,
try to arrange a finite count when a computation never returns, and
an arbitrarily large finite power on success. A zero in the R
position already fails by §2. Even a decoder under significantly
weaker constraints can have a compulsory infinite row. See
[waiting inside fixed programs](waiting-switches.md) and
[two list lengths](list-commands.md). Neither argument requires
a hypothetical finite count for its infinitude conclusion.
