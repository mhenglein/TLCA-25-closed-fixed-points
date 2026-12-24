# Route C · 14 December 2026

[Issue 151](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/151).
Start from the [problem](../research/problem.md) and [board](../STATE.md).

**Main restriction.** In a [finite counterexample](#what-any-finite-counterexample-must-contain),
all but at most one fixed class must eventually retain arbitrarily many
copies of every closed normal term. The [stress test](#stress-test-for-the-restriction)
shows why this condition alone cannot settle the problem.
If two fixed classes exist, no Fⁿ x can lose the free x by reduction.
Substituting either solution into an x-free reduct would identify them.

## What survived

**Ordinary proof for the head-variable case.** Suppose for fresh x

    F x →* λy₁…yₘ. x A₁ … Aₖ

with m,k ≥ 0. The Aᵢ may use x and the y's. For n ≥ 0, take fresh
a,b₁,…,bₙ, put R = a a b₁ … bₙ and define

    Hₙ = λa b₁…bₙ y₁…yₘ. R A₁[R/x] … Aₖ[R/x]
    Pₙ = Hₙ Hₙ I … I           (n copies of I = λu.u)

Both Pₙ and F Pₙ reduce to λy₁…yₘ. Pₙ A₁[Pₙ/x] … Aₖ[Pₙ/x].
Use the exposed right side to construct Hₙ. Inlining a version of F
before its head is exposed can give other initial indices. In Hₙ only
the trailing Aᵢ[R/x] can reduce.

Follow lambda bodies and left children of applications from the root.
Every reduct of Pₙ has a pair U V on this path with U,V closed reducts
of Hₙ. Initially use Hₙ Hₙ. A step in U or V preserves the pair.
Contracting U V exposes V V on this path. A step above U V contracts
an enclosing application whose function is a lambda. Its body contains
the pair on that same path, and substitution leaves the closed pair
intact. A step off the path outside U V cannot change it. Thus the final
variable on the path has de Bruijn index n+m, counting intervening
binders from zero. Two different n cannot have a common reduct.
Confluence gives infinitely many closed fixed classes, even for k=m=0.

**Failed extension.** For F = λx y.y x the free x survives in all
iterates but the raw left index in every initial diagonal is 0.
For F = λx y.y (x (λp q.q)), even the apparent dependency disappears
after two iterations, leaving λy.y I. Merely finding x in F x cannot
suffice. The open question is how to follow a persistent dependency
through arbitrary substitutions when it is off the left path.

## Replaying the falsification tests

Run from the repository root with Python 3.12, no packages or randomness.

    python3 -B experiments/route-c/check.py
    python3 -B experiments/route-c/probe.py
    python3 -B experiments/route-c/probe.py 'λx.x' '(λx.x x)(λx.x x)'

[Probe](../experiments/route-c/probe.py) accepts a closed F followed by any
proposed solutions. It adds Curry, Turing and diagonals of arities 0–2.
The default budget per comparison is 64 terms per side, 256 syntax nodes,
observation depth 3 and 32 head steps per observation. Paths index tuple
children from zero. The empty path is the root.

- JOIN supplies two lists of contraction paths ending at one term.
- DISJOINT gives sizes of two disjoint finite, fully explored reduction
  sets. Ω = (λu.u u)(λu.u u) and Ω Ω each reduce only to themselves.
  Both have Böhm tree ⊥ and are distinct fixed classes of I.
- HEAD_CONFLICT gives a Böhm address with different head labels, or a
  head normal form opposite a certified loop. A nonempty weak head
  segment M →⁺ M B₁ … Bᵣ (r ≥ 0) repeats with any extra stack.
  The detector resets after crossing a lambda. Head normalization and
  confluence justify the distinction.
- UNKNOWN includes bounded misses. Matching trees alone give no join.

**Default refutation.** Write T = λp q.p, E = λp q.q,
A = λp q.p T Ω, B = λp q.q Ω E and F = λx.x T E A B.
A T E →* T and B T E →* E, so A and B are distinct fixed points.
Both have head normal forms but no full normal forms. For D = λa.F(a a),
D D → F(D D) → D D T E A B. Thus Curry's point reduces to a third
fixed point D D without head normal form. This disproves coverage by
A and B. It does not settle the global count.

[Checks](../experiments/route-c/check.py) compare all one-step reducts of
closed terms through nine nodes with an independent named substitution
algorithm, replay 36 generator joins and stress the left index on four
operators at arities 0–3 with 80 states per cone. Finite tests only
challenge the proofs. They do not establish the universal statements.

## A necessary condition for any finite count

**Ordinary argument.** For every closed F construct a sequence of closed
fixed points Pⱼ. If any k ≥ 2 distinct indices have the same class P,
then for some d ≥ 1 there is a k-variable term W such that, at each
coordinate j, the following is an **open** β-equation in a fresh x.

    W(P,…,P,x,P,…,P) =β Fᵈ x                              (1)

Here F⁰ x = x and Fⁿ⁺¹ x = F (Fⁿ x). Thus finite count requires a
single P for which (1) holds for every finite k, with W,d allowed to
depend on k. Use an infinite fiber of j ↦ [Pⱼ]. With two fixed classes,
every coordinate matters, since an x-free reduct of Fᵈ x is impossible.

**Construction.** Keep variables of F, including its binders, fresh for
the following names. Replace each application M N in F recursively by
i Mⁱ Nⁱ, leaving variables and lambda constructors in place. Fⁱ is
normal and Fⁱ[I/i] →* F by reducing just the inserted identities. Take
pairwise different closed normal Nⱼ, e.g. λb₁…bⱼ z.z, and put

    Q = λq n v w r.v w                    V = λi n v w.Fⁱ
    Hⱼ = λa.a Q Nⱼ V I (a a)              Pⱼ = Hⱼ Hⱼ

The only redex in Pⱼ is the root. It reproduces Pⱼ once.

    Pⱼ → Hⱼ Q Nⱼ V I Pⱼ
    Hⱼ Q → Q Q Nⱼ V I (Q Q) →* V I
    V I Nⱼ V I →* F

**Path replay.** View disjoint selected closed subterms as labelled
leaves in a term with holes. Contracting an ordinary redex outside the
leaves works with any fillings, taking binders fresh for their free
names. Indeed for (λu.M) N, filling M[u:=N] gives the filled M with
the filled N substituted for u. This follows by induction on M. A hole
is unchanged because its filling omits u. Each occurrence of u takes
a separate copy of N with its labels, including zero copies if u is
absent. The only possible redex across a leaf boundary would apply
a leaf whose filling is itself a lambda.

We use two kinds of leaves. Start a Pⱼ leaf at level 0. It has no
internal step below the root. At its root step, retain the displayed
outer expression Hⱼ Q Nⱼ V I and put a new Pⱼ leaf one level higher
in the final argument. Alternatively, a leaf filled by Z with **no
lambda reduct** can take internal steps. Record only its current
reduct in that copy, leaving the term with holes unchanged. Neither
kind can supply a lambda at the boundary. These cases inductively
lift any finite reduction. In particular we can skip internal Z steps
and replay every outer step with new fillings, even ones that enable
extra redexes, since the replay need never contract those extra redexes.

**Independent inputs.** By confluence take finite paths from the k
points to one R, initially marking the whole source on each path.
Take d at least 1 and at least every level reached along these finite
paths, including marks later erased. On path j replace every level-h
mark in a term by F^(d−h) x, renaming binders to avoid capture. An
unmarked step still contracts in the modified term because replacement
commutes with that substitution. At a marked step the modified **new**
term reduces to the modified **old** one by the displayed computation.
Thus the modified endpoint equals Fᵈ x modulo β.

In R, marks from different paths cannot coincide because the Pⱼ
are distinct syntax. They cannot nest because a marked root is a redex
with no proper redex below it. Make all replacements at once with a
separate variable per path. This gives W. Filling another variable by P
restores its marked subterms up to β since F^(d−h) P =β P =β Pⱼ.
That proves (1) by congruence at R alone. No path needs to transport
another path's markings backwards.

## What (1) rules out

**Left inverses.** If closed L satisfies L (F x) =β x openly, applying L
d times to the binary W would give M(x,P) =β x and M(P,y) =β y.
Run weak head reduction on M(x,y). Until it sees a lambda or variable
at the head with no pending head redex, every step contracts a lambda
already on the function spine. It remains the same weak head step
after either substitution. An infinite run would contradict head
normalization of M(x,P). A leading lambda cannot yield a bare variable.
For head x, the first equation forces zero arguments since a free x
cannot consume them. But then M(P,y) =β P. Head y is symmetric. Hence the
constructed Pⱼ are pairwise distinct. This covers λx y.y x with
L = λu.u I, where the first index test failed.

**When P has no reduct beginning with lambda.** For any chosen reduct U
of Fᵈ x, (1) forces two further reducts of U of the forms

    R(x,B)    and    R(B,x)                                (2)

for the same R and some P →* B. Join U with W(x,P), then with W(P,x)
in a separate diagram. By path replay, ignoring internal P steps
yields W(u,v) →* S₁(u,v) and W(u,v) →* S₂(u,v). The first join fills
u with x and each v with a possibly different reduct of P. The second
fills v with x and each u with a reduct of P. Join S₁ and S₂ openly
to R. Take a common reduct B of all finitely many P fillings, or P if
none survive. Reduce them separately in the two joins. This yields
S₁(x,B) and S₂(B,x). Substitute in the open paths to R to get (2).

Positions are words of child indices from the root. The free x leaves
in (2) are at the u and v positions of R respectively, which are
disjoint because B is closed. No address is followed across a step. So
if all solutions lack lambda reducts and for each d ≥ 1 one can reduce
Fᵈ x so every two descendants share a free x position, all the Pⱼ are
distinct. Examples include any closed F with no lambda reduct (take
the right child d times) and F = λx.Ω (x I). In the latter case use
U₀ = x and Uₙ₊₁ = Ω (Uₙ I), whose only steps repeat Ω. All solutions
in both cases lack lambda reducts since F applied to anything does.

**Failed shortcut.** Even an unsolvable fixed P can satisfy (1) with
nonconstant iterates. Let T = λt x y.t t y x and H = T T. The head
cycle H x y →* H y x swaps the inputs. With D = λa.H (a a) (a a),
P = D D and F = λx.H x P, we have P → H P P and (1) for W = H
applied to its two variables. A balanced tree of height d using H
works for any k ≤ 2ᵈ after padding spare leaves with P. Every binder
in these terms is used, so β-reduction cannot erase the free x of
Fᵈ x. This tests the equation alone. It does not establish a collision
of the constructed Pⱼ or a finite count. The remaining obstacle is to
control the positions exchanged by reductions of arbitrary iterates.

## What any finite counterexample must contain

**Ordinary theorem.** Suppose 1 < |S(F)| < ∞. In all but at most
one fixed class the following holds. For each closed β-normal term A
and positive integer r, there is a representative **all** of whose
reducts contain at least r disjoint literal copies of A, up to α.
The exceptional class, if present, has a reduct beginning with lambda.
One can start from any representative and reduce to such a witness
by confluence. A, r are chosen before the witness.

**Proof.** First use r = 1. Call A avoidable for X if every reduct of
X can reduce further to a term without A. This is independent of the
representative by confluence. For any finite list of closed normal terms,
use distinct normal tags Nⱼ containing all of them, for example
λb₁…bⱼ k.k A B for two terms A,B. Use the same Pⱼ as above.

If X and Y are inequivalent fixed points with avoidable A and B
respectively, put both A and B in every tag. Suppose two different
Pⱼ have a common reduct R. Retain the two disjoint groups of marks
as above. For **any finite path** starting with disjoint selected
Pⱼ sites, replace just the tracked sites at each stage by a fixed Z.
Consecutive modified terms are β-equivalent. An external step still
contracts by the substitution argument above. At a marked root the
change is Z to Hⱼ Q Nⱼ V I Z, equivalent by Z =β F Z. The new mark
is immediately the whole Pⱼ in the last argument. Any lambda later
exposed by the surrounding computation lies outside this leaf.
No forward step out of Z is required. This proves the assertion by
induction on the path, even when every site disappears.

On the first path alone replace the first group by X. The result R₁
equals X modulo β. Its disjoint second group is intact. Start a **new**
path at R₁ marking only these second sites. Join R₁ with X, then reduce
on to avoid A. No mark survives, since each tracked Pⱼ contains A.
Apply the stagewise argument with Z = Y to this new path. Its modified
start is the simultaneous replacement in R and its end is unchanged.
Thus replacing both groups in R gives X.
Reversing the roles, using B, the very same simultaneous replacement
gives Y. This contradicts X ≠β Y. Hence the Pⱼ are pairwise distinct.

Now let just X avoid A, with no lambda reduct. Take tags containing A.
In the path from R₁ to the A-free term, distinguish the inserted X
copies from the second group. Steps in these copies cannot expose
a lambda to the surrounding term. Skip those steps and replay all
outer steps starting instead from R with the original first calls.
We ignore any newly enabled redexes in or across these calls. The
second group still disappears. Replacing the second
group at the start by **any** fixed Z therefore gives the same class
as R. The replay on the original second path gives Z, forcing a
singleton. Thus here also two different Pⱼ cannot join.

For r > 1 use the single closed normal pattern λk.k A … A with r
arguments. Avoiding r disjoint copies implies avoiding that pattern.
This proves the stated restriction without assuming a separator or
a normal fixed point.

**Limit.** An occurrence can come from computation inside F itself.
It need not be a call surviving from the input. The proof uses only
the two tracked groups. It remains to handle solutions whose reducts
permanently accumulate all normal patterns.

**Tests.** Run [collision.py](../experiments/route-c/collision.py) with
`python3 -B experiments/route-c/collision.py`. It checks six operators
with two tags, unequal levels under binders and an inert replay.
Two controls change V to manufacture the other program via its v
parameter. The resulting common term either duplicates and erases
both calls or swaps them forever. These are tests for the marking
argument, not collisions for the specific V encoding F above.

## Stress test for the restriction

Suppose again 1 < |S(F)| < ∞. The restriction on normal patterns also
applies to the distinct images C[X] under any one closed context C
with at least two fixed-point images. Put the two groups in C[R]. For distinct
images, join to C[X] and C[Y] and continue to the missing patterns.
Double replacement would give both images. If X has no lambda reduct,
lifting through X instead gives C[Z] =β C[R] for every fixed Z.
Thus a class whose image fails the restriction cannot have such a
preimage if there are two distinct images.

**Countertest.** The following F meets the normal-pattern requirement
even after every such observation, yet has infinitely many fixed classes.
Use H = T T, T = λt x y.t t y x as above. Let K = λx y.x and
S = λx y z.x z (y z). Build L as a tree of stacks. A node beginning
λk.k has four arguments, the stack top and three children which push
S, push K or replace the top two by the second applied to the first.
Use Church pairs, start with I as the empty tail, and leave malformed
paths unrestricted. The [exact closed term](../experiments/route-c/patterns.py)
uses self-application. Each postfix SK program has a finite address.
Every closed normal A has one by bracket abstraction (identity SKK,
constant K, application S). Its value reduces to A by confluence.
The node and its ancestors have bound variable heads, so that occurrence
of A is permanent once exposed. This is a **subterm**, not a reduct of
the whole L. Every reduct of the exposed root still begins λk.k with
four arguments. By confluence no reduct of L can have two initial lambdas.

    E = Ω K             D = λa b.H (a a b) (a a b)
    U = D D (E L)       F = λx.H x U
    B = λa b.H (a a b) U
    Xⱼ = B B (E Nⱼ)     Nⱼ = λb₁…bⱼ v.v,  j ≥ 1

U →* H U U and Xⱼ →* H Xⱼ U. All solutions lack lambda reducts by
the head cycle of H X U. To see persistence, use X =β H X (D D (E L)).
In H x (D D z) every binder is used. This property and the free names
survive every step, since no substitution discards an argument. The
fillings X and E L cannot supply a lambda. By path replay, each reduct
retains a copy of a reduct of E L. Pre-expose A in L first. This proves
persistence. For C with two different fixed images, C[x] cannot reduce
to an x-free term. Lifting through X thus retains a copy in C[X] too.

To separate Xⱼ, replace E L and E Nⱼ throughout by two distinct free
names. Again every binder is used and both fillers are inert. Every
reduct retains both kinds. Its outermost subterms of shape E M are
exactly the surviving fillers. Indeed an extra occurrence outside them
would require the unused binder in the literal K of Ω K. The open term
cannot supply K. Neither K nor Ω K can itself be a whole filler, and
K is normal so cannot contain one. Thus the only possible outermost
payloads are Nⱼ and reducts of L, and Nⱼ must occur. Since Nⱼ starts
with at least two lambdas, two different indices have no common reduct.

`python3 -B experiments/route-c/patterns.py` tests four stack addresses,
four fixed-point joins and 96 reducts with independent one-step replay.
This refutes sufficiency of the pattern test. It does not exhibit a
finite counterexample. The remaining problem is to separate a genuine
input dependency from arbitrary syntax manufactured inside F.

## Changing both inputs at once

**Falsified inference.** A common reduct can give individually fixed
replacements whose simultaneous replacement has an infinite orbit of
**nonfixed** classes. This happens even for two normal self-application
halves with a single redex and the exact open unfolding property.
The test changes the halves from the earlier universal compiler. It
does not assume or establish a finite exhaustive cover.

Use fresh local notation. For i = 0,1 define

    s₀ = λh x y.h x y                 s₁ = λh x y.h y x
    T = λt w x y.t t w y x            R(q,s) = λa.a q s (a a)
    M(q,l) = R(q, λh x y.l h y x)
    C = λq s r l u.s I T T r u (l I M(q,l) M(q,l))
    H = T T (C C)                     Pᵢ = R(C,sᵢ) R(C,sᵢ)
    F = λx.H x P₀

The first step of Pᵢ gives R(C,sᵢ) C sᵢ Pᵢ. For an open final input z,

    R(C,sᵢ) C sᵢ z → C C sᵢ (C C) sᵢ z →* H z P₁₋ᵢ

since sᵢ I B B →* B B and the lambda in M reverses the mode.
As H a b →* H b a, both Pᵢ reach H P₀ P₁, with the original recursive
calls at opposite children. Hence P₀ =β P₁ and both open unfoldings
give F z. Changing either call alone to any fixed X yields X.

**Cancellation.** H a b =β H c e iff the two unordered pairs of
β-classes agree, including multiplicity. To see necessity start with
T T w x y, marking T T as h and treating w,x,y as single leaves
holding the three actual arguments. Contracting h introduces
λw x y.h w y x with fresh names. Every application outside h and
the leaves has a single variable as argument in this open skeleton.
Every variable occurs once, only in argument position. Thus outer
contractions just substitute one name for another. No supplied value
can become the function of a redex there.

On an unmarked common reduct take weak head steps until the head
starts with the literal pair T T. An intervening lambda cannot be T
since its body still contains the marked T T on the left path.
Ignoring h as an atom, the remaining head steps strictly decrease
the skeleton size and stop with h and three arguments. Their order
is w,x,y up to swapping x,y. Indeed replacing h by λw x y.h w y x
in a fully applied occurrence swaps only the last two arguments after
the pending substitutions. This remains true under binders by first
performing the pending outer substitutions, which only rename leaves.
The same deterministic stop on both sides therefore joins the two
pairs up to exchange. Sufficiency follows by the head swap.

For fixed X,Y different from P₀ put Z = H X Y, allowing X =β Y.
Cancellation makes F injective. Any repetition among Fⁿ Z would give
Z =β H (Fᵐ Z) P₀ for some m ≥ 0, forcing X or Y equivalent to P₀.

Such X,Y exist. With E,Nⱼ from the preceding stress test take
B = λa b.H (a a b) P₀ and Xⱼ = B B (E Nⱼ). Then Xⱼ →* H Xⱼ P₀.
All binders in P₀ are used. The same holds in Xⱼ after replacing
E Nⱼ by a variable, which survives every step. The same outermost
E test as above separates the Xⱼ from P₀ and one another.

[Replay](../experiments/route-c/mixed.py) with
`python3 -B experiments/route-c/mixed.py`. The join takes 21 and 25
steps. Two reducers check the paths and 300 reducts of the open pair.
Only the ordinary cancellation proof covers all reduction orders.
A finite cover of fixed points could constrain a mixed change only
after a separate argument about how the mixture returns to that set.
