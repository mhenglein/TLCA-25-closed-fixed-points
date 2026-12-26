# Infinitely many solutions at every key of the weighted list

26 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8097181443) ·
[Admission rule](weighted-trials.md#1-the-modified-enumeration) ·
[Checks](../../reviews/weighted-trials.md)

Suppose two proposed solutions must stay different at K, and the
default should be the only answer elsewhere. The pointwise weight
comparison together with the finite key test keeps P and b(K)
distinct. The comparison and the specified deliveries alone
already prevent uniqueness **at every other key**.
The growing data in the example never appear in the visible key.
In fact even the row at K has countably infinitely many solutions.

Fix the modified list of [Weighted trials §1](weighted-trials.md#1-the-modified-enumeration).
Use pure β and arbitrary closed terms. This ordinary argument uses
the single-list and free-delivery premises there. It uses no key
test, no numerical bound on the trial and no assumed separation of
any two points. It works for any selection of the indicated approvals
with the same prices and deliveries. It does not apply to
[the original approvals](padded-minimum.md).
[Ordered histories](ordered-histories.md) extends the obstruction
to certain prices on a single binder of a literal P, including marks
first created after the submitted endpoint.

## 1. A state whose later binders cost more

Write L(t) = λz.t with z fresh and S(t) = λk.k t. Use I for the
identity, π = λu v.u and σ = λu v.v. Put

    D = λm x.m x (L(x σ (x π x)))
    C = D σ D.

D is normal. Four head supplies give L(D σ (D π D)), and D π D
returns D in four more. Thus C →* L(C). With the weights of
[Weighted trials](weighted-trials.md), put r,t on the two D roots
and zero everywhere else. The first exposed lambda costs r+4,
the new D roots have weights t,2t+4, and the remaining state
weights are zero. Indeed the four head supplies carry the left
binder price to L, and the right D is supplied twice in D π D.
The latter call returns its first argument with the additional
weight t+4. Starting from zero, the successive binder prices are

    4, 4, 8, 16, 32, 64, 128, …

For a weighted term a write g(a,j) for the price of its j-th
leading lambda, counting from one, in any reduct exposing that
many. Once exposed, a leading lambda retains its price. Weighted
confluence gives uniqueness, and every further reduct has the
same observations by projection. Initial weights need only
agree on the **one source** being compared.

For every reduct a of C, even if its weights have been reset
arbitrarily to natural numbers, g(a,j) exists and tends to
infinity with j. To see this, one full development of C takes
only its initial D σ and can be continued to L(C). Hence a
reduct in r parallel rounds reaches Lʳ(C) by the parallel
triangle and monotonicity of full development. Lift this
particular path from the given weights on a. The tail has
at least zero everywhere, so §1's calculation gives a lower
bound at every later binder.

## 2. Pending applications

Fix **any** closed c and any positive integer e. In this note
R, H and D are local names. Use the actual installed F_c and put

    R = λs u.F_c(s s (S(Lᵉ(u I))))
    H = R R,                 Xₑ(a) = H (S(a)).

Two supplies followed by S(a) I → I a → a in the indicated slot
give Xₑ(a) →* F_c(Xₑ(Lᵉ(a))). On the other side C →* Lᵉ(C).
Thus Xₑ(C) is a closed fixed point.

The next details control arbitrary reductions, including work
under both binders of R. Use the exteriors E[z] of
[Weighted trials §2](weighted-trials.md#2-a-price-retained-through-arbitrarily-many-openings)
at keys β-equivalent to c. They retain z under a neutral head
and have no redex crossing the inserted operand. Let a stack A
be a finite composition of the three operations

    L(t),          I t,          S(t) I.

The last two add no L. Use the following grammar for pending
operators, with independent choices of exteriors.

    R_E = λs u.E[s s (S(Lᵉ(u I)))]
    Q   = R_E R_D
        | λu.E₁[…Eᵣ[Q′ (S(A[u I]))]…],      r ≥ 1.

Q′ is another pending operator. The stack in the second clause
has exactly er copies of L. The grammar is finite and inductive.
It is closed under reduction. Supplying s produces the second
case at r = 1. An internal supply at Q′ when Q′ is an abstraction
adds its hidden exteriors. Its unique pending use receives the
argument under a frame S(t) I. Counts add, and reductions of
frames take S(t) I to I t to t. The exteriors have no free u
or s and cannot act on the inserted terms. This proves closure
by inspection of the possible redexes. Also Q =β H. Strip the
two removable frames and unfold H the indicated number of times
under its binder, using that each E is openly convertible to
the initial field.

From Q (S(a)), where a is a reduct of C, any finite reduction
therefore gives k ≥ 0 exposed fields and a pending application
Q′ (S(A[a′])) with ek new L frames and a →* a′. Reductions
in the state can interleave with these changes. One can tidy
the stack to L^(ek)(a′), a reduct of C. A pending application
differs from an exposed field since its operator has a lambda
reduct and the field operator is a zero. It also differs from
an unopened default with either half reduced internally. The
default's last operand still has a field for its body, unlike
S(t). The supply which exposes fields has a single-binder
operator with field body, and operand S(t). Neither is I or
starts with two lambdas. Thus a free path exposes **no** new
fields, though it may supply s.

## 3. Reading one order on two paths

A reading from a weighted term reaches h exposed fields with
their old sites selected, ending at Q (S(a)), where a is a reduct of C.
For order n ≥ 2 take as its price

    g(a,n+eh).                                                        (1)

One may expose this lambda by further state work. The state
can equivalently be left with the removable frames in place.
For j ≥ 2 an extra weight at its root has no effect on g(a,j).
Indeed it passes to the final root only, along the same path
in either direction of the comparison. Hence I t and S(t) I
at arbitrary weights have the observations of t from the second
lambda on. L shifts the indices by one. These assertions hold
under the fresh binders by weakening, or by filling an unused
name to return to the original scope.

In particular, after a continuation from depth h to depth k
the state b satisfies

    g(b,n+ek) = g(a,n+eh)        for every n ≥ 2.                     (2)

The pending argument receives exactly e(k−h) new L frames.
Variable and application prefixes at supplies affect only roots.
The formula follows by composing these facts, including internal
steps in the argument. This compares the two observations on
the actual state history. If two histories reach the same
weighted terminal, each can use (2) there. No unique parsing of
unfinished stacks is required.

Stripping the first field increases the order by e, retaining
the price. Free work retains depth and all continuations retain
the price by (2). Therefore these readings meet the hypotheses
of [Weighted trials §3](weighted-trials.md#3-exclusion-of-prints-at-a-minimum),
minimizing over **all** n ≥ 2. The mark is internal even at
depth zero.

## 4. No representative can pass

Suppose Xₑ(C) =β b(c), or that any approved xᵢ with cᵢ =β c
represents Xₑ(C). A common reduct with Xₑ(C) has a reading
by §2. Thus some source of the minimum has a reading. Choose
a price-minimizing approved (x,w) and its submitted comparison

    x →* E[U] ←* F_d(x),             d =β c.

By [print exclusion](weighted-trials.md#3-exclusion-of-prints-at-a-minimum)
no default or print from zero attains this minimum μ. We need
only this **one** comparison.

Take any μ-reading from x and join it with the left arm by
weighted confluence. Carry the reading along the continuation.
At least one field is now exposed. Replay the continuation
from E[U] with the right arm's weights. By dominance its
reading costs at most μ. Its first wrapper must be the old
one of E, since a print with that price is impossible. The
right arm reaches U from x inside its old operand. Replay the
restriction there, starting directly at x. This gives another
reading from x of order increased by e with price at most μ,
hence exactly μ. We now have μ-readings at unbounded orders.

**Agreement of positions.** At any one weighted reduct of x
two such readings have the same route through their fields.
Otherwise choose an example with the first disagreement as
shallow as possible. Pending and exposed shapes differ, so
the first discrepancy is at distinct wrappers in the same list.
These wrappers are disjoint. Both have closed pair arguments,
so neither contains a further use of that list name. Each is
the persistent old wrapper of its own decomposition. Under
any further reduction they remain distinct and the preceding
common sites agree.

Project this **one** endpoint over the left arm and replay
the same continuation with the right weights as above.
Both readings must use the single old site at the top. This
rules out a first discrepancy there. Otherwise restriction to
U and replay from x gives the two μ-readings on a single term
with their discrepancy one level earlier, a contradiction.

Fix the first reading at depth h with its actual state a.
For any of the unbounded higher orders m join the corresponding
reading to this fixed reading by weighted confluence from x.
The two routes agree on that endpoint and stop together.
At their common depth k apply (2) to order m on both histories.
The common state has price μ at m+ek. Hence g(a,m+eh) = μ.
This contradicts §1 for a with its one fixed initial weighting.

Consequently Xₑ(C) differs from b(c) and **no** approved
representative of that class at any equivalent key exists.
If the only additional rejection is a bounded test of equality
with K, no fixedness comparison of any representative can
satisfy the pointwise condition off K. Any such finite record
would occur and be accepted.

## 5. Counting the whole row

For two positive speeds e,f suppose the terms have a common
reduct. Follow the actual old positions coming from each
controller. If the positions disagree, a chosen child on one
side must be a print on the other. The closed pair has matching
key. Its second component is β-equal to b(c) by free delivery
and the actual list link. But the selected old child is in
the original X class by fixedness, §2 and C =β L(C).
This contradicts §4.

They therefore reach the same pending application. The operator
is either an application of two halves or a lambda, distinguished
by syntax. For the halves look under λs u in the first half.
For a lambda look under λu. In each case u occurs exactly once.
Follow it through the hidden fields. Their chosen sites are
forced by that occurrence, even under the binder. A field has
an Ω spine. Its zero operator differs from the final s s with
its variable head in the half case, and from a pending operator
with a lambda reduct in the other case. Thus the number r of hidden fields
is determined, with r = 1 inside a half. In the final S
argument the path to u has exactly er vacuous L frames. The
other two frames are applications and are distinguishable by
their operators. This forces er = fr and e = f.

There are therefore countably infinitely many distinct closed
fixed classes on each row. Countability of finite syntax gives
the upper bound on **all** solutions, without claiming this
family lists them.

## 6. Failure at a single node

How much of the comparison can be at fault? In a direct trial
the only deficit can be one unit on one node of any chosen
sort. The result above also applies to the following replacement
seeds C′. Each is D′ D′ T, the displayed D′ is normal, and T
has one distinguished node with weight t, all else zero.
For an application take J = λf.f I.

| Node in T | T | D′ | Price of emitted L | New weight in T |
| --- | --- | --- | --- | --- |
| Variable | I | λx i.i (L(x x (λf.i f))) | t+3 | t+1 |
| Binder | I | λx i.i (L(x x (i i))) | t+3 | 2t+1 |
| Application | J | λx i.i (λw.L(x x (λf.i f))) | t+4 | t+1 |

Here w is unused. Supply x and i and expose the first L.
For the first two rows the head identity contributes one
supply. In the third J passes I to the unused w, adding one
more supply. In the remaining argument reduce I f to f,
I I to I, or J f to f I under its binder as appropriate.
These give the listed costs and restore precisely the
original seed with its new weight. All three seeds have only
the first head redex initially. Thus their intrinsic costs
diverge after every reset by the argument of §1.

Use speed one. Put the indicated emitted price at t = 0 on
the L template in **both** R halves and zero elsewhere.
On the left of the direct trial expose the field and remove
S(C′) I. The two recursive halves come from the right R and
retain those prices. On the right emit one L in the state.
The new L prices agree, the exterior on the right is zero
and unboxing can only add to the seed root. At the one
indicated coordinate of its last argument the left falls
short by exactly one. This calculation concerns one trial.
Section 4 is what excludes a different proof of the same
class.

For any fixed finite cutoff one can bury that deficit deeper
by wrapping both paths in more literal fields. Indeed a rule
inspecting only a fixed finite depth of the old argument,
even with full exterior comparison, restores coverage away
from K on the corresponding installation. Given any closed
fixed y, enter F_c^d(y) instead for d sufficiently large.
Use all-zero initial weights and lift a join for y inside
those d unchanged fields. Every discrepancy lies below the
cutoff and F_c^d(y) =β y. Off K the finite key exclusion
cannot reject the trial. This argument gives no separation
at K with the weakened test.

## 7. Which weights the obstruction needs

The infinitude proof still works if (2) of Weighted trials
requires dominance only strictly inside U and strictly inside
the raw payloads under the list name at the endpoint of the
right arm. This includes copies in pending templates. One
may conservatively check every such payload. No comparison
is needed at the outer key, at separate index expressions or
at the roots of those payloads.

For U, a root addition passes to the result root alone. The
mark being compared lies strictly inside. For a raw occurrence
use indices having a free path to a literal normal level code.
This property persists by free projection and normality and
is preserved by the successor template. On filling pending
parameters with any such indices, the payload dominates a
reduct of a raw program at some such index, ignoring its
root price. At a supply use the actual supplied expression
with its remaining parameters filled as the new good index.
Actual weights are at least zero. An addition at the payload
root commutes with substitution, even if the payload at this
stage is a variable. Subsequent internal reductions preserve
dominance away from the root by raising the root alone before
replay. At an observed closed pair the supplied indices no
longer affect its syntax and the mark is internal. The same
lower bound on print price follows. This argument concerns
the obstruction. It does not justify resetting the interiors
of already worked raw payloads.

[Scope of the checks](../../reviews/weighted-trials.md) ·
[Remaining question](../../research/questions/Q001.md)
