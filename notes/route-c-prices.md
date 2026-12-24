# A fixed-point test for every approval threshold

**Correction.** [The original rotating targets fail](route-c-unanchored.md).
A139 rules out finite count under separation. A single closed
injection defeats the admission test in every effective proof order.

[Claim](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/151#issuecomment-7926814058) · [Problem](../research/problem.md) · [Finite controls](../experiments/route-c/prices.py)

Ordinary argument in λβ, building on [two choice families](route-c-kits.md).
A **single closed** F can record the exact supremum of its grant prices.
Prices are certified upper bounds independent of dispatch time.
For each m ≥ 1 we have a closed program Xₘ returning F-fixed answers
on **every** closed input. Write b for the supremum, zero on no grants.

* At m ≤ b every Xₘ value is S.
* At m > b the values form one joint β-injection of all pairs (m,q)
  outside S, all literal ends and all rotating targets.

In particular the test Xₘ I = Xₘ K is exact even with infinitely many
grants. A jump activates all skipped levels. There is also a version
that codes any enumerable set of labels on the remaining levels.

For [the full controller](#one-program-with-two-possible-outcomes)
the count is k precisely when every test succeeds. Otherwise there is
an explicit infinite tail of injections. The [new proof](route-c-unanchored.md)
excludes the first alternative for this controller, using the
mandatory tagged family independently of the threshold rows.

## Price the actual spelling

Use [the previous dispatcher](route-c-kits.md#two-families-installed-together)
E = D D I, F = λx.H(x), masked output Ĥ and normal D. Retain all
mandatory branches and the partner at zero. Introduce two more kinds
of rows below, using disjoint arithmetic progressions. Take the same
effective syntax enumeration at all addresses. Fix a closed interpreter
for closed text j, guarded by b₀ in the normal dispatcher where b₀
will receive I. Write Uⱼ for the **literal** application of this
installed interpreter to the canonical Scott numeral for j. It equals
text j by β. The interpreter is independent of the controller.

A paid grant submits j and finite proofs that Uⱼ is fixed and

    d(Uⱼ,H(Uⱼ)) ≤ p,             p ≥ 1.

Here d charges parallel rounds on the left of a join and the stated
price p can be padded. Every fixed text has such certificates by
confluence. No termination test for an arbitrary program is required.

Make a paid raw end first expose **exactly** Ĥ(Uⱼ). To do so run

    R = λr n f k.n (k f) (λv.r r v (λz s.s f) k)
    R R count zero (λn u.Ĥ(U(n))) I

with count computing j and U(n) the interpreter applied to n.
Use b₀ R R in D and write the mask using b₀ as before. Each Scott
exit supplies one more literal constructor to the accumulator or
passes it to the continuation. At a successor the supplied predecessor
need only convert to its numeral, by head factorization at fresh exits.
No work is done inside the accumulator. The last I stays pending up
to the unused u. Before selection the final operand is the index or I.
Simply inserting count in the field would leave arbitrary work there.

The paid row represents Uⱼ, hence is fixed. Realization identifies
it with S. Thus F stays injective by the exact kernel even with
infinitely many such rows. The comparison to H(Uⱼ) costs at most
one **after exposure**, while comparisons to Uⱼ itself can use the
certified p. These are separate costs.

## Record the thresholds

For m ≥ 1 let g = m+9 and use [the delayed half](route-c-wheels.md#why-finitely-many-grants-still-leave-an-injection)
with the four-binder code, the D-atomic F′ and the literal pair

    t(m,q) = λv.v m̄ q,                  p(t) = λi j k l.j F′ t,
    V = λr p a.p I K I I (r Iᵍ r p) a,   N = λu₁ … u_g.V,
    Xₘ(q) = N Iᵍ N p(t(m,q)).

Superscripts in argument lists denote separate copies. The first
binder reaches H(Xₘ(q)) in nine rounds. Use six selector contractions,
one parallel erasure of the guarded applications in F′ and two
contractions supplying the call and a. The pair is never needed here.

Let W be any computably enumerable collection of (m,q), saturated
under β in q. In particular enumerate all pairs at m ≤ p for each
paid grant, dovetailing forever over closed text. Allow any additional
enumerations. Use bounded checks at fresh addresses and defaults on
failure. For each enumerated pair add a row of the previous second
family, now with the four-binder argument p(t(m,q)) and

    Z = λh p a.p I K I I (h p) a,      answer P Z p(t(m,q)).

Use **all** choices P[z] = z(P[z]) at free z, as before. The computed
argument t need only be β-correct inside its literal code wrapper.
The normal dispatcher needs just this additional fixed template.
In particular P[z] = M Iᵍ M for M = λu₁ … u_g r.z (r Iᵍ r)
gives Xₘ(q) by contractions under binders. Every such row is fixed
and equals S. These rows are free of charge. Their last operand
has a head normal form, and after the final receiver is consumed
their field is exactly Ĥ(Y) for another choice on the **same**
argument. Thus the [size proof](route-c-kits.md#separation-from-the-rotating-targets)
still separates every Bᵢ from S and from each other when there are
no paid grants, regardless of W.

## Exact reading

For finite b consider the unenumerated pairs at m > b. Minimize
d(Xₘ(q),y) over hits with a raw end, a mandatory or additional family
answer, a Bᵢ or a submitted Uⱼ. Include all the allowed spellings of
the choices and labels. For Uⱼ append its comparison to H(Uⱼ)
at cost ≤ b, even if the original join was an application.

Every remaining rival has no application join with this probe.
The [prefix argument](route-c-kits.md#what-still-escapes) excludes
the original families, targets, indices and I. For the new family
the last operand would identify the two four-binder codes. Splitting
the rigid j heads and the pairs gives the same m and β-equal q,
contrary to saturation. Paid rows retain index or I up to the field.

At a binder debit g on the left. Before removing those binders only
the next guard and the contents of q can reduce, with at most one
guard removed per round. Advance the residual freely to H(Xₘ(q′))
where q →* q′. On the right refactor to the masked field if needed
as in [the receiver test](route-c-kits.md#a-necessary-condition-on-any-literal-c021-example).
Pay one to erase masks, or zero at an ordinary field. Paid raw rows
give Uⱼ as next rival, and the Uⱼ case already paid p and needs
no further charge. [Projection](../formal/FrontierResearch/Directed/Project.lean#L145)
gives a hit at cost at most the minimum plus max(1,b)−g, impossible.

Between two different unenumerated pairs above b, minimize cost again.
An application join recovers the pair. At a binder use the first
binder of the right probe, pay nine and debit the left g. Projection
cannot hit a raw end, so the pair comparison gets strictly cheaper.
This proves joint injectivity. In particular on **each** row above b
the only identifications are among labels in W, all equal to S.
With only the threshold enumerations this proves the initial claim,
including b infinite by realization alone.

## One program with two possible outcomes

Choose k ≥ 2 and use only threshold enumerations. Install the
[sequential controller](route-c-promise.md#proof-of-sufficiency)
with S,B₁,…,Bₖ₋₁. Use any partial computable admission rule. Give
the controller its own syntax by numerical program recursion.
Number finite certificates effectively with code i ≥ p, for example
by pairing the price with the remaining data. Invalid codes are
skipped. On acceptance at i actually charge i, starting at i = 1.
The controller waits for a proved classification before moving on.
On a target collision proof stop paid grants permanently. Continue
the mandatory and threshold enumerations at all times.

* Unbounded prices imply no target collision by the stop rule and
  no stalled certificate by sequential order. Every closed solution
  has a certificate, so the fixed count is exactly k.
* Bounded prices imply infinitely many fixed classes by the joint
  injection, even if all targets merge. In particular an infinite run
  of completed assignments with distinct targets and bounded prices
  is impossible.

At the start of query i, all prior prices are below i. If this is
a permanent wait with distinct targets, the entire row i is injective
outside them. If this makes the final paid grant and targets merge,
row i is constant S. **In both cases every row above i is jointly
injective outside the targets**, with known syntax before deciding.
No upper bound on the time of grant i is needed. A semidecision
accepting the former case and silent in the latter still suffices by
the last-grant proof. The row test itself semidecides the opposite
direction. Waiting for row i to collapse before granting i would
stall, since no higher grant can then be reached.

The [script](../experiments/route-c/prices.py) checks the literal
accumulator against direct insertion, the nine rounds on a finite
field, distinct pair codes and finite threshold schedules. It does
not verify arbitrary joins or prove unbounded progress.
