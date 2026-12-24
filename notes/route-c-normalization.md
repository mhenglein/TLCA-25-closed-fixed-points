# Removing the decoder from the first comparison

21 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/151#issuecomment-7897394486) · [Controls](../experiments/route-c/normalization.py) · [Problem](../research/problem.md).
Ordinary proof using [Meeting prefix](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/3568b1b2ef3130e7e1dece6cf5a8d8d7de7e6072/notes/meeting-prefix.md#1-a-tag-with-a-known-origin)
and the box results cited below. No change to its operator or approvals.

**Result.** For each horizon K we can compute K+1 literal targets
T₀,…,Tₖ from P. Write v(X) for the first i ≤ K with X →* Tᵢ, or ∞.
If m = v(S) is finite, a **successful front** at some j ≤ m−16
has actual submitted input xⱼ with

    m−11 ≤ Nⱼ + v(xⱼ) ≤ m−6.                                      (1)

The lower bound holds for every instruction. More precisely, on
both sides of the list write Nⱼ,xⱼ for the padding and input,
including defaults. Then

    P =β S   iff   for some K, j < K and side,
                   xⱼ →* Tᵣ for some r with Nⱼ+r+6 ≤ K.            (2)

In the forward direction one can require a successful front. The
reverse direction uses xⱼ =β S. The targets can depend on K.
For a hit from a successful front satisfying (2), any upper bound
on K bounds the candidate addresses, depths and exact endpoints,
though not the paths to them. This retains the **whole exterior**
in the [depth estimate](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/3568b1b2ef3130e7e1dece6cf5a8d8d7de7e6072/notes/nested-cuts.md#5-a-computable-test-for-the-threshold).
No decision of arbitrary reachability is inferred.

## A bounded normalization test

For a fixed b, decorate a term R with an inert unary box on any
subset of its nodes. Keep the erasures of the internal normal forms
attained in ≤ b parallel rounds. Call this finite computable set
L_b(R). Work also under boxes. Adjacent boxes may be merged since
one already blocks the redex and all interior steps still agree.

Suppose U →* R and V results by internally normalizing a decoration
of U in ≤ b rounds and erasing. Then V →* R′ for some R′ in L_b(R).
Indeed lift U →* R using the [internal and crossing rules](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/3568b1b2ef3130e7e1dece6cf5a8d8d7de7e6072/notes/normal-inputs.md#crossing-an-edge).
Across an internal step the parallel diamond keeps the same b
rounds to normal form. Across a crossing project those b rounds by
the crossing square. A simultaneous crossing of an internal normal
form is still internally normal. Its erasure is reached by β.
Thus the *same bound* holds at the far end, independently of the
path length. In particular we may normalize disjoint pieces at
once, boxing the operator of every application in the context.

## Preparing the exteriors

Let A_q[z] be B[z] after q exterior waves as in the
[previous test](route-c-adjacent.md#removing-the-opposite-tests-for-the-merger-question).
Each new print is advanced to a fixed common reduct with S at birth,
then developed once per later wave. These choices use only positive
links. The open sequence is cofinal from B[z]. The unique old z
stays behind the permanent head a. Set

    T₀ = P,      Tᵢ = A_{qᵢ}[Tᵢ₋₁]     (1 ≤ i ≤ K),

with strictly increasing qᵢ ≥ i. Each step extends a full development.
For now fix b and choose the qᵢ deterministically as follows.

* Choose q₁ so every member of L_b(P) reaches A_{q₁}³[P], where
  the power denotes nesting. This is a terminating search. By the
  [three-opening proof](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/3568b1b2ef3130e7e1dece6cf5a8d8d7de7e6072/notes/nested-cuts.md#3-the-terminal-in-a-normalization)
  each such erasure reaches a reduct of Bˡ[z Q] after restoring
  D D for z, with l ≤ 3. Here one needs the **open** join in that
  proof, before restoring D D. Complete the open reduct to nested
  waves by cofinality, keeping z Q inert. Restore D D and open the
  remaining 3−l layers. One sufficiently large q works for the
  finite set. For K < 3 one may still compute these auxiliary data.
* Having qᵢ, choose qᵢ₊₁ > qᵢ so every member of L_b(A_{qᵢ}[z])
  reaches A_{qᵢ₊₁}[z] openly. Each is a reduct of the open field.
  Use dovetailing over depths and finite reduction witnesses here
  and above. Fix the search order using the sets alone.

It follows that **every member of L_b(Tᵢ) reaches Tᵢ₊₃** when in
range. At zero use the first choice and advance the exteriors.
For the induction, replace the distinguished inner term by a fresh
z when reading an internal normalization of the outer field. This
works even with boxes on the wrapper. Its head a is permanent, so
no enclosing redex can inspect that operand. Copies of the whole
wrapper can be carried separately. Deleting steps inside the marked
operands leaves at most b internal rounds to a normal open exterior.
In each surviving operand, restriction gives at most b rounds to
an internal normal form of the decorated inner term. It is closed
and no outside substitution changes its interior. Erase and use
the second choice on the open exterior. Replay with the actual
operands, copying or discarding them as prescribed. The single
remaining z position selects one surviving operand. Advance it
by induction from level i−1 to i+2, and the exterior from qᵢ₊₁
to qᵢ₊₃. This proves the assertion without choosing a common
normal form for unrelated payloads.

## Closing the budget and cancelling

Increasing b can enlarge a field and expose more addresses. For
each b compute the above finite sequence afresh. Determine the
normalization costs of M(t) at every j < qₖ on both sides, using
the actual unnormalized successor expressions. Each reaches the
specified normal guarded code by totality. Use a fixed procedure,
for example iterated full development. Stop if all costs are ≤ b,
otherwise increase b by at least one. For K = 0 no test is needed.

This stops. For each fixed finite term L_b stabilizes by finiteness
of its decorations and confluence. Thus q₁ stabilizes, then q₂,
and so on through qₖ by the deterministic choices. The eventual
finite set of addresses has a finite maximum cost. No decision
about which decorations normalize was used. This is a termination
argument, not a practical estimate of runtime.

For k < m, B[U] →* Tₖ iff k ≥ 1 and U →* Tₖ₋₁. Indeed if the
original U is sent anywhere else, replay its exterior reading
from B[S] and let S supply that slot. All slots except the target
old one are reducts of S. This contradicts minimality. Otherwise
restrict to U. At zero the field binder rules out P.

At a first hit S →* Tₘ, factor through B[S]. The old target cannot
receive S, since S would reach Tₘ₋₁. A print born at j < qₘ thus
supplies Tₘ₋₁. Strip its ten literal layers by cancellation. Now

    M(t) I →* Tₘ₋₁₁.

Normalize just M(t). The bounded test gives A_Y I →* Tₘ₋₈ with
Y = Bᴺ[x] and A_Y the normal guarded code. Its two decoding rounds
give Y →* Tₘ₋₆ by the parallel triangle and the two advances of
the targets. Cancel N more layers. Hence N+v(x) ≤ m−6. This
excludes every default and gives j ≤ m−16 since N ≥ j+10.

Conversely, if r = v(x) and l = r+N+11 ≤ K, the corresponding raw
can supply Tₗ₋₁ by decoding first and growing the exteriors. Since
j < qₗ we can align it there by one exchange in B[S] as in the
[adjacent calculation](route-c-adjacent.md#removing-the-opposite-tests-for-the-merger-question).
Thus m ≤ l. If l > K the lower bound in (1) is automatic for
finite m. Finally any fixed join with p parallel rounds on P gives
v(S) ≤ p for **every** K ≥ p by cofinal development. This proves (2).

## A restriction on the winning submission

For the same targets count a parallel step as one and erasing an
internally normalized boxing as three if it normalizes within b
rounds. Let x = xⱼ win (1), with padding N. For any path out of x
of total cost c ≤ N+5 ending at Z, the above projection gives
Z →* T_{v(x)+c} strictly below m. If Bˡ[y] →* Z as well, repeated
cancellation forces

    v(y) ≤ v(x) + c − l.

So y cannot be S, and y = x requires c ≥ l. If y is another
submitted input of padding M then M ≥ N + l − c − 5 by (1).
These comparisons use the literal starting spellings. They give
no right to replace a β equality by a zero-cost path.

The unresolved question is whether the negative certificate at a
successful front forbids the *submitted input itself* from reaching
these exact Tᵣ. A proof based on its other arm still has to account
for arbitrary work on the repeated returns. The small controls test
the bounded projection, waiting D D and a finite budget model. They
do not implement the full schedule or certify separation.
