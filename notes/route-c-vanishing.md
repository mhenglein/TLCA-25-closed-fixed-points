# Which changes of representation can reach distinct fixed answers?

[Route C](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/151#issuecomment-7913068302) · [Problem](../research/problem.md) · [Controls](../experiments/route-c/vanishing.py)

**Ordinary proof in λβ.** Fix any computably enumerable equivalence E
on closed terms containing β, with p and q in different classes. For
example take the [two-class periodic construction](route-c-theory.md#saturating-the-theory-and-testing-a-transfer)
with p = P and q = S. Its extra equations are used only to specify E.

There is one computable sequence of closed maps Rᵢ with the following
properties. Call a row live if its exact kernel is E. All other rows
are constant on closed inputs. Live rows have upper density one.

* For **each** closed H of finite fixed count, from some index on,
  **every** closed program applied to Rᵢ p and Rᵢ q gives the same
  settled H-answer whenever both settle. The program can vary
  arbitrarily with i. This includes any injective recoding of the
  inputs. Finitely many rows can be used together, with arbitrary
  arguments and any finite congruence proof as specified below.
* This conclusion holds whenever equality on certified H-fixed terms
  does not compute the halting problem. With finite disjunctions of
  solution equalities and one fixed injective recoding of the output,
  the oracle condition is exact.

Compare [history slots §§48–49](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/5abcca328b28f68687cad2d6ab10d761e0af3e33/notes/universal-dec20.md#492-an-oracle-test-at-the-original-operator).
Here the rows are independent of H. We prescribe the whole input
kernel and compare two arbitrary actual answers. No history lift or
specified H-solutions are required.

## Rows and the full support of a proof

Number machines from 0. Record halts on empty input at positive stages
s, processing ties in index order. At the halt of i put

    a = 1 + max({i} ∪ {stages already recorded for j < i}),
    b = (i+1)a.

Declare all rows in (b,s] dead, permanently. Let aᵢ,bᵢ use **all**
halts of j < i, whether or not i halts. Every row of [aᵢ,bᵢ] survives.
Earlier indices kill only below aᵢ. A kill at stage ≥ aᵢ by any j ≥ i
uses an upper cutoff for its protected prefix at least bᵢ. Thus the
live proportion through bᵢ tends to one.

Any oracle giving, for each n, a finite bound f(n) ≥ n with some live
row in [n,f(n)] computes halting. In order of i, use the earlier
decisions and their halt stages to compute bᵢ. Simulate i through
f(bᵢ+1). A later halt would kill the entire guaranteed interval.
In particular no computable bound works. The lower density is zero,
since a positive eventual lower bound would give such intervals
[n,kn] for some fixed k and all large n, with finite exceptions
handled by constants. Counting many live rows cannot select them.

Use [C021](../research/claims/C021.md) to encode links on Church pairs
⟨i,x⟩ with i a numeral. Print all links within row i from E, and all
within-row links on death. One can enumerate a total sequence by
bounded stages with reflexive padding. Use even addresses for first
ends, odd for partners, mapping even to the next odd and odd to itself.
Pair projections separate row indices and recover β equality of
arguments. Thus the classifier applied to ⟨i,x⟩ gives Rᵢ x with the
stated exact kernel. No membership decision for E is used.

Let Γₙ be the congruence on closed terms generated over β by

    Rᵢ x = Rᵢ y    for every i ≥ n and all closed x,y.

Use all closed contexts. This descending family has uniformly
enumerable finite proofs, and every Γₙ exceeds β by a live row.
Any proof of an equation false in β must **use a live row**.
Otherwise all its steps hold in β. In particular the intersection
is β. A fixed false equation present at every n would let us
compute f(n) by finding a proof and reading the greatest row used.
A single chosen line of that proof need not use a live row.

Let A be β equality on pairs of closed terms carrying finite proofs
of H-fixedness. Treat malformed queries as false by syntax checking.
If Γₙ equates two β-distinct such terms for unbounded n, then A
computes halting. Given n, search finite proofs in Γₙ with certified
endpoints, asking A for inequality. Descent ensures success. The
maximum support again supplies f(n). Conversely halting decides A
by proof search. Finite count makes A computable by hardwiring an
exhaustive list without duplicates and searching for matches.

Settlement of u means Hʳ u is β-fixed for some finite r ≥ 0. Given
two Γₙ-equal terms that settle, use the larger settling time on both.
The resulting fixed terms still agree in Γₙ. This proves the first
claim even if the original terms were related by many changes.
A positive period alone does not give settlement.

## An exact test with finite alternatives

Fix a code B(L,d), for a nonempty finite list L of closed term pairs
and d ∈ {0,1}. Use a numeral coding the syntax of L. Require

    B(L,0) =β B(L,1)   iff   at least one pair in L agrees in β.

One closed B works for all lists. Use C021 again, linking the two
tags of a list when proof search finds an equal pair. Distinct list
codes have disjoint tags. B does not decide the predicate.

**Equivalence.** A computes halting iff there is one closed U injective
on **all** closed β-classes such that for arbitrarily large n there
is a list L of certified H-fixed pairs, each pair distinct in β, with

    U(B(L,0)) = U(B(L,1))    in Γₙ.                            (1)

Certificates accompany L and need not be encoded in it. From (1),
search with A as before, checking each pair. The two sides differ
in β by injectivity. U is fixed in the search. No search for proofs
of injectivity is needed.

Conversely, using A, decide liveness of row i by the assumed halting
reduction. Choose one such oracle program. Enumerate its finite
answer transcripts returning live, on all i. Resolve malformed
queries directly. Require finite β proofs for every positive answer.
Collect all negative valid queries, stripping certificates but retaining
their terms. To ensure a nonempty L, append one fixed distinct certified
pair to every list. Such a pair exists since A is noncomputable. For a
live row the actual computation gives a list with all pairs distinct.
For a dead row at least one negative answer in every printed transcript
must be wrong, so its two B labels coincide in β.

Use a final C021 classifier C with separate tags base and via. Set
U(z) = C⟨base,z⟩. For each printed transcript with fresh serial t,
input i and resulting L, print the two links, d = 0,1,

    ⟨base,B(L,d)⟩  ~  ⟨via,⟨t,Rᵢ p_d⟩⟩,    p₀ = p, p₁ = q.

An excursion from base through via back to base uses the same t.
Changing side requires a dead row by the exact row kernel. In that
case the two base payloads already agree in β. Hence every path
between base inputs preserves their β-class and U is injective.
On a live row the actual transcript now gives (1) at n = i by the
single program z ↦ C⟨via,⟨t,z⟩⟩ on Rᵢ p and Rᵢ q. This proves the
converse even with this restriction on the proof.

## A single output pair at every index

For comparison with the [two settled outputs test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/152#issuecomment-7912642470),
change the death set to the ordinary halting set K. The earlier bound
on intervals is no longer claimed. Write Sᵢ for these new rows.

There is a total computable g with i ∈ K iff g(i) ∈ A (a many-one
reduction) exactly when there are fixed closed U,W with U injective
on closed β-classes such that

    W i (Sᵢ p_d) =β U(Xᵢᵈ)    for d = 0,1,

for some genuine H-fixed Xᵢᵈ at every i, with distinct answers whenever
i is live. No algorithm supplying the Xᵢᵈ or decoding U is assumed.

Indeed search for certificates of those two matches. On death the
inputs agree, so injectivity forces equality. On survival injectivity
also ensures that any matches found give the promised classes. Thus
one A query decides K. Conversely choose certified pairs from the
reduction, replacing malformed queries by a fixed unequal certified
pair. Use the same base and via construction with Xᵢᵈ in place of
B(L,d), Sᵢ in place of Rᵢ and t = i. Dead rows have equal answers by
the reduction, so U remains injective. Take W i z = C⟨via,⟨i,z⟩⟩.
This works for any computable family of source pairs with equality
set K. More generally the same construction takes **any** c.e. death
set to single certified pairs when A is many-one complete.

## Limit

The labels in (1) and their images under U need not settle.
The exact test allows a finite disjunction because a computation can
make several negative queries. Dropping all but one can lose the error
that protects injectivity. This leaves open how to obtain witnesses
from two arbitrary fixed points, or to transfer a particular isolated
presentation. This does not settle [TLCA 25](../research/problem.md).

Run `python3.12 -B experiments/route-c/vanishing.py`. Finite controls
test late halts, joint supports, shared bridge tags and the loss of a
negative query. They do not check the infinite construction in Lean.
