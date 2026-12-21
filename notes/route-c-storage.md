# Why the stored doubling comparisons stop

21 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/151#issuecomment-7910907119) · [Controls](../experiments/route-c/storage.py) · [Problem](../research/problem.md)

In [Doubling](route-c-doubling.md) each use of the specified exit from a
stored Qⱼ at i to the approval at j forces **Nᵢ > Nⱼ + 10**. This uses
only the basic [Meeting prefix](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/a883ce2e3c9d62b5660013cb355b2050eb214359/notes/meeting-prefix.md#2-finite-data-and-repeated-choices)
padding. Hence those transfers in succession always stop, even on a
merger, independently of address order, the counters and the choice of
labelled squares. There is also a test for other proofs below. This
eliminates this proposed infinite run. It gives no separation for
arbitrary transfers.

## Charging a route already exposed

Use the notation of Doubling. In X(y) = R R y Ω three heads give
C(y,X(B²[y])). Write o for the recursive choice, e for the other.
Fix a finite route to a literal occurrence X(z) already available by
opening a prefix. At that occurrence take n ≥ 1 consecutive o choices.
Use distinct singleton site labels at the source. Suppose the prefix
openings leave both copies of R labelled by singleton site words. Consider
**any** path from the source already exhibiting the prefix and those
n choices as nested fields on that route. We allow exterior blocks
still in progress around previously exposed wrappers. Some contracted
binder on it has bracket nesting depth at least n−1. In fact its
word size is at least 3·2^(n−1)−2.

To see this, open the prefix and just n−1 recursive choices in head
order. Use the [ordered histories](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/a883ce2e3c9d62b5660013cb355b2050eb214359/notes/splitting-heads.md#getting-an-old-operand-edge).
At each R R step the two new halves come from substituting the
operand at r r. Each receives one variable letter, an argument
bracket containing the operator word, then the operand word.
The two remaining heads substitute the register and Ω elsewhere.
Thus both halves start with size 1 and depth 0, and a step sends
size w to 2w+2 and depth h to h+1.

Project the proposed path across these openings by residual squares,
tracking additive weights in parallel. In the common reduct the last
field binder from the proposed path persists in its wrapper. Finish
the exterior levels only, leaving carried payloads untouched. By
[route agreement](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/a883ce2e3c9d62b5660013cb355b2050eb214359/notes/meeting-prefix.md#2-finite-data-and-repeated-choices)
it is at the selected occurrence after the n−1 choices. From the
shorter opening this payload was still R R applied to two arguments.
Reaching a binder must contract that R R. Steps inside either half
cannot remove its outer binder or change that binder's root word.
Finishing the exterior cannot perform this contraction. Thus it is a
residual of a step of the proposed path, with the same binder word.
This reasoning allows early work inside the halves or under binders.

## Applying the charge to the first square

Write a for the submitted input arm, b for the old restriction from
x to U and p₀ for the first path out of U in the negative trial.
Here x = X(T), T = X(S). If a already exhibits e o^ℓ, so does b
followed by p₀. Indeed the latter is the other side of a labelled
completion of a. Exposed wrappers and field binders persist.
Here we use [Key feedback §4, items 1–3](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/a883ce2e3c9d62b5660013cb355b2050eb214359/notes/key-feedback.md#4-routes-under-a-directed-bound)
as in Meeting prefix. At each finished level a front passes its old
wrapper once to the new child, a back leaves it in place, and the
intervening head steps pass the wrapper or enclosing tail once.
The free receiver cannot fire. Thus the original head survives once,
even at a partial stop. Complete partial exterior blocks without
entering the carried payload. For any two completions join again
with additive weights. Projecting the chosen free head back to
the earlier field gives its unique source by noncrossing. A new
print there cannot be this old head. Restrict to that payload and
repeat through the prefix. In particular at the endpoint of b;p₀
the chain carried from a has the prescribed route, with the last
binder already present. No cost for finishing a partial exterior
is charged to p₀. In the projection above such steps act outside
that binder and cannot supply its required contraction.

For Qⱼ put ℓ = Nⱼ + 10 ≥ 20. The second transport explicitly opens T
ℓ times on that choice in a. In the first transport, b works on T
inside the argument of X. Take the two prescribed openings of T,
join side slots separately and make the bottom change only inside
the register of X(B⁴[S]), as in [the construction](route-c-doubling.md#two-transports).
Thus U = X(w) where w has those two fields on its old route and
ends there in X(z) for some z. The selected prefix at U takes e
and those two choices. The remaining ℓ−2 choices at X(z) must be
exposed by p₀. Opening X(w) only prefixes the root of w on this
copy, leaving the bottom R halves untouched. The charge, starting
fresh on U, gives

    K ≥ 3·2^(ℓ−3)−2.

For any U = X(w), three heads can always be taken again in the
recursive child. Its path in C has four right application edges.
Thus the maximum right depth M allowed in 2K individual steps is
at least 4⌊2K/3⌋. Consequently Nᵢ ≥ M+10 > ℓ. In particular no
ordering of these comparisons at their target addresses can realize
the free reuse of Qⱼ.

## Allowing an arbitrary earlier reduction of the register

Use [the return rule](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/a883ce2e3c9d62b5660013cb355b2050eb214359/notes/return-across-prints.md#1-the-program-and-its-routes)
with its extra Nᵢ ≥ 2B₀, where B₀ bounds the parallel rounds of b.
For any submission at x with U = X(w) and a exhibiting e o^ℓ the
same strict inequality holds. There is no restriction on how many
openings b made or where in the register it worked.

Apply the charge from x to b followed by p₀. The e opening leaves
the R halves of T untouched. A parallel round adds at most one to
maximum bracket depth. In an inside-first development each old
contracted binder retains its original root word until contracted,
and concatenation takes the maximum of depths. Thus all words at U
and contracted on b have depth ≤ B₀. Restoring those words in place
of the fresh site numbers on p₀ adds at most B₀ to depth. A word of
size ≤ K has depth at most (K−1)/2 since each bracket introduces
at least one extra site letter besides its contents. Hence

    ℓ−1 ≤ B₀ + (K−1)/2.

If 2B₀ > ℓ we are done. Otherwise K ≥ ℓ−1 and again
Nᵢ ≥ 10 + 4⌊2K/3⌋ > ℓ. This test needs actual exposure on a.
A join on the same input can leave the destination decoder pending,
or create the long chain only after many repeated choices. Neither
is covered. In particular a finite doubling run can still be followed
by unrelated transfers. The next question is whether unbounded
repetitions can open the required chain while keeping the first
square short at every visit.

Run `python3.12 -B experiments/route-c/storage.py`. With dummy prints
the check compares full histories when the recursive calls fire under
the remaining binders first or in ordinary order. It also checks
the numerical bounds over finite ranges. The projection argument
is informal.
