# Route C · Charging the two recursive uses separately

[Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/151#issuecomment-7886196958) · [Problem](../research/problem.md) · [Decoder cycles](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/175).

**Result.** In a displayed return one can demand the entire growth
factor from either recursive use alone, if their origins remain
distinct across the supplied comparisons. The right use alone must
pay at least half the number of choices in nested substitutions.
Even without distinct origins, **every prescribed finite order**
of the two uses occurs in the ancestry of a sufficiently late tag.
There is no assertion of distinct supplying events across orders.

These are ordinary arguments on the tagged single list, using the
[actual paths and route conventions](route-c-rigidity.md#path-conventions).
They refine the [polynomial test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/175#issuecomment-7886142835)
and [ancestry test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/175#issuecomment-7886196617).
No change of printer or admission rule is required.

## The order test on any forward arm

Number syntax sites at the start. Keep the ordered histories with
A brackets. Prefix the application word to the result. At a variable
use prefix its word followed by A[the consumed binder word] to
the inserted root. A bracket and its immediately preceding variable
letter stay adjacent. Also the last bare letter in its contents is
the origin of the consumed binder. These rules commute with residual
squares by substitution. In particular a prefix at a redex root
passes to the result, and the prefixes at a variable and at an
inserted operand concatenate in that order. Keep the additive
labels for route transport separately.

Take a display of depth d to the literal P. In its right D let p
be the outer binder origin and w,u,v the variable origins of the
tag use and left and right uses in r r. Origin means the last bare
letter. These four are also read at every sufficiently late rigid tag.
For the canonical opening at generation n ≥ 1 the tag word and the
next two binder words have the forms

    tag_n = H_n W A[B_n] R_n
    B_(n+1) = U A[B_n] R_n
    R_(n+1) = V A[B_n] R_n.

Here W,U,V end at w,u,v. Both halves now carry the same interiors.
B_n ends at p. Use the [tag comparison](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/175#issuecomment-7886196617)
on any actual reduction exposing the same route through field d+n
(fields numbered from zero). Its tag word agrees before any further
completion since the literal tag persists at the rigid position.

Prescribe any word in U,V of cost at most n−1, charging one for U
and two for V. Starting at the actual tag take the displayed W
bracket. In B_j a U instruction enters B_(j−1) at the shown bracket.
A V instruction goes to the suffix R_(j−1) **of the same word**,
then enters B_(j−2) at its V bracket. Thus the selected brackets
nest strictly, each with binder origin p. Tracing each one back to
its supplying step gives an actual chain of earlier contractions,
in the prescribed order going backwards. It ends in the tag use
going forwards. This works anew at every cut of an infinite
displayed itinerary. The recipes select positions in a word, even
if u and v have the same origin. In that case the positions alone
do not distinguish source variables.

## A test before searching for a display

Take a cycle of specified sections

    X_i →* C_i[Z_i]       and       X_(i+1) →* Z_i

with ℓ_i choices in C_i and indices modulo the cycle length.
Use a separate copy of the syntax for each phase. At every Z_i
identify the two origins of each variable site across its two
arms. Take equivalence closure on the phase sites. Assign each
component one nonnegative price. This is finite. On a displayed
cycle u at successive phases belongs to one component, and likewise
v. Indeed compare an arbitrarily late common tag inside the selected
payload. Each of the two variable sites there has a single origin
back in Z_i. That site's two ancestors were identified. Try all
possible component pairs if unknown.

Use independent initial node weights. A substitution at a variable
of price c adds its weight plus c times the binder weight to the
inserted root. A contraction adds the application weight alone to
the result. Equivalently, evaluate each bracket with multiplier c
read from its preceding variable letter. Substituting histories
for initial letters leaves that pair intact with the inherited
colour. This explains why composition works and why prices at Z_i
must agree across the two arms. Let A_i and B_i be the resulting
matrices into the actual payload, on the first and second arms.

Fix t>0 and λ=1+t. Give u and v prices x,y respectively satisfying

    0 ≤ x ≤ λ,               y = t(λ−x).

If their components coincide take x=y=t. All other components
may be priced independently. For a displayed cycle there must be
nonzero nonnegative rows h_i at Z_i such that

    h_i A_i = λ^ℓ_i h_(i−1) B_(i−1).                                  (1)

For the proof, after the first canonical opening write b,r for the
two binder weights, U,V now for the two interior variable weights.
They transform by

    b′ = U + x b + r,           r′ = V + y b + r.
    K = t(t b + r) + t U + V,               K′ = λ K.

The second equation uses t x + y = t λ. For a display of depth d
take Φ = K / λ^(d+1). This row is nonzero because V retains a bare
letter. It is intrinsic to the displayed route with these prices.
Indeed the same-route comparison of words in the polynomial test
identifies B_n and R_n at sufficiently late common indices. The
tallest top-level bracket in the tag then encloses B_n, since the
traversal prefixes have bounded bracket height and the suffix has
only earlier brackets and fixed interior contributions. This is a
comparison of words before evaluation, including at zero prices.
The interiors agree as well. Divide the common K by λ to the
common field index to get the same Φ.

Set h_i to Φ for the tail at Z_i. Prepending its two arms computes
Φ at X_i as λ^(−ℓ_i) h_i A_i and at X_(i+1) as h_i B_i. This proves
(1) and retains a single choice of scale throughout. In particular
for arbitrary positive node weights w_i one needs

    ∏_i max_j (A_i w_i)_j / (B_i w_(i+1))_j  ≥  λ^(∑ ℓ_i),

where each maximum is over the ratios at one payload.

**Two independent budgets.** For distinct components set all prices
except u to zero and x=λ. Then try all zero except v with y=tλ.
In either test count the greatest nesting of charged brackets in
each site history, dropping uncharged brackets with their contents.
Write a_ij and b_ij for these counts on the two sides, including
zero for a bare letter. With unit starting weights the degrees in
t are precisely the counts in the first test and twice the counts
in the second. Taking growth at infinity in the product gives

    ∑ max_j (a_ij − b_ij) ≥ ∑ ℓ_i       for u alone,
    ∑ max_j (a_ij − b_ij) ≥ (∑ ℓ_i)/2   for v alone.

Both tests must pass for the **same** proposed component pair.
The subtraction uses the very same payload site, even across a
decoder. Counting contractions on the forward arm alone loses it.

## Control and limits

On the actual old opening S = A A I →² B[S] versus the identity,
A = λl z.B[l l z]. With uniform price t the two l uses give exactly
the same recurrence as above at x=y=t after the first opening.
The row K evaluated after one opening solves the uniform equation
for length one. But the late tags are literal copies of D in the
right A. Their right variable class contains just the corresponding
tag sites in the two halves. Neither is substituted. Price only
that class at six, with t=2. Every unit-weight output site in the
returned S has weight at most two. Its two halves and I receive
only a variable prefix at their roots. The other arm has unit
weights, so the ratio is at most two, less than three. Thus the
split test rejects a genuine section passing the uniform equation.
This old route was also excluded by the ancestry test. It is **not**
an example of a cycle passing through an authorized decoder.

[Tests](../experiments/route-c/ports.py) compare named and indexed
β steps on small fields, check copying, erasure and substitution
orders, and use a smaller normal Q with the actual D. They check
18 price choices, a changed-price negative control, the old seed
with one wrapper in place of the list, and bracket orders through
11 levels. They do not run the installed program. The missing step
is to rule out cycles that can pay both budgets or whose two
components coincide, and to control nonperiodic escape. Neither
the product nor its cancellation applies unchanged to an open run.
