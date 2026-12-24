# A recurrence on the route that reaches P

21 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/151#issuecomment-7898282150) · [Controls](../experiments/route-c/recurrence.py) · [Problem](../research/problem.md).

**Result.** In the original one-list construction with serial
preparation, a finite test can bound the saving over **any number**
of indicated returns on a displayed route. It uses the future shifts
of that same route. A computable choice of guard excludes every
passing row from the height minimum, without refusing any trial.
A merger then needs a nonnegative vector in a specified subspace
coming from ambiguity or an irreducible polynomial of degree ≥ 2.
We do not exclude those possibilities. Ordinary proof in pure λβ.

## The two matrices

Use [Route discrepancy §§1,4](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/3568b1b2ef3130e7e1dece6cf5a8d8d7de7e6072/notes/route-discrepancy.md#4-a-signed-test-at-actual-positions),
including its notation for

    a : x →* E[U] ←* B[x] : c,       b : x →* U.

The right restriction b is at the indicated old wrapper. The
other wrappers have given paths from raw prints. The protected
call is P = D D Q. A displayed route reaches P after finitely many
choices and continues by its old choices. L inserts the indicated
choice by going along b, placing that route at U, and going back
along a. L is defined on **all** displayed routes at x. Its inverse
is defined on those taking this choice. A negative trial excludes
the infinite indicated route.

Label each syntax node at a source by a separate basis vector.
Entries are polynomials in z. At a contraction with application
vector u and binder vector v add u+zv at the result root. At
each insertion add the replaced variable vector plus zv there.
This counts the original letters of [ordered histories](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/3568b1b2ef3130e7e1dece6cf5a8d8d7de7e6072/notes/ordered-origins.md#2-how-much-order-the-test-can-keep)
with coefficient of zʲ counting occurrences inside j brackets.
It therefore respects the residual squares. Reading in a common
completion with the usual additive labels gives the same vectors,
by the head exchange argument there. Starting all node heights
at zero, the maximum degree of a node's vector is exactly its
height under the maximum rule of Route discrepancy.

At successive fields on a displayed route read the first r of
r r inside the rigid tag D. The readings eventually agree since
the prescribed openings copy the interior from the same right
half. Call this eventual vector w and its maximum degree h(w).
It is nonzero. All entries have nonnegative integer coefficients.

Let A,B be the matrices whose columns are the vectors on U from
a,b respectively (B here is a matrix, distinct from the field B[x]).
Take any displayed route r₀, put rⱼ = Lʲr₀, and let wⱼ be its
reading on x. For the reading vⱼ on U after transport along b,

    wⱼ = B vⱼ,                     wⱼ₊₁ = A vⱼ.                        (1)

Indeed one evaluates the very same eventual word on U with the two
sets of inherited labels. This uses linear substitution of the
initial vectors, including inside brackets. No unchosen sibling
is charged. Write a₀,b₀ for the largest entry degrees of A,B.
Every column has at least one letter, so

    −b₀ ≤ h(wⱼ₊₁) − h(wⱼ) ≤ a₀.                                     (2)

## A finite test

Here are linear algebra instructions. They refine the [visit vector
test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/3568b1b2ef3130e7e1dece6cf5a8d8d7de7e6072/notes/diagonal-choices.md) by retaining bracket depths and
working on the part of a relation that can persist in both directions.
Let K = ℚ(z), ordered by eventual sign at positive infinity, and let
n be the number of nodes of x. Work over K. Start with V₀ = Kⁿ and

    T = { (Bv,Av) : v arbitrary },
    Vᵢ₊₁ = dom(T ∩ Vᵢ²) ∩ ran(T ∩ Vᵢ²).

This decreasing sequence stabilizes by n. Put V = Vₙ, R = T ∩ V².
Every wⱼ with j ≥ n lies in V by (1) and induction using both
neighbors. Here the infinite forward continuation matters.

Starting at zero take the subspace N of states reachable by
finitely many R steps. Iterate image from {0} to stabilization.
R gives an automorphism M on V/N. Indeed two outputs with inputs
differing by N differ by a successor of N, thus by N. The resulting
map is defined everywhere and onto by stabilization of V, hence
invertible. Write π for this quotient map.

Factor the characteristic polynomial of M in K[X]. For a monic
irreducible factor f = ∑ fᵢ Xⁱ keep it in the following exceptional
set exactly when

    all fᵢ are polynomials in z,        deg f₀ < maxᵢ deg fᵢ.          (3)

Use degree −∞ at zero. Constant terms f₀ are nonzero by invertibility.
No linear factor qualifies. Let J be the sum of the primary spaces
ker f(M)ⁿ for (3), and put D₀ = π⁻¹(J) inside V.

Choose any computable finite horizon m on the submitted data.
Let Cₘ consist of starting vectors of m successive transitions
in R with all states and all intermediate v nonnegative over K.
It is a polyhedral cone by elimination. C₀ is just the nonnegative
part of V. All actual readings from time n belong to Cₘ.

**Pass if D₀ ∩ Cₘ = {0}.** Equivalently find a row p annihilating
D₀ with p w ≥ ∑ wᵢ on Cₘ. Indeed, normalize the finitely many
nonzero generators of Cₘ to coordinate sum one. If a nonnegative
combination with coefficients summing to one lies in D₀, separation
fails. Otherwise linear inequality elimination on the quotient by
D₀ gives such a row. This uses only ordered field operations.
Factorization is effective by clearing denominators. Put
Δ = max(0,max deg pᵢ), using numerator degree minus denominator
degree. If Cₘ is zero, no displayed orbit exists and take Δ = 0.

For every passing row and every k ≥ 0,

    h(w₀) ≤ h(wₖ) + n(a₀+b₀) + Δ.                                    (4)

**Proof.** From time n the quotient readings are Mʲπwₙ. On their
K-span the characteristic polynomial has coefficients in ℚ[z].
To see this, choose coordinates for π, extending linearly from V.
All these iterates have a common denominator since every w is
polynomial. Their ℚ[z]-span lies in a fixed scaled free module
of finite rank. It is therefore free of finite rank over the
principal ideal domain ℚ[z]. It is invariant under M. A basis
gives a polynomial matrix and is a K-basis of the orbit span.
By Gauss's lemma every monic irreducible factor there has polynomial
coefficients. This is why a denominator in an eigenvalue cannot
be used to produce arbitrary decrease on these infinite orbits.

Drop the exceptional primary spaces. On the remaining orbit span
every monic factor has constant coefficient of largest degree.
Products retain that property by the degree bound on each term
and exact multiplication at the constant coefficient. Since p
kills N and the exceptional part, the scalar sequence p wⱼ from
j = n satisfies this product recurrence by Cayley–Hamilton,
of order ≤ n. It cannot vanish by the inequality on Cₘ. Solve for the
earliest term. All coefficients now have degree ≤ 0. Hence for
k ≥ n the degree at n is at most the largest degree in the window
k through k+n−1, by backwards induction. The two bounds on the cone give

    h(wⱼ) ≤ deg(p wⱼ) ≤ Δ + h(wⱼ).

Apply (2) across the initial n steps and the final window.
For k < n just use (2). This proves (4).

## Consequence for the unrestricted program

Use the [serial installation](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/3568b1b2ef3130e7e1dece6cf5a8d8d7de7e6072/notes/carried-activations.md#3-a-variant-with-measurable-costs)
with all negative trials, the guarded default and the original
padding bounds. For the successful front let C be the largest
zero-start height on the paths from raw prints to other payloads
on c, or zero with none. Use positive guard lengths H everywhere.
On a pass take

    H > C + n(a₀+b₀) + Δ.

This is a total calculation on checked finite syntax before emission.
It changes no acceptance condition or fixedness comparison. In
particular the unrestricted coverage proof still gives at most two
closed fixed classes. There is no runtime efficiency claim.

Under a merger let τ be the minimum eventual height on all raw
prints and displayed routes. By [Route discrepancy (8)](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/3568b1b2ef3130e7e1dece6cf5a8d8d7de7e6072/notes/route-discrepancy.md#4-a-signed-test-at-actual-positions)
a minimizing print with least display depth gives a successful
input and route with height ≤ τ−H−3. The H serial erasures and
normal code put the H+3 floor at operator children. A fresh
departure before decoding would lower depth at no greater height,
and a fresh departure after decoding or a default would violate
minimality of height.

Undo its k indicated choices to the first disagreement, calling
the resulting route r₀. Thus the given reading is wₖ. Transport
r₀ along a. At a newly added wrapper its height is ≥ τ by the
raw source with zero labels. At an existing other wrapper the
reading at zero from that raw differs upwards by at most C,
by comparing labels at this same payload. Hence h(w₀) ≥ τ−C.
Now (4) contradicts the choice of H.

Thus a winning row needs a nonzero nonnegative path through D₀
for the whole chosen horizon. Indeed on the quotient J is invariant,
and no nonzero nonnegative v can have Av or Bv zero. This is a
necessary algebraic path, with no inference that the actual wⱼ
lie in D₀. If B has full column rank, N is zero. In
that case a split characteristic polynomial over K excludes
the row. We have not shown that actual matrices avoid (3) or
that the possible directions in D₀ are realized by routes.

## Stored data and a countertest

There is also a simple direct case of (1). Suppose U=x, b
performs any loop inside a closed register, and the indicated
call on a passes that register through unchanged, using the
original once there and nowhere else **inside that call**.
Other wrappers may use it too. Take this as a matrix condition:
B is identity off the register and block diagonal with register
block G. The register rows of A are identity there and zero
elsewhere. Every nonregister column of A thus contributes to
the nonregister rows. Contributions from controller sites at
the register root on a are allowed.

For the register components uⱼ of wⱼ we have uⱼ = G uⱼ₊₁.
Every column of G has an unbracketed letter, so coefficient
sums at z=1 cannot increase with j. They eventually stabilize.
On that tail every used column has just one letter of degree
zero. Thus the degrees stay bounded there and only finitely
many vectors occur. A repetition gives a cycle under G. For
every earlier time, iterate G backwards in time from that
cycle, staying on it. The register degree is therefore constant
throughout (allow −∞). Off the register the degree cannot
decrease by (1). So (4) holds with zero loss and H>C suffices.

For a literal trial use Ω = (λv.v v)(λv.v v). First approve

    Y(v) = T T v Ω,                 T = λl v h.B[l l v h]

at v = Ω by its direct opening. Take that address j. Write
Cⱼ[w,x] for the j+1 fronts down the old slot in the field
on x with w replacing the last print. That print reduces to
Bˡ[Y(Ω)] with l equal to ten plus its padding. Now take

    R = λr v h.Cⱼ[Bˡ[Y(v)],r r v h],          x = R R Ω Ω.

On a take just the three heads. On c take those fronts, decode
the indicated print and perform one Ω loop in the first Ω of
the old input. This leaves identical syntax. For both trials
the last Ω excludes the normal Q before the field binder at all
repeated cuts. The register step copies to the sibling, and
its unrestricted powers have unbounded height: each contraction
passes its binder height plus one to the new operator. This
does not imply growth on a contributing route.

Finally nonnegative polynomial trajectories alone do allow
arbitrarily large drops even without ambiguity. Put c=2+2z,

    B = ((c,0),(1,1)),              A = ((1,1),(0,c)),
    q₀=2, q₁=c, q₋ⱼ=qⱼ,             qⱼ₊₁=c qⱼ−qⱼ₋₁.

The coefficients are nonnegative by induction on the differences
qⱼ₊₁−qⱼ for j≥0, and the degree is |j|. With vⱼ=(qⱼ,qⱼ₊₂)
we have Bvⱼ=c(qⱼ,qⱼ₊₁) and Avⱼ=Bvⱼ₊₁. Start arbitrarily
far to the left. The characteristic polynomial X²−cX+1 is
irreducible since z(z+2) is not a square, and satisfies (3).
Even requiring the usual count of letters by depth is insufficient.
Adjoin an identity coordinate with value one to both systems.
For any ordered history the total polynomial is 1+(1+z)b(z),
where b counts brackets opened at each depth: a word with l
top brackets has l+1 top letters and l child words. The augmented
totals are 1+c qⱼ₊₁ for v and 1+c(qⱼ+qⱼ₊₁) for Bv, both of the
required form with no missing intermediate depth. This is a
matrix example only. The [script](../experiments/route-c/recurrence.py)
checks these identities on finite ranges, a passing reverse
bound and literal β histories with a two-slot stub. It does
not implement the general test or decide the spectrum.
