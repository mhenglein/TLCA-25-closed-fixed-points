# One graph hit suffices, and no operator can pass at every point

[Route C](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/151#issuecomment-7920742936) · [Problem](../research/problem.md) · [Controls](../experiments/route-c/closed_cuts.py)

The [Ω graph certificate](route-c-common-cuts.md#a-finite-certificate-of-failure)
cannot work at **every** fixed point of any closed F. But **one** such
certificate at any fixed point already forces a closed injection of all
closed β-classes into the actual fixed set. Drop all its maps Hᵥ, allow
different gates at every level, and require the diagonal law only on
closed inputs. There is also a test on a single orbit below.

This is an ordinary argument in finite pure λβ. The arbitrary finite
count question remains open. In particular a difference between two
solutions need not be visible by the observations used here.

## A uniform implication

A zero has no abstraction reduct. A closed W misses M if every reduct
of W can be continued to a term with **no** reduct of the closed M as
a subterm, even under binders. Let D₁ be the intersection of the images
of all powers of F, and D₂ the intersection of Fⁿ(D₁) over all n.
Periodic points and points on complete backward histories lie in D₂.

Use the one closed program S of [Delayed names §1](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2a0daa4e073276a6cf443b102d9da8e6663eb57b/notes/delayed-names.md#1-a-fixed-point-outside-all-classes-missing-a-payload).
Every S t is F-fixed. We use exactly these two cases of its cut theorem.
For X = S t, if H X = W misses M, then H(Fⁿ z) = W at a free z for some
n ≥ 1 and hence all larger n. If S has a collision on unequal arguments,
the same holds at **every** X in D₂. The latter case applies under finite
exhaustion. No assumption on injectivity of F is needed.

Take any nonempty finite vector X of points covered by the applicable case,
any closed operation H, and a possibly empty tuple w of closed zeros. Assume

    H(w,X) = W,         W misses M.                                       (1)

There is one N such that the following holds simultaneously. In coordinate
i take any arity rᵢ ≥ 1, any nᵢ ≥ N and any closed Kᵢ satisfying

    Kᵢ(t,…,t) = F^(nᵢ) t                 for every closed t.                    (2)

Use a fresh variable block Yᵢ of length rᵢ and variables p in place of w.
Then

    H(p,K₁(Y₁),…,Kₘ(Yₘ)) = H(p,X)                                      (3)

**openly**, including in p. No agreement of the Kᵢ at free arguments
is required. Each Kᵢ may in particular be a tree of depth nᵢ of different
closed diagonal presentations of F. A deeper tree with uneven depths
works by substitution at the cut.

**Proof.** Write Ω = (λx.x x)(λx.x x), Z = Ω M. Z is a zero and every
reduct contains a reduct of M. Go through the coordinates once. Holding
the other entries at their current closed values, apply the cut theorem
to replace Xᵢ by F raised to some positive exponent on Z, retaining W.
Once the exponent is chosen there, every larger exponent is allowed
*at that step*. To keep earlier choices independent of later ones, use
the following extra detail.

After the pass at the chosen exponents kᵢ, mark the Z at every one of
these positions. Join to W and continue until the endpoint misses every
reduct of M. In a reduction with marked closed zeros, an internal step
only updates a zero. All other steps replay on replacing the zeros by
separate variables. No mark can supply a binder, and substitution carries
each surviving copy intact, with bound names chosen fresh. No Z mark
survives. Thus H(w,(F^(kᵢ) zᵢ)ᵢ) = W openly with all zᵢ independent.
This permits simultaneous increases, so use N = max kᵢ.

Now insert Kᵢ(Z,…,Z) instead. Equation (2) at Z alone still gives W.
On a new path to a clean endpoint mark the supplied w and all the
supplied Z independently. Every Z mark disappears, so replay gives
a result depending only on p. In particular it is independent of every
leaf **before** p is filled. For each i choose any tᵢ with F^(nᵢ) tᵢ = Xᵢ,
possible since Xᵢ lies in D₁. Filling its leaves with tᵢ identifies
that result with H(p,X) by (2). This proves (3). We used (2) only
at Z and at a single restoring input for each coordinate. With only
the Z test we still obtain independence of the leaves.

## A graph test at one point

For one X and a possibly infinite graph of closed values dᵥ, give
each vertex v finitely many children
u₁,…,uᵣ and a closed gate Lᵥ. Require

    Lᵥ(dᵤ₁,…,dᵤᵣ) = dᵥ,             Lᵥ(t,…,t) = F t on closed t.

Unroll from any vertex to depth N. Its diagonal gives Fᴺ by induction.
The indicated leaf values recover dᵥ. Thus (1) implies

    H(p,dᵥ) = H(p,X) openly.                                             (4)

Thus if X is in D₂ and (1) holds, a failure of (4) at even one closed
parameter proves S injective. For X = S t a violation is impossible without any count
hypothesis. This gives both assertions about the old graph by taking
w empty, W = Ω and M = I, the identity. The graph there requires the
root to give Ω I, which differs by the shape of the only reduct.
The earlier escape criterion remains valid. Its all-centres hypothesis
cannot be witnessed solely by those Ω certificates.

For X fixed the gate law need only hold at X and each Fʲ Z, j ≥ 0.
More generally give each vertex a closed unary Eᵥ, E at the root the
identity, and require

    Lᵥ(Eᵤ₁ t,…,Eᵤᵣ t) = Eᵥ(F t)

at those same arguments. If each dᵥ = Eᵥ bᵥ for some closed bᵥ,
put the E operations at the leaves and apply the two tests again.
This version needs (1) only at the root. The orbit test matters.
Agreement at X alone would allow the identity gate for constant F.

## Why a single infinite unfolding can be misleading

Here is a limit preserving **any** original periodic action. Take a
closed C with fixed a. Write pairs ⟨x,y⟩ = λp.p x y with projections
π₁,π₂. Take an [A123 list](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2a0daa4e073276a6cf443b102d9da8e6663eb57b/notes/finite-without-return.md#2-normal-generators)
J linking ⟨z,⟨t,t⟩⟩ to Ω for all closed z,t, with no other links.
Use c = J(Ω) and

    B(z,x,y) = J(⟨z,⟨x,y⟩⟩),
    F u = ⟨C(π₁ u), c⟩,
    K_z(u,v) = ⟨C(π₁ u), B(z,π₂ u,π₂ v)⟩.

The kernel gives B(z,x,y) = c exactly at x = y, with all three inputs
recoverable by equality off that diagonal. Pairs cannot equal Ω.
K_z is a closed diagonal presentation. The periodic classes of F are
exactly ⟨b,c⟩ for C-periodic b, with the same periods.

**Every finite graph** over these K gates has just c in its second
coordinates. Indeed on a graph with m vertices use the m-ary diagonal
operation on Church vectors whose i-th output on v₁,…,vₘ is
B(zᵢ,πᵢ vₗ,πᵢ vᵣ), where l,r are the child vertices of i and πᵢ
now denotes vector projection. Its diagonal is the constant c vector
even on malformed inputs, since both projections use i.
Supply in slot j the vector constantly equal to coordinate j of the
unknown vector. All suppliers agree at the constant c vector. The
[constant diagonal theorem](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2a0daa4e073276a6cf443b102d9da8e6663eb57b/notes/switch-perturbation.md#3-simultaneous-tests)
therefore forces the constant c vector. First coordinates follow C
on the first-child graph and hence are periodic, by following an edge
until a repeat. Thus every value on a finite graph is F-periodic.

There is a closed injection z ↦ D(z) outside even
the first image of F admitting these trees to every depth. Its values
all map in one F step to the same fixed X = ⟨a,c⟩.

Choose computable closed texts tᵢ satisfying

    tᵢ = B(I,tᵢ₊₁,c),               tᵢ ≠ c.

Use the [syntax waiting construction](../research/approaches/A019.md#a-general-waiting-argument).
At stage i check by bounded proof search for t₀ = c, using the literal
text from the proposed program index. On a hit give tᵢ value Ω,
otherwise give it B(I,tᵢ₊₁,c). The recursion theorem on indices and
the closed evaluator make the texts available before any test.
At a first hit Ω differs from the abstraction c. The kernel propagates
inequality to t₀, a contradiction. So t₀ ≠ c and the equations imply
all later inequalities too.

Put D(z) = K_z(⟨a,t₀⟩,X). Use K_I with children ⟨a,tᵢ₊₁⟩, X at
⟨a,tᵢ⟩, and two copies of X at X. This gives one coherent infinite
unfolding. The kernel gives injectivity and exclusion as claimed.
Only the root gate uses z.

Taking C constant a gives exactly one fixed class. With H(p,u) =
p Ω (π₂ u), a first selector in place of w gives Ω at X but a second
selector for p distinguishes D(z) from X. Thus a binder in place of
the zero can invalidate (3). With H(u) = π₂ u the same example shows
that one cannot remove the missing-term condition either. Indeed (3) itself
forces c to miss no closed term in this example.

Run `python3 -B experiments/route-c/closed_cuts.py`. Both reducers check
492 moves in a marked example with copying, binders and internal steps
of a zero. The finite tree model checks 91,530 graph assignments and
first hits at depths 1–32. It does not model cyclic β-terms or prove
the list and cut theorems. What remains is to force a violation when
all distinguishing observations necessarily retain every closed term.
