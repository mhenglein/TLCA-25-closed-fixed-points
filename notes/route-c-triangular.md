# A tagged collision survives every lift with a reset

[Route C](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/151#issuecomment-7922563239) · [Problem](../research/problem.md) · [Controls](../experiments/route-c/triangular.py)

**Any second field whatsoever is allowed** in

    G z = ⟨F(π z), U z⟩,      π z = z (λu v.u),     ⟨a,t⟩ = λp.p a t.

If two different normal tags of F give the same answer X, and G has
only one fixed class V projecting to X, then for some n and closed M

    M(z,V) = Gⁿ z = M(V,z)      openly in z.                           (1)

No condition on other fibres, no bound on the number of F solutions,
no specific list construction. More precisely we construct two G-fixed
terms above X. Either they are different or we obtain (1). Thus a lift
preserving this fibre cannot break the two axes at the selected collision.
This rules out a strategy proposed in [the previous reduction](route-c-projected-trace.md#one-choice-before-all-later-lifts)
for this whole family. It leaves the global problem open.

The [diagonal print construction](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/56ec95db37fbfd75c2ae6c6121c39bb7d86897b2/notes/universal-dec20.md#a-control-without-assuming-a-finite-counterexample)
can even preserve the exponent for its particular U. Here n can increase.
Everything below is an ordinary argument on finite terms in pure λβ.

## Reset condition

More generally take closed F,G,P and a closed binary program E with

    P(G z) = F(P z),    P(E(a,t)) = a,    E(P(G z),G z) = G z           (2)

at free inputs. For pairs take P = π and E(a,t) = ⟨a, t (λu v.v)⟩.
The last equation uses the pair produced by G. It need not hold on an
arbitrary t in place of G z. Conditions (2) compose. For two lifts in
succession use P₁ ∘ P₂ and E₂(E₁(a,P₂ t),t). The projection of an
output of the second lift is an output of the first by intertwining.
Thus the result includes arbitrary finite towers of dependent pairs.

For any F-fixed X use

    K(t,a) = G(E(a,t)).

Every T with T = K(T,X) projects to X by (2). Also T is a G output,
so E(X,T) = T and T is G-fixed. Conversely every G-fixed point over X
solves this equation. The main issue is cutting this recursion to get
Gⁿ z at a **free** z. Iterating K with X held constant would lose the
variation in the first field.

## Three redexes

Take any closed binary K for now. Take I = λx.x and let J be either I or λa b.a b. Choose
normal codes Q,C with Q J = F and C J = K. Obtain these by replacing
applications recursively by applications of a fresh guard to the two
translated children, then abstracting the guard. Use distinct closed
normal tags h. In the following abbreviations all displayed applications
are inlined and binders chosen fresh.

    W = λs q.q J s,                R = λt a q.q J t a,
    H = λp q r.q I,                L = λa b.b H (λz.a),
    left(m) = m h W Q,             right(m) = m h R C,
    take(m) = m I L,               [u₁,…,uᵣ] = λp f.f u₁ … uᵣ,
    D = λv.[left(v v)],           Bₕ = λv.[right(v v),take(v D)].

Write D with its tag understood and Bₕ as B in the calculations.
Both halves are normal. The following three marked applications each
have just the root redex.

    D D → [left(D D)]
    B D → [right(D D), take(D D)]
    B B → [right(B B), take(B D)]

Put Xₕ = left(D D) and Tₕ = right(B B). This Xₕ is the
[usual tagged seed](route-c-trace-width.md#the-bound) when J is I. Keep the
same choice of J throughout a comparison.
We have left([a]) = F a and right([t,a]) = K(t,a).
The essential calculation is

    L x (L a) = (L a) H (λz.x) = H H (λz.a) (λz.x) = a.

Thus take(B D) = L (right(D D)) (L Xₕ) = Xₕ, giving

    Xₕ = F Xₕ,             Tₕ = K(Tₕ,Xₕ).

The B D step creates ordinary base seeds only when its own redex
opens. This avoids hiding a reducible base seed inside a marked half.

## A separate base input for every recursive call

Suppose two tags have the same Xₕ = X and the same Tₕ = V. Take a
finite join of their Tₕ terms. In each history mark the initial B B.
Ordinary contractions transport whole marks by substitution, including
copying or erasing them. When a mark itself contracts, mark precisely
the new applications shown in its row above. For clarity one can colour
nodes by replacing each entire marked redex by a fresh constant with
its indicated expansion rule. Initially each history has one colour
and one occurrence. Induct on the particular reduction. A step at
a colour gives exactly its row with new colours on the displayed
children. A step strictly inside is impossible since the halves are
normal. At any other redex neither the application nor its binder
is a colour, since colours represent applications. Ordinary substitution
therefore copies or erases whole constants, and forgetting the colours
gives the exact next reduct. This covers steps inside an enclosing
right or take call, including steps made before either is decoded.

At the endpoint no colour of one history can strictly contain another
because its proper subterms are normal. Equal positions would require
equal literal applications. The two half shapes differ by the arity
of f, and each left half contains its tag at the same position for
that shape. Different tags therefore exclude coincidence. Unmarked
copies of the same text do not matter.

Number B B generations from zero, increasing by one at succession.
A B D created at generation j keeps index j. Its two D D children
start at (j,0), and D D succession increments only the second index.
Choose m and l positive strictly above every B B generation and every
D D second index, respectively, in both histories.

Use a block of independent variables t,u₀,…,uₘ₋₁. Put

    Aⱼ = Fˡ uⱼ,           Tₘ = t,        Tⱼ = K(Tⱼ₊₁,Aⱼ)  for j < m.

The following replacements respect every marked step up to open β.

* B B at j becomes [Tⱼ₊₁,Aⱼ].
* B D at j becomes [right([Aⱼ]),take([Aⱼ])].
* D D at (j,i) becomes [F^(l−i) uⱼ].

For D D the next left call adds back the missing F. The B D rule is
exactly its contractum with both children interpreted. Applying take to
that rule yields Aⱼ by the L calculation. At a B B step the first child is
right(B B), whose marked argument now has index j+1. Its value is
K(Tⱼ₊₂,Aⱼ₊₁) = Tⱼ₊₁. The second child is take(B D), giving Aⱼ.
No equation for right(B D) is used. Thus the contractum reads
[Tⱼ₊₁,Aⱼ] as required.
Ordinary exterior steps commute with replacement by freshening all
binders. In particular a marked application cannot itself be the
binder supplying an exterior contraction.

Putting t = V and every uⱼ = X restores all three original mark
classes. For D D use X = F X and D D = [X]. For B D and B B use
their displayed rows. Replace both groups at the join with separate
blocks. Restoring either block now gives T₀ on the other, openly.
This proves simultaneous axes for the entire expression T₀ even when
K has no relation to a lift. The recursion starts with the bare variable
Tₘ = t and independently supplied base inputs. A particular K can
erase any of them, including t. Only the displayed equations are
claimed. Increasing l is allowed.

## Synchronizing the powers

Use (2) and K as above. The two Xₕ agree by the base collision.
Each Tₕ is then G-fixed over X by the reset calculation, so a singleton
fibre gives their equality. Without uniqueness assume that second
equality separately. Choose n ≥ m+l and in
each block use its own free z to put

    t = G^(n−m) z,            uⱼ = F^(n−j−1−l) (P z).

At z = V these are the restoring inputs. On a free axis Aⱼ equals
P(G^(n−j−1) z). Starting with Tₘ and working backwards, (2) gives
Tⱼ = G^(n−j) z. Every use of reset is on an actual output because
n−m ≥ l ≥ 1. This proves (1) for every such n.

For finite nontrivial count, pigeonhole already gives a repeated tag
among the first k+1 at the original operator of count k. **Every**
such collision has the conclusion at **every** count-preserving tower
above it with (2) and a bijective projection on fixed classes. No
minimization is needed. A way forward would have to exploit something
stronger than the absence of (1) there, or use a projection without
the reset law. A second class in the same fibre alone would
give no new answer at F.

The controls use two reducers for the marked transitions, open readings,
early contractions under binders and pair resets. A finite enumeration
compares synchronized and frozen base inputs. These tests do not check
all joins or prove the unrestricted theorem.
