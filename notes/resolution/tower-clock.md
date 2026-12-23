# A clock with one development per exponential

23 December 2026. #150 and #149. Base c784508. The proposed use
is in the [release test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2bc131d9373a716dadbb27160c5318b5f3fa0674/notes/carried-activations.md).
Can the ages of fields on a path force a cost at every change of
input? A clock which only adds one wrapper per step has no uniform
bound on how far ahead the clocks in a given term can be. One
can add k copies of an inert prefix to the kth field while emitting
the fields. First make an asymptotically fastest persistent clock.
Then test whether its bounded lead also bounds how much work **one
repeated comparison** can have done at later positions. That
second inference fails, even with no change of input.

## The stream

Write Ω = (λv.v v)(λv.v v) and [x,y] = Ω x y, so a displayed
pair has persistent positions even under arbitrary reduction.
Let C = λf x.f(f x) be Church two, and use

    Q = λr z.[z,r r (z C)],             Z = Q Q C,
    T₀ = 2,                             Tᵢ₊₁ = 2^Tᵢ.

All syntax is finite and closed. Let D be complete development,
contracting all redexes present at the start inside first, with
no further contraction of a created redex. Use position i for i
right branches and one left branch in the stream, indexing from
zero. Then

    at position i in D^(i+4) Z is the literal Church numeral Tᵢ.         (1)

The entry is permanent. A numeral has no redexes and Ω has only
a self-step. In particular every reduct of Dⁿ Z for n ≥ 4 contains
a subterm of size at least T_{n−4}.

Conversely, for *any* finite U with |U| ≤ Tₕ, every subterm of
every result of n parallel rounds from U has size at most T_{n+h}.
Count one node per application, binder and variable. In a single
parallel round a subterm of size m yields at most 2^m nodes by
structural induction, bounding substitution by the product of
the developed body and operand sizes. Iterate. In particular if a
subterm has already reached a reduct of Dᵏ Z then k ≤ n+h+4.
This is uniform in position, with no bound on the depth at which
the subterm occurs. It is the tower size bound of
[Replication rate §4](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2bc131d9373a716dadbb27160c5318b5f3fa0674/notes/replication-rate.md)
with a single term attaining it up to a constant in the height.

### Proof of the timing

Use the jump J(w) = (λz.[z,Q Q (z C)]) w. Then

    D Z = J(C),                    D J(w) = [D w,J((D w) C)].

Define v₀ = C and vᵢ₊₁ = D(vᵢ C). This exposes vᵢ after
i+2 rounds. The critical point is that just two more developments
suffice for the entire tower, independent of i.

Use binary trees p with leaf f and constructor c(p,q), and write
m(p) for the number of leaves. Interpret a tree at a term x by

    V(f,x) = x,                V(c(p,q),x) = λz.V(p,x)(V(q,x) z).

Freshen all binders. Replacing every leaf of p by q gives pq with
V(pq,x) literally V(p,V(q,x)) and m(pq)=m(p)m(q). Put

    E(f)=c(f,f),               E(c(p,q))=E(p)E(q).

Then m(E(p))=2^m(p) and E(p) is a nonleaf. For every p,

    D(V(p,C)) = λz.V(E(p),z).

For a leaf this is C. For a node use the two inductions, since
V(p,C) and V(q,C) already start with a lambda. Both applications
in the body contract, yielding V(E(p),V(E(q),z)). Also, for a
variable g, D(V(p,g) w) = g^m(p) (D w), by the same tree induction
using addition of the two exponents.

Now vᵢ starts with a lambda and D vᵢ = λg.V(pᵢ,g) with p₀ = c(f,f)
and pᵢ₊₁ = E(pᵢ). Indeed D(vᵢ C) = V(pᵢ,C), so the induction
advances. The variable calculation at the two subtrees of the
nonleaf pᵢ gives D² vᵢ literally the required Church numeral.

## A bounded lead does not bound the gain on repetition

The next example deliberately separates the two questions. Let

    A = λr z.[z z C, r r z],          S = A A Q,
    H = λx.[S,x].

We use a new S local to this example. In two beta steps S goes
to [Z,S]. If W = D S then D W = [Z,W]. Both A and Q stay unchanged
under D. For m ≥ j+2 the position j of Dᵐ S is therefore

    D^(m−j−2) Z.                                                       (2)

The clock loses one round for each position to the right.

Let P(z,y) = [z,y] and write P_z^b(y) for b literal nestings at
the left input z. For each integer b ≥ 0 take

    R_b(z) = λr y.[y, r r (P_z^b(y))],
    X_b = R_b(Z) R_b(Z) S.

Two head contractions give the first row S and a tail with S
replaced by P_Z^b(S). This tail is reached from X_b by just b
uses of S →² [Z,S] on the initial argument. Hence X_b is a
closed fixed point of H. This is a fixed finite proof per b.

For m ≥ k+2 the row at position k in Dᵐ X_b is literally

    P_(Dᵐ Z)^(bk) (Dᵐ S).                                             (3)

To check this let V(z,w) be the term after just the self-application
of R_b(z) in R_b(z) R_b(z) w. Its development is

    D V(z,w) = [D w, V(D z, P_(D z)^b(D w))].

The first development from X_b gives V(D Z,D S). Iterate using
D[x,y]=[D x,D y] and retain the subsequent developments on each
exposed row. In particular all bk prepared clocks have the **same**
age m. Compared with (2) at j < bk the saving is j+2, unbounded
for b positive. The very same right path repeated on the old slot
buys the b new positions at each return. It does not have to speed
up any already maximal clock.

### Separation

In fact X_b and X_a for b > a are inequivalent. Otherwise for
a constant c and every m,

    Dᵐ X_b →* D^(m+c) X_a.

This uses the parallel triangle at a fixed join, followed by
monotonicity of full development under reduction. Explicitly
X_b →* Dᶜ X_a for a sufficiently large c. If U ⇒ V then
V ⇒ D U and hence D U ⇒ D V. Iterate along the path and on m.

Take k large, j=bk−1, and m large compared to j+k and at least 4.
Follow row k, entry j. All pairs on this finite path persist.
By (3) the entire Dᵐ Z on the left must reduce to the entry on
the right. By (2) and (3) that entry is

    D^(m+c−(b−a)k−1) Z.

For |Z| ≤ Tₕ this contradicts (1) and the upper bound as soon as
(b−a)k > c+h+3. This proves a countably infinite family for this H,
including the case a=0, without an origin assumption on a join.
It is a control operator and says nothing about exhaustion at
the proposed one-list operator.

## Limits and checks

This rules out bounding cumulative savings from a single proof just
because the clocks cannot have an unbounded lead in absolute time.
In the intended application a separate argument would need to show
that a particular decoder cannot be prepared like the prefix in
(3). There is no such conclusion here for an arbitrary program,
and no claim of separation at the one-list operator. A next question
is whether the **same** clock, as opposed to a different position in
each row, can be made responsible for all the successive credits.

Lean 4.33.1 from formal/ with lake env lean --stdin, external files
only. Tower.lean SHA-256
38f07031757994848ca0f2a9329a3f22aa47175504faa2423b916deda37fc254,
Tower.towerPrice checks (1) including the literal numeral at the
specified position. Rows.lean SHA-256
d6995b47e6c18e2fd59929e9296753fb2d72eb453aad3381648607acc0693709
includes the same derivation and checks (2) in Tower.single, the
fixed comparison with [S,X₁] in Tower.fixed and the prepared entries
in (3) for b=1 in Tower.cohort. All pass, with only propext,
Classical.choice and Quot.sound among their axioms. The arbitrary-b
induction, upper size bound, persistence and separation here are
ordinary arguments.
