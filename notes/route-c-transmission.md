# Route C · One open equation suffices · 20 December 2026

[Problem](../research/problem.md) · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/151#issuecomment-7884925824).
Ordinary proof relative to [Cross readings §§1–2](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/56a1d985df0756740835fca66ddaacda4a241881/notes/cross-readings.md#1-the-presentation-and-its-count).
No claim of a solution to Q001.

**Result.** For any hypothetical finite example with at least two
answers, take the injective presentation H of the same count. Choose
b from the [tagged fixed points](route-c.md#a-necessary-condition-for-any-finite-count)
of H and any other H-fixed a. Use **any** closed L and d ≥ 1 with

    L(b,z) = Hᵈ z   at free z,              L(a,b) = a.              (1)

These hypotheses follow from [(66)](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/56a1d985df0756740835fca66ddaacda4a241881/notes/universal-dec20.md#191-just-two-equalities)
at G = λz.Hᵈ z, including G = H for d = 1. The other open axis
[used previously](route-c-menu.md#the-two-open-equations-rule-out-both-hits)
is unnecessary. At finite count we may choose b at a collision of two
tags, so (1) is available for some d. The obstruction itself needs
no finite count and no collision.

For every closed y,

    L(a,y) ∈ im Hᵈ   iff   y = b.                                    (2)

Thus the second hit of (65) fails at **every** protected entry, for
every such L. At G = H [both fail for every history with the
simultaneous assignment](#at-the-operator-itself). For larger powers
we can arrange failure of both hits at all entries.
The conclusion concerns the presentation H and the
specified b. An arbitrary fixed point need not admit the replacement
used below.

## The free input survives a change of the other argument

Write [x] for a basis element of the free abelian group on closed
β-classes. We use H x = ⟨F(π₁ x), J x⟩ from Cross readings. Its
projection π₁ bijects periodic classes with those of F and intertwines
the actions. Use its linear map D with D[H x] = [x]. In a pair with a
finished right field, D counts +[U] for each payload U in that field
and subtracts one fixed print per attached child at its parent level.
The first field is ignored. In particular D[a] = [a], D[b] = [b].

Join L(b,z) with the pair obtained by opening the last H in Hᵈ z
and exposing the initial forest in its right field. Use the literal
tagged seed for the first argument on the left. Continue the common
reduct to a finite display from the right.
At each of d levels expose a pair and a finished right field.
One distinguished payload continues to the next level, ending at z.
Every other payload there is closed and independent of z. Indeed,
start the pair with J(Hᵈ⁻¹ z) on the right. Use confluence and forest
cofinality in Cross readings §2. The old wrapper travels once, its
payload reduces internally, and each new payload reduces from a closed
print. Complete the old payload by induction on the remaining depth.
No claim about z in the left fields is needed.

Follow only the designated seed on the left through this entire path.
It is a closed application B with exactly one redex, its root.
It contracts to W B with W = H as operators in β, by decoding the
normal program without using B. At that step mark the new B.
Other steps transport the marks by substitution, including copying
and erasure. A marked application cannot supply a lambda to an
exterior contraction. Replacing each current mark by a therefore
preserves β-equality along the path. For a marked step use a = W a,
and for every other step use the same contraction. W may now expose
a binder. Only its last operand B is marked. This tracks origins,
even in the presence of identical unmarked copies. We need conversion
after replacement, not a forward reduction from a.

No such mark can cover any part of the required exterior. For the
[literal generators](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/56a1d985df0756740835fca66ddaacda4a241881/notes/closed-images.md#4-what-can-be-damaged-outside-a-packet)
the two generators are normal with the local receiver r free. The
indices are normal too. Every application of a generator along a
stage or tail spine contains that free r. Wrappers r U and the pair
receiver spines likewise have their local head free. A surrounding
abstraction is not an application. This leaves only left fields and
payloads, recursively down to the bare z. In particular an unselected
payload stays closed after replacing the marks and is still independent
of z. The modified display represents L(a,z).

Substitute y and w for z in this one display. Taking D cancels all
sibling payloads and subtraction terms, leaving the difference of the
two distinguished children. Repeating d times gives

    Dᵈ([L(a,y)] − [L(a,w)]) = [y] − [w].

Use w = b and (1). The score of L(a,y) after d readings is
[a] + [y] − [b]. For y ≠ b the coefficient at [b] is negative,
whereas the reading of Hᵈ x is [x]. This proves (2).

**Any history.** Take just the first equation of (1). Let pᵢ = H pᵢ₊₁
at every index. Replace a mark after k marked unfoldings on its path
by pᵢ₊ₖ instead of a. Each marked step now uses pᵢ₊ₖ = W pᵢ₊ₖ₊₁.
The same difference formula follows with pᵢ in place of a. Thus if
L(pᵢ,y) = Hᵈ u and L(pᵢ,w) = Hᵈ v with y ≠ w then u = y and v = w.
Indeed [u] − [v] = [y] − [w]. Either this row agrees with Hᵈ
wherever it hits the image, or it hits at most once.

## The same entry in both tests

A value outside im Hᵈ never becomes periodic. Injectivity cancels the
steps leading to a cycle, and a periodic term is in every power image.
Let p be any entry of a [protected history](route-c-inert.md#choosing-the-history-without-assuming-a-finite-count),
with p = a permitted in a theory keeping a ≠ b. Write Lₜ = L t.
For any fixed point choice Θ put r = Θ Lₚ.

* If r = b, then L(p,b) = b. The assignment gives L(a,b) = b,
  contradicting (1) and a ≠ b. Thus Lₐ(Θ Lₚ) never becomes periodic.
* Lₐ(Θ G) equals a if Θ G = b. Otherwise it never becomes periodic.
* For the other hit, include in the protected list all inequalities
  Hᵐ⁺ᵏ(L(a,a)) ≠ Hᵐ(L(a,a)) for m ≥ 0, k > 0 and all L,d certified
  by (1). These true conditions by (2) are computably enumerable by
  enumerating the two positive proofs and the exponents. Any eventual
  period of Lₚ a would contradict one of them under p = a.

This last choice uses one list and one history for all the tests,
alongside the given classifier conditions. It needs no effective
choice of a failing history for each L. Already the constant a
history refutes (62) for z ↦ L(a,z). None of this turns an
Lₚ-fixed point into an H-fixed one.

## At the operator itself

At d = 1 suppose only that a single theory Γ extending β admits
pⱼ = a simultaneously for all j and keeps a ≠ b. Then

    L(pᵢ,y) = H w in β   implies   Γ proves y = b and w = a.

Use the history replacement in the **same** display as the constant
a replacement. Write S(p) for the sum of the other payload symbols
with the appropriate pᵢ₊ₖ fillings, S(a) for the constant version,
and R for the sum of subtracted prints. Read the two actual β-joins
for L(pᵢ,y) and L(a,b) once, obtaining

    [w] = [y] + S(p) − R,              [a] = [b] + S(a) − R.

Now send each basis element to its Γ-class in the free abelian group
on those classes. The two S sums agree term by term by congruence.
Hence [w] + [b] = [y] + [a] in this group. Since a and b are still
different, the asserted equalities follow. In particular L(pᵢ,a)
is outside im H and can never become periodic. This uses neither the
assignment to b nor extra protected inequalities. It does need the
assignment on the tail used by the marks. It never applies D to a
Γ-class. For d > 1 a further reading of a sibling need not commute
with taking Γ-classes, so this proof stops after one level.

## Limit and checks

The centre matters. Lift F = I and take b,a projecting to true and
false respectively. Then L(t,z) = (π₁ t) (H z) a satisfies (1) at
d = 1, yet L(a,y) = a for every y. This example has infinite count.

Run `python3.12 -B experiments/route-c/transmission.py`. Two reducers
check replacement through an unfolding, duplication and erasure, and
the two generator moves with sample prints. A separate scan checks
the exterior through four levels. A partition test checks the last
cancellation with two siblings. Controls catch a closed exterior
redex and a selector discarding its input. The first test draft read
the opposite duplicate and omitted a shift under the forest receiver.
The checks now keep z free. They do not establish the lift theorem or
the unbounded display argument.
