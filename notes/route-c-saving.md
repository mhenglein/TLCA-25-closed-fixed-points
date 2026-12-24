# Which advanced copies can actually save work?

21 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/151#issuecomment-7899645472) · [Tests](../experiments/route-c/saving.py) · [Problem](../research/problem.md)

In [Fresh addresses §5](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/a883ce2e3c9d62b5660013cb355b2050eb214359/notes/fresh-addresses.md#5-exact-saving-on-a-protected-comparison)
the old protected input meets just one front. Taking the cheapest copy
anywhere can give the wrong answer by **the entire price**. For a
choice of the two normal decoders below, an arbitrary finished first
field has an exact finite test relative to single-payload joins.
It eliminates the unbounded search over exterior trees. This is an
ordinary argument. It does not bound the changes to the field during
repeated comparisons or decide the individual β joins.

## Spellings and price

Use the [two-list printer](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/a883ce2e3c9d62b5660013cb355b2050eb214359/notes/key-feedback.md#1-the-two-lists-and-the-upper-bound)
with [spine numerals and directed cost](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/a883ce2e3c9d62b5660013cb355b2050eb214359/notes/fresh-guards.md#1-operators-and-prices).
Write B = G[Ω]. Let v have a binder reduct and no application reduct
ending in K. Examples include the protected P and a literal default
pair. Write h = d(B,G[v]), possibly infinite. In d only the first
arm to a common reduct pays. Charge a parallel round once if it
contracts any redex whose two components can simultaneously specialize
to I modulo β. Projection cannot increase cost.

    I = λx.x,   K = λx y.x,   ω = λx.x x,   Ω = ω ω,   Nᵢ = λh.h Iⁱ⁺¹
    Vᵢ = Nᵢ I C_F Nᵢ K,      Uᵢ = Nᵢ I C_B Nᵢ K
    C_F = λu w.w (u I M(u) (u I ω ω)) I
    C_B = λu w.w D I R,      D = λz.z I (z I),      R = λd x.d x x.

Here Iⁱ⁺¹ denotes separate arguments. Use the same trials as before
with normal open [literal decoder](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/a883ce2e3c9d62b5660013cb355b2050eb214359/notes/key-feedback.md#3-what-a-collapse-would-cost)
M(u). On Nᵢ have it return I for invalid data, and λz.x with unused
z for a valid output x admitting a binder. This just changes the
output syntax computed by the trial program. Install the programs
with these spellings before making any test. Nᵢ I reduces to I.
Thus the front Vᵢ releases Ω or the literal x. The back Uᵢ releases
D R → R I (R I) →* Ω. Both generators remain normal on a free index.
The result below uses these choices, without presuming that arbitrary
interpreters have the same intermediate reducts.

**Guard exclusions.** At cost p ≤ i a raw left print at i is still
at its numeral or inside the i+1 successive I I steps. Before each
step there is a unique redex, so parallelism cannot skip one. All
these stops end in K and still display C and Nᵢ. Hence

* neither print can meet v,
* Uᵢ cannot meet Vⱼ for any j or Uⱼ for j ≠ i,
* Vᵢ cannot meet Uⱼ for any j.

Indeed a valid front cannot meet a back by confluence. Every reduct
of an invalid front contains ω. Until C_F is supplied this is literal.
After that supply, replace the whole default Nⱼ I ω ω by a fresh
variable. The open term reduces to that variable, so cannot lose it.
The default cannot supply a binder and every reduct of it contains
ω, so this argument lifts through all closed reductions. The early
back stops contain no ω. In the opposite direction, on a right back
the only stops ending in K before supplying C_B have the original
index and back code. Just after supplying it we have (λw.w D I R) K.
After this the successive forms are K D I R, (λy.D) I R, D R and
reducts of R I (R I). None ends in K. Indeed with A,B ranging over R I,
λx.I x x and ω, the forms A B and I A B are closed under reduction.

## A finite comparison

Take any finished expansion W of B with arbitrary internal reductions
in its slots. For a subtree at level i compare it to a bare stage at
the same level with incoming demand Y on the free arm. Initially
Y = v. A node has a root token X and ordered children S₁,…,Sₙ.
Use [scheduled completion and opposite factorization](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/a883ce2e3c9d62b5660013cb355b2050eb214359/notes/fresh-addresses.md#4-the-price-of-the-new-field).
They give the following equivalent problem. Expand both to the same
ordered shape and require d(left token,right token) ≤ p everywhere.
For sufficiency do the exterior work free, then interleave the
independent internal paths, aligning their paid rounds and padding
with idle steps. For necessity complete on the paid arm, preserving
each price from its actual old spelling or raw new print, and read
the other arm at that very endpoint.

**One row.** Form the list of children

    [bare Vᵢ, bare X, S₁,…,Sₙ, bare Uᵢ].

Choose any position for Y. Compare every child at i+1 against Vᵢ
before that position, Y there, and Uᵢ after it. Accept if some
choice succeeds everywhere. This row is realized by two new fronts
and one back on the left. Both roots are Vᵢ. On the right take
as many fronts as the chosen child's one-based position and fill
the rest with backs.

Conversely the left row including its root after a new fronts and
b new backs is

    Vᵢ repeated a times, X, S₁,…,Sₙ, Uᵢ repeated b times.

The right row has a prefix of Vᵢ, then Y, then only Uᵢ. Keep the
middle block on the left. If Y was outside it, keep one corresponding
end token. Omit all other exterior comparisons and pad the two ends
as needed by identical matches. A former root comparison works in a
bare child by using its direct join there. This proves the rule even
when neither side had any children.

**Stopping the recursion.** Take L at least p and strictly larger
than every original node depth in W, root depth zero. At L there are
only bare left tokens X and right demands Y equal to v or a raw print
of index < L. Accept precisely when

    d(X,Y) ≤ p,  or for some j ≥ L
    d(X,Uⱼ) ≤ p  and  d(Vⱼ,Y) ≤ p.                                  (1)

To see necessity follow X and Y through equal front counts. If they
separate first at j, one left and one right raw print at j enter the
two comparisons. A **new left back** could only meet its own index
and side, by the exclusions. Its opponent is either the earlier Y
or a still later print, impossible. So the left has more fronts.
The old X now faces Uⱼ and a new Vⱼ faces Y. No later new left print
can meet that Uⱼ, so X itself must meet it. If Vⱼ separates from Y
again, either a new left back faces Y, already excluded, or Vⱼ
faces a later right back. In the latter subtree neither Vⱼ nor any
still later left print can meet that back. Thus Vⱼ meets Y directly.
For sufficiency carry both tokens down to j by identical fronts and
use one left front opposite one right back there.

The second option in (1) needs only Y = Vᵢ. Compute a finite length
tᵢ of a reduction from Vᵢ to Ω or to a binder, by the total trial
and its release. Then j+1 ≤ p+tᵢ. Indeed project this right reduction
over the join from Vᵢ. Starting from the common token, at most tᵢ
more paid rounds reach a reduct of Ω or a binder. Neither can be an
early stop of Vⱼ. This proves finiteness **relative to** the displayed
token predicates, without an oracle for comparing entire forests.

## A sharp failure of the cheapest-copy rule

Suppose h is finite. Take a valid j with j+1 ≥ h. Carry Ω down to j
by one front at each preceding level, leaving those prints raw.
There make n ≥ 1 fronts, no backs. In order take any reducts
Y₁,…,Yₙ of these n copies of Vⱼ, followed by the old Ω. Then

    d(W,G[v]) = min(h, d(Yₙ,v)).

Projection gives the h bound. Taking n−1 fronts and one back on the
right at j realizes the other bound. At price p < h the old v must
meet one of the Y's. A raw front meeting it would give h ≤ p by
[opposite blocks](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/a883ce2e3c9d62b5660013cb355b2050eb214359/notes/serial-projection.md#5-unbounded-distance-bounded-saving),
and no back or Ω can meet it. If v meets an earlier copy, the next
copy faces Uⱼ. This holds even after more fronts at j, which shift
the old positions together. In that child no later left print can
meet Uⱼ by the exclusions. Its existing valid token cannot either.

For a literal default pair v printed repeatedly, h is finite and
positive. Advance the first n−1 copies to v and leave the last raw.
The slot minimum is zero but the actual price stays h. Advancing
only the last copy to v instead gives zero. Under a merger the same
contrast holds for P using common reducts with P at a valid address,
since each valid output is then β-equal to P. Thus paying arbitrarily
many copies can be irrelevant. The remaining question is whether
the actual repeated comparisons can pay the copies selected by the
row test enough to force a cheaper protected join.

Run `python3 -B experiments/route-c/saving.py`. Two reducers check
312 guard exclusions with stand-in front code. A bounded search
with 0–3 extra children per end agrees with the row and stopping
rules on 11,250 directed tests and 510 fan patterns. These finite
controls do not decide any unbounded β join.
