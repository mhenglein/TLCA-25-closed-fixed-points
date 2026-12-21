# A full infinite tree at the default fixed point

21 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/151#issuecomment-7900787001) · [Control](../experiments/route-c/perfect.py) · [Problem](../research/problem.md)

For each finite r ≥ 2 change the back print in the serial one-list
candidate. Keep its exhaustive negative test on the front. This gives
a closed operator with **at most two fixed classes**, including all
divergent inputs. There is one full r-ary subtree starting at its
default T. Every infinite path has zero tag heights. If the protected
P merges with T, the paths are limits of actual displays of **one
constant eventual height**. At each level n we can require all rⁿ
displays to have the same *least* depth n+1+h, where h is the raw
minimum. No infinite path of the subtree is itself displayed.

[Binding prices §3](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/a883ce2e3c9d62b5660013cb355b2050eb214359/notes/binding-prices.md#3-the-trees) gave
arbitrarily tall finite trees after varying prefixes. Here the tree
is coherent through all levels in a modified program. We exclude
its new back prints as sources of the global minimum. The argument
does not exclude the ordinary front approvals. Q001 stays open.

## The literal change

Use [Meeting prefix §§1–2](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/a883ce2e3c9d62b5660013cb355b2050eb214359/notes/meeting-prefix.md#1-a-tag-with-a-known-origin)
with [serial preparation](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/a883ce2e3c9d62b5660013cb355b2050eb214359/notes/carried-activations.md#3-a-variant-with-measurable-costs)
on fronts. Work in pure λβ. Write I = λx.x, n₀ = λh.h I,
n₁ = λh.h I I, s(t) = λh.t h I. In a field with local binder a use

    G(t) = q p q a t,                 H(t,x,v) = p p q a t (a x) v,
    B[x] = λa.a D (H(n₀,x,G(n₀))),   F = λx.B[x].

Here D is the linked normal tag. Keep the six-argument front f.
For free p,q write Cᵣ[x] for B[x] with its terminal G(n₀)
replaced by r−1 nested applications of H(n₁,x,G(n₁)) to G(n₀).
They associate to the right, so all r−1 children are **siblings**.
Use fresh binders and put

    L = λl v.Cᵣ[l l v],         U(t) = t I L L I,
    g = λp q a t.H(s(t),U(t),G(s(t))) G(t).

L uses its own fresh field name. Its occurrences of p,q are free
in the template. Everything in g is normal, including the literal
n₁. Using s(n₀) inside L instead would put a redex in g. After
installing p = f, q = g set T = L L I. There is no textual recursion.
Keep the original default S on failed fronts, with at least one
reserved failure. Use the new generators in S, the gate P = D D Q
and all trial tests. The index construction only needs the finite
syntax at a proposed program index.

At every actual index t the back U(t) reaches T since t I →* I.
We have two literal paths

    T →² Cᵣ[T] ←* B[T].

On the right expand the root terminal r−1 times, normalize the
successors and reduce the new backs to T. Hence T is fixed before
using any approval. The prescribed S and P openings still work.
Each front V at its own address reduces to a power of B on a
certified fixed x, or S. The [opposite blocks](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/a883ce2e3c9d62b5660013cb355b2050eb214359/notes/earlier-releases.md#2-the-list)
give B[V] =β B[U] at that address. Thus x =β T at every success
and S =β T by the reserved failure. Every raw print represents T.

The [coverage proof](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/a883ce2e3c9d62b5660013cb355b2050eb214359/notes/meeting-prefix.md#2-finite-data-and-repeated-choices)
applies. The arities and exterior blocks are unchanged, the generators
are normal, the gate still opens with its original right half, and
every other slot in a finished comparison represents a fixed term.
For any closed fixed x different from P, its early indicated spellings
are equal to x. Each root test therefore terminates negatively.
It has a finite certificate and the exhaustive schedule prints it.
This gives exactly one class on a merger, exactly two otherwise.

## First exits and the minimum

Use the supplied labelled [transport](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/a883ce2e3c9d62b5660013cb355b2050eb214359/notes/release-balance.md#1-the-terms-and-the-paths).
A display ends at literal P after finitely many wrapper choices, then
continues by the prescribed old choices at P. Let h be the least
display depth among all **front** prints, allowing infinity.

At T or U(t) no display can end before reaching a field. Until the
binder the final operand I cannot meet the normal Q. In any path
to a finished field take the prescribed heads first. For U the index
may first need normalization, or one may follow its weak head path
on I directly. Its spine supplies only identities before L L I.
The head steps are forced on a path to a binder. Moving them first
copies the internal steps and preserves the labelled endpoint.

Now [read the finished target](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/a883ce2e3c9d62b5660013cb355b2050eb214359/notes/repeated-residuals.md#3-two-ways-to-finish-a-field)
from Cᵣ[T]. Its chosen slot descends from a recursive T, a fresh
back or a fresh front. This reads the same target without extending
the terminal. A normalized index in a child just prepends the
corresponding index reductions from the original raw spelling.
At each of the first two possibilities we obtain a display one
shorter on T or a back. Finite descent forces the third. Conversely,
any front can be born by expanding down the root's old slot, leaving
the pre-existing tail alone. The same calculation at S uses its
single old S. Consequently

    δ(T) = δ(U(t)) = δ(S) = 1+h.

The global raw minimum is h. Finiteness is equivalent to merger.
Indeed a displayed front represents T and its fixed-class payloads
continue to represent T by the fixed equations and persistence of
wrappers. Conversely transport the canonical display of P to T on
a merger. The [threshold argument](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/a883ce2e3c9d62b5660013cb355b2050eb214359/notes/nested-cuts.md#5-a-computable-test-for-the-threshold)
still gives min(N+δ(x))+5 ≤ h ≤ min(N+δ(x))+10 over fronts.
It uses ten literal layers and the five-choice normalization allowance
only at the minimizing raw, now necessarily a front.

The same exclusion works for [eventual height](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/a883ce2e3c9d62b5660013cb355b2050eb214359/notes/route-discrepancy.md#4-a-signed-test-at-actual-positions).
At equal minimum choose least display depth. Restriction to a source
with zero initial labels cannot increase the reading. A back would
lead to a front of no greater height at strictly smaller depth by
the descent above. Thus the minimum still has to pay the serial
guard of a front. Each displayed transfer entering a back spends
at least one choice and eventually leaves through a front. In
particular an actual height minimum, choosing least depth to break
ties, still needs an approved x with a display of height at most
τ−H−3, where τ is the minimum and H the guard at that front. The
argument uses the serial charge on fronts only. Bounds counting
a decoder charge at **each back** do not transfer.

## One tree, with exact depths

Open T by its two heads at each chosen recursive position. The r
wrappers stay distinct in every completion. Finite words specify
compatible prefixes starting at level zero, with first differences
exactly where their letters differ. For a recursive choice the
finished-target reading gives a display one shorter on the very
same transported continuation. The converse prepends that opening.
So each recursive letter adds exactly one to least display depth.
An infinite word would require arbitrarily large least depth.

Use zero initial node heights. A contraction raises the result and
inserted roots to at least one above the binder, also retaining the
old application and variable heights at those roots respectively.
In the selected T each L is copied from the right L. Its root may
heat up, but its **proper interior** is untouched. The supplied I
likewise travels only inside the recursive calls. Thus the next
tag interior still reads zero. More precisely after n letters the
operator L has height n. Its contraction passes n+1 to both l
insertions. Neither this charge nor the charge on supplying v
enters the generators, indices or tag of the opened field.

Suppose a merger and fix a depth-h display of one minimizing front.
After any finite word open T once more, generate that front down
the same root path and use the chosen display. The inherited labels
in the print are identical for all words. Indeed the hot roots only
affect the whole field binder and the recursive payloads. The front
moves its old wrapper whole and computes the print from the untouched
generator and index. Thus all these displays have one eventual height.
They have least depth exactly n+1+h by the preceding depth equality.
Their closure in the common-prefix metric contains every infinite
word. Transport over one fixed join to P preserves agreement lengths
and adds at most a fixed height cost, by the maximum rule.

This does not supply an infinite itinerary of displayed recursive
choices. The limit paths fail the finite arrival condition. To prove
separation it would suffice to rule out this single coherent family
at the protected term, with the depth and cost bounds transported
through one join. A tree of arbitrary infinite routes there is easy
even without merger. Open P once and select among r successive
backs, then open T recursively. The missing property is the
approximation by displays ending at P. We have no exclusion.

Run `python3.12 -B experiments/route-c/perfect.py`. The check uses
the actual tag and back with a small neutral front. Two reducers
check the common field and twelve numeral releases at each arity
2, 3 and 4. Five levels check every child interior and the rising
operator label. The full front interpreter, coverage and separation
are outside the computation.
