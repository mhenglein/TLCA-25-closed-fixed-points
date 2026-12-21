# Exactly which inputs can share a return to the fixed set?

[Route C](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/151#issuecomment-7918261046) · [Problem](../research/problem.md) · [Finite controls](../experiments/route-c/batches.py)

**Ordinary argument in pure λβ.** For every k ≥ 0 one operator with
two specified fixed points admits a common return on every k closed
inputs, but fails on a particular k+1 inputs. This includes k=1.
Even a computable β-respecting injection of all closed classes into
the fixed set through the two points does not ensure k=1.

Here a return on T means a closed H fixing the two specified points
such that for each w in T, some m ≥ 0 satisfies
Gᵐ⁺¹(H w) = Gᵐ(H w). The positive answers below can take m = 0.
Pointwise return would already imply infinitude by the
[finite-list diagonal](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/c399430a121d088d5ea8b40444be2ba9d6e2c459/notes/route-c-settlement.md).
The construction shows that requiring one more input at a time
genuinely strengthens this sufficient condition. It leaves the
finite-count problem open.

## Exact statement on pairs

Use Church pairs ⟨u,v⟩ and projections π₁,π₂. Take Ω = δ δ with
δ = λx.x x, t₀ = Ω (λx y.x) and t₁ = Ω (λx y.y). Take **any**
uniformly computably enumerable sequence Rₙ of sets of closed texts
containing these two terms. Read membership up to β. There are
closed F,G and distinct fixed points a,b of G such that for any
set T of closed pairs, possibly infinite, a return exists exactly if

1. every ⟨u,v⟩ in T has F v = v, or
2. some single Rₙ contains all the first coordinates in T.

The restriction to pairs matters. A general w need not equal
⟨π₁ w,π₂ w⟩. The two sufficient tests work on projections of
arbitrary closed w.

## Construction

Use the [normal list, sparse dispatcher and separation proof](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/c399430a121d088d5ea8b40444be2ba9d6e2c459/notes/route-c-settlement.md#a-list-with-finite-tables)
with these changes. Enumerate all closed texts tᵢ starting as above.
Use the wrapper J(M) = (Ω Ω) (L(M)). Write

    F x = J(⟨0,x⟩),     Xᵢ = J(⟨1,i⟩),     Bₙ x = J(⟨2,n,x⟩).

Use nested pairs with normal numerals. Print exactly the links

    ⟨1,i⟩ — ⟨0,Xᵢ⟩           for each i,
    ⟨1,i⟩ — ⟨1,j⟩            when tᵢ = tⱼ,
    ⟨1,i⟩ — ⟨2,n,tᵢ⟩         when tᵢ belongs to Rₙ,

and a reflexive tag 3 filler. Use finite certificates for the last
two requests. This still gives a computable enumeration and literal
forward decoding. Neither Ω occurrence changes in any reduction.
Stripping this fixed application prefix preserves joins and budgets.

For clarity, colour links by [tᵢ], with a separate filler colour.
Equal inputs give equal names directly. At a least sum of parallel
budgets witnessing a merger of names of different colours,
[joint projection](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2a0daa4e073276a6cf443b102d9da8e6663eb57b/notes/ordered-links.md#2-actual-joins-including-unfinished-reductions)
matches some two tokens of different colours since both readings
add the same counts at each address. These cannot be the same raw
end. The [packet estimate (2)](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2a0daa4e073276a6cf443b102d9da8e6663eb57b/notes/fixed-endpoint.md#forcing-both-charged-prefixes)
saves at least one per print. At tag 1 the two indices must agree
and at tag 2 the input classes must agree, even for infinite rows.
Only two tag 0 prints remain possible. Projecting their fields
gives a cheaper merger. Thus Xᵢ = Xⱼ iff tᵢ = tⱼ.

By the [list kernel and forest score](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2a0daa4e073276a6cf443b102d9da8e6663eb57b/notes/finite-without-return.md#reading-a-finished-forest)
the components containing data packets are now indexed by [tᵢ].
Each contains just one tag 0 vertex modulo β, with field Xᵢ.
Each other tag 0 vertex is isolated. Hence F is injective and
F Xᵢ = Xᵢ. A table packet ⟨2,n,r⟩ belongs to a data component
exactly when r belongs to Rₙ, and then its colour is [r].

    G w = ⟨π₁ w,F(π₂ w)⟩,     Aᵢ = ⟨tᵢ,Xᵢ⟩,     a = A₀, b = A₁.

For case 1 take H w = ⟨π₁ w,π₂ w⟩. For case 2 take
H w = ⟨π₁ w,Bₙ(π₁ w)⟩. Both fix a,b. The map tᵢ ↦ Aᵢ on texts
is the claimed computable injection modulo β. In particular no
partial computable β-invariant classifier defined on all fixed
points can distinguish a,b. Composing with this map gives a total
classifier on closed terms. A self-referential term returning t₁
if assigned the value at t₀, and t₀ otherwise, rules out a difference.

## Why mixing rows cannot help

Assume H works and case 1 fails. Include the two pins in T.
Write Y(u,v) = π₂(H ⟨u,v⟩). On T every Y value is F-fixed, by
cancelling the finite number of F steps using injectivity. At
the pins these values are X₀,X₁.

Join Y(t₀,X₀) to X₀, marking the two supplied zeros separately.
Continue to the [finite tree](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/c399430a121d088d5ea8b40444be2ba9d6e2c459/notes/route-c-settlement.md#a-zero-input-forces-constancy)
from X₀, decoding every newborn packet to literal syntax in its
birth wave. Replace the surviving marks by u,v. This represents Y
at all fillings since neither marked source can supply a binder.
A label now consists of the prefix Ω Ω applied to a finished list.
The only closed zeros outside its payloads are the whole label,
the prefix and the two Ω occurrences. Neither mark can cover the
prefix or an Ω. Only X₀ can cover a whole label, giving the second
projection. The remaining possible changes are in table arguments
and recursively in tag 0 children. All packet indices remain intact.

**Every child passes.** Start at the root and suppose the current
label is F-fixed at every sample. It cannot be the second projection
since case 1 fails. At each sample cancel the outer prefix against
F applied to this label. In the finished forest, as multisets of
packet components,

    existing payloads = {component of ⟨0,current label⟩}
                         + one printed component per forest edge.

This is the score formula applied to each component indicator.
All terms at a given filling are closed inside the packets, since
literal packets were decoded before replay and the marks were closed.
The right side contains only the filler and components of tag 0
packets with F-fixed fields. Every table slot must therefore have
its argument in its own row at every sample. Every tag 0 child has
an F-fixed value at every sample, since equality of components for
tag 0 implies equality of fields. This proves the assertion down
the same finite tree. No uniformity of the settling times is used.

**One table must change.** At the root the indicator of colour
[t₀] differs between the pins. By the same score, at least one
existing packet changes this indicator. Data and filler cannot.
A change at a tag 0 child lets us repeat inside that child. Thus
some table argument R(u,v) equals t₀ at exactly one pin.

The only reduct of t₀ is itself. Replay a reduction to it with
the two pin inputs marked. At the second pin neither t₁ nor X₁
can reduce to a closed zero subterm of t₀. Those subterms are
only Ω and t₀. At the first pin only t₀ itself can survive,
and only as the whole result. Thus R is either constantly t₀
or the first projection on all closed inputs. The change forces
the latter. Since this very slot passed at every sample, its row
contains all first coordinates, proving case 2.

### Why arbitrary spellings of a pair of projections fail

Take every row to contain just t₀,t₁. Write K = λx y.x,
K′ = λx y.y, I = λx.x and D = λu v.⟨u,v⟩. Put

    w = λs.s (K Ω) (K I) (K (K a)),       H z = z D.

Then w K = Ω and w K′ = I. These projections fail both tests,
since Ω is neither pin input and I is not F-fixed. But H fixes
every actual pair and H w = (K (K a)) (K Ω) (K I) = a.
In particular the singleton {w} passes while {⟨Ω,I⟩} fails.
Thus the two projections alone cannot classify arbitrary inputs.

## Sharp tests

List all rows consisting of the two pins t₀,t₁ and k arbitrary
closed texts. Every k inputs pass by projecting, even without the
pair promise. The k+1 pairs ⟨i,I⟩ for distinct normal numerals i
fail. None of their first coordinates is a pin, and I is not
F-fixed. All examples have countably infinite fixed sets.

More generally, on the probes ⟨i,I⟩ any computably enumerable
downward closed family of finite numeral sets containing the
empty set occurs. Print a row for each enumerated face together
with the two pins, using empty extra lists for idle stages.
This allows independent control of which finite tests fail.

The script checks both β reducers on prefix and projection examples, 255 finite
row families on 64 samples each, and a finite model of mixing
slots. If one slot can change the first pin without being a
projection, two slots can combine to defeat the test. These
controls do not certify the λβ argument.
