# Scope of the two open equations

29 December 2026 · [Proof](axes.md) · [Reviews](../../reviews/moves28/axes.md) · [Replay](axes-replay.md)

## Why the actual operator matters

The equations and fixedness alone do not identify a centre for an arbitrary operator. For instance let R u = u I, V = I and z be the Curry fixed point of R. Then R V = V and R z = z. The deterministic weak-head calculation of z repeatedly exposes a fresh copy followed by one more argument I and never reaches a head normal form. Thus z differs from I.

Write u Iⁿ for n successive applications to I, with u I⁰ = u. For each positive p use

    Bₚ(x,y) = (x Iᵖ⁻¹) (y Iᵖ).

At y = I this gives x Iᵖ, and at x = I it gives y Iᵖ. Both are exactly the requested open powers. The [initial review](../../results/moves28/axes/Axes-archive.json) incorrectly called R idempotent and used a single binary expression. Already x I I and x I are distinct normal forms. The separate expressions above correct the assertion. This example has no claim to the literal W construction. Its V is itself a lambda, whereas the fixed V of [the proof](axes.md) cannot reduce to a lambda.

## From T to the original F

The fixed sets correspond by X ↦ h X and v ↦ W(z,v) by [the selector calculation](selector.md). There is also a direct transfer for open axes.

* Suppose C has both axes for F at W(z,V), with exponents k,l. Take B(x,y) = h(C(W(z,x),W(z,y))). Induction gives Fⁿ(W(z,x)) = W(z,Tⁿ x) openly. Thus B has axes for T with exponents k+1,l+1 at V.
* Conversely take B for T and put C(X,Y) = W(z,B(h X,h Y)). Since h(W(z,V)) = V, the two open equations at W(z,V) now have powers k+1 and l+1 of F. Here Fⁿ⁺¹ X = W(z,Tⁿ(h X)) by induction.

For every fixed X of F one has X = W(z,h X) and V = h X fixed by T. Thus the sole possible fixed centre of open axes for F is W(z,z) = P(z), and it does admit such equations. This is an ordinary consequence. The Lean input treats T directly.

## Applying the separate alternative

Assume the [guarded-call alternative](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-8178867450). Apply it **directly** at T to each of its specified calls. Separately apply it directly at F to each of its specified calls. In the absence of a closed injection the first family can give only z and the second only P(z). Injections in either fixed set transfer to the other by the displayed maps, which are closed terms. This applies in particular to a finite total.

The argument cannot start with an arbitrary fixed V and invoke the alternative there. It requires the specified [normal decoder and call](../resolution/ranked-paths.md). No coverage of all fixed points by those calls has been proved. A second fixed point, if present at finite total, has to avoid **all** the axes, including those with unequal positive powers. Merely deriving the two equations at z cannot give a contradiction since there is an explicit witness. The open question about arbitrary closed operators is [Q001](../../research/questions/Q001.md).
