# Review of `example/Diagonal.lean` against the paired-spectrum return

27 December 2026. Read-only check of `Diagonal.lean`, its clean Lean output,
and the paired-spectrum/recoverable-return claim.

## Verdict

`Diagonal.lean` gives the requested obstruction, with one important scope
condition: the proposed return must be an open pair-return whose three fixed
readings are genuinely the same `r` under the substitutions, and its range
law must say that **every** input is a joint reading of the same pair of
arguments. Under those hypotheses, a retraction onto the paired-spectrum
image cannot exist when the image omits even one pair.

The file compiles. The declarations `forced`, `exact`, and `noReturn` depend
only on `propext` and `Quot.sound` (as recorded by `Diagonal.txt`). The failed
`DiagonalFirst.lean` is not needed and should not be used as evidence.

## What the theorem says in the binary case

Take the index type to be the two coordinates. Let `r i` be the two open
component terms of a proposed return `R` after applying it to a Church pair of
the two variables and projecting the result. Let

* `p` say that `r` fixes the constant assignment `(pin,pin)`;
* `k` say that `r` fixes `(I,I)`; and
* `vfix` say that `r` fixes one separated assignment `(P,Q)` with
  `¬ Beta P Q`.

For `v = (P,Q)`, `Diagonal.exact` proves that `r` fixes **every** assignment
`x = (x₀,x₁)`:

```text
Beta (sub x (r 0)) x₀  and  Beta (sub x (r 1)) x₁.
```

The proof is not an extensionality or eta argument. `forced` first shows that
each component reduces to some input variable; `vfix` and separation of `P,Q`
identify that variable with its own coordinate; specialization then gives the
result for arbitrary `x`.

Now add the range requirement for a return onto

```text
D = { (Y P, Y Q) : Y closed }.
```

For every closed pair `(x₀,x₁)`, the range law supplies a `Y` with
`(sub x (r 0), sub x (r 1)) = (Y P,Y Q)`. `exact` turns the left side into
`(x₀,x₁)`, so every closed pair would have to belong to `D`. Equivalently,
`Diagonal.noReturn` gives an immediate contradiction from any witness `w`
which is not readable as `(Y P,Y Q)`.

Therefore, if the paired-spectrum construction proves that an unlisted
individually `P`-fixed value `P'` paired with a `Q`-fixed value `Q'` is outside
the **joint** image `D`, then `w=(P',Q')` is exactly the missing reading and
the proposed return is impossible. The phrase “unlisted `P'`” by itself is
not enough: one must establish `¬∃Y, (Y P,Y Q) =β (P',Q')`. A shared closed
reader could in principle map the two inputs to those two outputs unless the
paired-spectrum recovery/separation lemma rules it out.

## Consequence for `S ∘ R`

Let `S(x,y) = (P x,Q y)`. If `R` really retracted all closed inputs onto
`D`, fixed every member of `D`, and every member of `D` were individually
fixed by the corresponding component, then the fixed points of `S ∘ R` would
be exactly `D`:

* `d ∈ D` gives `R d = d` and `S d = d`;
* if `S(R x) = x`, then `R x ∈ D` and `S(R x)=R x`, hence `x=R x∈D`.

Thus a co-singleton `W` giving exactly two separated joint readings would
indeed yield exactly two fixed classes **if** such an `R` existed and the
paired-spectrum record has exhaustive two-class coverage. But `Diagonal.exact`
shows that the same `R` would be the identity on all pair inputs, forcing its
range to contain every pair. In that case `S ∘ R` has the componentwise
Cartesian fixed set, as the independent `pairFixedIff` control states, and
any additional individually fixed `P'` together with a `Q` fixed point yields
an additional fixed pair.

So the proposed finite count is conditional on the impossible return. The
diagonal result rules out this particular “joint readings plus three anchors”
route; it does not rule out a non-retracting or non-recoverable coupling.
