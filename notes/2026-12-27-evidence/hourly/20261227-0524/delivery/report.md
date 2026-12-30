# H27-0524 delivery provenance review

## Question

Can the free-delivery square force a marked chain which reaches a reduct of
`F_e^(w+1)(x_w)` to be the first `w+1` old sites of the level-`w` print? The
same question for the back is whether a free continuation meeting a reduct of
`b(e)` fixes its provenance.

## Result

The requested provenance implication is false under the current installation
assumptions. Free projection gives a common residual and preserves a protected
field spine, but it does not identify which approved packet supplied that
spine. An earlier approved packet can preload the missing fields in its closed
input.

Take `r < w`. Suppose the key `e` has a closed fixed input `x_w`, so that

```
F_e(x_w) =β x_w.
```

The closed input

```
x_r := F_e^(w-r)(x_w)
```

is also fixed at the same key. If the record with index `r` and input `x_r`
is approved, its literal front packet is

```
F_e^(r+1)(x_r)
  = F_e^(r+1)(F_e^(w-r)(x_w))
  = F_e^(w+1)(x_w)
```

as syntax, with the usual right-associated unary iteration. Its zero-length
free continuation already meets the target. Thus all `w+1` field roots can
come from an earlier print plus a preloaded input. None of the roots is forced
to be one of the first `w+1` old sites in the level-`w` residual grid. This is
not a bounded-search counterexample. It is a structural counterexample family
whenever the two indicated records are admitted.

The family also explains the precise remaining statement. In a protected
field spine, a free step cannot create or remove a whole `F_e` root. The root
operator is the zero `Ω`, and external substitutions cannot cross the marked
old wrapper. Therefore a free continuation to a reduct of a target with
`w+1` protected roots forces the source occurrence to have exactly `w+1`
protected roots. It does not force the roots to have been created by the level
`w` print. An earlier print at index `r` is possible exactly when its input
already contributes `w-r` roots, as above. Excluding this requires a new
hypothesis such as a root-free input certificate or a minimum/height inequality
that rules out preloaded spines. Neither is present in the current v2 gate.

## The back

`b(e) = R_e R_e` is more rigid for a different reason. Its root operator and
operand each begin with exactly one lambda, so opening the root is not a free
contraction under the definition used by the delivery proof. A free square can
transport an occurrence of the literal `b(e)` and can reduce inside protected
components, but it does not justify a free provenance claim for the field
`F_e(b(e))` obtained by opening that root. Any argument that follows a marked
chain through this opening needs a separate ordinary residual proof. The same
earlier-print switch remains possible at the opaque `b(e)` packet itself.

## Sharp conditional lemma

For a protected marked occurrence, the valid conclusion is therefore:

1. The source and target have the same number of retained whole `F_e` roots
   along the marked spine.
2. The source occurrence is either the original wrapper or a raw print. In the
   raw-print case at index `r`, the packet's input must carry exactly `w-r`
   additional roots to reach a target with `w+1` roots.
3. If a separate certificate says that the input at every earlier approved
   packet has no such root spine, then `r=w` follows and the first `w+1` roots
   are the level-`w` roots. The current delivery and pending-index invariant
   do not supply that certificate.

The existing free-projection result is still useful for ordered labels and
common endpoints. It cannot be upgraded to source-site identity by itself.

## Checks and limits

This is an ordinary symbolic check against the definitions in
`notes/resolution/heights.md` and `notes/resolution/retained-key.md`. No
repository files, formal declarations, or installation data were changed.
No full self-enumeration was run. The counterexample family is conditional on
the two preloaded-input records being approved, which is exactly the missing
gate fact a future minimum argument would have to establish or exclude.

Status: **FAIL for exact first-site provenance; PASS for root-count invariance
under a protected free spine; PENDING for any global exclusion of preloaded
earlier prints.**

## Follow-up review of the schedule refutation

The proposed schedule argument does refute the concrete preloaded family for
the sealed v2 enumeration, provided the stated maintained-right-arm invariant
is used. The earlier symbolic switch omitted this schedule fact.

The term code is prefix-free. A plain application starts with `10`, while a
selected application starts with `11`. The complete record has the fields
`p,q,c,x,a,b,T` and no suffix after `T`. With the prefix before `T` fixed, the
marked source scripts determine their endpoint `T` uniquely. Consequently a
different approved record of the same length cannot first differ inside `T`.
For a later approved record `w`, either its first difference from `v` is before
`T`, or it is longer. Every same-length word obtained from `v` by replacing the
`T` suffix with a word beginning `11` therefore lies strictly between `v` and
`w`. There are exactly `2^(|T_v|-2)` such words. They are rejected by the
`plain T` check, but the schedule consumes rejected words and skips no rank.
The padding rule can only increase the index gap, so

```
w - v > 2^(|T_v|-2).
```

Now suppose the earlier packet used `x_v = F_e^(w-v)(x_w)` literally. The
maintained right arm keeps the original old wrapper once, and each nested
`F_e` root is an application headed by the zero `Ω`. No contraction can consume
one of these roots, and the protected wrapper does not erase the old child.
Thus all `w-v` preloaded roots occur in the plain endpoint `T_v`. Each root
costs at least the two-bit application prefix `10`. The outer field from the
right arm supplies one additional application root, so

```
|T_v| >= 2((w-v)+1).
```

Combining the two inequalities gives `w-v > 2^(|T_v|-2) >= 2^(w-v)`, which is
impossible for every positive `w-v`. The exact symbolic switch is therefore
not realizable by two approved rows of this schedule.

This does not yet prove that every marked chain comes from its same-level
packet. It closes the specific earlier-print switch only when the input's
preloaded roots are literal and the right-arm persistence invariant applies.
An earlier print could still differ in key or in a nonliteral β-equivalent
input unless a corresponding height or encoding bound is supplied. The back
remains separate: `b(e)=R_eR_e` is not a free redex because its operator and
operand each begin with one lambda. A free continuation can transport the
opaque `b(e)` occurrence, but opening it to `F_e(b(e))` requires an ordinary
residual argument.

The schedule review is therefore **PASS against the literal preloaded-input
counterexample, PENDING for full delivery provenance**. The first report's
FAIL applies to the unrestricted abstract installation and should not be read
as a counterexample to the sealed v2 schedule.
