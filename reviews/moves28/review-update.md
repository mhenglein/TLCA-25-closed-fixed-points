# InspectW25: wcarrier25 §3 follow-up

Date: 2026-12-28

This is a separate follow-up to `read.md`; the first review is unchanged.
I read `lead/wcarrier25.md` §§2–3 and the newly supplied `lead/Pull10.src`.

## Verdict

The two deductions in `wcarrier25.md` have different status:

1. The equal-length collision deduction is correct **given** the stated
   variablewise projection of root-cover §1.  It must use `peelMany` on the
   one open term with fresh variable suffixes, exactly as Pull10 does.  It
   must not use `sameStack` to compare the two differently filled suffixes.

2. The unequal-length extension is false, even for an uncovered identity
   focus with an exact decoder.  Pull10's `shorter` gives the sharp control.

## Why the equal-length proof works

For a pair of equal-length stacks, `Pull10.Simultaneous` is the exact premise
needed from ordinary root-cover §1:

```
Zeroes a, Zeroes b, (forall i, not Beta (a i) (b i)),
Beta (sub a m) (sub b m)  ->  forall i, Roof i m.
```

`freeze` first replaces coordinates that are already beta-equal by a common
closed representative and leaves each genuinely different coordinate as a
fresh variable.  It applies `Simultaneous` to the transformed term, then uses
`pullRoof` to recover the original distinguished name.  `funnel` packages the
fresh variables as the suffix of one open term
`J x z_1 ... z_k`.  The `z_i` are variables and hence inert.  The required
removal is therefore exactly

```
peelMany (inertVar for each z_i) :
  Roof () (J x z_1 ... z_k) -> Roof () (J x).
```

This is the right direction: the suffix is removed from one term after the
cover has been obtained.  `sameStack` only says that appending the *same*
inert closed suffix preserves an already-existing `Roof`; it cannot compare
the two original stacks with different entries and is not the argument here.

`Pull10.noCollision` then combines `funnel` with `visible (ps := [])`.  Its
scope is precise: it assumes `Simultaneous` and two readbacks at
`J omegaTerm` and `J ident`; it does not silently prove `Simultaneous` from
the imported Lean library.  Thus the ordinary root-cover theorem still has
to be accepted in the `Roof` formulation (or a bridge from its `Shield`
form must be supplied), but the projection/removal deduction itself is
sound under that premise.

## Unequal-length control

Take `J = ident`, `a = omegaTerm`, `b = omegaTerm · omegaTerm`, and put one
extra suffix `omegaTerm` on the `a` side:

```
J a omegaTerm = I Omega Omega =beta Omega Omega
J b           = I (Omega Omega) =beta Omega Omega.
```

The two zeros are inequivalent (`Bohm.sameViewsNotBeta` / rigid-shape
argument), while the open focus `J x = I x` is uncovered.  Moreover `L = I`
is an exact decoder at both probes: `I (J x) =beta x`.  Thus unequal lengths
cannot be added to the no-collision theorem, even with the decoder premise.

I retained a strict Lean control for this exact equality and inequivalence
in `unequal_I_control.src`; the repaired combined replay passed.  The first
mis-instantiated root-step attempt is retained as
`unequal_I_control.failed.src` and `controls.failed.strict.log`.

The identity anti-`Roof` control is separately in `identity_control.src` and
also passed in that replay.  Its initial failed root-step spelling is kept in
`identity_control.failed.src`.

## Consequence for the W25 handoff

The equal-length statement can be handed off as conditional on the explicit
`Simultaneous`/root-cover premise.  The sharp unequal example should be
recorded as a boundary, not treated as an unresolved arity gap: no theorem
for unequal lengths is possible at this level of generality.  The remaining
bridge is only the ordinary/formal identification of root-cover §1's cover
predicate with Pull10's `Roof` premise; `peelMany` is already the correct
suffix-removal mechanism once that bridge is available.

## Evidence

* Strict replay of `Pull10.src`: existing `lead/Pull10.log`, exit 0.
* Strict replay of `Pull6.src`, `Outlet4.src`, and `Role4.src`: private
  `Pull6.strict.log`, `Outlet4.strict.log`, `Role4.strict.log`, all exit 0.
* Repaired controls: private `controls.strict.log`, exit 0.

No repository or GitHub files were changed.
