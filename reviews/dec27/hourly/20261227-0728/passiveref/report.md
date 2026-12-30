# Root-active host stress test

H27-0728, private review of the proposed host exclusion for #150. Base
`2d6fe3160a8816a06a16f183d0a870122a509a89`. Read the project rules, the
approved problem, `central/binding.md`, `central/geometry.md`, the v2 list
description, `heights.md` §4 and the earlier shielding and branch reviews. No
repository files, branches, issues, builds or external writes were changed.

## Verdict

**Conditional pass for a direct live field host, with an important generic
caveat.** The proposed exclusion is coherent when “host” means a node whose
word contributes directly to the root word of the protected paid field in the
actual displayed route, and when the v2 linear wrapper/no-erasure invariant is
instantiated. Root activity plus the no-free-variable-operator condition by
itself is insufficient in pure lambda calculus.

## Generic supplied-hole control

`counterexample.py` is a small named-term check in this directory. Let

```text
Δ = λu.u u,       Ω = Δ Δ,       W = Ω I,
R(b) = (λz.Ω) (W b),
D = λq.q q,       I = λi.i.
```

`R(b)` is open root-active. Its only free name `b` occurs as an operand, and
the root-redex path contracts to Ω. Every reduct has no free variable at an
operator head. Nevertheless the closed context

```text
(λb.(λa.a R(b)) D) I
  → (λa.a R(I)) D
  → D R(I)
  → R(I) R(I).
```

The body uses the supplied `a` once. Since `R(I)` has no abstraction reduct,
the last term is a display with a zero operator and still contains the two
copies of `W`. Thus the sentence that a supplied hole cannot create an
application around an old marked body is false as a generic lambda lemma,
even with one occurrence of the outer hole.

This is not a live-field counterexample. `W` is buried below the
root-erasing redex of the root-active `R`. No reduct of `R` exposes `W` as the
root of a display or as the direct root of a displayed paid field. The fresh
word at `W` remains an opaque descendant. A root-active ancestor can therefore
occur somewhere in a displayed syntax tree while failing to be a direct host
of the marked field root.

## Why the v2 route can exclude the direct host

For a selected old-line activation, the marker is placed before the written
round and the surviving paid field is a whole `H P` application with zero
operator. `binding.md` follows that specific application-to-lambda edge and
the lexical box through `BB → BM → i → l → d → j → r → s`. The live box is not
crossed as an operator, and the marker is required to occur directly in the
field-root word at the later protected display.

Consider a putative open root-active ancestor `R` of that direct host.

* If the open list binder is still visible, the displayed wrapper has the
  form `a [k,y]`. If `R` contains that wrapper as a subterm, then the reduct of
  `R` already has the free variable `a` as an immediate operator. This violates
  the stated hypothesis on `R`.
* If a closing substitution has replaced `a`, the generated application is
  outside `R`. Substitution can copy or erase the whole `R` region, and can
  prefix the copied root, but it does not pull an interior `H P` constructor
  through the root of `R`. Exposing the marked field at `R`'s root would give a
  display reduct of `R`, contradicting root activity. An application generated
  around `R` therefore leaves the marked field below an opaque ancestor, as in
  the generic control, and cannot make `R` a direct host of the field-root
  word.
* The fixed v2 list needs the sorted exterior invariant from `heights.md` §4.
  The old wrapper and tail occurrences are linear. The actual closed list
  uses its approved wrapper supply, and an exterior step can carry the old
  child once, copy or erase a complete marked region, or work inside it. It
  cannot use an interior marked field as an operator or extract its root word
  into a different wrapper. This is the premise that rules out treating the
  generic `D` control as an allowed list continuation.

The distinction matters. A whole `H P` field is a display headed by a zero,
so it is not root-active. A root-active term has no abstraction reduct and is
a zero in the “no abstraction” sense, but it has no display reduct. The proof
must keep those notions separate and must require direct liveness at the
protected field root. Mere syntactic containment of a marker under an
root-active term is not enough.

## Masked list

Replacing the incoming D-side wrapper by a fresh variable `w` gives a useful
mask, but the fact that `w` cannot itself be reduced does not prevent an
enclosing redex from erasing or duplicating the occurrence. The required
argument is the stronger v2 linearity statement. Open the list binder at a
fresh `a`, restore the actual D atom at `w`, and replay only exterior steps.
The old wrapper is used once, its neutral pair is not consumed, and the S-side
marked wrapper is disjoint. Under that invariant every restored step carries
the marked chain as a whole. A root-active subterm inside the masked atom is
removed from the host analysis. A root-active subterm outside it is subject to
the direct-root argument above.

Without the linear/no-erasure premise, the generic control shows that a free
hole can manufacture `R R` around an old root-active term. Therefore the
statement “w is free, so no enclosing erasure or duplication is possible” is
invalid. The correct claim is conditional on the actual list grammar and its
protected-wrapper residual lemma.

## Limits and next obligation

This review finds no counterexample under the following explicit premises.

1. The paid BB is a named selected residual below the original P, with the
   independent `x x` branch excluded.
2. Its field root survives on the specified S-side display, with a direct
   fresh marker in that root word.
3. The old-pair and v2 sorted-exterior invariants carry the selected wrapper
   once through every continuation being quantified over.
4. `R` has no free-variable operator in any of its reducts.

The result remains an ordinary conditional lemma. `Right.lean` and
`Witness.permanent` do not establish the v2 protected-chain/no-erasure
premise. A formal or ordinary proof must state that premise before converting
the marker chain into the all-continuations `visible` hypothesis. This local
pass does not solve Q001 or complete the #150 obstruction.

## Reproducibility

```text
python3.12 -IB counterexample.py
generic linear-hole control: R -> Ω, (λa.a R) D -> R R
R has no free-variable operator, while R R is a display
```

The script is a generic sanity check only. It is not a v2 installation test.
Scope released at 08:09 GMT on 27 December 2026.
