# One marked source, two incompatible argument lists

## Question

Can two descendants of one physical source occurrence be assigned one common
closed argument list merely because their final field syntax agrees? Can a
marked source be copied, retain its provenance at both endpoint roots, and
still receive different actual call arguments?

## Decisive closed counterexample

Use the closed de Bruijn terms

```text
I       = λa.a
K₁      = λu.λw.u
K₂      = λu.λw.w
C       = I
S       = λu.(λa.C) u
T       = (λx. (x I) (x K₂)) S
```

Mark the single inner application `(λa.C) u` at path `10` inside the one
source occurrence `S`. The ordered-history reducer first contracts the root
of `T`, copying that marked application into two descendants. It then calls
the first copy with `I` and the second with `K₂`:

```text
T
→ (S I) (S K₂)
→ ((λa.C) I) ((λa.C) K₂)
→ C C
```

The two marked inner applications are at residual paths `000` and `100` after
the source copy. Their actual argument lists are `[I]` and `[K₂]`. Because
`I` and `K₂` are distinct beta-normal forms, no one closed term `D` can make
both immediate source outputs `(λa.C) I` and `(λa.C) K₂` by the same `S D`
call. The calls are genuinely incompatible at the source cut.

The source mark survives. Under the ordered `R/A` history update, both final
`C` roots contain the same passive mark `999999`, and the final syntax is
literally the identical application `C C`. Thus the counterexample has one
physical marked source, two copied descendants, the same endpoint syntax and
surviving provenance at both endpoints. The two endpoint words have the same
structural route shape, with the same sequence of `R` and `A` brackets around
the source mark, even though their ordinary node labels differ. This is not
the earlier weaker erasing example where the source mark disappeared.

The reducer prints these two endpoint words as

```text
(3, R(4, A(1), 12), 13, 999999, R(14), 15)
(7, R(8, A(1), 12), 13, 999999, R(14), 15)
```

The numeric labels differ because the roots are distinct physical copies, but
the bracket route and source mark are identical.

## What this refutes

It refutes the shortcut of replacing the two copy-specific arguments with one
common argument list based on the endpoint field syntax. A common trace would
have to retain `[I]` for the left call and `[K₂]` for the right call. The
history marks identify both descendants but do not identify their arguments.
The result applies directly to a residual square that copies an open or
closed host before the two arms make separate calls. The two endpoint words
also differ in their preceding ordinary labels, as expected for distinct
physical roots, while carrying the same source mark.

## What this does not refute

The source `S` is closed, so its external substitution is trivially common.
I did not find a valid beta term where two genuine descendants of one source
occurrence receive different external closed substitutions. In ordinary
capture-avoiding beta copying, free variables retain their original binding
ancestry, up to lifting. Separate inner reductions can still demand different
actual call arguments as above. Therefore a common-substitution statement
could be true with a separately proved residual-ancestry lemma, but it does
not imply a common argument list and cannot be inferred from equal endpoints.

The safe formulation for H27-0524 is the one already used in `direct.md`.
Each copied descendant gets its own closed witness, argument list and trace.
No uniformity across copies is assumed. The counterexample does not by itself
settle Q001 or the full v2 installation.

## Reproducibility

```text
python3.12 -IB copy_arguments.py
one marked source occurrence: inner path 10
different copy arguments: I and K_right
marked endpoint roots: True True
same R/A route shape: True
identical endpoint syntax: True
```

Source SHA-256 is `2a204d4364b3ba57a803a0418b58723fa838a5955638167747f0da1e0c112005`.
The output log SHA-256 is `6f6adeeb4473c4eed4577f58c400147efe3a3f069c5d23427537116666c8448b`.
Python is 3.12.5. No full installation was run.

## Release

The copied-source assignment is complete and released. No repository files,
branches, external systems, or publication material were changed.
