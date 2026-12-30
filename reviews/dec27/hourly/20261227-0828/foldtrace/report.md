# Scott-index fold trace

H27-0828, private review for #150 on clean base
`2d6fe3160a8816a06a16f183d0a870122a509a89`. The installation hash for
`LB/candidate-v2.md` is `7c1fb9bb27714d08e006796d345c8acbd4b51fa22e254ca4fd729401ad86043c`.
No repository files, issues, branches, builds or external writes were changed.

## Question

Can a single decorated Scott index be consumed by the actual compiler and
leave an arbitrarily long chain of live boxes on distinct `F_K` fields? This
is the possible exception to the one-component argument at the switched list.
I tested the generic Scott fold first, then compared the result with the
literal `loop`, `qn`, `quote`, `trans`, and `shell` equations in v2.

## Generic fold control

The v2 loop is

```text
loop n f x = n x (lambda k. f (loop k f x)).
```

I wrote an exact finite metadata model in [scott_fold.py](../../../../../experiments/dec27/hourly/20261227-0828/foldtrace/scott_fold.py).
Scott zero is `lambda z s.z`, and successor is `lambda z s.s n`. The model
uses the project convention that a box crossed in operator position remains
around the contractum with `live = false`.

There is a real generic counterexample to any blanket claim that a Scott fold
cannot create a vertical chain. If each successor body is annotated as

```text
lambda z s. Box_i(s n),
```

then the fold gives

```text
Box_(n-1)(F (Box_(n-2)(F (... (Box_0(F P))...))))
```

with all `n` boxes live. The script checks this for `n = 1,...,7`. Therefore a
proof based only on the fact that the source is a Scott numeral would be
wrong. The annotations must be shown to have a permitted residual origin.

The two source positions that are actually available from a decorated
numeral behave differently.

* A box around the whole successor constructor is crossed when that
  constructor is used as the Scott operator. The output has one box per
  level, but all are broken.
* A box around the predecessor argument in `s (Box_i n)` is crossed at the
  next recursive call `loop (Box_i n) f x`. Again all boxes are broken.

The model prints, for every tested `n`, `root/arg live=0` and
`body live=n`. The live case is exactly the `Box_i(s n)` annotation and does
not arise from a selected beta redex in a normalized successor.

## Why the live generic counterexample is unavailable in v2

The literal numeral constructor is the normal term

```text
S n = lambda e c. c n
```

Its application `c n` has a variable operator and its predecessor is a
normal numeral. No beta redex occurs at that body position, so the marker
introduction rule cannot place a live box around `c n`. A box introduced at an
enclosing redex either remains outside the entire numeral or crosses when the
numeral is used as an operator. A box introduced around a supplied predecessor
is crossed by the recursive `loop` call. Capture-avoiding substitution lifts
the existing mark scope but does not create a fresh live box at the unmarked
`c n` application. The same applies to the actual `num` helper, which is the
de Bruijn spelling of this constructor.

This remains true after the case handler is supplied. Then `c n` may become a
redex `(lambda k. F (loop k f x)) n`, but a box introduced at that pre-round
redex is crossed by the lambda operator and is immediately `live = false` in
the marker calculus. Its contractum is already an `F` field with a zero/root
active operator, so there is no later selected redex at which to introduce a
new live box around that field. The live body annotation in the generic
counterexample is therefore a post-contraction annotation with no permitted
selected-redex origin.

This is the key residual-origin restriction. The generic body-annotated fold
is a valid semantic warning, while the actual normalized index has no source
event at the only position where such a chain could remain live.

## Literal handlers

The relevant v2 clauses are in `candidate-v2.md` lines 182, 249--254 and
267--270.

```text
qn n = n (dbl v1) (lambda k. dbl (A var (qn k)))
quote t = t ... (lambda n. tpl (A v2 (qn n))) ...
trans t = t ... (lambda n. A (A (V n) proj) proj) ...
shell d t = t V ...
```

Each Scott input occurrence is used once by `qn`, once by the variable case
of `quote`, and once by the variable case of `trans`. The lambda and
application cases recurse once per syntax child. `shell` only recurses on
the quoted syntax and carries its depth parameter. None of these handlers
creates an annotation around a case-result application. A copied input
occurrence can produce copied output occurrences, but those are separate
branches, not a nested chain from one source occurrence.

The outer `loop` and `seek` calls can copy an index into several control
arguments. That does not repair the missing body annotation. Each copy is
consumed at its own Scott operator, and any surviving copy is an independent
branch. A chain of distinct fields requires one live box at each recursive
case result, which the actual handlers never manufacture.

The project’s existing v2 checker passed both actual quotation/translation
and controller-filler suites

```text
python3.12 check_v2.py
PASS shortlex, data quotation, translation, shell, marked paths, budget,
open field and decoder. Machine ticks 1702811
PASS actual controller fillers, toy field gate, both approved packets,
sextuple controls. Total ticks 1781172
```

Those checks have no marker metadata, so they validate the literal handlers,
not the residual-origin lemma. The generic control is the independent
falsifier for over-broad Scott arguments.

## Verdict and remaining implication

**Conditional obstruction.** A marked Scott index cannot create the needed
live vertical chain through `loop`, `qn`, `quote`, `trans`, or `shell` unless
the comparison supplies a live box already at a normalized constructor body
`c n`. The v2 marker calculus has no permitted selected-redex origin for that
position. A single index may still be copied to multiple outputs, so this
does not identify the copies or complete #150. The missing global step is to
connect every actual selected box in the switched comparison to the permitted
residual origins above, including pending `Raw` payloads. This result is an
ordinary conditional argument, not a solution of Q001.

Scope released at 08:xx London, 27 December 2026.
