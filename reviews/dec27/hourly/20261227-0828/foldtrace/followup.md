# Foldtrace follow-up

H27-0828, private reassessment on clean base
`2d6fe3160a8816a06a16f183d0a870122a509a89`. Literal v2 is
`LB/candidate-v2.md`, SHA-256
`7c1fb9bb27714d08e006796d345c8acbd4b51fa22e254ca4fd729401ad86043c`.
Only this private follow-up is added. No repository files, issues, branches,
or external messages were changed.

## Correction

The earlier residual-origin claim was too strong. A later normal case body can
carry a live box introduced at an earlier written cut:

```text
lambda z s. Box_i((lambda v.v) (s n))
  ->region lambda z s. Box_i(s n).
```

The contraction occurs inside the box, so it does not cross the box boundary.
When that successor is then called by
`loop n f x = n x (lambda k. f (loop k f x))`, the box remains live around
`f (loop n f x)`. Repeating this at marked levels gives a live vertical tower.
The same applies to a normal field obtained from an earlier marked redex.

`scott_fold.py` checks this for `n=1,...,7`: root and predecessor-argument
boxes are broken as Scott operators, while the earlier-identity-redex boxes
give `n` live boxes. Thus normality at the later cut does not establish an
origin restriction. The old report's sentence asserting that no such origin
exists is withdrawn.

## Literal v2 path

Assume marks only on numeral input nodes and no mark on `E`.

* In `dispatch`, `i` is used as the `seek` target, the initial fuel, and the
  `check/send` budget parameter. `seek` uses the first two copies only in
  `eq i j` and `le i j`; with clean whole alternatives, these selectors can
  leave at most a flag around the selected whole result, not inside a word or
  syntax field.
* `send` uses the third copy in the `meet` threshold and in
  `loop (S i) (f c) x`. The latter is a genuine carrier. Arbitrary live body
  marks on the numeral can produce, before output consumption,

  ```text
  (f c) (Box_(n-1) ((f c) (... Box_0 ((f c) x) ...))).
  ```

  This survives for the retaining projection `pi`. The actual `controls()`
  sides are `pi` and `sigma`; `sigma` discards the loop branch in favor of
  `default (f c)`. A failed `and` also discards the packet.
* `packet c y = lambda h.h c y` carries the retaining result as an operand.
  A partially applied `out` does not itself consume that operand. Therefore
  the pre-fold tower cannot be excluded merely by citing `out`.

## Full fold boundary

If the syntax data tree is deliberately computed first and **all** of it is
then consumed by `fold`, no live `i`-derived mark remains at the folded output.
This uses a local structural induction, not the invalid origin argument.

* A box around a complete `V`, `L`, or `A` node is crossed when `fold` applies
  that node to its handlers.
* `A` and `L` recurse into every child, so nested field boxes are reached.
* At `V n`, `fold` calls `nth xs n`; a box around `n` is used as the Scott
  operator and becomes broken there.

Thus the loop can expose an arbitrarily long live stack before fold, but a
complete fold kills each member at a constructor or numeric-index read. This
requires that the relevant nested syntax tree really is the fold input. If
`out` is left partial and returns a packet handler result without subsequently
folding that payload, the pre-fold survival statement still applies.

Checks already run:

```text
python3.12 -I .../foldtrace/scott_fold.py
python3.12 .../20261227-0828/central/check.py
cd swarm/LB
python3.12 check_v2.py
```

The first shows the corrected live towers, the second shows pre-fold flags
but `after fold 0` for all tested loop sizes and `live=0` for both send sides,
and the sealed v2 checker passes both suites. Revised verdict: the old blanket
Scott obstruction is false; the narrower no-survivor result is conditional on
reaching a complete syntax-data fold. This is not a solution of Q001 or #150.
