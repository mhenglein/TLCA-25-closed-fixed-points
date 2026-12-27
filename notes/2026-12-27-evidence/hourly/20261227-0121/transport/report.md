# H27-0121 transport report

27 December 2026 · private read-only scope · base `origin/main`
`2d6fe3160a8816a06a16f183d0a870122a509a89`

## Question and verdict

Let `h = a(x)`, `a(U) = h + d`, and let `B0 : x ⇒^q U` be the right-arm
restriction of a minimizing literal trial.  For a shortest `h`-reading `S` of
`x`, let `b(S)` be the historical number of old-opening starts in the residual
projection through `B0`.  A pending start is counted after its prescribed
completion.  This is a count on the projected history, not a count of marks
which survive in the final display.

Under the existing residual-tile, old-opening-completion, and literal-depth
lemmas, the following is proved:

    d ≤ b(S) ≤ ceil(q/8).                                      (1)

The lower bound uses the completed projected prefix: `b(S)` starts give `U` a
literal reading of depth `h+b(S)`, so minimality of `a(U)=h+d` gives `d≤b(S)`.
The upper bound is the eight-round supply bound: at most one old start can be
completed per eight rounds of `B0`, including one unfinished start at the
boundary.  This is exactly the triangle/height estimate in
`notes/resolution/heights.md` and the completion clause in
`notes/resolution/padded-minimum.md`.

Consequences:

* If `d = ceil(q/8)`, then **every** shortest `h`-reading `S` has
  `b(S)=d`.  Its projected path can be stopped after completing those starts;
  the endpoint has literal depth `h+d=a(U)`, hence is a shortest reading of
  `U`.  This includes the saturated `q≤8,d=1` case.
* If `q≤8`, then `d∈{0,1}`.  For `d=1` the preceding saturation argument
  applies.  For `d=0`, choose any shortest reading `V` of `U` and take
  `S := B0;V`.  Since `a(U)=a(x)=h`, this is an `h`-reading of `x`; projecting
  this same history across `B0` makes the common `B0` prefix cancel, so
  `b(S)=0`, and `V` itself is a shortest `U`-reading.  Thus the requested
  existence statement holds for all `q≤8`.
* For arbitrary `q`, the statement is therefore established whenever
  `d=ceil(q/8)` (and also when `d=0` by the self-projection construction).
  For `q>8` and `0<d<ceil(q/8)`, (1) leaves room for every shortest reading
  to have an extra historical start.  I found no proof that a shortest
  reading with `b(S)=d` must exist, and no literal λ-term counterexample.
  Status of this subcase remains `UNKNOWN`.

The first falsifier for the remaining subcase is a neutral step after a height
jump which forces all shortest `x`-reading projections to take an extra
historical start before the projected endpoint can be completed.  A neutral
step may change the displayed lineage, but this does not refute the saturated
result: the relevant invariant is `b(S)`, not survival of a chosen final mark.

## Why the bounds are sound and what they do not prove

The field notes state that a recorded reading of depth `l` through `t` rounds
retains its old sites and can complete at most `ceil(t/8)` extra old levels;
they also state `a(y) ≤ a(y') ≤ a(y)+ceil(t/8)` for `y ⇒^t y'`.  Applying the
same residual rectangle to a shortest `S` and `B0`, then stopping after each
completed start, gives the two sides of (1).  No claim about the final
survival of the selected syntactic occurrence is needed.

The residual projection remains path-specific.  Overlapping selections cancel
only inside one fixed residual tile; confluence supplies common reducts but
does not identify endpoint projections from two unrelated histories.  The old
closed operand persists under the neutral pair head, but that occurrence
invariant alone does not let one delete an extra historical start when
`d<ceil(q/8)`.  The missing general lemma is one of:

1. choose a shortest `S` minimizing `b(S)` and prove `b(S)≤d`; or
2. show that an extra start can be removed while preserving a shortest
   endpoint and the residual rectangle.

Neither follows from height monotonicity, confluence, or the triangle bound
alone.  The stronger assertion “a chosen old mark survives in the final
display” is unnecessary and is not claimed.

## Focused tests

1. **Height arithmetic.**  A private Lean test proves
   `d≤ceil(q/8)` and, if `q≤8`, `d≤1` from the field height triangle.  It
   compiles with no `sorry` declarations.
2. **Zero gap.**  The explicit `S=B0;V` self-projection gives `b=0` and a
   shortest `U` reading whenever `d=0`.
3. **Saturation.**  The sandwich `d≤b≤ceil(q/8)` gives `b=d` for every
   shortest `S` when `d` is maximal; no cancellation or mark-liveness claim is
   used.
4. **Neutral/lineage control.**  A finite confluent abstract residual graph
   with `q=8,h=1,d=1` has one historical start (`b=1`) but zero surviving final
   marks after a neutral step.  This passes the saturated theorem and shows why
   final-mark counting is the wrong invariant.  It is not a λ-calculus
   counterexample and does not challenge the result above.
5. **General submaximal gap.**  No literal control found a case with
   `0<d<ceil(q/8)` and forced `b>d`; this remains the next falsification test.

## Evidence and limits

Lean command:

```text
python3.12 swarm/lean-slot.py \
  < hourly/20261227-0121/transport/private.lean \
  > hourly/20261227-0121/transport/private.log 2>&1
```

Result: `PASS`; Lean 4.33.1 helper; no `sorryAx` (reported dependencies are
`propext` and `Quot.sound`).  Python control:

```text
python3.12 -B transport_model.py
```

Result: `PASS saturated historical-start control`, with
`q=8,h=1,d=1,ceil(q/8)=1,historical_starts=1,surviving_old_marks=0`.

SHA-256:

```text
private.lean       b35a1ed9a063cdea18b1aff86d850ef656d2d08b0ba130129a00a148bb09f093
private.log        d3a2408e509e382ff0bb0ff339d0a42840c359aed3887ee69b944783f429ad41
transport_model.py 7468c4a3df4a2f158039437e92662bada4be2cf525a1cac5dfcc8796b3bcdd53
```

No repository files, branches, builds, publication or external messages were
changed.  The private scratch path is released; no ownership is retained.
