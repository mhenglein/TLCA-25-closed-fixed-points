# Arity and p=9 phase audit

## Verdict

The local arity implication is **correct with the stated hypotheses**, and
there is no off-by-one in `Supply.required`:

```lean
Via (root t) (p ++ (true :: rs k)) z
```

means an `A` followed by exactly `k` `R` brackets because `rs k` has length
`k`. `Supply.required` returns a closed environment and a list of exactly
`k` closed arguments whose fed source reduces to a lambda
`lam w f` with `¬ Miss 0 f`. Here `¬ Miss 0 f` means a syntactic occurrence
of the immediate lambda's de-Bruijn binder in its body; it is not, by itself,
a claim that the binder is semantically demanded after every later reduction.
The current combined Lean output reports `Supply.required` without
`sorryAx`.

The global graph application remains conditional. A site must have the
`Acts`/`AllAct` premise (or obtain it through `Supply.freshAll` from a
tracked direct source and `Flat` labels), and the route must be at the root
word of that actual site. Merely seeing an `A R^k` string in an arbitrary
printed word does not give the closed-instance conclusion.

## Three checks

### 1. `k=0` and `k=1`

For `k=0`, `rs 0=[]`, so the route is exactly `p ++ [true]` and the result
has an empty feed list. For `k=1`, the route is `p ++ [true,false]` and
`Shot.more` contributes one closed argument. The `spine` induction in
`Arity.lean` increments the feed length once per `Shot.more`, so the claimed
`k` is neither `k+1` nor `k-1`.

### 2. Stopping threshold

For p=9, stop the backward walk only at

```text
p + q + 8 = 9 + q + 8.
```

If the consumed alpha suffix has length `a ≤ p` and the current full route
has length `D > p+q+8`, the preceding fresh prefix has

```text
D - a > q + 8.
```

That margin is sufficient to retain the initial `R` plus the phase context
needed before the `A R^k` cut, including the X case with `k=5`. The old
`p+q+1` cut only guarantees a prefix greater than `q+1`; it does not provide
this eight-symbol phase margin. `Supply.windowRoom` and
`RepeatExit.spineAllowance` use the new `+8` arithmetic.

The integration must nevertheless update the walk itself. The older
`Vertical.noBound`/`Nine.frequency` declarations and `central/graph.md` still
show the old cut `p+q+1` in the current scratch input. The new arithmetic
does not retroactively change a walk that was allowed to stop in the interval
`(p+q+1, p+q+8]`; the route-to-arity conclusion is valid only after the cut
and its frequency bound are changed consistently.

### 3. Mixed-boundary count

The pure p=9 tables are correct:

```text
X = A R R R R R A A : 0,0,1,2,3,4,5,0
Y = A R R A R R A A : 0,0,1,2,0,1,2,0
```

The earlier expectation that only two mixed pairs exist is false. At mixed
offsets 3 through 6, the two boundary orientations give these eight possible
extra `(nine-letter window, k)` pairs:

```text
i=3: (ARRAAARRR,2)   or (RRRAAARRA,2)
i=4: (RRAAARRAR,3)   or (RRAAARRRR,0)
i=5: (RAAARRARR,4)   or (RAAARRRRR,1)
i=6: (AAARRARRA,5)   or (AAARRRRRA,2)
```

Each is distinct from the 16 pure pairs. At offsets 4--6, several window
strings also occur in the pure family but with the opposite arity, e.g.
`RRAAARRAR` has pure arity 0 and mixed arity 3, while `RAAARRARR` has pure
arity 1 and mixed arity 4. The corrected local replay finds 24 total possible
pairs. The compiled `Needs.twenty` lemma proves the precise consequence:
all 16 pure pairs plus **one orientation at each mixed offset 3,4,5,6** give
20 distinct qualifying pairs.

This is a stronger premise than the older phase note's “at least one of two
mixed words” statement, which by itself only supplies one mixed offset and
cannot imply 20. The graph proof must establish the four mixed disjunctions
`Q(mix i true) ∨ Q(mix i false)` for every `i=3,…,6`; the arity/counting
lemma then supplies the 20-pair conclusion.

## Handoff

The checked implication is therefore a conditional PASS:

* `A R^k` at a genuine eligible site yields a closed source instance feeding
  exactly `k` closed arguments to a lambda with an immediate-binder use;
* p=9 pure offsets use the listed k values;
* the corrected mixed bookkeeping supports 20, not the earlier 17/18 count,
  provided one mixed orientation is proved at each offset 3--6;
* the walk cut must be raised to `p+q+8` everywhere before using the
  eight-symbol margin.

No repository files or external state were changed. This scoped audit is
released.
