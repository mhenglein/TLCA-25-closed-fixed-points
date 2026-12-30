# H27-0524 · An exposed branch cannot be a minimizing carrier

Private follow-up to [#150/8112804451](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8112804451), on base `2d6fe3160a8816a06a16f183d0a870122a509a89`. No repository, branch, issue, publication, or installation files changed.

## Question and first falsifier

The previous delayed carrier kept its parameter under `Z Z t`, so the growing
`H^j(P)` copies could not reach a visible field root. I tested the smallest
repair that exposes one copy while retaining another growing copy. Let

```
H(t)       = F_K^m(t),       m >= 1
pair(a,b)  = lambda s. s a b
C_0(t)     = t
C_(r+1)(t) = pair(t I, C_r(H(t))).
```

The first component is an operator occurrence of the parameter. The second
component carries the old hidden growth. An outer context can retain both
components, for example by applying the pair to a constructor that keeps its
two arguments. This is a genuine beta term, unlike a word-only duplicate.

At `t=P`, the first component has the free delivery

```
P I  ->*  F_K(P) I,
```

using the same literal free reductions that deliver the first K-field in the
v2 construction. The other component can independently follow

```
H(P) ->* H^2(P) ->* ... .
```

Thus a finite `C_r(P)` really can keep an exposed component and a growing
component in the same residual extension. This defeats any argument based
only on raw syntax growth or on the existence of a single hidden parameter.

## Why it does not supply a minimizing counterexample

The exposed component creates a cheaper projection. The pair is a disjoint
context, so perform the free `P I ->* F_K(P) I` reductions only in the first
component and leave every `H(P)` component idle. The result contains the
literal K-equivalent field root while the hidden branch has not paid for any
of its growth. Under the merger premise, the old field-floor argument applies
to this projection exactly as it does to the three free R supplies in the
delayed control. The enclosing old depth is forced to the minimum-front level
`L`.

For a row with record index `i`, this gives the same score obstruction already
identified for the deposited control. Its forward score is at least `i+L`,
where the selected minimum has score `L-2`. The dormant branch does not lower
the score because beta-equivalence does not turn the free projection into a
shorter forward delivery. Consequently this carrier is an adverse raw-growth
control, not a valid minimizing row.

The argument uses only the project free-square premise. If the proposed
operator occurrence is hidden under a redex that is not free, this exact
projection is unavailable and the test does not classify it. If every
occurrence of the parameter stays in argument position under the protected
zero/pair shapes, the open-return obstruction in `../20261227-0423/central/shield.md`
applies instead. This gives a useful local dichotomy for this family:

* direct free operator occurrence gives a low-cost K-field and violates the
  minimizing-height bound;
* protected argument-only occurrence can grow, but cannot expose a marked
  field root on the persistent path.

The remaining gap is a carrier whose first operator use is nonfree and whose
surviving field root is not protected by an open return. No such carrier was
found in five variants of the pair wrapper. This is a conditional obstruction,
not a proof of Q001 or a separation result.

## Checks and limits

The beta equations above are direct one-step/congruence calculations. The
free delivery premise is the one recorded in `notes/resolution/heights.md` and
the H27-0423 delayed-control checks. I did not materialize the v2 installation
or run a repository build. The construction is deliberately finite and can
still produce arbitrarily many exposed branches if the context duplicates the
parameter. What fails is its use as a genuine minimizing approval.

Next question: can a nonfree first operator use avoid both the free-field-floor
projection and the open-return shielding lemma while retaining the same marked
root in a common residual? That is the smallest remaining provenance gap.
