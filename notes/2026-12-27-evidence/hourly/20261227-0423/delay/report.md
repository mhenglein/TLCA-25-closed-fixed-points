# Three-supply delayed carrier probe

H27-0423 · private follow-up to #150/8111778685 · base
`2d6fe3160a8816a06a16f183d0a870122a509a89`. This is a finite adversarial
control only. It does not modify the v2 installation, and it is not a
minimizing approval or a counterexample to Q001.

## Construction and exact square

Use the same finite `H=F_K^2` and the same approved-front exterior as the
0324 deposited control. Replace the old closed-zero carrier

```
Z0 = λz d. z z H(d),       C0(t) = Z0 Z0 t
```

by

```
Z  = λz d s. z z H(d) s,
D(t) = λa. Z Z t a.
```

The three head reductions under `λa` are literal. They give

```
D(t) = λa. Z Z t a  →³  λa. Z Z H(t) a = D(H(t)).
```

The first redex is the `Z Z` inside the lambda body. The next two supply
`d` and `s`. This was checked on the actual finite tree, with the old ten
round payment script on the innermost P performed before the three R
supplies. Define `y_j = R R D(H^j(P)) I`, and use the same `Q` and printed
front as the earlier deposition. The horizontal path `A_j` opens the two H
layers at the P argument of `D` and then makes the three R supplies. The
vertical path `B_j` makes the three D supplies. After the square, the two
copies of the D script are made in parallel. The exact assertions are

```
 A_0(y_0) = Q(y_1,D(H(P)))
 B_0(y_0) = y_1
 A_1/B_0 = B_0/A_0
```

The test then checks the corresponding `j=0` endpoint after two blocks and
rejects the one-copy wrong-scope path. `variant3.py` reports
`square 0 whole ordered endpoints equal, omission test retained`.

## It passes the finite cycle diagnostic

At the reset node `0100101001101010011010`, the alpha word has the two exact
length-nine prefixes `ARRRRRAAA` and `ARRARRAAA`, while the beta word is a
singleton. The same node gives the witness for both constant periods and
both mixed orders. `graph_probe.py` runs the existing certificate checker on
all four periods and all U nodes without masking any carrier. Each result is
`zero-potential certificate (False, ...)`, so the zero potential fails and
the required positive-cycle diagnostic is present. The finite run has
`alpha max route 16`, `beta max route 0`, and all four length-16 patterns pass.

The route is at a real active site in the D body. It is not a dormant extra
terminal. The endpoint remains the exact same plain syntax on both sides of
the square, including the retained `a` binder.

## Closed-zero inventory

The new carrier is not a closed zero. `D(t)` is lambda-headed. Its body
`Z Z t a` has the bound `a` free relative to that subterm. The only closed
new head subterm is `Z Z t`, and it reduces in two steps to a lambda-headed
term `λs. Z Z H(t) s`. Thus it is not a zero. The active P argument is the
same eligible P site as in the original construction. Under the merger
premise, each `H^j(P)` is β-equivalent to P, so these field subterms are
eligible even when a particular residual is a zero. `Z` itself is a lambda.
The closed ancestors enumerated on the active path are the outer old
residual, D's lambda, `Z Z`, field prefixes, `H(P)` and P. The field
prefixes are exactly the Ω/list shapes handled by the existing branch
condition that a closed zero on a marked field path is either a whole field
β-equivalent to P or its Ω-prefix which becomes such on application to P.
No new ineligible closed-zero subtree encloses the active payment.

This is the requested version that survives omission of all *ineligible*
closed zeros. It does not claim that every outer old residual is eligible,
and it does not prove that the control can be a genuine minimum. Those are
precisely the remaining minimizer obligations. If the branch proof is
strengthened to omit eligible P-equivalent pockets as well, this control is
intentionally excluded, but that is a different test from the current
graph.md rule.

## Checks and limits

Commands

```
python3.12 -IB variant3.py
python3.12 -IB graph_probe.py
```

Both passed on Python 3.12.5. The square and graph are finite controls with a
supplied front. They do not execute self-enumeration, instantiate an actual
approved record, prove a visible comparison, or establish a minimizing trial.
The result is an obstruction to treating every delayed carrier as an
ineligible closed zero. The next question is whether the v2 residual and
minimum-height premises can force this lambda-headed carrier to be exposed
or charged before it supports the required visible print.

Files and ownership are private to `delay/`. No branches, repository files,
issues, publication files or external records were changed by this probe.
