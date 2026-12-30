# H27-0524 final syntax-host check

## Question

For `p=9`, does the direct `U` host of the second `B B` event remain an
application syntax node after the ninth projected firing and all enclosing
substitutions in that round?

## Result

Conditionally **yes** under the fixed v2 syntax and inside-first parallel
serialization. I found no outer-variable counterexample. The argument needs
one small invariant that `shift.md` did not state explicitly.

The literal `B` is

```
    B = lambda x. x M x D I (x x)
```

so its body root is an application. Immediately before the ninth firing the
selected redex has the form

```
    app a (lam b bodyB) operandB
```

after all earlier selections in that nine-round block. The root contractum is

```
    put (cat a (wrap false b)) (sub operandB b 0 bodyB).
```

`sub` preserves the constructor of its body root and `put` only changes its
word. Therefore the fresh marker on the immediate operator lambda word is
inside the emitted `R[b]` on an **application-rooted** contractum.

The outer-variable cases preserve this conclusion. If the marked contractum
is in an argument of an enclosing beta, substitution copies the entire
application-rooted term or erases it. If it is in the body, replacing a body
variable inserts the entire term with `put`, again preserving its application
root. If the marked term is under a lambda or in an application child, the
context constructor remains. If the marked term is the operator of an outer
application, that outer beta cannot fire after the ninth event because the
new root is an application, not a lambda. A newly created redex is also
unavailable in the same parallel round. Thus a surviving marked occurrence
at the end of the ninth round still has an application constructor. The
variable-body example `((lambda z. z z) C)` gives two copies of the same
application-rooted contractum when `C` is the marked event. The example
`((lambda z. lambda u. z) C)` gives a lambda wrapper, but the marker remains
on the inner application node, not on the wrapper.

This also handles the crucial substitution case in the direct-origin proof.
`markedOrigin` may return a direct syntax node carrying the marker. With the
root-constructor invariant, any surviving node carrying the marker at the
field root is an application node. A variable or lambda node can carry other
prefix words, but it cannot acquire this marker because the marker is first
introduced only by the B B contractum's `R[b]` and `put`, and subsequent
substitution copies that whole application subtree.

## Limit

The conclusion is specific to the last B B at `p=9`. It would require an
extra induction if later rounds were allowed to fire the new application
root. It also assumes the marked-redex projection from `D_d/S` to `A_0` has
already been established by `shift.md`. The finite `tagged.py` replay is
consistent with this invariant, but does not prove it for every v2 residual.
No broader claim follows about Q001.
