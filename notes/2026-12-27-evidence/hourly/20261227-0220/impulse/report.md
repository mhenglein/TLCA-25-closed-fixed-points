# Delta-height impulse (private scratch)

Question: does the first increase of `H_j(t)=a(Delta^t u_j)` force the next
increase exactly eight rounds later below `L`, and hence rule out a true
minimum with `p >= 9` per increment?

First falsifier: beta-expand the second `B` by a sequentially created
identity chain, so the outer `B` application still fires at round 1 but the
next `B M`/`B B` start is created arbitrarily late.

Use the exact v2 spine `B=B_0`, `M`, `D`, `I` from `LB/candidate-v2.md` and
define

```
G_0(X)     = (lambda k. k X) I
G_(n+1)(X) = (lambda k. k X) G_n(I)
Y_n        = B G_n(B)
```

Then `G_n(X) =beta X`, hence `Y_n =beta P=B B` and `a(Y_n)=0`. A complete
development of the gate satisfies
`Delta G_n(X) = C_(n+1)(X)`, where `C_1(X)=I X` and
`C_(m+1)(X)=(C_m(I)) X`; one fresh identity layer is exposed per round.
Consequently, after the outer `B` opening in `Delta Y_n`, no literal `B M`
or `B B` start is present until at least round `n+2` (the first `B M` of
the ordinary `P` trace is at round 1). A direct complete-development trace
on the candidate B/M/D/I spine gave:

```
             t=0  1  2  3  4  5  6  7  8  9  10
P:  #BM       0  1  1  1  1  1  1  1  1   2   3
    #BB       1  1  1  1  1  1  1  2  3   3   4
Y_8:#BM       0  0  0  0  0  0  0  0  0   0   1
    #BB       0  0  0  0  0  0  0  0  0   0   1
```

The exact bounded script is `impulse/gate_trace.py`; run
`python3.12 -I impulse/gate_trace.py` from the hourly scratch directory. It
uses no repository imports and does not materialize K or the list.

The structural reason is the no-new-redex rule: `Delta` develops each
existing gate layer but cannot fire the `B M`/`B B` application created only
when the final `B` appears. The height bounds can be made explicit before
that final exposure. For `1 <= t <= n+1`, the complete development has an
outer application whose left spine is the ordinary `H` spine with every
would-be `B` replaced by a remaining `C_m(B)` gate, and whose rightmost
child is still a separate tail. Reducing all those remaining gates (without
starting the child) reaches exactly `H P`, then the standard one-field
continuation reaches `F_K(P)`. Hence `a(Delta^t Y_n) <= 1`. Conversely, the
left operator reduces to `H` (or a reduct of it), and `H` is a zero; it can
never become an abstraction, so no reduction can cross the outer application
to reach literal `P`. The separate terminal tail cannot help. Therefore
`a(Delta^t Y_n) = 1` for `1 <= t <= n+1`, while `a(Y_n)=0`. For `n>=8`, the
first increase at round 1 is still only height 1 at round 9, disproving exact
eight-round spacing for arbitrary closed beta-terms. Increasing `n` makes the
plateau arbitrarily long.

This does **not** establish an installed minimizing trial. `Y_n` is merely a
candidate input; it must appear as an approved key-K record and attain the
minimum of `N_i+a(x_i)` against every earlier eligible record. The current
v2 facts only give the ceiling/diagonal bounds, not uniqueness of the
shortest reading or a way to transfer this gate into the chosen minimum.
Thus `p >= 9` remains open: the gate defeats an argument from arbitrary
`beta`-equivalence, but minimality could still add a missing rigidity lemma.

Private Lean stdin check (passed via `lean-slot.py`): for every `N >= 9`,
the abstract profile `H_N(0)=0`, `H_N(t)=1` for `0<t<N`, and `H_N(t)=2`
for `t>=N` satisfies `H_N(t)<=ceil(t/8)` and
`H_N(t+8)<=H_N(t)+1`, while its second increase is at arbitrary `N`.
This records that the known upper-bound/calibration inequalities do not
imply exact spacing.

No repository files, branches, issues, or external messages changed. All
paths released.
