# Direct-host lemma review (corrected)

## Verdict

The direct-host implication **passes under the direct premise**. The earlier
report's counterexample is withdrawn: it marked the immediate operator word
and followed the emitted `R[...]` token, which is a `Via ... [false] ...`
occurrence, not a `Via ... [] ...` occurrence.

The exact premise is `Via (root y) [] z`. By the definition of `Via`, an
integer below an `R`/`A` wrapper cannot satisfy it. A direct `z` is an integer
in the word of the host node itself, after the firing, and the fresh U mark is
independent of the operator's word.

## Formal route

`central/Direct.lean` defines

```lean
AtRoot tag source x := Via (root x) [] tag -> Trace source x
```

and tracks this predicate at every tree node. The important substitution case
is `trackSub`: when a variable is replaced, a direct tag in
`cat old (wrap true body)` is forced by `noWrap` to come from `old`; the
inserted open body is nested and cannot create a direct tag. `trackStep` then
handles a beta firing, and `directSource` propagates the tracked
`Trace source x` through an arbitrary `Star (fun _ => True)` continuation.
The current `central/stdin.log` reports `Reset.directSource` with no
`sorryAx`; the earlier failed `first-direct.log` is obsolete.

The open-substitution flattening is the `readSub` lemma in
`central/Sound.lean`:

```lean
read env (Reset.sub x b d t) = read (splice env d x) t
```

`splice` uses the required lift/skip operation, so this is capture-free even
when the source tree is open under ancestors. `realize` lifts a `Trace` to a
semantic reduction, and `directInstance` specializes it as follows:

```lean
mark : Reset.AtRoot tag x y
live : Reset.Via (Reset.root y) [] tag
env  : Nat -> Closed
--------------------------------
exists src : Nat -> Closed,
  Red (read src x) (read env y)
```

Thus a direct tag on a closed output subterm gives a closed, capture-free
instance of its source subtree reducing to that output subterm. This is a
conditional result: the `AtRoot`/`Tracked` provenance premise still has to be
constructed for the selected U host. For the stated fresh-U construction, the
initial host is the source itself and the fresh root mark gives the trivial
`Trace.refl`; `directSource` supplies the later continuation.

`Origin.markedOrigin` is useful for locating a contributing direct U host
from a marked nested `R` event, but it must be followed by this direct-host
trace/instance argument. It does not turn the nested `R` integer itself into
a direct integer.

## p = 9 target

With the payment definitions

```text
B = lambda x. x M x D I (x x)
P = B B
H = B M B D I
```

the root beta firing of the selected `B B` is exactly

```text
(B M B D I) P = H P
```

before the surrounding guards/completion. The second of the last two paid
roots in the p=9 block has this same local shape. The independent fresh U
integer is attached to the resulting U host root, so it is a direct
`Via (root (H P)) [] z` occurrence (or the corresponding later residual).
It is **not** the operator-lambda integer emitted inside the new
`R[...]`; that one has route `[false]` and is excluded from the direct claim.

Consequently the former `B`-versus-`H P` obstruction does not apply. `B` was
the consumed operator and is the wrong source for this question. The source
subtree for the direct U mark is the post-firing U node (`H P` at this cut),
and `directInstance` gives the required closed-instance reduction even if the
selected host is later viewed under open ancestors.

## Required handoff correction

In `shift.md`, keep `markedOrigin` for the nested-R location step, but state
the source-subtree conclusion only after identifying the independent direct U
host and invoking `Reset.directSource` plus the `Sound.directInstance`
realization. Do not use the immediate operator-lambda mark as evidence for a
direct host.

No repository or external state was changed. This scoped review is released.
