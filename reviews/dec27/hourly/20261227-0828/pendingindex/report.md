# H27-0828 pending-index review

Date: 2026-12-27 08:38 GMT
Claim: #150 / `8115907589`
Base checked: `2d6fe3160a8816a06a16f183d0a870122a509a89`
Scope: ordinary decorated-term audit; no repository or GitHub changes.

## Verdict

`UNKNOWN` for the exact v2 controller. The proposed generic exclusion is not
valid: a box-free packet reached by **some** reduction path does not exclude
live boxes in an arbitrary decorated index, in another copied index, or in a
different unfinished raw atom. The missing ingredient is an origin- and
path-sensitive liveness theorem for the actual `U₀/W₀` handlers. Plain
β-confluence is not that theorem.

This is a decisive counterexample to the unrestricted claim, not a
counterexample to the intended construction under the stronger hypothesis
that every index supplied to it is genuinely unboxed.

## Minimal decorated counterexample

Here `□` means the metadata box from the private binding model, not the
ordinary v2 lambda macro `box(v) = λa b.v`.

```
N0       = λz s.z
N1       = λz s.s N0
N1□      = λz s. □(s N0)
σ        = λx y.y
```

`N1□` is closed and `erase(N1□) = N1`, a closed Scott numeral. Its box is
under the bound successor variable, so the erased operator of the boxed
subterm is variable-headed; it is deliberately *not* a paid BB birth.

After the root application to `σ`, and then the internal contraction under the
box, one obtains a term of the form `λs.□(λy.y)`. The box remains live. An
isolated controller with two literal uses of its input,

```
Cdup(t) = pair (t σ) (t σ),
```

therefore has two surviving box occurrences after `t := N1□`, even though the
erasure of each input is the plain numeral. This models both an early local
reduction and duplication of an `N` supply. Capture-avoiding substitution and
lifting transport the box with each copy; they do not remove it.

The converse endpoint is also easy: `Cdrop(t) = (λq.N0) (t σ)` reaches the
box-free packet `N0` by the outer erasing contraction. Thus an observed
box-free packet is compatible with a decorated input having had a live box
before it was discarded. A witness for “some path to a packet with no boxes”
does not establish that all paths, all copies, or all maximal index components
were box-free.

The bounded executable test is
`decorated_pending_index.py` in this folder. It reports:

```
erase(one_boxed) is the plain closed Scott-one skeleton: PASS
one root beta and one internal beta retain the live box: PASS (1 box)
two literal pending-index uses retain two independent boxes: PASS (2 boxes)
the boxed erased operator is variable-headed, so it is not a BB birth: PASS
an outer erasing redex can also reach a box-free packet: PASS (0 boxes)
```

Script SHA-256: `4a09bdee0a5b70c11ff647d86fb7e5ec574b864339b19897509ac3372e4a3f14`.
This is a small falsification model, not a proof about the full controller.

## Passage through actual v2 Raw

The candidate has

```
Raw(C,t) = G_{t π}((λj.tr(C) box(t σ) box(A_j) box(D₀)) E₀).
```

Thus `t` is present in both the `t π` guard and the `t σ` branch. `tr` and
`G` recurse structurally through applications and lambdas; neither is an
arbitrary-metadata eraser. A decorated occurrence can consequently be carried
or copied into a raw payload unless the selected branch later discards it.
The privileged free-delivery statement that Raw reaches a literal answer is
an ordinary erasure/path statement and does not by itself state that every
metadata box on the route has been crossed or killed.

The component argument in the prior central note is useful but conditional:
it treats a whole raw payload or maximal index as one owner component and
tracks copies at an `N` supply. It prevents a box from being *invented* by an
exterior supply, but it does not prove that a box already in an arbitrarily
decorated `T` is absent, nor that another unfinished atom has no box.

## What survives under the stronger origin hypothesis

The intended positive statement is plausible with this extra hypothesis:

1. The initial `T` is an unboxed literal Scott numeral, not merely an erasure
   of one.
2. Every pending `N` fill is an unboxed literal iterate.
3. Every live box under consideration is introduced only by the selected BB
   birth rule, and the origin tag is preserved through substitution/copying.
4. The actual `U₀/W₀` route is checked to cross or erase every `tσ`/`tπ`
   occurrence before claiming a box-free packet.

Under (1)--(3), the existing `binding.md` invariant that a paid BB result is a
zero-operator field `H P`, never consumed as a function, can be used to keep
paid boxes outside an unboxed numeral component. At a pending supply, the
correct order remains the one in `heights.md` and `labels.md`: use the original
index first, then reduce its copies. This handles unsupplied local names but
only transports the provenance already present in the supplied index. It does
not repair an arbitrarily decorated input.

## Decorations and confluence

Erasure commutes with each decorated β step: a decorated step projects to the
corresponding ordinary β step. Therefore ordinary β-confluence joins the
**erasures** of two developments. It does not force the metadata decorations
to agree. One development may carry a box through a copied argument while
another crosses an erasing redex; both can have the same unlabelled reduct.
Conversely, an unboxed endpoint says nothing about whether a paid box existed
earlier in that component or remains in a sibling component.

The required theorem must therefore quantify over all relevant residuals (or
provide a metadata-aware backward trace), preserve origin tags at every `N`
supply, and separately audit unfinished raw atoms. A single ordinary
box-free path plus confluence is insufficient.

## Checks and release

Ran:

```
python3 .../20261227-0828/pendingindex/decorated_pending_index.py
```

No Lean or full v2 installation was needed after the bounded model gave the
decisive gap. The repository remained clean at the stated base. I made no
GitHub, issue, branch, or publication changes. Release this investigation;
the remaining high-value test is an exact metadata-aware trace of the actual
`U₀/W₀` Raw delivery path under the four stronger hypotheses above.
