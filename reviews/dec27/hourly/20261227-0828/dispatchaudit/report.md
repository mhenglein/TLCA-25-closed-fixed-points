# H27-0828 dispatch audit

Date: 27 December 2026 (08:xx GMT)
Claim: [#150 comment 8115907589](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8115907589)
Base: `2d6fe3160a8816a06a16f183d0a870122a509a89`
Literal candidate: `TLCA-25-swarm-live/LB/candidate-v2.md`, SHA-256
`7c1fb9bb27714d08e006796d345c8acbd4b51fa22e254ca4fd729401ad86043c`.

This is an independent, local-only audit. I changed no repository files, issues,
branches, builds or external state.

## Verdict

`dispatch.md` is not yet a verified proof as written. I did not find a
decisive exact-v2 trace in which a live index mark is proved to enter the body
of a `V`/`L`/`A` syntax constructor or a variable-index numeral. The formal
`succCell`/`read` lemmas support the opposite local fact: a mark in a translated
Scott case result stays on the whole result (or on a whole inserted argument);
it does not migrate into the result body merely because the result is
substituted.

There is nevertheless a real gap in the current claim. `dispatch.md` first
allows arbitrary live boxes at *any* node of `N_j`, including a normal
successor case body, but the later loop argument silently uses the stronger
invariant that the only surviving marks are roots of complete encoded syntax
nodes. That root-only/residual-origin lemma is not proved for the stated
quantifier. The exact v2 conclusion may be recoverable after adding it and
checking the `fill`/`lift`/`out` boundary, but this report should be treated as
`UNKNOWN` for the present proof, not as a solution of Q001.

## First obstruction: a body mark survives the Scott fold

Use the marker notation `B_i` for a live metadata box, and the ordinary Scott
numerals

```text
N0       = λz s. z
N1       = λz s. s N0
N1^B     = λz s. B_1(s N0).
```

This is deliberately the position that line 7 of `dispatch.md` says is
allowed. In the actual loop

```text
loop n f x = n x (λk. f (loop k f x))
```

the successor branch reduces, beneath that box, to

```text
B_1((λk. f (loop k f x)) N0)
  →* B_1(f (loop N0 f x)).
```

Putting one such box at each successor case body produces the finite residual
shape

```text
B_(n-1)(f (B_(n-2)(f (... B_0(f x) ...)))).
```

The private executable `foldtrace/scott_fold.py` checks this exact metadata
model for `n = 1,...,7`; all `n` body boxes remain live. Its companion report
also checks that boxes on the numeral root or predecessor argument are broken,
so this is specifically the omitted body position, not a generic claim that
all index marks survive.

The central Lean result has the same shape. `Case.lean` proves

```text
succCell ... : Walk ... (a b (paint e y) (bx d k t))
```

where `b` is the case-result application flag. `read` only consumes a root
paint when that result is subsequently used as an operator. It does not
justify the sentence in `dispatch.md` that an arbitrary body mark has already
disappeared or cannot be carried into the next `f` call.

This is not, by itself, a full counterexample to the exact controller: the
result of `f c` is intended to be a complete syntax-data node, and the final
`out t a b = fold a b nil t` may apply that node as an operator and break a
root flag. The generic fold therefore falsifies a *blanket Scott-fold
exclusion*, but does not show that the literal v2 `out` cannot clean the
residual.

## Exact-v2 boundary that still needs a lemma

The source clauses are:

```text
field v p c x = A (A (A (A dd dd) c) (v c x)) p
packet c x = L (A (A var c) x)
send ... = ... (packet c (side (loop (S i) (f c) x) (default f c))) id
out t a b = fold a b nil t
```

Thus a body mark first becomes a mark on the whole `f c` result. It is passed
as an argument through `packet`/the selected `side` before `out` traverses the
data. The proof needs the following explicit invariant, for every decorated
`N_j` allowed by line 7:

1. `loop` can leave a mark only at the root of a complete data subtree (or at
   a whole inserted predecessor), never inside a `V` index, lambda body, or
   `A`/`L` constructor body;
2. `fill` and `lift` preserve that invariant when they splice the previous
   tree; and
3. the finite `out` walk observes every such root as an operator, including
   roots that arrived through `packet` and `side`, so all tested marks are
   broken before the claimed clean result.

`dispatch.md` sketches these points under “syntax data invariant”, but its
base case is an arbitrarily decorated numeral and its proof does not state the
residual-origin induction or the exact `packet`/`side` observation. The
normal-v2 fact that a freshly constructed numeral has no beta-redex at `s n`
would supply the missing base only after the claim is weakened to boxes with
permitted selected-redex origins. It cannot be used while line 7 explicitly
allows an arbitrary pre-decorated `B_i(s n)`.

There is a second, related scope issue in the Raw step. The private
`pendingindex` audit gives a closed decorated `N1^B` and shows that an early
ordinary beta path can carry the mark through a copied pending `t σ`
occurrence, while an erasing path can reach a box-free packet. Ordinary
confluence of the erasures does not reconcile these metadata paths. Therefore
“reduce `t` to `λd.d E N_j`” is enough only if the comparison has already
proved the origin restriction and confinement to that one `N_j`; it is not a
general replacement for a metadata-aware residual trace.

## Administrative substitutions

I found no direct failure in the abstract `selector` theorem: when the
unmarked selector reduces to a variable, `selector` gives a path to the chosen
substitution up to a root paint. Likewise, `succCell` supports the claim that
the two projections of a supplied predecessor remove the *box wrappers* used
by the translated numeral.

The unsupported step is applying those local facts to all the actual `seek`,
`fill`, `lift`, and `out` substitutions while retaining the stronger
root-only invariant. In particular, a selected `f c` call receives the old
loop tree as an argument; saying that `fill` “walks the fixed frame” does not
by itself show that every residual mark is at a complete-node root or that the
later `out` call reaches it. This is a proof obligation, not a reason to count
the present check as a verified result.

## Evidence and limits

* `foldtrace/scott_fold.py` is a bounded independent falsification of the
  unrestricted Scott-fold subclaim, not an exact full-v2 counterexample.
* `central/check.py` tests only `N(j)=box(Closure(tr(num(j)),(),True))`, i.e.
  a root mark on the whole translated numeral. Its reported `live=0` results
  do not test internal case-body marks or pending-index copies.
* `Case.lean` proves the local translated zero/successor and read rules, but
  not the full `field`/`fill`/`packet`/`out` residual theorem.
* Under the stronger assumptions “the input numeral is literally unboxed” or
  “every live mark has a permitted selected-redex origin and the origin is
  tracked through all copies”, the dispatch strategy remains plausible. Those
  assumptions must be stated and proved before the claim can be promoted.

**Conclusion:** no exact runtime-index-to-constructor-body counterexample was
verified here; the first decisive audit result is that the current universal
claim has an unproved origin/root-only invariant. Preserve the claim as
conditional/`UNKNOWN` and require the metadata-aware `loop` → `fill` → `out`
lemma before relying on it in the #150 packing argument.

Scope released at 08:xx GMT, 27 December 2026.
