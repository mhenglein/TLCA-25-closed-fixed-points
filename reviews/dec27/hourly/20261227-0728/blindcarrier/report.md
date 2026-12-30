# Delayed carrier audit

H27-0728, private review for #150.  The question is about

```text
Z = λz.λd.λs. z z (H d) s
D(t) = λa. Z Z t a
```

with applications left-associated, `H` closed, `t` closed, and `a` a fresh
free variable.  This report is an ordinary proof of the local carrier fact,
with a bounded falsification script as a check.  It does not claim anything
about a visible shifted print or the global fixed-point count.

## Result

Under those hypotheses, `Z Z t a` is root-active.  In every ordinary beta
reduct, the free occurrence of `a` is still an argument occurrence and never
an operator occurrence.  The proof uses the fact that the only binder in a
`Z` instance which can receive the marked occurrence is its final `s` binder,
and that binder uses its variable exactly once as the final argument.  The
`z` and `d` binders always receive closed terms (`Z` and a reduct of an
`H`-iterate of `t`).

## Root activity

Put `E(x) = Z Z x`.  A head reduction has the exact three-step shape

```text
E(x) a
  → (λd.λs. Z Z (H d) s) x a
  → (λs. Z Z (H x) s) a
  → E(H x) a.
```

The same calculation applies when reductions have first been made inside
closed arguments.  Iterating it gives an infinite weak-head computation

```text
E(t) a →* E(H t) a →* E(H² t) a →* ... .
```

At every stage the whole term is an application whose left spine has a root
redex.  It never reaches a variable, an abstraction, or an application with
a zero operator.  By the standard weak-head factorization used in the
project's root-activity notes, a reachable display would also be reached by
weak-head computation.  Therefore no reduct is a display and `E(t) a` is
root-active.  This does not require `H` or `t` to normalize.

## The marked variable cannot become an operator

Track the unique residual of the fresh free `a` through a finite reduction.
All copies of `Z`, all copies of `H`, and every reduct of `t` are disjoint
from this residual and remain closed.  Consequently a beta contraction whose
argument contains `a` can only be the final application in a `Z` spine.  It
has the form

```text
(λs. Q s) a
```

where `Q` is a closed reduct of a term `Z Z (H x)` for a closed `x`.  The
variable `s` occurs once, as the right child of the displayed application.  A
contraction therefore replaces that occurrence by `a` in an argument slot.
It cannot put `a` in a function slot or duplicate it.

Reductions inside `Q` do not inspect or move `a`.  If `Q` itself exposes a
lambda and the outer application fires, its body has the same form with one
more `Z` spine, namely the next instance of `E(H x) a`.  Thus the residual
invariant is preserved.  Induction over the reduction length gives both
uniqueness of the marked occurrence and the no-operator property.  In
particular, reductions in `H x` cannot affect the claim because `H x` is
always an argument of the `Z Z` spine and has no free `a`.

The distinction between `z`, `d`, and `s` matters.  `z` is copied in the body,
but it is always supplied with the closed term `Z`; `d` is supplied with a
closed `H`-iterate of `t`; only `s` receives `a`, and `s` is linear and in
tail position.  This is why the usual counterexample in which a marked
argument is supplied to `λx.x x` does not apply here.

## Bounded check

`bfs.py` implements capture-avoiding named beta reduction and exhaustively
explores all redex choices through depth 7.  It tested `H` equal to `I`, the
duplicator, `K`, `Ω`, and `λq.q q`, with `t` equal to `I`, the duplicator,
`K`, and `Ω`.  It found no reduct with `a` in operator position.  The largest
finite state set in this run was 1,042.  This is a falsification check only,
not evidence for the unbounded theorem.

## Limits

The proof assumes `H` is a closed term and `t` is closed.  It does not cover
an `H` with a free `a`, a `t` containing `a`, or a modified `Z` whose `s`
variable occurs as an operator or more than once.  It also does not establish
that a marked chain in the full list construction survives arbitrary
enclosing reductions.  That separate no-erasure and branch-persistence
invariant remains an obligation for the #150 obstruction.

Status: **PASS for this local carrier lemma, conditional on the stated
closedness and linear-tail hypotheses.**

Private scope released 2026-12-27 08:xx London.  No repository files,
branches, builds, issues, or external records were changed.
