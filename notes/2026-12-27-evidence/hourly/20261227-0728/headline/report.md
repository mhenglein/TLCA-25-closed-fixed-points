# Parked copies defeat a bare recovery inference

H27-0728, private review for #149, on clean base
`2d6fe3160a8816a06a16f183d0a870122a509a89`. I tested the weakest proposed
one-row implication: whether a free input that can remain alive in an open
root-active term necessarily leaves a recoverable tag on the deterministic
weak-head path.

## The control

Use pure beta and write

```text
I       = lambda x.x
D       = lambda x.x x
Omega   = D D
C_n(t)  = D^n (Omega t)
H_n(t)  = (lambda z.Omega) C_n(t).
```

Here `D^n` means a left-associated nesting of the duplicator applications,
with `C_0(t) = Omega t`. The script `parked.py` uses de Bruijn indices for
bound variables and free strings for the test names. It passed under Python
3.12.5 for `0 <= n <= 6`.

The two key reductions are exact and independent of the spelling of `t`.

```text
H_n(t)  ->  Omega                         (outer beta step)
D q     ->  q q                          (inside C_n)
```

Before choosing the outer step, reduce the `D` layers inside the carrier. The
input is then present in exactly `2^n` copies, all below the operand of the
outer erasing redex. Choosing that outer step erases all copies at once. The
control checked the counts `1,2,4,8,16,32,64`, and checked that every expanded
term still has the outer erasing redex.

For any closed `a` and `b`, including inequivalent normal forms `I` and
`lambda x.lambda y.x`,

```text
H_n(a) =beta Omega =beta H_n(b).
```

The deterministic weak-head path takes the outer redex immediately. Its first
result is `Omega`, whose root contraction repeats forever. The path never
visits the carrier and never reads `t`. The common endpoint contains no `t`
and therefore has no tag that can be read back to distinguish `a` from `b`.

## Why this term is root-active

Any reduction that leaves the outer redex uncontracted can only change its
operand or reduce the `Omega` in the operator body. The whole term remains an
application with a literal lambda operator. If the outer redex is contracted,
the result is `Omega`, and every reduct of `Omega` is again `Omega` up to the
same root contraction. There is no reduct that is a variable, an abstraction,
or an application headed by a zero. Thus every `H_n(t)` is root-active as an
open term, even though its carrier contains an input occurrence that can be
kept alive for arbitrarily many internal steps.

This is a genuine collision with a parked input. It is also a warning about
quantifiers. “There exists a reduction retaining a marked occurrence” is too
weak for tag recovery. A competing reduction can erase the entire marked
carrier, and confluence only supplies the common root-active endpoint
`Omega`.

## Strongest justified conclusion

The control does not solve Q001 and does not provide a finite example with two
fixed classes. The closed operator `lambda t.H_n(t)` has the singleton fixed
class `[Omega]`, since every input maps to `Omega`. The result is local and
decisive against the shortcut that persistent survival in some reduct forces a
recoverable tag along the chosen head path.

A valid recovery lemma needs an occurrence-sensitive hypothesis, such as a
specified surviving path whose carrier cannot be erased by the competing head
step, or a requirement that every relevant reduction preserve a marked copy.
Root activity alone does not provide that hypothesis. If a later proof uses a
tag from `H_n(t)`, it must identify a particular reduction and show that its
marked carrier survives the comparison, rather than relying on its presence in
the initial open term.

## Evidence and limits

* `parked.py` is deterministic, finite and seed-free. It checks capture-free
  substitution, exact root contraction, carrier expansion and free-variable
  counts.
* No Lean theorem was needed. The root-active claim follows by the two-case
  reduction analysis above. No repository files, branches, formal files,
  issues or publication artifacts were changed.
* This is not a counterexample to the stronger statement that a *specified
  surviving occurrence* in a collision can be recovered. It only rejects the
  unqualified inference from persistence or root activity to recoverability.

Scope released at 2026-12-27 07:35 UTC.

## Targeted follow-up: the residual can survive the whole weak-head run

The first control only retained its input along an internal path while the
outer weak-head step erased it. I tested the stronger premise directly. Let

```text
Y = lambda f.(lambda x.f (x x)) (lambda x.f (x x))
F = lambda r.lambda a.r a
R = Y F
q(z) = (lambda x.I) z
G(z) = R q(z).
```

After one unfold, the operator `R` reaches the repeating root loop

```text
R1 q -> (F R1) q -> (lambda a.R1 a) q -> R1 q.
```

The deterministic weak-head path performs those three root/left-spine
contractions forever. It never contracts `q(z)`, and the same free occurrence
of `z` remains at the operand path through every cycle. It is not used as an
operator and it is a specified persistent residual on the entire infinite
weak-head run. The term is root-active because every root state has an
operator with an abstraction reduct, while the path never reaches an
abstraction at the whole-term root.

Nevertheless the non-head redex in the operand gives

```text
G(z) -> (at the operand) R I.
```

Therefore `G(a) =beta R I =beta G(b)` for any closed `a,b`, including
inequivalent normal forms. The deterministic weak-head history with a
persistent `z` is compatible with a beta-equivalent constant that erases the
tag under a non-head contraction. The closed operator `lambda z.G(z)` maps
every input to `[R I]`, so it has only that one fixed-point class.

`head_loop.py` checked eight complete weak-head cycles, one persistent free
occurrence on each cycle, and the common non-head endpoint under Python
3.12.5. This answers the intended stronger question. Persistent survival on
the chosen weak-head run does not by itself force a recoverable tag or more
than one fixed-point class. A useful recovery theorem must also forbid a
non-head beta contraction that erases or beta-normalizes the parked carrier,
or must require that the marked occurrence survive the comparison reductions
as a specific residual with its surrounding context.
