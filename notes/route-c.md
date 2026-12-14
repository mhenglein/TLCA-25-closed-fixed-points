# Route C · 14 December 2026

[Issue 151](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/151).
Start from the [problem](../research/problem.md) and [board](../STATE.md).

**Proposed global test.** If F has two closed fixed classes, no iterate
Fⁿ x can lose the free x by reduction. Substituting either solution into
an x-free reduct would identify them. Can a surviving x always be recovered
in an unfolding, even when all head observations agree? Try the leftmost
variable of a term, following lambda bodies and function children without
contracting. Vary the number of binders between that variable and its binder
in a self-application. If every reduct retains this number, confluence gives
infinitely many classes. Attack this first under binders and with erasing
arguments, then check whether the hypothesis covers all nonconstant iterates.
In parallel, attack any proposed two-class cover with explicit generators.
A search miss is UNKNOWN.

## What survived

**Ordinary proof for the head-variable case.** Suppose for fresh x

    F x →* λy₁…yₘ. x A₁ … Aₖ

with m,k ≥ 0. The Aᵢ may use x and the y's. For n ≥ 0, take fresh
a,b₁,…,bₙ, put R = a a b₁ … bₙ and define

    Hₙ = λa b₁…bₙ y₁…yₘ. R A₁[R/x] … Aₖ[R/x]
    Pₙ = Hₙ Hₙ I … I           (n copies of I = λu.u)

Both Pₙ and F Pₙ reduce to λy₁…yₘ. Pₙ A₁[Pₙ/x] … Aₖ[Pₙ/x].
All reducts of Hₙ retain the displayed binders and head R because only
the trailing Aᵢ[R/x] can reduce.

Follow lambda bodies and left children of applications from the root.
Every reduct of Pₙ has a pair U V on this path with U,V closed reducts
of Hₙ. Initially use Hₙ Hₙ. A step in U or V preserves the pair.
Contracting U V exposes V V on this path. A step above U V contracts
an enclosing application whose function is a lambda. Its body contains
the pair on that same path, and substitution leaves the closed pair
intact. A step off the path outside U V cannot change it. Thus the final
variable on the path has de Bruijn index n+m, counting intervening
binders from zero. Two different n cannot have a common reduct.
Confluence gives infinitely many closed fixed classes, even for k=m=0.

**Failed extension.** For F = λx y.y x the free x survives in all
iterates but the raw left index in every initial diagonal is 0.
For F = λx y.y (x (λp q.q)), even the apparent dependency disappears
after two iterations, leaving λy.y I. Merely finding x in F x cannot
suffice. The open question is how to follow a persistent dependency
through arbitrary substitutions when it is off the left path.

## Replaying the falsification tests

Run from the repository root with Python 3.12, no packages or randomness.

    python3 -B experiments/route-c/check.py
    python3 -B experiments/route-c/probe.py
    python3 -B experiments/route-c/probe.py 'λx.x' '(λx.x x)(λx.x x)'

[Probe](../experiments/route-c/probe.py) accepts a closed F followed by any
proposed solutions. It adds Curry, Turing and diagonals of arities 0–2.
The default budget per comparison is 64 terms per side, 256 syntax nodes,
observation depth 3 and 32 head steps per observation. Paths index tuple
children from zero. The empty path is the root.

- JOIN supplies two lists of contraction paths ending at one term.
- DISJOINT gives sizes of two disjoint finite, fully explored reduction
  sets. Ω = (λu.u u)(λu.u u) and Ω Ω each reduce only to themselves.
  Both have Böhm tree ⊥ and are distinct fixed classes of I.
- HEAD_CONFLICT gives a Böhm address with different head labels, or a
  head normal form opposite a certified loop. A nonempty weak head
  segment M →⁺ M B₁ … Bᵣ (r ≥ 0) repeats with any extra stack.
  The detector resets after crossing a lambda. Head normalization and
  confluence justify the distinction.
- UNKNOWN includes bounded misses. Matching trees alone give no join.

**Default refutation.** Write T = λp q.p, E = λp q.q,
A = λp q.p T Ω, B = λp q.q Ω E and F = λx.x T E A B.
A T E →* T and B T E →* E, so A and B are distinct fixed points.
Both have head normal forms but no full normal forms. For D = λa.F(a a),
D D → F(D D) → D D T E A B. Thus Curry's point reduces to a third
fixed point D D without head normal form. This disproves coverage by
A and B. It does not settle the global count.

[Checks](../experiments/route-c/check.py) compare all one-step reducts of
closed terms through nine nodes with an independent named substitution
algorithm, replay 36 generator joins and stress the left index on four
operators at arities 0–3 with 80 states per cone. Finite tests only
challenge the proofs. They do not establish the universal statements.
