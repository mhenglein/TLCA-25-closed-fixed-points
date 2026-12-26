# Independent review of the size-13 hand arguments in #169

19 December 2026 · base `4d725effc4f3fd9dad91b8aa456a972ed5e3eb7b`

See the [coverage and replay audit](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/4b8449f72a058d9d75449e32ea8e4eff73b40586/experiments/review13-dec19/README.md) for the full size-13 population. Run the separate grammar check with `python3.12 -B experiments/review13-dec19/grammar_check.py`.

## Scope and verdict

I read `notes/redexes-13.md` §§2 and 5, `formal/FrontierResearch/Address.lean`,
and `formal/FrontierResearch/WeakHead.lean` before making this assessment.  I
also wrote and ran the independent AST checker in
[`experiments/review13-dec19/grammar_check.py`](../experiments/review13-dec19/grammar_check.py).
It uses its own named-term representation, capture-avoiding substitution,
one-step reduction, and a structural recognizer for the two grammars.  It does
not import the census code.

| Argument | Verdict | Qualification |
| --- | --- | --- |
| Lemma 1 (weak-head inertness) | PASS | Add the explicit repeated-block argument and cite the weak-head abstraction corollary of `WeakHead.factor`. |
| Tag lemma | PASS | The self-loop and the positional Ω argument in §5 suffice. |
| Two grammars | PASS on the hand proof and bounded check | The check is bounded; the unbounded closure and no-Ω induction remain ordinary mathematics, not Lean. |

I found no counterexample to the three arguments.

## 1. Lemma 1

The substitution step is sound: every weak-head step of `m` lifts to the
corresponding step after `[X/x]`.  In case (a), the endpoint remains headed by
the variable `y ≠ x`, so it is not an abstraction.

For case (b), the sentence “the steps ... repeat forever with more arguments”
should be expanded.  If the weak-head segment is

```text
sⱼ →* sₖ = sⱼ P₁ … Pₗ,
```

then after substitution the same segment exists.  When `l = 0` it is an
immediate cycle.  When `l > 0`, lift the whole segment under the current block
`P₁[X/x] … Pₗ[X/x]`; the endpoint gains another copy of that block.  Repeating
this construction gives an infinite weak-head reduction.  This removes the
only compressed step in the written argument.

The appeal to standardization is appropriate, but should cite an explicit
corollary: from a full reduction to an abstraction, `WeakHead.factor` supplies
a head path whose endpoint can still be shown to be an abstraction.  The Lean
theorem itself is the more general factorization
`Red m n → ∃ t, Path m t ∧ Below t n`; it is not literally stated as the
one-line standardization claim in the paper. Invert `Below t (lam b)` using its sole matching constructor `Below.lam` to conclude that t is an abstraction.

One implementation distinction matters.  `Address.Inert m` is the absolute
property that no reduct of `m` is an abstraction.  The Python helper
`inert(m, x)` used by the route search is a stronger, relative test: it also
rejects a weak-head result headed by the currently tracked variable `x`.
That is useful for proving inertness after substituting an arbitrary `X`, but
it is not a literal implementation of `Address.Inert`.  The route shape itself
matches `Address.At`: body steps increment the de Bruijn index, and left/right
steps require the operator-side inertness condition.  The left-versus-right
search order affects which witness is found, not existence of a witness.

## 2. Tag lemma

The fixed-point calculation is correct:

```text
D D Pᵢ → (λp.F (D D p)) Pᵢ → F (D D Pᵢ).
```

The lifting argument in §5 works for the following reason.  `Pᵢ` has
no abstraction at its root, its only redex is the Ω self-loop, and every
subterm of `eᵢ` is normal.  Therefore reducing inside a copy of `Pᵢ` leaves
that copy syntactically unchanged.  A redex whose operator is exposed across a
copy boundary cannot originate in the hidden `λz.eᵢ`, so every nontrivial step
outside a copy is the substitution instance of a redex in `D D p`.

The Ω-marker argument is also sound, but the size sentence should be made
structural.  If a source subterm `R|π` contains `p`, then after substitution
`Pᵢ` occurs there either at the root or as a proper subterm.  Since `Pᵢ` is
strictly larger than Ω, that substituted subterm cannot itself be Ω.  Hence an
Ω occurrence in `R[Pᵢ/p]` can only come from a source Ω or from the left child
of a source `p` occurrence.  Hypothesis (ii) excludes the former, giving the
claimed exact marker positions.

For a common reduct, the same Ω position has the same parent position in both
`R[Pᵢ/p]` and `R′[Pⱼ/p]`.  Hypothesis (i) supplies at least one `p` occurrence,
so the corresponding subterms are `Pᵢ` and `Pⱼ`; syntactic equality (up to
alpha-renaming) then gives `i = j`, provided “distinct” for the `eᵢ` means
distinct modulo alpha-equivalence.  No concrete counterexample was found.

## 3. Two grammars

The independent checker generated source grammar terms at depth 2 with size
cutoff 80, then checked every one-step beta-reduct against a separate
structural recognizer.  It also checked the exact free-variable
conditions and scanned every AST subterm of every generated `R`, `D`, and
`G(v)` for Ω, rather than checking only the root of `G`.

```text
case 3: R=8,  D=14, G=655;  max sizes 23, 31, 80
case 4: R=10, D=30, G=1910; max sizes 24, 34, 80
both: closure misses 0, free-variable failures 0, Ω subterm hits 0
```

The hand closure cases are coherent.  The only points worth making explicit
in the paper are:

* In the `R a` case, the result is a new surrounding context of the same
  grammar shape; it need not itself be a bare `R` constructor.  This is what
  preserves `G(v)` when a lambda operator is contracted.
* In the `(λq.C[G]) v` case, alpha-rename every binder of `C` that could
  conflict with the free `q` before substituting `v`; the “binders capture
  nothing in the hole” condition is the invariant needed here.
* The no-Ω argument is an induction over the context and grammar, not only a
  root-operator observation.  In particular, `F` contains δ as its left
  subterm, so the proof should explicitly rule out the pair `δ δ` at every
  context position.  The grammar shapes do provide that induction.

The checker is a bounded sanity check, not a proof of closure for arbitrary
context depth or arbitrary lambda-prefix length.  Its independent evidence
supports the hand proof but does not replace the unbounded induction or the
unreviewed size-13 census routes.

## Bottom line

Issue #169 can be marked **PASS with minor proof clarifications**.  The tag
route is a credible ordinary proof for the two displayed operators, and the
new checker independently supports both grammar closures and the no-Ω claim
at the stated cutoffs.  The result should still be described as an ordinary
proof plus bounded computational support, not as Lean-verified mathematics.
