# Independent review of the E28 anchor theorem

28 December 2026. Audited draft `aff6b76ead6323c2684cc765618916a9ebcca511`
(base `2d6fe3160a8816a06a16f183d0a870122a509a89`) against the `Q001`/`C021`
setup. Ordinary, read-only review; no experiment or repository file was
changed.

## Verdict

Conditional pass; I found no counterexample to the proposed weakening. It is
publication-safe only with the cut-to-free lemma stated as an explicit
dependency. That lemma must allow an arbitrary closed observation/context (in
particular `T^n o R`, even if its syntax contains mixed-seed-shaped material),
ordinary beta reduction under binders, and labels that need not normalize. The
current `guarded-representations` note gives this as an ordinary proof sketch,
not a formal theorem.

## Core implication

Read "preimage" as a closed `y` with `C y =beta C A`, and assume

    C y =beta C A  =>  exists n, T^n y =beta A.

Apply this to `y = R (C A)` and choose one such `n` (no uniform bound is used).
Let `O = lambda z. T^n (R z)`. Then `O (C A) =beta A`. Since `T A =beta A`,
`T B =beta B`, and `H (C x) =beta C (T x)`, both `C A` and `C B` have
constant complete backward `H`-histories.

For the other anchor, induction on the update law and the assumed equation for
`R` give

    C (O (C B)) =beta C (T^n (R (C B)))
                 =beta H^n (C (R (C B)))
                 =beta C B.                                  (*)

Thus `O(C B)` cannot be `beta A` because `C A !=beta C B`.

If the long-seed map `t -> U(t)` has a collision `U(a) =beta U(b)` with
`a !=beta b`, instantiate the cut-to-free lemma with `G = H`, `X = C A`,
`W = A`, and context `O`. It yields, for some `k`,

    O (H^k z) =beta A

at a fresh `z`. Substituting the closed term `C B` and using its constant
history gives `O(C B) =beta A`, contradicting (*). Hence no such collision
exists. The closed map `t -> U(t)` is then an injection of all closed beta
classes into `Fix(H)`, so `H` has infinitely many fixed classes.

## Falsifier checks and limits

* `n = 0` is harmless: `O = R`, and (*) still follows. A constant/erasing
  reader is also harmless; if the cut lemma forced `O(C B) =beta A`, (*) is
  already the contradiction.
* No head, normal-form, or default-fibre property of `B` is used. The proof
  uses only that `B` is closed and `T`-fixed and that the two code classes are
  distinct. The preimage condition is used only at `C A`.
* The Curry cofinality premise should be recorded, not abbreviated as "simple
  Curry head." For the literal `A = Y_0 = lambda f.(lambda x.f(xx))(lambda x.f(xx))`,
  every ordinary reduct stays in the grammar `lambda f.f^m D_0` with the
  one-binder half `lambda x.f(xx)` (up to further copies of the same redex).
  It has a continuation with no literal `N(s,t)`, whose `V` half has the
  seven-binder prefix `lambda v d1 d2 d3 d4 d5 h`. This covers the `n=0` Curry
  case and does not invoke eta or normalization.
* With the exact default kernel, the off-image corollary needs its full
  meaning: `C x =beta C y` iff `x =beta y` or both are in
  `D = Fix(T) \ {A}`. If `C x` is an `H`-fixed code, exactness forces
  `T x =beta x` (the alternative puts `x` in `D`), so the image contributes
  only `C A` and the single `D` code (represented by `C B`). The infinite
  family above therefore has infinitely many classes outside the image.

The remaining publication issue is not the weakened-kernel algebra; it is the
ordinary cut lemma's full quantification over arbitrary `O`, its maximal-site
argument in the presence of seeds introduced by the context, and the explicit
cofinal Curry lemma. Without those hypotheses the conclusion is only
conditional, and exactness of `C` must not be silently reintroduced.
