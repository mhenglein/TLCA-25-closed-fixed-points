# Initial test of the diagonal argument

28 December 2026 · [Read the disposition first](finite.md) · [Lean inputs](../../notes/commands28/finite-replay.md). The following are dated working notes. Local filenames identify the original trials. Where a claim changed, see the disposition above.

# U18 DNC and strict-lower-bound audit

## Question

Assume the `Bottom` lemma and the singleton compiler in `lead/BoundAvoid2.src`.
For `Below F c h t := exists y, End c y and reach F t h y`, each h-level is a
finite beta-support and every closed beta-class occurs at some level.  Audit:

1. whether an oracle selecting one normal code outside `Below h` for every h
   computes a diagonally noncomputable function; and
2. whether a c.e. relation of sound strict lower-bound certificates can have
   unbounded first coordinates.

The audit must distinguish arbitrary term outputs from normal code outputs,
and `Below` (minimum over raw endpoints and beta spellings) from a price to a
particular displayed target.

## First falsifiers

Try the evaluator diagonal when the diagonal source only beta-reduces to a
normal code, when `h_e` is found by an ordinary raw comparison rather than a
known bound, and when the selector returns an arbitrary closed term instead of
a code.  For c.e. certificates, try to exploit the varying raw endpoint or
the beta-change in `reach`; if soundness still implies `not Below h`, a direct
self-referential printer should contradict any unbounded certificate stream.

## Expected evidence

Replay `BoundAvoid2.src` strictly.  Read back `Few`, `Below`, `Bottom`,
`sameFee`, `absolute`, `compiler`, `noChoice`, and labels.md section 9.  Record
the exact hypotheses needed for the DNC reduction and any stronger oracle/path
characterization.

---

# U18 verdict: diagonal choice from bounded `Below` prices

## Result

**PASS, with explicit coding hypotheses.** Under the `Bottom`/compiler result, an oracle that returns a coded normal tag outside the cheap set at every height computes a diagonally noncomputable function. The argument is ordinary and does not require the oracle to decide the cheap sets.

There is also a stronger result for the exact `Below` price used by `BoundAvoid2`: no c.e. relation of sound strict lower-bound certificates can have unbounded first coordinates. This uses the recursion theorem and the total coverage `forall t, exists h, Below h t`; it does not by itself prove a second fixed-point class.

The labels §9 argument is not interchangeable without a bridge: labels discusses the price of reaching a particular displayed target `V(t)`, while `Below` minimizes over an arbitrary raw endpoint and permits beta-equivalent spellings. A target-price lower bound is useful here only when it implies a sound strict lower bound for `Below` (or when a uniform comparison theorem is supplied).

## Formal evidence

The pinned source `lead/BoundAvoid2.src` has SHA-256
`ff784dd0b9b834a3f1ab79cbdef13010cc12046565e7754f62ab73133824bb90`.

Relevant declarations:

- `Few` is a finite beta-support predicate (lines 5779--5780), and `Bottom` is `forall p y, Few (Tight F p y)` (5819).
- `Below F c h t` is `exists y, End c y and reach F t h y` (6162--6163).
- `compiler` gives, under `Bottom F`, `Below I h`, `Few (Below h)`, and total coverage `forall t, exists h, Below h t` (6249--6260).
- `sameFee` transports a `reach` witness across beta equality (6302--6304), and `absolute` makes `Below` monotone in the height (6311--6313).
- `noChoice` already proves that, at a fixed height with a finite cheap support and a known cheap witness, there is no c.e. search for a complement witness (6336--6340).

The strict replay was:

```text
LEAN_NUM_THREADS=1 lake env lean --stdin -DwarningAsError=true -j1 \
  < lead/BoundAvoid2.src > dnccheck/BoundAvoid2.replay.log 2>&1
```

It exited 0. The independent stdin probe `dnccheck/below_probe.src` checked beta invariance and height monotonicity through `sameFee` and `absolute`; it also exited 0. No repository files were modified.

## DNC construction

Fix a total computable family `N(n)` of pairwise beta-inequivalent closed normal terms (for example, a chosen syntax family of normal numerals). Put

```text
C_h = { n : Below F c h (N n) }.
```

`compiler` gives that every closed term has some height, so every `n` belongs to some `C_h`. `absolute` makes the `C_h` increasing. `Few (Below h)` and pairwise inequivalence make each `C_h` finite. Thus at every h there is an n outside `C_h`.

Assume `A` is a total oracle/choice function satisfying

```text
not Below F c h (N (A h))
```

for every h. The phrase “chooses an expensive tag” must mean this coded-normal form. If the oracle returns arbitrary closed syntax instead, an effective decoding/injectivity hypothesis is needed before this becomes a numeric DNC function.

For a program index e, use the standard universal evaluator/recursion construction to make a closed term `S_e` such that, if `phi_e(e)` halts with value n, then

```text
Beta (S_e) (N n).
```

Search the effective enumeration of finite raw witnesses for `Below F c h (S_e)` and take the first successful h, calling it `h_e`. The search halts mathematically by compiler coverage; it does not require an effective bound on h. Define

```text
f(e) = A(h_e).
```

If `phi_e(e) = n` and `f(e) = n`, then `Below F c h_e (S_e)` and `sameFee` transport the witness to `Below F c h_e (N n)`, contradicting the defining expense of `A(h_e)`. Therefore

```text
phi_e(e) down  =>  f(e) != phi_e(e),
```

so `f` is DNC. This is a genuine ordinary argument once the effective witness enumeration, universal evaluator, and chosen normal code family are part of the ambient lambda-calculus setup.

## Stronger c.e. lower-bound obstruction

Let `R(h,t)` be c.e. and sound for the exact `Below` price:

```text
R(h,t)  =>  not Below F c h t.
```

If the first coordinates of `R` were unbounded, build a self-referential closed term `S` that first enumerates raw `Below` witnesses for its own syntax until it finds `Below F c h0 S`, then enumerates `R` until it finds `(h,t)` with `h >= h0`, and finally outputs the literal closed syntax `t`. Both searches terminate: the first by compiler coverage, the second by c.e. unboundedness. Hence `Beta S t`; `sameFee` gives `Below h0 t`, and `absolute` gives `Below h t`, contradicting soundness of `R(h,t)`.

Therefore an exact-`Below` c.e. relation of sound strict lower bounds has bounded heights. This covers arbitrary finite proof formats, not only a selector and not only normal tags. The only substantive assumptions are effective enumeration of raw witnesses, the recursion/quotation construction, and soundness with respect to the *minimum raw-endpoint* price.

## Exact selector characterization and limits

For the fixed code family `N`, an expensive selector is exactly a path through the co-c.e. tree of finite assignments avoiding the c.e. forbidden pairs `(h,n)` with `n in C_h`. Equivalently, the set of selectors is the nonempty `Pi^0_1` class

```text
{ A : forall h, A(h) notin C_h }.
```

This is a necessary-and-sufficient description of the choice problem. Every such selector computes a DNC function by the construction above. I did not establish the converse: an arbitrary DNC function need not compute a path through this particular `Pi^0_1` class. A `0'` oracle would suffice to find an outside n at each h because each `C_h` is c.e. and finite, but DNC alone is not shown to suffice.

Finally, this is a non-effectivity result about selecting expensive tags. It is not evidence that the classifier has infinitely many fixed beta classes: a singleton classifier can still have finite cheap support at each h and total union over all tags. To turn the labels §9 “unbounded certified lower bounds imply infinitude” into a result here, first prove that its displayed-target price lower bound implies a sound strict lower bound for `Below`; otherwise the two prices are different predicates.

## Status

`PASS` for the coded-normal DNC claim and the stronger exact-`Below` c.e. obstruction; `PENDING` only for any application that silently identifies target-specific labels prices with `Below` prices. The next precise question is whether the current C021 construction supplies the required target-to-raw price bridge uniformly in the tag.
