# Adversarial review: marker rank for `u_j` and masked `M_(r-1)`

H27-0728, claim `#150 / issuecomment-8114877086`, base
`2d6fe3160a8816a06a16f183d0a870122a509a89`. Private review only. I read the
project instructions/problem, `STATE.md`, `research/INDEX.md`, the registry and
the relevant Q001/C027 records, then H27-0624 `central/chronology.md`, this
hour's `central/plan.md`, `Box.lean`, `Hit.lean`, `Right.lean`, `Lift.lean`,
`Witness.lean`, and the earlier branch/mask/low-height reviews. No repository
files, builds, issues, branches, publication files or external records were
changed.

## Verdict

**The proposed lower bounds are not proved by the live-marker assumption.**

The marker chain gives a useful witness on the selected canonical path, and it
could support `t_j - 1` for `u_j` after adding an explicit protected-chain and
residual-origin lemma. It does not by itself give the bound for **every**
unmarked reduct of `u_j`. For `M_(r-1)` the conclusion is weaker still: the
masking argument can justify an exterior-restricted path or one common masked
residual endpoint, not every arbitrary reduct of the masked term.

The formal API confirms the quantifier gap. `Link.allReducts` (in
`20261227-0728/central/Lift.lean:62-66`) assumes

```text
demand : ∀ a, Path n a → ∀ k, CoversR k a → u' ≤ k
```

for every decorated continuation from the marked endpoint `n` and every cover
parameter `k`. The live-marker assumption supplies a `Reaches` witness at the
selected endpoint, but no theorem establishes that every such continuation
still has a `Reaches (u' + 1)` witness. `Path.keepsR` preserves `OKR`; it does
not preserve `Reaches`. `boundedR` only supplies the upper cover
`CoversR (htR (drop m)) m`. Thus `allReducts` cannot be instantiated without
assuming essentially the desired all-continuations persistence statement.

`Witness.permanent` does not close this gap. Its hypothesis
(`central/Witness.lean:49-53`) is already

```text
visible : ∀ a, Path n a → Reaches (i+1) zeroR zeroR a
```

and its conclusion merely chooses one decorated lift for each ordinary
reduct. It neither proves `visible` nor relates `Reaches` on an annotated lift
to the semantic closed-zero measure `b(drop a)`. A separate marker-to-host and
marker-to-`b` theorem is still needed.

## Four checks

### 1. Formal `allReducts`/`Reaches` check: fails as stated

The diamond/lift part is sound as a transport mechanism: an ordinary
`Red (drop m) t` can be lifted, joined with the selected marked path, and
evaluated at a common decorated endpoint. But the last step is exactly the
missing demand. The following implications are not present:

```text
live BB chain at n
  -> Reaches (t_j) at every a with Path n a
  -> u' <= every k with CoversR k a
  -> b(drop t) >= t_j - 1.
```

The first arrow is not a consequence of `Step.keepsR`/`Path.keepsR`. A root
contraction can copy or erase a marked argument, and `Hit.cross` can turn a
box's `live` flag off when the box is crossed in operator position. The
calculus deliberately allows these operations. The old-line claim that the
selected canonical chain is not consumed as a function is a statement about
one projected execution, not a quantified invariant over every `Path n a`.

The last arrow is also independent. `Reaches` is an annotation-level witness;
`drop` removes boxes and tags. To use it for `b`, one must prove that every
chosen box has a residual closed-zero field root, that the roots are still a
nested chain after the arbitrary path, and that no annotation-only box is
being counted. `Witness.lean` contains none of those source-position and
closed-zero hypotheses.

### 2. `u_j` before the switch: conditional only

There is a plausible ordinary repair for the *completed old-line region*.
State and prove a `ProtectedChain(u_j)` lemma with all of these premises:

1. At the cut being quantified over, the `t_j - 1` marked roots are actual
   whole field applications, not just future redexes whose roots will be
   created by the selected completion.
2. Each root is a closed zero (`H P` with zero `H`) and every ancestor between
   it and the tested `u_j` region is either another such zero or a specified
   neutral/linear wrapper.
3. Every wrapper on the chain uses that occurrence once and no redex above the
   chain has a body that erases it. A root contraction, copying step, and
   substitution must be shown to retain at least one descendant of every
   marked root.
4. The marker references are pulled back to a real source position in the
   arbitrary reduct, rather than only to a common endpoint of the canonical
   and arbitrary paths.

Under `ProtectedChain`, confluence plus the marked residual rectangle gives a
common endpoint containing the chain; residual pullback then gives one host in
the arbitrary reduct for each marked root. The closed-zero confinement argument
from the earlier branch review can then establish the nestedness and the
`Z =β P`/`Z P =β P` condition in `b`. This is a valid **conditional** route to
`b(Y) ≥ t_j - 1` (and hence the corresponding right-depth lower bound).

The current marker text does not state premises 2–4 as a theorem. In
`central/binding.md:29-31`, “the selected guard work ... does not cut an
application-lambda edge” is for the single triggering chain, and “persists
under every further reduction” is asserted without the no-erasure and
source-position proof. The earlier branch record makes the same distinction:
`20261227-0324/central/branch.md:30-38` describes a completed marked display
and then forms a residual rectangle, but it does not turn the canonical
completion into a proof that every reduct of the pre-switch source already has
the required roots.

A simple local control explains the distinction. With the candidate's own

```text
B = λx. x M x D I (x x),   P = B B,   H = B M B D I,
```

the recorded recurrence has `P → H P → H (H P) → ...`, with `H` and `P`
zeros. A marked path can expose an arbitrarily long zero chain, while the
reflexive reduct `P` itself only displays the original root. Therefore a
marker over roots created by the chosen path is not a lower bound for every
reduct of the *pre-completion* term unless the source already carries the
markers/roots through a protected residual map. This is a local falsification
of the inference, not a counterexample to the sealed v2 installation; the
installation may provide `ProtectedChain`, but that fact must be stated and
proved for `u_j`.

Even if the chain is already present in a completed `H_1(H_2(...P))` region,
the generic lambda calculus permits an enclosing erasing context
`(λw.I) [H_1(H_2(...P))]`. Reducing the root removes every marked descendant.
The old pair/zero-spine hypothesis must explicitly exclude this context for
all reductions being quantified over. “It is never consumed as a function”
only excludes consumption of the zero field itself; it does not by itself
exclude erasure of the field as an operand of an enclosing redex.

### 3. Masked `M_(r-1)` at the switch: no for arbitrary reducts

The mask argument has a sound narrower form. If the incoming wrapper is
replaced by one fixed inert hole, the exterior is linear, all selected steps
avoid the hole, and the same de Bruijn/free atom is used at every level, then
the exterior script is a homomorphism in that hole. This gives one literal
masked endpoint (or a residual endpoint carrying the marked roots) and is the
conditional result in the earlier mask review.

It does not establish the `allReducts` demand for `M_(r-1)`. The quantifier
over `Red (drop m) t` permits a path that enters the masked hole, uses a
wrapper copy as an argument, crosses a marker box in operator position, or
contracts an enclosing redex that discards the hole. The fixed-hole proof
explicitly omits those steps. A bound for “every exterior-only reduct” is not
a bound for every reduct of the term.

There is also a type/semantic issue: the masked hole is a fresh variable under
the list context, so its intermediate term need not contain a closed-zero
subtree. The `b` measure applies to closed zero subterms. One can restore the
actual closed wrapper and use a no-escape residual theorem, but that theorem
must identify a physical descendant of each marked root; word equality or the
same route word is insufficient.

### 4. Arbitrary overruns: fixed completion length is not invariant

The low-height control in
`20261227-0423/lowexit/report.md:7-32` is directly relevant. After the
recorded endpoint, one more old opening below the retained bottom gives
`Y_d → Y_(d+1)` and changes the displayed height from `d` to `d+1` in the
tight field recurrence. Thus a proof that fixes the original completion
length or original `CoversR` parameter cannot silently quantify over arbitrary
overruns. Extra openings may preserve the old chain and make the lower bound
stronger, but that requires a separate residual invariant; an overrun can also
copy or erase a branch if it is not inside the protected zero/linear pocket.

For `M_(r-1)`, the safe quantified statement is therefore one of:

* every reduct along a specified exterior-only path has the same masked hole
  and the `t_r-1` marked chain;
* there is one common residual extension of the finitely many masked paths in
  which all selected roots survive; or
* every arbitrary reduct has a bound with the actual number of additional
  openings and an explicit no-erasure/source-residual invariant.

None is the current unrestricted “every reduct of `M_(r-1)`” claim.

## Minimal repair needed

To make the `u_j` statement usable, add one ordinary theorem before invoking
`allReducts`:

```text
ProtectedChain(U, m, n, t):
  every Path n a has t live root-descendants in one nested closed-zero chain;
  every descendant has a source position in every lifted Red U ->* drop(a);
  each chain zero is beta-equivalent to P (or becomes so after application to P).
```

Then prove `Reaches`/`OKR` from that theorem, not conversely, and instantiate
`demand` for every `a` and `k`. For the mask, replace `Path n a` by a
declared exterior-only path class or prove that the masked hole is a protected
linear region for all paths; then restore the closed wrapper before applying
`b`. Freeze the bound at the recorded cut or add the overrun count to the
height budget.

**Final status: `PENDING` / not a verified bound.** The marker chain is a
promising conditional localization device; it does not currently prove
`b(Y) ≥ t_j−1` for every reduct `Y` of `u_j`, and it does not prove
`b(Z) ≥ t_r−1` for every reduct `Z` of `M_(r−1)`.
