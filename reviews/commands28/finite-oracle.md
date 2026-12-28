# Review of the positive overestimate and arbitrary syntax

28 December 2026 · [Read the disposition first](finite.md) · [Lean inputs](../../notes/commands28/finite-replay.md). The following are dated working notes. Local filenames identify the original trials. Where a claim changed, see the disposition above.

# U18 majorant audit

## Question

Do the final `Positive.src` definitions really give a positive, c.e. finite-class
over-approximation of the exact cheap-tag sets, and does that justify the claimed
`Pi^0_1` selector subclass and a stronger diagonal/non-c.e.-lower-bound result?

## Fixed objects

- `Below F c h t := exists y, End c y and reach F t h y`.
- `Bill F P` supplies a unique numerical fee `P y k` and a comparison from
  every fixed y to `F y` at that fee.
- `Envelope` recursively peels h outer layers, adding the fee to p and choosing
  an x from the finite stage prefix.
- `Major h t := exists x in segment c (h+1), Envelope h 0 x t`.
- `majorant` proves `Few (Major h)` and `Below h t -> Major h t`.
- `Seal` is the positive disjunction for a term convertible to a box, pi, or
  translated Scott numeral; `Safe` additionally requires a two-lambda shape.

## First falsifier

Try to establish, from the exact definitions and no unstated effective witness
assumption, that `Major h` is c.e. uniformly in h. The likely obstruction is
that `Bill.ready` gives an existential proof of `P y k`, but `Major` still uses
the proposition `P` as an input and has no enumerator for it. If this fails,
check whether the concrete “first fixedness proof” P is a computable positive
predicate and whether its uniqueness is preserved under beta-equivalent y.

## Secondary tests

1. If `Major h` is c.e., test whether its finite beta-support gives a computable
   selector for an expensive code or only a `0'`-relative choice.
2. Check whether a positive `Seal` gate removes the negative existential from
   the original strict gate without changing `reach`, `Below`, or the upper
   bound. A positive over-approximation must not be mistaken for exact
   membership.
3. Re-derive the exact c.e. strict-lower-bound obstruction only for sound
   certificates of the minimum raw-endpoint price; separately identify any
   bridge needed for target-specific labels prices.

## Stop condition

Stop at a proof, a concrete counterexample to c.e. enumeration/effectivity, or
five failed variants at the same obstruction. Preserve exact commands and Lean
readback in this private directory; do not modify the repository or GitHub.

---

# U18 verdict: `Major` and the positive gate repair

## Executive verdict

**Conditional PASS for the repaired construction; NOT established as written.**

The exact `Below` predicate is not uniformly c.e. merely because it has an
existential endpoint. A `reach` witness may contain a `some false` step whose
gate is the negative proposition `not Paired m n` (the definition at
`Positive.src` lines 1900--1903). Thus the earlier “enumerate all `Below`
witnesses” premise is withdrawn.

The new `Major` construction does give a finite beta-class over-approximation
at the propositional level. It becomes a uniformly c.e. over-approximation only
after adding a precise effective hypothesis on `P`: `P y k` must be the graph
of a deterministic *first certificate found by an effective search*, not the
relation “k is the least possible fee” unless that least-fee relation is
separately shown c.e. Under that hypothesis, the proposed expensive-selector
`Pi^0_1` subclass and the repaired DNC argument are valid.

## Exact source audit

The audited source is `lead/Positive.src`, SHA-256
`0996e82bb6257803e36e2189d7aa3f350cfe4ef57e47d7b48186a2cf7fb05423`.

The relevant declarations are:

- `Seal` is the positive disjunction “convertible to `box x`, `pi`, or a
  translated Scott numeral” (4774--4776).
- `Safe` requires a two-lambda syntax and `Seal`; the `none` branch of the
  final `Gate` uses `Safe` (4809--4815).
- `Tight` uses only `Last p i`, where `false` is absent from `i` (5461), and
  then an indexed `Compare` (5750--5752).
- `Bill F P` assumes only single-valuedness of `P` and, on a fixed `y`, one
  `P y k` plus an all-paid comparison at k (6928--6933).
- `Envelope` recursively peels those fees and finite stage prefixes
  (6936--6939).
- `Major h t` is the finite-prefix envelope (6974--6975), and `majorant`
  proves `Few (Major h)` plus `Below h t -> Major h t` (6977--6984).

The strict replay was:

```text
LEAN_NUM_THREADS=1 lake env lean --stdin -DwarningAsError=true -j1 \
  < lead/Positive.src > majoraudit/Positive.replay.log 2>&1
```

It exited 0.

## What is and is not c.e.

`Below F c h t` is defined as `exists y, End c y and reach F t h y`. The
existential `y` and finite `End` list are harmless. The problem is the proof
object inside `reach`: `Trap28.Gate false m n` is

```text
not (exists sigma, Beta (sub sigma m) half and Beta (sub sigma n) half),
```

which is a negative existential. The `Seal` branch does not remove this
branch from arbitrary `reach` witnesses. Therefore no effective enumeration
of exact `Below` certificates follows from the source definitions.

`Major` is different. If the following effective version of `P` is supplied,
then `Major` is c.e. uniformly in `h`:

1. Enumerate finite all-paid comparison certificates for
   `Compare (List.replicate k true) y (F y)` in a fixed deterministic order.
2. Let `P y k` mean that the first certificate found for `y` has fee k.

The graph of this `P` is c.e. and single-valued by construction. For a fixed
`y`, the search halts because beta equality to `F y` has an all-paid finite
comparison. `Tight` contributes only true-indexed steps and hidden `none`
steps; the latter require `Safe`, whose `Seal` certificate is positive. Hence
finite proof-tree enumeration gives c.e. `Tight`, then c.e. `Envelope` by
induction on h, and finally c.e. `Major` over the finite `segment`.

This must not be confused with “the least fee is c.e.”. The least-fee graph
needs a negative assertion that no smaller comparison exists. In general a
c.e. relation with nonempty fibres can have a non-c.e. least-value graph, e.g.
`R(e,0)` iff a c.e. event A(e) occurs and `R(e,1)` always; the least value is
0 on A and 1 off A. The source does not prove that the particular lambda
comparison relation avoids this issue.

## Beta invariance and finite cumulative support

`Major` is beta-invariant even though its base `Tight` changes the target
instance from `protect F t` to `protect F u`. The transport must reset the
target in every `Gate`, not merely rewrite the two `Beta m t` fields. The
private probe `majoraudit/beta_probe.src` proves:

```text
Beta t u -> Major c F P h t -> Major c F P h u.
```

It transports `Paired` through `changed`, then `Gate`, `Pulse`, and `Rounds`;
the initial shorter proof attempt failed exactly because it left the target
instance unchanged. The repaired stdin replay exited 0.

Define the monotone cumulative cover

```text
CumMajor h t := exists j <= h, Major j t.
```

The private `majoraudit/cum_probe.src` Lean replay proves beta invariance and
finite support of `CumMajor` from the individual `Few (Major j)` facts; it
also exited 0. `majorant` plus compiler coverage gives

```text
forall t, exists h, CumMajor h t.
```

The cumulative form is useful because raw `Major h` need not be monotone in h,
whereas `CumMajor` is monotone by definition.

## Selector and DNC consequences

Assume the c.e.-`P` hypothesis above, `Bottom`, the `Bill` laws, and the
compiler coverage. Fix a total computable family `N(n)` of pairwise
beta-inequivalent closed normal terms and put

```text
D_h = { n : Major h (N n) }.
```

Each `D_h` is uniformly c.e. and finite up to beta, and every tag belongs to
some `D_h`. Therefore

```text
{ A : forall h, A(h) notin D_h }
```

is a nonempty `Pi^0_1` class of selectors. Any such selector is expensive for
the original `Below` price because `Below h t -> Major h t`.

For a program index e, build `S_e` so that halting `phi_e(e)=n` implies
`Beta S_e (N n)`. Search the c.e. `Major` certificates for `S_e` and let h_e
be the first successful height; termination follows from total Major coverage.
If A avoids `D_h`, then `f(e)=A(h_e)` is DNC: equality with a halting value n
would transport `Major h_e S_e` across beta to `Major h_e (N n)`, contradicting
A’s choice. As before, “DNC” requires the selector to return a decoded normal
code; an arbitrary closed syntax selector only gives a beta-class avoidance
function until an effective code extraction is supplied.

An oracle such as `0'` can choose from this class by deciding c.e. membership
in each finite `D_h`. A DNC oracle alone is not shown sufficient to compute a
path through this particular `Pi^0_1` class.

## Stronger lower-bound statement

The earlier exact-`Below` obstruction remains valid, but its hypothesis must be
stated correctly: if `R(h,t)` is c.e., unbounded in h, and every enumerated
pair satisfies `not Below h t`, a self-referential term can wait for its own
`Below h0` witness, then output a t from an `R` pair at h >= h0. `sameFee` and
height monotonicity yield `Below h t`, contradiction. This does not require
`Below` itself to be c.e.

There is an analogous result for `CumMajor`: a c.e. relation sound for
`not CumMajor h t` cannot have unbounded first coordinates, because
`CumMajor` is c.e., beta-invariant, total, and monotone. For raw `Major h`, do
not claim this: `Major` is not shown monotone, so a witness at h0 cannot be
transported to a later R-height without passing to `CumMajor`.

None of these non-effectivity results proves a second fixed beta-class. The
labels §9 target-specific price still needs a separate bridge to either
`Below` or `CumMajor` before its infinitude consequence can be reused.

## Status

`PASS` for the propositional finite over-approximation `majorant` and for the
beta-invariant cumulative selector construction. `CONDITIONAL` for the c.e.
and DNC claims, pending an explicit first-certificate implementation of `P`.
`FAIL` for the stronger unstated claim that exact `Below` is uniformly c.e., or
that the least-fee relation is automatically c.e. No repository or GitHub
paths were modified.

---

# Update on `uchoice18.md`

## Disposition

**Section 3 is correct after the syntax-return repair.** It does not require a
normal-form oracle and it handles arbitrary finite closed syntax, including
terms with no normal form. The main remaining correction concerns the
effectivity wording in §1: the negative gate invalidates one natural uniform
enumerator, but does not prove that the exact `Below` relation is not uniformly
c.e.

The audited file is `lead/uchoice18.md`, SHA-256
`333d7210e955b119bc6d52bfaa1b4ce62496bee7b6f6b067e459cc961410063c`.

## Section 3: ordinary DNC proof

The proof is sound under the stated singleton assumptions:

1. Finite syntax has decidable valid codes and computable tree operations.
   A universal lambda interpreter can simulate `phi_e(e)`, validate a result,
   and, if it is a valid code for a closed term `v`, reduce to the term `v`.
   The interpreter must recurse under lambdas, but this is ordinary finite
   syntax interpretation. No normalization of `v` is requested. If the
   computation diverges or returns an invalid code, no condition on `T_e` is
   needed.
2. `X(T_e)` is fixed for every closed input, independently of whether the
   simulation halts. The zeroth raw endpoint `y0` is fixed in the singleton
   installation. Uniqueness therefore gives `Beta (X(T_e)) y0`.
3. Enumerating all-paid finite comparison certificates for
   `X(T_e) =>^a z <-* y0` eventually finds one. This search is total on every
   e because beta equality has a finite reduction diagram, and all left steps
   can be paid. It does not enumerate exact `Below` witnesses and does not use
   the negative free-step gate.
4. The raw endpoint certificate gives `Below (a(e)) T_e`. If
   `phi_e(e)` is a valid syntax code for `v`, then `Beta T_e v`, so beta
   invariance gives `Below (a(e)) v`.
5. If a valid selector returns `s(a(e))` with syntax code equal to
   `phi_e(e)`, its returned spelling would be both selected as expensive and
   `Below (a(e))`-cheap, a contradiction. Invalid machine outputs cannot equal
   the valid syntax code returned by the selector.

Thus `d(e) = code(s(a(e)))` is DNC relative to the selector. This applies to
selectors returning arbitrary closed spellings, not only Church numerals or
normal forms. Consequently no computable selector exists. The proof does not
claim that every DNC oracle computes a selector.

## The c.e. distinction in §1

There are three different statements here:

1. **Fixed-height, nonuniform c.e.** If `Below h` is finite in beta classes,
   beta-invariant, and every beta class is c.e. once a representative is
   supplied, then for each fixed natural h there exists a c.e. index for
   `Below h`: choose one representative from each class and enumerate the
   finite union. This is an existence statement and need not be effective in
   h.
2. **Uniform c.e. in h.** The finite-support theorem does not provide a
   computable list of representatives as h varies. The `some false` gate is a
   genuine obstruction to the attempted enumeration of exact `Below` proofs,
   because it contains `not Paired`. But failure of that attempt is not a
   proof that another uniform enumerator cannot exist.
3. **Searchable complement.** `noChoice` rules out the stated `Histories.Search`
   for the complement at a fixed h. That also does not by itself refute c.e.
   membership of `Below h`; a c.e. set can have a non-searchable complement.

Therefore §1 should say “nonuniformly c.e. at each fixed h, if the finite
representatives are chosen existentially; no uniform enumeration has been
constructed or ruled out.” It should not say that the exact `Below` relation is
proved nonuniformly/uniformly c.e. from the negative-gate analysis, nor that it
has been proved not uniformly c.e.

## `Major` and the selector subclass

The §2 repair is the right way to obtain a positive c.e. over-approximation,
provided `P` is implemented exactly as described: run a fixed effective search
through all-paid ordinary comparison certificates and emit the fee of the
first certificate found for each spelling. That graph is c.e. and single-
valued, and it is total on fixed spellings. “First” must mean first in this
effective certificate search; “least numerical fee” would require negative
information and is not automatically c.e.

With that `P`, `Tight` is c.e. because `Last` excludes false indexed rounds and
the hidden `none` steps use positive `Safe`/`Seal` certificates. `Envelope` and
`Major` are then c.e. by finite recursion and finite stage prefixes. The
checked `majorant` theorem supplies only

```text
Below h t -> Major h t
```

not equality. Hence selectors avoiding `Major h` form a valid c.e.-defined
`Pi^0_1` subclass of all expensive selectors. The earlier beta-invariance and
cumulative-support probes pass; no monotonicity of raw `Major` is needed for
this subclass. Passing to `CumMajor h := exists j <= h, Major j` gives the
monotone version.

## Strict lower-bound consequence

The final claim about a c.e. set of sound strict lower bounds is correct when
“sound” means `mu(t) > j` for the exact raw-endpoint price. If the first
coordinates are unbounded, enumerate a pair with `j >= h` and output its
finite spelling. Monotonicity makes this a total computable selector, which
contradicts the DNC result. The same applies to a partial certificate checker
provided confirmed outputs are sound and their confirmed heights are
unbounded.

This does not show that the exact cheap relation is not uniformly c.e.; it
only rules out a uniformly c.e. *unbounded sound strict-lower-bound* relation.
For `Major`, use the monotone `CumMajor` relation if a corresponding strict
lower-bound theorem is desired.

## Status

`PASS`: arbitrary-syntax DNC proof in §3 and the sound strict-lower-bound
obstruction. `PASS conditional`: c.e. `Major` selector subclass, assuming the
explicit first-certificate implementation of `P`. `CORRECTION`: negative-gate
failure disproves the proposed uniform witness enumeration, not uniform
non-c.e.-ness of exact `Below`.

No repository or public files were changed.
