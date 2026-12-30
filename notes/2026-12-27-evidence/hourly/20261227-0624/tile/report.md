# Rich R/A payloads on one residual tile

## Verdict

**Conditional PASS.** The marked residual tile and the operand projection
survive when each `R`/`A` carries the stripped operator lambda and operand as
a pair of open terms, provided the pair is compared after the same
capture-avoiding context transport and modulo open beta-equivalence. The
payload itself must be updated by every lift, renaming and substitution that
acts on the decorated term. The ordinary word order remains the prescribed
inside-first residual order.

There is a real failure mode if a payload is compared as a literal pair of
syntax trees without its ambient context. A binder rename or an outside
substitution then makes two payloads look different even when they are the
same residual event. This is a representation bug, rather than a failure of
the tile after contextual transport.

## Exact algebra

For a local context `A`, use

```text
Payload A = (T A, T A)
```

where the first component is the complete operator lambda and the second is
the operand. The lambda's own bound variable remains inside its `T A` body.
For `r : A -> B` and `s : A -> T B`, transport both components pointwise.
The following identities are the only facts needed at a tile.

```text
renPayload s (renPayload r p)
  = renPayload (fun x => s (r x)) p

subPayload t (subPayload s p)
  = subPayload (fun x => sub t (s x)) p

renPayload r (subPayload s p)
  = subPayload (fun x => ren r (s x)) p
```

These are the ordinary de Bruijn `renRen`, `subSub`, `renSub` identities on
both fields. `Payload.lean` checks all three in Lean 4.33.1. It also checks
that open beta-equivalence of both components is preserved by either
transport. The proof uses the existing parallel diamond and
Church--Rosser theorem, so it does not assume normalization.

At a firing, make the event pair from the current redex `(lambda body) arg`.
Prefix the result root with `R[payload]` and each inserted variable root with
`A[payload]`, using the established result-before-insertion order when both
prefixes meet. Existing payloads are transported by the same substitution as
the surrounding syntax. Newly inserted decorations are lifted before that
substitution. Since the identities above hold before quotienting, they also
hold for the beta classes of the payload components.

## Tile argument

Take a selected source redex and two prescribed residual projections to a
common application. Internal work can change the current operator or operand
before the selected firing, but each such change is a reduction of one of the
two payload components. The two payloads are therefore beta-equivalent to
the payload at the selected source cut. External work contributes a
capture-avoiding substitution and lift. The residual square gives the same
composite substitution on the selected lineage, because `subSub` and
`contractSub` commute the inner and outer choices. Hence the two final
payload pairs are beta-equivalent in one transported local context. The
small consequence used in the tile is formalized as `payloadTile` in
`Payload.lean`.

The argument applies separately to each copied residual. It does not merge
two physical copies just because their unlabelled syntax or payload classes
are equal. If a selected occurrence is erased, there is no surviving
residual to compare. If the same selected event is cancelled on both sides,
its `R`/`A` brackets disappear on both sides. A newly created redex exposed
by an enclosing substitution has no source residual payload and must not be
claimed by this tile.

The operand lemma can therefore close any remaining local variables at the
common transported payload with `I`, as before. The new pair records more
information, but it does not change the path to the original closed operand
or add a reduction round. This conclusion is existential per selected
lineage and per endpoint. It does not supply one common substitution for
different copied lineages.

## Falsification attempts

1. **Operator free variable changed by an outer substitution.** Use
   `((lambda z. ((lambda x. z) I)) A)`. Reducing the inner redex first
   records `(lambda x. z, I)`, then the outer substitution transports it to
   `(lambda x. A, I)`. Reducing the outer redex first exposes exactly
   `(lambda x. A, I)` at the inner firing. The raw terms differ at the
   intermediate cut, but the transported payloads agree.

2. **Shadowing under an enclosing binder.** In
   `((lambda z. (lambda z. ((lambda x. z) I))) A)`, the `z` in the operator
   payload is the inner binder. Capture-avoiding substitution leaves it
   untouched on both projections. A name-based payload update would change
   it incorrectly. De Bruijn lifting in `subPayload` handles this case.

3. **Nested insertion and copying.** In
   `((lambda z. z z) ((lambda u. u) I))`, reduce the argument redex before
   duplicating it, or duplicate first and reduce one chosen copy. The chosen
   physical copy has the same payload `(lambda u. u, I)`. The other copy may
   take different work, which is irrelevant and must not be identified with
   the chosen residual.

4. **Cancellation or erasure.** In
   `((lambda z. I) ((lambda u. u) V))`, one path can fire the argument event
   before the erasing root and the other can erase first. The argument's
   `R`/`A` payload is absent at the common endpoint in both paths. Comparing
   an erased event with a surviving event would violate the residual-lineage
   premise and is not a tile counterexample.

## Limits

The richer payload does not independently prove the v2 grid, the selected
residual projection, a common physical copy, separation, or Q001. The
context requirement must be stated in any later use of the operand lemma.
Comparing raw payload syntax across different binders, or using a payload
from a newly created redex as if it came from the written source, remains
unsound.

## Evidence

`Payload.lean` compiled through the private two-slot Lean helper with Lean
4.33.1, `warningAsError=true`, and no `sorry` or additional axioms beyond
the existing `FrontierResearch` foundations. The input SHA-256 is
`4f4a95f7101db4827fb50efe43a80af4d2ae5d09d28d41fb15cd50bdee56bc74` and
the log SHA-256 is
`2f182547f29bbf1b09fecd3384cd998170f97767761009ed17da3547acbb63e0`.

Scope released after this report. No repository files, branches, external
systems or publication files were changed.
