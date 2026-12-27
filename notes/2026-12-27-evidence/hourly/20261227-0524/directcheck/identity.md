# Fifth-round identity check

## Decisive verdict

**Conditionally yes, but not from the two labels alone.** If the projected
`I D` is a selected residual of the same A₀ d event, after the selected
inside work, then the residual rules force the A₀ d redex at that cut to have
an identity operator (up to bound renaming and word prefixes). An enclosing
selected contraction can lift, substitute, copy, or erase the whole residual,
but it cannot change the application-to-immediate-lambda edge of a surviving
selected redex. A literal `I D` residual therefore has a literal identity
lambda at its tracked source cut.

The fresh color and the two emissions `R[l_d]`/`A[l_d]` are only an
occurrence marker. They do not, by themselves, imply that the source syntax
is `I`; the shape conclusion uses the selected-residual invariant.

## Three falsification attempts

### 1. An enclosing substitution creates `I D`

The term

```text
(lambda x. x D) I
```

creates an `I D` redex when the enclosing redex fires. A color on the copied
`I` can subsequently produce the same-looking `R/A` pair. This would defeat a
proof based only on the endpoint spelling and labels. It is not a
counterexample to the requested statement because the new `I D` root is not a
residual of an A₀-selected redex; it was created by placing a lambda against
an application. The shift rules explicitly exclude such newly created roots
from the selected residual map. The exclusion must be stated at the fifth
round, not left implicit.

### 2. A non-identity operator normalizes internally

An initial d redex may be

```text
((lambda u. I) V) D
```

or a lambda whose body contains an internal redex reducing to its bound
variable. Before inside work its operator is not literally `I`; after the
specified inside work it is `I`, and the selected d redex is then literally
`I D`. This does not refute the claim *after* inside work, but it does refute
the stronger claim that the original unworked source spelling was already an
identity. The report must use the cut after exactly the selected inner
development and not silently move the conclusion back to round zero.

### 3. An enclosing selection duplicates the marked occurrence

For example, an enclosing body of the form

```text
(lambda x. x D x D) I
```

can copy one marked `I` argument into two residual `I D` roots. Both roots
can carry the same fresh color and each can later show the two emissions. This
does not change the identity shape of either surviving residual, but it does
defeat the phrase “the actual source d redex” if that is meant to identify one
unique physical occurrence. The residual proof must select one source address
and one surviving residual; erasure of another copy is harmless, while a
surviving copy needs its own residual edge. A color value alone identifies an
event only modulo copying.

## Required hypotheses

The identity inference is sound at the fifth paid activation only with all of
the following conditions explicit:

1. The d event in the projected path is the image of a named A₀ application
   address in the same round. The projected `j` event is its selected
   residual, not a redex newly exposed by an enclosing substitution or by
   unrelated completion work.
2. All selected work strictly below the d operator has been serialized before
   the cut, and the projected operator at that cut is syntactically `I`, not
   merely beta-equivalent to `I` or carrying the same word. No selected step
   contracts the d application root before this event.
3. The residual map preserves the application root and its immediate lambda
   through lifts, substitutions, and enclosing selections. If the d event is
   in an argument and is copied, the proof follows the chosen physical copy;
   it does not merge copies because their colors agree.
4. The fresh color is inserted in the immediate d operator **binder word** at
   that cut, not in the application word. The replay carries that color along
   the same selected residual map, including the inside-first serialization,
   and verifies that the observed `R[l_d]` and `A[l_d]` are the two emissions
   of this one firing. A color inherited from an enclosing firing, or two
   equal uncolored words, is insufficient.
5. The marker is checked at a concrete residual position. If the replay is
   restarted from an unmarked endpoint, or only preserves endpoint words,
   it can lose the source address or duplicate it and cannot support the
   “actual source” conclusion.

Under (1)--(3), the syntactic conclusion follows without using the marker:
an enclosing contraction never changes the immediate lambda of a surviving
selected residual, and internal work has already been accounted for. The
marker in (4)--(5) then identifies which residual was the d event and why its
two emitted labels are the intended pair.

## Handoff

This is a local conditional PASS for the fifth-round shape implication. It is
not a proof that the residual hypotheses hold for every A₀ rectangle. The
remaining obligation is to exhibit the source address, the inside-first
serialization, and the occurrence-sensitive marker replay for this d/j pair;
the new-redex and copied-residual cases must be excluded or tracked exactly.
No external actions or other files were changed. This scoped review is
released.
