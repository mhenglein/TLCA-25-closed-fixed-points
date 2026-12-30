# Review of the open-return rigidity argument

H27-0423, private review of `central/next.md`. Base
`2d6fe3160a8816a06a16f183d0a870122a509a89`. No repository, issue, branch,
publication, or external changes.

## Verdict

**PENDING, with a useful restricted lemma.** The equation

```text
D(v) =β D(F_K^m(v))
```

does not by itself imply the proposed rigidity or a bound on the number of
closed-zero ancestors. It is an equality of open terms and carries no
residual provenance. A generic counterpattern is `D(v)=λa.v a` with an
identity `F_K^m`, placed in the closed context `[-] I`. The parameter then
appears as the operator after one β-step. This is not a counterexample to the
sealed v2 constructor, since its actual `D` and `F_K` have more structure. It
does show that the open-return equation cannot be used as the missing
structural lemma.

## What the actual constructor can support

For the carrier in `delayed.md`,

```text
Z = λz d s. z z (F_K^m(d)) s
D(t) = λa. Z Z t a,
```

the parameter first enters the `d` argument of `F_K^m`. It is never the
operator of that call. The sorted exterior invariant in `notes/resolution/heights.md`
is the right tool here. It treats the old payload as a linear wrapper or
tail, proves that reductions in the exterior use that payload once, and
proves that the surrounding operator retains the payload under internal work.
With that invariant instantiated for `D`, a marked constructor inside a
closed parameter has the following no-extraction property.

* Internal β-steps keep the mark inside a descendant of the closed parameter.
* A redex above it either copies the whole marked parameter or erases it.
* A prefix emitted by that redex is attached to the copied root. It does not
  pull an interior history letter onto the ancestor's application or binder.
* The `F_K` occurrence keeps the parameter in its list-payload position. The
  marked letter can occur in a field child, but it remains under the closed
  `F_K(Z)` region after plugging a closed `Z`.

This establishes that a marked letter cannot become the *root word* of a
protected field merely from the open return. It does not establish that the
letter is absent from every field below that root. If `F_K(Z)` is β-equivalent
to `P`, that whole region is an eligible nested pocket and may contain marked
positions. If it is not β-equivalent to `P`, a separate no-escape argument is
needed to discard it as an ineligible pocket.

## The zero-ancestor count does not follow

For closed `Z`, every `F_K^r(Z)` that remains at the Ω/list boundary is a
closed zero whenever its root cannot reduce to a lambda. Repeatedly reducing
the carrier can therefore create arbitrarily many nested closed-zero
ancestors. This is consistent with the displayed return
`D(Z) →* D(F_K^(mr)(Z))`. There is no contradiction from the fact that the
open term with `v` has a fixed finite syntax. A β-equivalence class may have
reductions with arbitrarily many nested contexts.

The proposed “open confluence gives a contradiction” step also needs two
additional facts that are absent from `next.md`.

1. The marked letter must be shown to survive to the chosen displayed root,
   rather than being erased on one residual branch. A common residual join or
   a conditional statement for a retained marked field is required.
2. The enclosing zeros must be proved ineligible, or their contribution must
   be bounded by the semantic pocket measure. A chain of eligible zeros is
   allowed by that measure because the containing regions are mutually nested.

Thus “many zero ancestors” alone is not a contradiction. It only rules out a
root-level contribution if one has already proved the no-extraction and
ineligibility conditions.

## Recommended narrowed statement

For the explicit v2 `D`, prove a contextual marked-payload theorem using the
existing sorted-exterior/linearity induction. The theorem should say that,
for every closed context and every residual retaining the marked displayed
field, each surviving marked constructor has an ancestor chain consisting of
the original parameter region and `F_K` payload regions. No marked interior
letter can be promoted to the application root of a field outside that chain.
Then split the application.

* If one ancestor is an ineligible closed zero, the no-escape lemma permits
  omitting the whole region from the graph.
* If all ancestors are β-equivalent to `P`, the positions are eligible and
  the graph must account for them. The open return does not exclude this case.
* If the context opens another old field after the recorded reading, update
  the height bound by the number of added fields. The original low-height
  bound cannot be reused unchanged.

Status remains **PENDING**. The actual carrier appears to have the needed
linear no-extraction shape, but the open-return identity alone is insufficient,
and the arbitrary closed-context/zero-ancestor rigidity claim is unproved.

## Follow-up referee verdict on `central/shield.md`

The narrowed one-path statement is materially better. I found no genuine
counterexample under these hypotheses: the displayed field root is fixed on a
protected path of depth `d`, the protecting regions are literal `F_e` fields
or their `Ω e V` prefixes, and the old-pair invariant supplies one retained
free occurrence in the common residual. Along that path there are at most two
closed-zero ancestors per displayed field. The earlier objection about adding
more fields after the recorded reading does not apply to this statement,
because it does not claim a bound on arbitrary later displays.

Two conditions still need to be explicit for the proof to be valid.

1. The phrase “erasure of all occurrences also qualifies” must be removed from
   the lower-bound hypothesis. Confluence gives a common reduct of `J(v)` and
   `J_n(v)`, but if that reduct has no free `v`, the lower bound is vacuous and
   there is no contradiction with the `2d` upper bound. The application needs a
   retained free occurrence in every relevant common residual, or a separately
   proved old-wrapper persistence lemma for the actual `D` and `F_K` path.

2. The upper-bound replay must quantify over a reduction that retains the
   specified marked field root. A generic closed context can duplicate or erase
   an unprotected occurrence. The field/list and neutral-pair assumptions can
   provide the required retained residual for the mixed path, but this should
   be stated as a premise of the theorem and used when choosing the common
   reduct.

The statement that a `v`-region becomes a closed zero after filling is sound
for the literal field and `Ω e V` ancestors because their Ω head cannot expose
a lambda. It should not be presented as a property of arbitrary open regions
without that head/closure lemma. With these repairs, the open-return argument
is a valid conditional exclusion of the delayed carrier class. It remains a
local obstruction and does not settle the real minimum or Q001.

## Final follow-up verdict on the addendum

The new persistence and erased-case clauses close the logical objection for
the **conditional** statement. If the open term has a v-free reduct,
persistence of the marked field gives a common reduct with both a surviving
`v` and no `v`, which is impossible. If no v-free reduct exists, every
β-equivalent reduct retains at least one free occurrence, so the lower field-
depth bound applies to the common reduct. Counting only residuals of the
literal protecting fields also removes the concern about arbitrary open
regions becoming zero after filling.

The persistence clause is still an ordinary residual lemma that must be
proved for the selected v2 reading. The Ω head, neutral list wrapper, and old
pair are the right ingredients, but they do not follow from the open-return
equation alone. Displays where the marked print can be erased must remain
outside the theorem.

Final verdict: **PASS for the conditional open-return lemma, PENDING for its
instantiation at every real minimum.** I found no counterexample once
persistence and the no-v-free split are included. This remains a local
exclusion and does not settle Q001.
