# Review of literal recovery

26 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-8090945160) · [Base](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/9d9e04edc0a6244fb55c6d85171b96968fd9a342)

**Verdict.** Accept the four notes as ordinary arguments with
the corrections below. Independent readers checked the table,
rotation, selector, bounded-width argument, open labels, exact
price and effective selection separately. No finite count above
one, nor a proof that such counts are impossible, follows.

## Which quantifier changes the result?

* [Distance](../notes/resolution/distance.md) fixes a target and
  varies the source over the entire fixed class. Every natural
  depth occurs in a single-class example. From each starting
  source one can also reach arbitrarily expensive sources. A
  positive cost cannot drop to zero along reductions of that
  same source.
* [Shift](../notes/resolution/shift.md) permits a fixed number
  of new applications. A collision of two normal labels gives
  a common pair of bounds for both calls. Across examples with
  one class, the least number of new applications can be any
  nonnegative integer. The rotation's lower bound needs only
  the cases before the first full lap. At zero reading depth a
  projection still costs its own supplies.
* [Reverse](../notes/resolution/reverse.md) fixes a source in
  the table example. Varying the selector gives effective
  targets exceeding any given price even after arbitrarily
  many new applications.
* [Labels](../notes/resolution/labels.md) keeps the selector
  and decoder fixed. All but finitely many closed normal
  labels exceed any one threshold in that same example.
  There is no algorithm that always names one above a
  requested threshold. Neither high price nor literal
  recovery itself distinguishes closed classes in the table.

## The old site and premature opening

Both the table and the [single list](heights.md#the-application-of-a-child-to-a-tail)
needed a missing application rule for tails. With the linear
names split at that application, its operator keeps the base
sort and cannot expose a binder. Substitution for a pending
index is performed before the independent reductions of its
copies. The print must reduce **to** the occurrence in question.
Mere convertibility would not justify projecting the delivery.

One reader tested an unfinished decoder on V = B B. At
E box(B) box(B), supply the first box and unpack it under the
remaining binder. Writing r = g π π gives a genuine early step

    (λg.B r) box(B) → (λg.r D′ Q I (r r)) box(B).

Supplying the second box and unpacking its three occurrences
now delivers B D′ Q I V, the first reduct of V. The direct
route delivers V. Requiring exactly V after arbitrary work
would be wrong. The comparison uses a reduct of the delivered
answer, reached from the previously observed spelling by free
steps. Independently, the finite controls test a prepared cell,
a tail and delivery inside an unfinished iteration.

## Rotation, prices and labels

The rotation argument must preserve the open variable when
passing through a projection. The lower transfer uses a neutral
argument z π before filling. A bound on the number of copies
is unnecessary. The argument for the whole fixed class uses
only beta equality to a tuple obtained after applying the
operator. There is no eta step.

For the specified six-binder selector, exposing Ω u costs
one more step than exposing the head that produces it. The
sharp 2n+2 bound includes n = 0. For a general selector the
weaker statement in the note remains separate. The original
finite budget control discarded a terminal state if fields
remained. This can hide a path after earlier work advanced
the bottom. The corrected test keeps its fee. An independent
enumeration with absolute due times checked the bound before
the repair was accepted.

A finite completion of a stage gives a cut on all competing
small completions by lifting a weak head path **backwards**
with the same number of parallel rounds. This shortened the
original width proof. The list grammar allows the free hole
in an open exterior. Under each binder a marked ambient
label must be lifted, even inside either half of a call.

A join with an open target gives a display of the target class.
It may fail to give the literal target, as the erased z in
[§7](../notes/resolution/labels.md#7-arbitrary-programs-as-labels)
shows. The exact price proof uses the old site instead of
inferring a reading from an arbitrary display. For the control
with just one decoder in the table, a changed reading forces
a matching entry at a strictly smaller index than the depth.
The second normal decoder is absent at every such index. This
control and the exhaustive table are distinct installations.
A reader of the [combined draft](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/6790b431d596ad72c694a6c788de3007a455e0d2)
caught an ambiguity in this comparison. The final paragraph
of §10 now rebuilds the alternative decoder using the F of
the exhaustive installation before applying its coverage
theorem. Moving the old literal terms across would be invalid.

## What the effective test uses

The waiting program searches for a comparison by checking
finite syntax. It never waits for the label to finish before
that search. The stop flag forces Ω, ruling out an exposed
binder on the chosen finite path by confluence. The other
branch returns normal guarded code. This distinction is what
allows even a divergent requested term to be restored exactly.

One cannot replace the labelled call by an arbitrary context
of fixed terms. For F = I, take A(s) = (λx.I) s and X = A(I).
All the A(s) are convertible and fixed, but no open power of
I can give a reading from X of A(λx y.x). The open power
reduces to the variable, and X cannot reduce to that target.

## Checks and boundaries

The inputs linked in all four notes were checked on the same
base as this review, with Lean 4.33.1 and warnings as errors.
The following supplemental inputs include their exact commands
and SHA-256 values.

* [Projection and cost](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-8091062392) checks pending
  substitutions, transport, the lower projection transfer and
  the final selector charge. The original two modules for
  selectors and free pairs duplicated declarations. The
  combined test uses the matching shared definitions once.
* [Width and open labels](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-8091409548) checks the
  prefix bound subject to the stage laws, the revised free
  rule, free decoding, lifted occurrences and the last index
  subject to field stripping.
* [Exact prices and effective selection](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-8091586842)
  checks transport with a literal or varying bottom, another
  decoder, the two lower-bound inductions and the protected
  program output. The effective interpreter, table syntax
  invariants and all-solution conclusions are ordinary proofs.

Run the companions from the repository root without Python
optimization.

```sh
for check in heights table_distance rotate reverse label_width
do
  python3.12 -B "experiments/resolution/$check.py" || exit 1
done
```

All passed with Python 3.12.5. The checks include 20 guarded
prints, 30 stream lookups and six iteration depths, 920
substitution cases, 224 projections, 41 selectors, 1,296
budgets, both orders of the changed open labels, widths
1, 3, 9, 27, 81 and 8,640 index cases. They are finite
controls. No completeness conclusion relies on those counts.

**Remaining question.** Can two different closed fixed classes
force effective lower bounds at a single labelled call, or
force a solution outside all such calls to generate infinitely
many further classes? Merely varying the selector or listing
all closed labels of one decoder fails the controls above.
