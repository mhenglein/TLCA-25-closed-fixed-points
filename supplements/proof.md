# Two-input extraction under explicit cutoffs

[Source](CloudPilot25.lean) · [Project](../README.md)

From the repository root run `python3 -I supplements/replay.py` with Python 3.11 or newer and the project’s pinned Lean toolchain on PATH. This independent check compiles the imported sources in a temporary directory, runs a fresh kernel replay and checks the dependencies of every declaration in the supplement. It leaves the main import list unchanged.

## Original research note

The original checks below describe the development layout. Use the command above for this edition.

[Claim](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/137#issuecomment-7693295086)
on base 1b2ba848e6e1a2155bd2ff331f6c91c821d4671d.
The coverage draft e1822e759a16bca1416c68ff234b0a86bfd2d8df
counts programs. This check concerns extraction from a finite exception.

## Route before implementation

Use the A083 binary cutoff once on the existential test outside the
written list. For each listed program either it retracts or its unary
test misses an argument. Combine unary bounds by list induction and
take the maximum with the binary bound. Every later joint success on
distinct indices must now be a listed retraction. Use coverage only
at that final bound. Test the empty list, a repeated exceptional input
and a witness varying with the pair.

## Result and assumption ledger

[Lean source](CloudPilot25.lean) in
`FrontierResearch.CloudPilot25`. Conditional implication checked.
For any closed C, let D be the β-range of P C. The imported
`OneContext.Local.Hit C h x` says h x belongs to D and h fixes P C x
modulo β. By `Local.full`, passing everywhere is equivalent to mapping
every closed input into D and fixing every member of D.

* Fix one w from naturals to closed terms. `UnaryCutoff w` assumes eventual
  failure for every searchable β-invariant unary predicate missing some
  input. `PairCutoff w` assumes the binary instance for `Outside H S l`.
  Here H has a uniform finite certificate on the syntax of h applied to x
  and is stable under β in x. A miss anywhere implies one bound excluding
  joint successes outside l at all later distinct indices. The quantifier
  over h is inside Outside. Bounds depending on h would be insufficient.
* `Histories.Search S` supplies a Build verifier for membership of written
  closed syntax in S with an existential finite tree certificate. S need
  not be β-saturated. `TwoZeros.test` supplies the uniform verifier for Hit.
  `Local.stable` and `Local.positive` give argument stability and unary search.
* `Exception C S l` gives arbitrary closed x,y, possibly equal, for which
  every joint success in S belongs literally to the finite list l. Extra
  entries and duplicates are harmless. With l empty, tail excludes all
  late distinct joint hits. Finitely many program β-classes would not
  justify filtering by literal equality. Decoding h only up to β can
  change both membership tests.
* `listed` proves the finite unary bound. `tail` proves the simultaneous
  conclusion above without coverage. `LatePairs` says for every N there
  exist i,j ≥ N with i ≠ j and one h in S hitting both w i and w j.
  This permits h to vary with the pair. `extract` returns a retraction
  belonging to both S and l. No exactness premise is used.

## Ordinary inputs and limits

[Ordinary A083 §3](../notes/zero-return.md#3-one-sequence-chosen-before-the-maps)
supplies a single sequence of zeros satisfying both cutoffs. In ordinary
mathematics, dovetail written h and three certificates for membership and
the two hits, skipping literal list members. Finite Build computations
are effective by structural recursion. The same h witnesses stability
in either input. Thus Outside is positive. Constructing the common
sequence and applying this computability argument remain outside this
module. The existing Lean Sequence.Universal gives unary avoidance only.
Zerohood and disjoint cycles are unused once the bounds are supplied.
No translation from arbitrary c.e. presentations to Search S is proved.
For the ordinary c.e. version, enumerate S directly in the same argument.

No classifier or family meeting all the hypotheses for an exact C is
produced. No fixed-class count follows here. The next test is whether
any exact C admits a common passing program for every closed pair.
A failed pair even with all programs available excludes LatePairs for
that C by ordinary A083. Q001 remains open.

## Distinctness control

`diagonal` takes β-distinct data a,b and uses the searchable family
of h with h a =β h b. Preimages of a,b give an exceptional pair with
no common success. For every sequence and every N, the constant at
P C (w N) passes at i = j = N. No member of this family retracts,
since it would fix both a and b. This refutes extraction in S after
dropping distinctness. Retractions outside S are unconstrained.
`identityData` gives such data concretely for C = I. `exactData`
supplies them conditionally under SwapLabels.Realizes 1 C.

## Checks

Fresh Git archive of the base plus this module, official Lean 4.33.1
Linux x86_64 under /tmp. From formal, run

    lake build +FrontierResearch.CloudPilot25
    lake env leanchecker FrontierResearch.CloudPilot25

PASS in 27.502 s (83 jobs) and 0.406 s respectively. Import the module
in `lake env lean --stdin` and run `#check` and `#print axioms` on each
fully qualified declaration (PASS in 0.232 s). All five definitions
are axiom-free. All six theorems use propext and Quot.sound, with
Classical.choice additionally in listed, tail and extract. No placeholders.
An initial diagonal build used unavailable le_rfl, corrected to Nat.le_refl.
One independent read-only Codex reviewer checked definitions, quantifiers,
ordinary assumptions and both controls. No bounded experiments, whole-tree
reproduction, integration, registry edits or publication.
