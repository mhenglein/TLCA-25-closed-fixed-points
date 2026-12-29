# Earlier review · Links

28 December 2026 · [Current assessment](probes.md) · [Trial manifest](../../results/keys28/probes/checksums.tsv)

This early note labels the work #149. The actual claim for the new question is #150. The four bridge names map to Printer1 through Printer4. The material below records an earlier review. Local paths are shortened. The current proof and status take precedence.

> # PrinterKeys independent audit
>
> 28 December 2026, issue #149 / P28.  Private review only; no repository or
> GitHub files were changed.  The question was whether the joint-return graph
>
>     F_c x = Ω c (L_c x),
>     R_c = λu.F_c (u u),
>     b(c) = R_c R_c,
>     H X = λf.F_f (X f)
>
> still works after removing the extra `[x]` pack, when a total numerical trial
> checks `U K` periodic for `F_K` and `U J` periodic for `F_J`, and an accepted
> `U` installs the literal links `[U c]` / `[b(c)]` for every `c`.
>
> ## First verdict
>
> The direct, unpacked bridge is sound.  There is no new obstacle caused by
> replacing `F_c x = Ω c (L_c [x])` by `F_c x = Ω c (L_c x)`: a literal list
> link is immediately a beta link between `F_c (U c)` and `F_c (b(c))` by
> congruence, and `Injective.cancelPeriodic` cancels it whenever both values
> are periodic under `F_c`.
>
> The proposed graph therefore collapses every *coordinate* of an H-periodic
> term, provided all of the following are explicit:
>
> 1. the trial is an exhaustive proof-carrying enumeration of `(U, pK, pJ)`;
> 2. an accepted `U` installs the direct link for every closed `c`, not only at
>    `K` and `J`;
> 3. the ordinary pointwise induction for `H` is proved, so an H-period gives a
>    period of `U c` under every `F_c`; and
> 4. `b(c)` is the literal knot default, hence periodic (indeed fixed) under
>    `F_c`.
>
> This does **not yet collapse every H-periodic closed beta class**.  Coordinate
> agreement
>
>     ∀ closed c,  U c =β b(c)
>
> does not by itself imply beta equality of the two operators `U` and
> `λf.b(f)`: pure beta has no general extensionality or eta rule.  A separate
> open-variable/body comparison (or a finite tuple constructor with projections)
> is still required.  The finite Church-tuple case is safe; `boxCongr` gives
> tuple beta equality from coordinate beta equalities.  The arbitrary function
> case remains a precise gap, not a refutation of the coordinate bridge.
>
> ## Exact Lean evidence
>
> All commands were run from `formal/` with Lean 4.33.1:
>
>     LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true -j1 --stdin < <source>
>
> The private sources and logs are:
>
> * `bridge1.src` / `bridge1.log` — defines the un-packed `knot` and `default`,
>   proves `defaultFixed`, `fixedPeriodic`, and
>   `directLinkCancel`.  The latter is exactly
>
>       Periodic F U → Beta (F U) (F (b F)) → Beta U (b F)
>
>   using the periodic-point cancellation theorem.  PASS, exit 0.
> * `bridge2.src` / `bridge2.log` — proves `listLink`: a beta link
>   `L c U =β L c V` gives
>   `Ω c (L c U) =β Ω c (L c V)` with no pack or projection lemma.  It also
>   contains `twoProbeGap`, an explicit total Nat control showing that
>   periodicity and direct links at only probes 0 and 1 do not imply equality at
>   an arbitrary coordinate 2.  PASS, exit 0.
> * `bridge3.src` / `bridge3.log` — proves the first-order pointwise calculation
>   for `H X = (c ↦ F c (X c))`, the H-period-to-coordinate-period implication,
>   coordinatewise cancellation under direct links, and Church-pair collapse.
>   PASS, exit 0.
> * `bridge4.src` / `bridge4.log` — the beta-level version.  Under the explicit
>   ordinary hypothesis
>
>       Beta ((it H n X) c) (it (F c) n (X c))
>
>   it proves `periodicCoordinate`, `jointFromH` at `K,J`, and
>   `hLinksCollapse` for all `c`.  This is the exact statement the concrete
>   H-syntax must instantiate.  PASS, exit 0; the three declarations use no
>   additional axioms.
>
> ## What is legitimate
>
> For `b(c)` the root contraction is literal:
>
>     (λu.F_c (u u)) R_c  →  F_c (R_c R_c) = F_c (b(c)).
>
> Thus `b(c)` is fixed and is a period-0 witness.  If an accepted `U` has a
> finite proof that `U K` is periodic under `F_K` and `U J` is periodic under
> `F_J`, the checker can be total and independent of `c` by enumerating a
> triple `(U, certificateK, certificateJ)`.  It validates the two finite beta
> proof objects and either emits the all-`c` link or falls back.  Every
> H-periodic `U` has a period witness at every coordinate, so its K/J witnesses
> occur somewhere in this exhaustive triple enumeration.
>
> That is different from one trial which fixes `U` and waits unboundedly for
> both proofs, then falls back if neither appears.  Such a trial is not total:
> failure of a periodicity statement is not semidecidable.  The source must
> make the proof witnesses (or an equivalent finite certificate code) part of
> the enumerated input, and must prove that the enumeration covers every
> closed `U` and every finite pair of witnesses.
>
> The C021 step must also be literal: the installed endpoint at the selected
> level must be the actual pair for `U,c` and `b(c)`.  A generic statement that
> the generated equivalence contains a desired equality is not enough for the
> direct endpoint argument.  Once the endpoint is literal and the no-pack
> shape is in place, `bridge2.listLink` supplies the exact `F_c`-image link.
>
> ## Remaining failure modes to close
>
> * **Only two probes:** `twoProbeGap` refutes the inference from K/J facts to
>   all coordinates.  The valid route is instead: H-periodicity gives all
>   coordinate periods; K/J only certify that `U` is accepted; the accepted
>   record must then install links for every `c`.
> * **Operator equality:** coordinate beta equalities do not automatically
>   compare `U` with the canonical function.  This is the main unresolved
>   implication for “all H-periodic classes.”  A finite returned tuple avoids it
>   through `boxCongr`; a function-valued solution needs an open `f` proof,
>   an injective tuple encoding with a proved retraction, or another explicit
>   beta-level extensionality argument.  Closed agreement alone is insufficient
>   as a proof step.
> * **False-positive accepted U:** K/J periodicity is only a sufficient
>   admission test for the H-periodic family, not a characterization of all
>   accepted U.  A false-positive `U` still installs all-c links.  This is harmless
>   for the conditional statement about a final H-periodic U (that U has all
>   periods and cancellation applies), but it is not harmless for any separate
>   claim about row fixed sets or absence of unintended C021 edges.  Such a claim
>   needs an additional safety argument.
> * **Pack notation:** if `[U c]` in the concrete source is still an actual
>   lambda pack rather than merely notation for a literal C021 endpoint, then
>   `listLink` above does not apply; a pack faithful/cancellation lemma is needed.
>   The parent’s revised direct definition removes this issue only if the
>   endpoint really is `L_c (U c)`.
>
> ## Handoff
>
> Status: **conditional PASS for the unpacked coordinate bridge; OPEN for whole
> H-periodic beta-class collapse**.  Preserve `bridge1` through `bridge4` and
> their logs.  The next decisive check is to instantiate `bridge4.pointwise`
> with the actual `H` syntax and to add a term-level argument turning the
> coordinate result into beta equality (or explicitly downgrade the result to
> coordinate collapse).
>
> SHA-256 (sources):
>
>     6097369ae324374377376eedbcf04fc3cae7aa923c15ec1ae0429159511a2747  bridge1.src
>     90fa619f43057ea61f6d7cdc4245f36221143c19bb632ea65cba62c90b780b7f  bridge2.src
>     0ee7384f53ae98dc423a61091c8303fc79a93e8160ea694d9aefc023950bc550  bridge3.src
>     33c4c54cdec86b0e12d44a31ae08bb133f44b382287814e1b9c97e33b759929c  bridge4.src
