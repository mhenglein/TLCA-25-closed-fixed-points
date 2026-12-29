# Earlier review · Installed

28 December 2026 · [Current assessment](probes.md) · [Trial manifest](../../results/keys28/probes/checksums.tsv)

The intermediate conditional proof is InstalledFirst. The claim about tuples refers to equality of two coordinates. Program equality requires more. The final compiler and the exact theorem are in ClosedKeys. The material below records an earlier review. Local paths are shortened. The current proof and status take precedence.

> # Independent audit of `InstalledFirst.src`
>
> Date: 2026-12-28.  Scope: read-only audit of the private source
> `lead/InstalledFirst.src` and the imported definitions used by its final
> `Installed` namespace.  No repository or GitHub files were changed.
>
> ## Evidence and strict replay
>
> The audited source has SHA-256
> `06ad89c7b1b600c89831df3d2c27c04528d19cda2c13ba6c76f31314ac8cac13`.
> The imported declarations were read in `formal/FrontierResearch/Injective.lean`,
> `Links.lean`, `FixedTraces/Stage.lean`, `FixedTraces/Select.lean`, and
> `FixedTraces/Shell.lean`.  The source was replayed from `formal/` with:
>
> ```text
> LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true -j1 --stdin \
>   < InstalledFirst.src
> ```
>
> Result: `RC:0`, no warnings or placeholders.  The `#print axioms` output lists
> only the expected library axioms (`propext`, `Quot.sound`, and, for the
> choice-based search/selection lemmas, `Classical.choice`).  In particular,
> `Installed.uniqueH` and `Installed.one` use only `propext` and `Quot.sound`.
>
> ## Verdict
>
> The final formal argument is sound **conditional on the full `Installed`
> structure**.  It does not accidentally use `sorry` or circularly invoke its
> conclusion.  It proves one `H` periodic beta-class, coordinatewise simulation
> of every closed endomap, synchronized-orbit reflection, and the opposite-key
> barrier.  It does **not** prove that every joint tuple is `H`-periodic, nor
> that there is exactly one joint tuple or one `P` representative.  If “one
> available joint periodic tuple” means existence of the default tuple, that is
> proved; if it means uniqueness or that all joint tuples lie in the default
> class, it is an overclaim.
>
> ## What `Installed` actually assumes
>
> At lines 1273--1285, the definitions are:
>
> ```lean
> Joint C U := ∀ i, Periodic (act i (C i)) (U ·ₗ key i)
>
> eval   : ∀ U i, Beta (H ·ₗ U ·ₗ key i)
>                  (act i (C i) ·ₗ (U ·ₗ key i))
> good   : ∀ k, Joint C (P k)
> covers : ∀ U, Joint C U → ∃ k, P k = U
> raw    : ∀ i k, Beta (entry (C i) k) (P k ·ₗ key i) ∧
>                  Beta (twice (C i) k) (point H ·ₗ key i)
> link   : ∀ k, Beta (H ·ₗ P k) (H ·ₗ point H)
> ```
>
> `eval` is an all-closed-input schema, quantified over `U`; it is not an
> open-term equality containing a free variable and it does not provide an
> extensionality/retraction theorem.  `link` is also a closed equality at each
> `P k`, not `Beta H H'` as operators and not a statement for arbitrary `U`
> unless `covers` is first applied.  The default is exactly the global
> `point H`, with `pointFixed H : Fixed H (point H)`.
>
> The `covers` hypothesis is syntactic equality (`P k = U`), not beta equality.
> It is a very strong exact enumeration assumption, but it says neither that
> the index is unique nor that a joint tuple is `H`-periodic.  `good` likewise
> only gives periodicity of the two key projections under their two `act`
> operators.
>
> ## Claims checked
>
> ### One `H` periodic class: PASS
>
> `Installed.supplies` (1297--1300) correctly transports a periodicity witness
> for `H U` through `eval` to `Joint C U`.  `base` supplies the default joint
> tuple.  `sameNext` uses `covers` and `link` to obtain
> `Beta (H U) (H (point H))` for any joint `U`.  `one` then applies
> `Injective.cancelPeriodic` to `U` and `point H`, so it proves the stronger
> statement
>
> ```text
> Periodic H U -> Beta U (point H).
> ```
>
> `uniqueH` (1331--1332) is therefore a valid packaging of the fixed-point
> consequence: `Unique H` means one fixed-point beta-class.  No conclusion is
> assumed in the `Installed` fields; the cancellation and the supplied
> periodicity witness are explicit.
>
> ### “Exactly one available joint periodic tuple”: conditional / ambiguous
>
> Existence is available: `base : Joint C (point H)`, and `covers` applied to
> `base` gives some `k` with `P k = point H`.  But the source has no
>
> ```text
> Joint C U -> Periodic H U
> Periodic H (P k)
> P k = P l -> k = l
> Joint C U -> Beta U (point H)
> ```
>
> lemma or field.  `sameTuple` (1311--1314) only proves
> `Beta (U · key i) (point H · key i)` for each coordinate.  It cannot be
> lifted to `Beta U (point H)` without a separate retraction/extensionality
> theorem.  `link` is not injective and does not provide that reflection.
> Consequently `P` may contain duplicate representatives and may contain joint
> tuples that are not known to be `H`-periodic.  The valid statement is “all
> `H`-periodic tuples lie in the default class, and the default tuple is an
> available joint tuple,” not “the joint predicate has exactly one tuple.”
>
> ### Coordinate dynamics for every closed `s`: PASS, with exact scope
>
> `image` (1228--1229) is
>
> ```text
> point i c (drive s) (cargo x),
> ```
>
> not a raw insertion of `s`.  `driveAt` transports iterates of `drive s` on
> `cargo x` to `cargo (it s n x)`.  Thus `orbitLaw` (1235--1237) correctly
> simulates every closed `s` through this encoding:
>
> ```text
> Beta (image i c s x)
>   (it (act i c) n (image i c s (it s n x))).
> ```
>
> For an installed coordinate, `l.links` supplies the companion link needed by
> `orbitExact` (1239--1245), yielding exactly
>
> ```text
> Beta (image i (C i) s x) (image i (C i) s y)
>   <-> ∃ n, Beta (it s n x) (it s n y).
> ```
>
> This is synchronized equality at one common time `n`.  It is not a claim that
> arbitrary eventual recurrence is ordinary periodicity of `x`; the explicit
> `returnsExactly` theorem retains the `m+n` offset and is the correct precise
> form for returns.
>
> `injection` (1337--1350) is also sound.  `raw` plus `sameTuple (good k)` gives
> the required literal `entry`/`twice` links, and imported
> `FrontierResearch.Links.injectiveIff` turns those links into injectivity of
> each `act i (C i)`.  This is a genuine conditional derivation, not an
> assumed classifier-injectivity field.
>
> ### No return at the opposite key: PASS under the stated meaning
>
> `barrier` (1231--1233) proves, from
>
> ```text
> Beta (q · key i) (image i c s x),
> ∀ listed x, Periodic (act j e) x,
> i ≠ j,
> ```
>
> that `q · key j` is not periodic under `act j e`.  Instantiating `c := C i`,
> `e := C j`, and the first component of `l.links` supplies the required listed
> periodicity.  Hence an image available at one installed key cannot have a
> return at the other installed key.  This excludes periodicity of the opposite
> key projection; it should not be paraphrased as exclusion of every arbitrary
> beta equality unless “return” is defined exactly as `Periodic`.
>
> ## Ink/Passage dependency check
>
> The earlier raw concerns are not silently discharged by the names `Ink` and
> `Passage`:
>
> * `Ink` is closed under `pair`, `abs`, `map`, and `subst`, but its `hit` case
>   still requires an explicit `S x` and `Red (closedIn x) z`.  `Still S` is a
>   separate no-lambda-reduct hypothesis used by `Ink.asLam`/`pulls`; it is not
>   inferred from an arbitrary installed tuple.
> * `Passage.transfer` requires `large x`, no lambda reduct for `x`, an `Edit`
>   witness, and a beta endpoint.  Its conclusion is deliberately a disjunction
>   `t = y ∨ Stages.Listed e t`; it does not always recover the literal `y`.
> * `Back.step`, `Back.stable`, and `Back.prints` are hypotheses.  In
>   `Passage.excludes`, the extra premise
>   `∀ z, Red x z -> Tower i z` is also an explicit assumption.  `Tower.big` and
>   `Tower.still` can discharge size/no-lambda obligations for terms already
>   carrying a `Tower` certificate, but they do not prove that every reduction
>   of an arbitrary `P k` is a `Tower`.
> * The final opposite-key barrier uses the guarded `oldPair`/`Passage.seeList`
>   route and the `Links.other` periodicity supplied by `Installed.links`.  The
>   structural lemmas therefore support the barrier once those hypotheses are
>   supplied, but they do not construct `Installed.raw`, `Installed.link`,
>   `good`, or `covers`.  Those five fields remain the external installation
>   obligation.
>
> ## Final disposition
>
> `InstalledFirst.src` is a strict, axiom-transparent conditional result.  Keep
> the following wording: “an `Installed` witness forces one `H` periodic beta
> class; realizes every closed endomap through the `drive/cargo` image; reflects
> image equality as synchronized source orbits; and excludes opposite-key
> periodic returns.”  Do not claim that it proves uniqueness of the joint
> predicate, periodicity of every `P k` under `H`, or an open/extensional `H`
> equation.  To obtain those stronger claims add an explicit field such as
> `Joint C U -> Periodic H U` (or a direct `Joint C U -> Beta U (point H)`) and,
> if an actual unique representative is wanted, a separate beta-class
> separation/quotient condition on `P`.
