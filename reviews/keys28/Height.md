# Earlier review · Height

28 December 2026 · [Current assessment](probes.md) · [Trial manifest](../../results/keys28/probes/checksums.tsv)

Original retained terminal and the first proposed delayed key. The four trial names map in order to PShape1 through PShape4. The material below records an earlier review. Local paths are shortened. The current proof and status take precedence.

> # K28 / Pkeys independent audit
>
> ## First verdict
>
> The proposed positional lemma is insufficient. “The same C021 site is old
> or printed at J” is a source-position statement, not a value-bearing
> periodicity statement. It does not identify the right child with a known
> `F_J`-periodic term, and it does not provide a coherent residual occurrence
> when a reduction enters, duplicates, or erases that child.
>
> This remains true for the cleaner `w_n` family. The family removes the static
> terminal P, but it does not by itself repair persistence, key stability, or
> replay.
>
> ## Formal evidence
>
> All files below are private scratch in this directory. Each was run from
> `formal/` with:
>
> ```text
> LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true -j1 --stdin < FILE.src > FILE.log 2>&1
> ```
>
> * `trial1.src` / `trial1.log` PASS: an old-to-old positional witness can have
>   a child `P` periodic for `F_K = const P` while the same child is not periodic
>   for the edited `F_J = const ident`. This is a concrete normal-form
>   counterexample to transferring periodicity from the positional label alone.
>   It also proves `periodicRed`: once periodicity under the same operator is
>   actually known, arbitrary internal reducts preserve it.
> * `trial2.src` / `trial2.log` PASS: for
>   `w τ = λh.h Ω τ`, `π = λa b.a`, and arbitrary closed `σ`,
>   `keyS τ σ = (w τ) π σ` reduces to `Ω σ`, independently of `τ`. Thus
>   `k(w_n)` erases the distinguishing `τ_n`; literal pending operands can only
>   separate the `w_n` values if an additional persistence/projection theorem
>   keeps those operands visible.
> * `trial3.src` / `trial3.log` PASS: a pending lambda operator can erase its
>   operand (`(λw.I) w_n → I`) or duplicate it
>   (`(λw.w w) w_n → w_n w_n`). A lambda reduct for the pending operator alone
>   therefore does not establish a unique surviving child.
> * `trial4.src` / `trial4.log` PASS: the key-erasure calculation above with
>   arbitrary `σ`, not just `ident`.
>
> ## Audit of the cleaner family
>
> For `w_n = λh.h Ω τ_n` and `π = λa b.a`:
>
> ```text
> (w_n π) σ  →  (π Ω τ_n) σ  →  Ω σ.
> ```
>
> So the key is independent of `τ_n`. If `σ = π`, this is the K-shaped key
> `Ω π`; if `σ` is the second selector, it is the J-shaped key `Ω σ`. A claimed
> structural K→J edit must therefore specify exactly which literal selector is
> edited and prove that the edit survives the key computation. The fact that
> `w_n` contains no literal K is not by itself such a proof.
>
> The proposed “old vs old” separation also needs more than a literal pending
> argument. In `R = λs w. Ω (k(w)) L_{k(w)}([s s w])`, `w` occurs in both the key
> and the bracket payload. The root supply can make multiple residuals, and an
> arbitrary reduct of a pending operator may choose a residual, erase it, or
> copy it. A common reduct of two pending terms cannot be projected to
> `w_n` versus `w_m` until a designated live occurrence and a residual map are
> proved. C021’s old/printed classification is existential; it does not choose
> the same ancestry at later stages.
>
> ## Period phases and reductions inside the child
>
> The useful positive fact is conditional: if `U` is genuinely periodic for a
> fixed `F_J`, every phase `it F_J i U` is periodic, and every reduct of every
> phase is periodic. `trial1` and `trial2` check these facts using the repository
> definitions of `Periodic`, `it`, `Beta`, and `Red`.
>
> What is still missing is key stability. Periodicity alone does not imply
>
> ```text
> k (it F_J i U) =β J  for every i.
> ```
>
> The printer must either establish this explicitly for every phase used by the
> replay, or use a key projection invariant that is constant across the whole
> periodic orbit. It also must return a value known periodic under that same
> `F_J`; merely printing a C021 pair at J does not supply that value relation.
>
> ## Static P and circularity
>
> Adding a terminal P after proving the printer changes every `F_c` and every
> default `b(c)`. It can change the C021 predicate, the accepted links, and the
> periodic inputs, so the old printer proof cannot simply be reused. Adding P
> before the printer is sound only if P is included in the self-referential
> syntax/index construction and all C021 links are rechecked for the resulting
> program. A “common inert terminal” shortcut still needs a proof that no
> decoder/list path inspects, copies, or erases it.
>
> The no-terminal `R R w_n` variant is cleaner and avoids this circularity, but
> then the persistence/projection lemma for the literal `w_n` is indispensable.
>
> ## Decisive repair
>
> Replace the positional lemma by a persistent value-bearing residual lemma:
>
> 1. For every selected left old site and every finite common reduction, choose
>    a designated right residual occurrence and prove it survives the next step
>    (a one-live-copy/linearity invariant for the wrapper and list).
> 2. At that occurrence prove either `Beta child U_i` for a supplied periodic
>    `U_i` under the same `F_J`, or `Beta child b(J)` with a period witness.
>    “Old or printed” without this value clause is not enough.
> 3. Prove key stability for all phases used by the replay, e.g.
>    `Beta (k (it F_J i U)) J` for every required `i`.
> 4. Prove the residual map commutes with arbitrary reductions in the child;
>    then `periodicRed` handles reductions that enter it. This must be an
>    induction on residuals/contexts, not a replay assertion from aligned
>    syntax alone.
>
> No finite proof-length bound is needed for the local periodicity transfer once
> these invariants hold, but a separate well-founded descent or cofinality
> argument is still needed to ensure that the selected residual is eventually
> reached. The current positional lemma does not provide that descent.
>
> ## Status
>
> Formal probes: PASS. Ordinary audit: the proposed implication is REFUTED under
> the stated assumptions; the global construction remains OPEN. No repository,
> publication, or GitHub files were changed.
