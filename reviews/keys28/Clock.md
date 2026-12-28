# Earlier review · Clock

28 December 2026 · [Current assessment](probes.md) · [Trial manifest](../../results/keys28/probes/checksums.tsv)

The three trial names map to Scott1 through Scott3. Rotor in the final proof instead reuses the fully checked packet construction. The material below records an earlier review. Local paths are shortened. The current proof and status take precedence.

> # ClockKeys handoff
>
> ## First verdict
>
> PASS for the pure beta state machine, phase successor, and key erasure;
> CONDITIONAL for use inside the pending `R`/`Q` comparison.  The successor does
> not inspect an arbitrary closed value.  It projects only the designated hidden
> state `w tau` with a fixed selector.  It therefore gives the parent a clean
> infinite disjoint union of finite cycles.  It does not by itself prove that an
> arbitrary reduction of a pending term retains a live copy of that state.
>
> ## Lean evidence
>
> All files below are private scratch only; there were no repository or GitHub
> writes.
>
> * `trial1.src` / empty `trial1.log`: symbolic proof of `projectRho` and
>   `S_step`.
> * `trial2.src` / `trial2.log`: preserved failed attempt.  The generic
>   `stepSucc` calculation was left with nested substitutions; this is a proof
>   engineering failure, not a counterexample to the Scott calculation.
> * `trial3.src` / empty `trial3.log`: strict rerun, including the normal-form
>   Scott numerals `scNorm`, normal payload examples, `S_next_step`, and the
>   zero Scott transition.
>
> The deterministic command for the passing source was:
>
> ```text
> cd formal
> LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true -j1 --stdin \
>   < ClockKeys/trial3.src \
>   > ClockKeys/trial3.log 2>&1
> ```
>
> The result was `RC=0` with an empty log.
>
> ## The term and the phase theorem
>
> The source defines
>
> ```text
> w tau = lambda h. h Omega tau
> rho   = lambda a b. b
> S N   = lambda x h. h Omega (N (x rho))
> ```
>
> `projectRho` proves `w tau rho =beta tau`.  `S_step` proves, for arbitrary
> closed `N`, `tau`, and `tau'`,
>
> ```text
> Beta (N tau) tau'  ->  Beta (S N (w tau)) (w tau').
> ```
>
> The source also contains the instance theorem `S_next_step` with `N=next`.
> Thus the actual successor only needs its two Scott case equations supplied;
> the wrapper/phase transfer is already checked.  `strictNormalPhaseExample`
> uses beta-normal payloads and `strictScottZeroNormalExample` checks the zero
> case on a normal Scott numeral.
>
> ## Infinite disjoint finite cycles
>
> Use beta-normal Scott numerals
>
> ```text
> N0       = lambda z s. z
> N(n + 1) = lambda z s. s Nn
> ```
>
> and the normal pair `pair a b = lambda p. p a b`.  Index states by
> `(p,l)` with `p >= 1` and `0 <= l < p`; put `r = p - 1 - l` and
>
> ```text
> tau(p,l) = pair (Np) (pair (Nl) (Nr)).
> ```
>
> The closed `next` in `trial3.src` projects the three fields and applies
> `stepLR`.  Its intended transition is
>
> ```text
> T(l+1,r) = (l,r+1),       T(0,r) = (r,0).
> ```
>
> Starting at `(p-1,0)`, the successive states are
> `(p-1,0), (p-2,1), ..., (0,p-1), (p-1,0)`.  Hence the cycle has period `p`;
> no earlier state repeats because its first coordinate is different.  The
> first Scott field separates distinct `p`, and the second field separates
> distinct phases at fixed `p`.  Pair projections and Scott normal-form
> injectivity give beta-injectivity.  Consequently this is a disjoint union of
> one cycle of every positive finite period.  The Lean source formally checks
> the selectors, the zero branch, and the generic wrapper transfer; the
> remaining `stepSucc` substitution is an ordinary two-line Scott calculation
> left outside the passing stdin proof.
>
> ## Key and reductions
>
> For the parent's `pi = lambda a b. a`, `sigma = lambda a b. b`, and
> `k(w) = w pi sigma`,
>
> ```text
> k(w tau)  ->*  (pi Omega tau) sigma  ->*  Omega sigma.
> ```
>
> The key is deliberately independent of `tau`; the phase/index remains in the
> unconsumed operand `w tau` of the pending shape.  Applying `S` in any fixed
> context is safe by beta congruence.  If a reduction duplicates the designated
> operand, every surviving copy is beta-equal to the same `w tau` and therefore
> has the same index; reductions inside the normal `tau` cannot change it.  If a
> reduction erases the operand, however, no index survives.  Thus the exact
> claim needed by the parent is a live-residual invariant: every relevant
> arbitrary reduct of `Q (w tau)` must retain at least one designated `w`
> descendant.  The phase construction does not supply that invariant.
>
> The older `GuardedYes`/`AllCargo` `pendingBarrier` theorem has a hypothesis
> `Beta w (arg n)`, not `Beta w (w tau)`.  It cannot be cited for this family
> without the corresponding `w tau`-specialized barrier.  If `PinGuard.src`
> contains that specialization, the structural K-to-J obstruction is compatible
> with this handoff; otherwise this is a precise missing premise.
>
> ## Relationship to the retained-key/height arguments
>
> `notes/resolution/retained-key.md` warns that a local residual sequence does
> not identify one globally retained slot; `notes/resolution/heights.md` likewise
> requires linear tracking of the old wrapper and a projected path/raw origin.
> The hidden phase successor solves neither warning.  It improves the payload
> available after a live occurrence has been retained, while the key erasure
> keeps all phases at the same structural key.  The next decisive parent test is
> therefore to combine the specialized K-to-J barrier with a proof that one
> `w tau` occurrence survives every allowed reduction of the pending body.
