# R4 independent review of the two pending supplies

**PASS for the paired keys in §2.** For the retained B, the minimum over all Q of max(d(Aₙ,Q), d(Cₙ,Q)) is exactly n+1 for each n ≥ 0. Q may be open, may follow two unrelated reductions and can use unlimited rounds. The upper witness is Q = Dₙ. The lower bound works under the weaker Lean Setup. **FAIL for the stronger inference that Setup alone gives the stated price to Dₙ.** At B = E = I and n = 1 both prices to D₁ are four. The supplier already distinguishes the ordinary upper proof from the formal result in §6.

Scope is the paired-key obligation of [#150](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8119345745). I read the plan, saved checkpoint.md and first-verdict.md before opening the proof, and restricted the supplied report to §§1, 2 and 6. The review does not certify any subsequent list or activation argument, the key reader, a stationary update, or a count. Only pure β is used. No class, including a divergent class with identical observations, is excluded from the underlying question. Q001 remains open.

## Inputs and exact predicates

Write I = λz.z. For the concrete result B = λx.x M x D I (x x) as in retained-key.md, with closed normal M and D, and E = λp q r s t.I. Use fresh binders and left association.

    L₀ = λr.v r r B                     R₀ = λr.v B r r
    Lₙ₊₁ = λr.v r ((r E) Lₙ B)           Rₙ₊₁ = λr.v r ((r E) Rₙ B)
    Aₙ = λv.Lₙ B                        Cₙ = λv.Rₙ B
    U₀ = v B B B                        Uₙ₊₁ = v B Uₙ
    Dₙ = λv.Uₙ

With marker (B,B), one source redex is chargeable when one closing substitution of its exterior names, including surrounding binders, makes both halves β-equal to B. A parallel step costs one if any selected redex is chargeable. A protected step selects none of these. In d(X,Q) minimize the cost from X to a common reduct, with infinity for no join. PaidMarker.Safe tests the same substitution for both halves. Free.root checks the source pair and both subderivations. Path.pay accepts any parallel round, even idling, so Path at index i expresses a budget ≤ i. Meet existentially chooses the endpoint separately for each comparison. One cannot replace max by min since Q = Aₙ gives d(Aₙ,Q) = 0.

## Why the crossing survives reducible operands

The blind verdict predicted an obstruction at the common position. A direct argument by tracking literal inserted copies would be insufficient because reductions may erase them. The two open head tests below remove that premise.

Factor each proposed reduction from W to the two pending level-zero applications as a deterministic weak-head prefix followed by work below that spine. The two stops are ordered. Equal stops require a single body with two distinct normal forms. At the earlier stop write (λr.N(r)) d. Below-spine work gives d →* B and N(r) →* the earlier normal triple. The later path must next contract the whole application.

Factor N(r) before instantiating r. Its head path terminates at a v spine. Each open step survives substitution of d. Apply Shorten.expose successively to the later reduction from N(d). It must admit a below-spine route to the later pending application before the v display, since that display remains neutral. At this stop a proper operator head step would persist after substitution, impossible for an immediate lambda operator. The open redex is therefore whole, (λs.M(r,s)) e(r). Its contraction on the open path and the below-spine route on the instantiated path give

    M(r,e(r)) →* earlier triple at r
    M(d,s)    →* later triple at s.

Neither d nor e needs to be normal. Currency.expose on one test gives a variable-headed open reduct of M. Currency.afterNF carries both tests to that same reduct by confluence and normality of their targets. A head r survives in the first test, s in the second, so only v works. Split the three arguments at this shared head. In the middle position the open head must be bare r or bare s, since each survives as a variable in one test and the result there is bare. Bare r would require the lifted d to reach s despite its normal abstraction reduct. Thus e(r) →* r. At the position changing from B to s, r would be neutral in the first test and cannot yield an abstraction. Again bare s is forced, so e(r) →* B. Confluence contradicts the two normal forms. This uses the last position in one orientation and the first in the other. It never requires d = B or e(d) = B.

## Budget and upper schedule

Each pending half is normal because r E is neutral. Closing v by λa b c.B b at zero or λa b.B a above zero makes the operator reduce to λr.B r and hence to B by β under its binder. This uses B's literal abstraction. PairedKey.etaAbs uses no η rule. Thus the first non-idle contraction is whole and charged. At zero budget both pending applications must remain intact, contradicting Currency.cross.

At level n+1 with budget n+1, wait and drop either remove this paid contraction or extend the unrestricted source path over it if the endpoint is still pending. In the latter case the contracted left term can idle at budget n. Advance the left by Meet.left to v B (Lₙ B) or v B (Rₙ B). This rectangle needs only ordinary B E →* I. It charges no unlicensed advance on the source. Factoring both source paths to those neutral spines gives the same first head display by determinism. The final operand supplies a single new source at budget n by extract, contradicting induction. The outer λv uses the same argument at the first binder. For any extra free names of Q, close them all by B. Path.inst and Currency.sr preserve the two comparisons and own fixes the sealed keys. The appended PairedKey.auditOpen checks this last implication in Lean.

For the concrete upper schedule, after a paid positive opening take

    B E → E M E D I (E E) →⁵ I.

The first operand supplied to B is E, a closed normal form different from B. Each of the next five operators has at least two leading lambdas including I's binder, while B has one. Leave E E untouched until erased. The next I application is protected since I and B are distinct closed normal forms. The next pending application is now exposed. This gives 8n+1 singleton rounds of which n+1 are paid, ending at Dₙ. Both individual prices to Dₙ are exact as well. Since Dₙ is normal the endpoint is forced. Apply drop and left advancement as above to either arm alone and project its final argument against the unchanged normal Uₙ. At zero a pending application cannot reach the normal triple for free. The n binary v nodes before the ternary node distinguish the closed normal Dₙ by arity. These price and distinctness arguments are ordinary proofs.

## Strongest adverse check

Setup requires only normal B and E, a literal abstraction B and B E →* I. At B = E = I it holds. Write H for either L₀ or R₀ in that instance. Under λv the only non-idle parallel choices at level one are forced in order.

    (λr.v r ((r I) H I)) I
    → v I (((I I) H) I)
    → v I ((I H) I)
    → v I (H I)
    → v I (v I I I)

Every source has exactly one redex. The first is charged by the positive witness above, the second is I I, and the final two use v = λa b c.I b to specialize H to I. The endpoint is normal. Thus each d to D₁ is exactly 4 > 2. This refutes only a generalization of the upper schedule. It does not evaluate the minimum over arbitrary Q for this altered marker. The missing hypothesis for carrying the schedule over is protection of the B E computation and of the I application. A direct next test for any proposed replacement B,E is to check those two protections before inferring an exact price.

Compared with the scalar peak argument identified in the plan, both spellings here normalize to the same term and have the same supplied operand. The obstruction uses the two incompatible shared positions, without requiring root activity or a divergent tag. No gap remains in the assigned paired inequality. Any transfer to the price of an installed packet is a separate, unreviewed implication.

## Replay and handoff

Base and observed HEAD and origin/main were 2d6fe3160a8816a06a16f183d0a870122a509a89. Formal tree 8f4d48b91f4da5365a2565f2001fdf5f5ab30ab7. All nine inputs passed SHA-256 before and after the checks. The immutable input manifest is inputs.sha256. The SHA-256 of first-verdict.md is a666abca8cd742a848b94618c2848409eb94955e703c766eb5248f64678c3c66. Locks.lean is 84092cea7c336c2bb2ae52d3d4150c96a6265e3f425ee177de3a0a98c010f8df. The first 30004 bytes of LocksRead.lean match it exactly. The appended readbacks and open-source check give file hash 55d38648d21b4633f394fd6eba44262b0edf3c92f12da9d18f8b50907b2ca55e. The independent named check setup_limit.py is 1dfc6f73cd14a575bf148739f71525e545b0bdf0b7d32b28b80b36c1f741e012. See outputs.sha256 for all local evidence hashes.

Run from the pinned project with the existing compiled imports.

    T=swarm
    D=$T/C0/key-peak
    W=$T/C0/peak-keys
    git rev-parse HEAD origin/main HEAD:formal
    shasum -a 256 -c "$D/inputs.sha256"
    python3.12 -B "$W/controls.py"
    python3.12 -B "$D/setup_limit.py"
    python3.12 -B "$T/lean-slot.py" < "$D/LocksRead.lean"
    (cd "$D" && shasum -a 256 -c outputs.sha256)

One review attempt. PASS on one Lean 4.33.1 stdin job via the slot, from formal with LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true -j1 --stdin. LocksRead.log records types, Setup, Safe, Path, Meet and axiom readbacks. Currency.cross, PairedKey.closedTwin and PairedKey.auditOpen use propext, Classical.choice and Quot.sound. PairedKey.joint uses propext and Quot.sound, sharedNF uses propext. equalEnd is ordinary forward reduction in Lean. No formal exact upper theorem is claimed.

Python 3.12.5, deterministic, no seed. PASS on the supplied 80 mock traces at indices 0 through 19, 38 nested or disjoint peaks and 31 unguarded schedules. PASS on four independent named level-one traces with capture checks and α comparison, treating M,D as opaque closed normal children. The named test checks forced choices for I,I and a chosen protected route for the retained shape. Both logs are local. Finite tests alone give no universal exclusion. No build, census, integration or repository-wide reproduction run.

**Released to C0.** All review artifacts are private in the directory above. No repository edits or retained ownership. No other assignment taken.
