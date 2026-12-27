# R4 independent replay | S26-2040 | 26 December 2026

**PASS for the fixed unpadded control.** The closed trees in [raw.json](../../../../results/dec27/swarm/R4/raw.json) give
`x ⇒⁸ F_d(Y) ⇐¹⁸ F_c(x)`. The minimum total parallel cost of a common reduct of c and K is exactly 36. With these same trees and lengths the threshold is i+35. Only i=0 passes. At i=1 equality rejects. The special schedule in [payments §2](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/779e9762f19ac47d5ebc4315a6453ad8c396325a/notes/resolution/payments.md#2-a-trial-at-height-one) puts the proposal first by construction. The certificate alone gives no location in another schedule.

The [claim](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/151#issuecomment-8102794925) covers read-only review at `779e9762f19ac47d5ebc4315a6453ad8c396325a`, formal tree `8f4d48b91f4da5365a2565f2001fdf5f5ab30ab7`. HEAD and origin/main matched the pin at intake. Inputs gives the Git blobs. [First assessment](first-assessment.md) preceded the existing review and producer comparison. One research attempt, one address correction during replay, no new search or enumeration. Stopped at decisive evidence.

## What was replayed

Take I = λi.i, δ = λx.x x, Ω = δ δ and K = λz.z (I I). Write Cₙ(t) for n unused leading binders on t applied left-associatively to n identities. Put c = C₃₆(K), d = C₁₈(K). In the five/three-supply list template take the finite filler I on both sides, exactly as in the pinned fixture. Write V(k,v) for List(λh.h k v). Use M = λi l d.d. Guard each application mn as (j mʲ) nʲ, treating the key and old holes of V as atoms. Fill the guarded V with Cₙ(Kʲ) and the untranslated s s. The decoder Dₙ is λj r s t u.j δ δ Cₙ(Kʲ) followed by that filled argument. D = D₀, B = λx.x M x D I (x x), P = B B. Only the first decoder varies in

    xₙ = M M M Dₙ I (M M) B D I P
    x = x₁₈        Y = x₀        F_k(v) = Ω k V(k,v) P.

[replay.py](../../../../experiments/dec27/swarm/R4/replay.py) is a private direct check with fresh names. A copied argument gets new names for its own binders and retains all references to enclosing binders. Comparison uses prefix A for application, L for abstraction and a zero-based decimal distance terminated by a dot for a variable. Looking up an unbound name fails. Every round has closed source and destination. [traces.json](../../../../results/dec27/swarm/R4/traces.json) lists source and destination SHA-256 values and every selected input position, with L and R for operator and operand, b for body, empty path for root. Nested work precedes substitution. A selected root must already be a redex in the input.

* Two separate head steps give P → (B M B D I) P → Y. The first four left rounds remove the three M supplies and the j supply. Round five supplies r and removes 250 guards under its operator, retaining all dummy supplies. Its result is (λs t u.Ω d V(d,s s)) B D I P.
* Round six copies the supplied B into the two uses of s. Round seven discards D and takes the first head step on that new B B. Round eight discards I and takes the second head step there. The terminal P is idle. Mark counts are 1, 1, 1, 1, 251, 1, 2, 2.
* After k right rounds the term is literally F_{C_{36-k}(K)}(x_{18-k}) for 0 ≤ k ≤ 18. Four disjoint contractions per round remove one supply at each outer key and each of the two guarded sites inside the first decoder. Thus x reduces to Y independently of any output from the controller. Both endpoints equal the separately constructed F_d(Y) up to bound names. SHA-256 of that encoding is `4c71855276bab056e39b58e3fd6dca2f731bb785de6afb609d14e794b4ee4b59`.

## Why no comparison costs 35

Let h(m n) = h(m)+1 and h(variable) = h(abstraction) = 0. For every parallel step u ⇒ v, h(u) ≤ h(v)+1. An uncontracted application adds one on both sides of the operator induction hypothesis. A contracted root starts at exactly one and its target has nonnegative depth. Variables and abstractions start at zero. This argument allows idling, reduction below binders and nested marks. Every reduct of K remains an abstraction by inversion of the parallel rules at a lambda and induction on the path. Since h(c)=36, any common reduct costs at least 36 steps on the c side alone. The 36 individual spine contractions in the trace end at K with the other arm idle. This proves equality without a finite-search inference. It gives no general lower bound on p.

[Lean stdin](../../../../notes/2026-12-27-evidence/lean/swarm/R4/private-test.md) PASS against FrontierResearch, Lean 4.33.1. `R4.dropAtMostOne` takes only a Par derivation over arbitrary T A and reports propext. `R4.keepBinder` takes Red from a lambda and reports no axioms. An example checks λw.(λx.λy.x) w ⇒ λw.λy.w. Par.root uses sub (plug q) on the developed body, Red is the finite reflexive transitive closure. The iteration over lengths and exact numerical conclusion above are ordinary arguments. The full arms were checked in Python. A small follow-up target for R3/C0 is `spineBudget` stating h(u) ≤ n whenever n Par steps take u to a common reduct with any abstraction. Induct on the counted path using these two declarations.

## Falsification and comparison

[Five corruptions](../../../../results/dec27/swarm/R4/observations.md#out-3) rejected. Reporting slot 1 for the designated slot 0 fails the position check. Accepting equality at the real slot 1 fails the threshold check. After one right step, moving the protected j reference in the pair key one binder inward to r remains closed but fails the residual comparison. Swapping the two fresh B copies at the old site preserves the entire unlabelled tree but fails the source/use check. This tests that specific history claim, not β-validity of the unlabelled tree. Selecting two consecutive supplies in one round fails because the second redex is new. The first draft of the right path used LL for a guarded operator. The check stopped at a non-application. In (j mʲ) nʲ the operator hole mʲ is at LR. Correcting that address fixed the replay.

After the verdict, [compare.py](../../../../experiments/dec27/swarm/R4/compare.py) matched all 11 input and target trees and all 26 rounds including every mark and intermediate hash against the pinned indexed producer. Only this separate comparison imports that code. Like E003 the check distinguishes copies by source and uses fresh names against indexed syntax. Unlike the fixture's small-key search, the lower bound is structural. The [existing review](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/779e9762f19ac47d5ebc4315a6453ad8c396325a/reviews/payments.md) agrees. Its passing index-one run rebuilds q=19 and cost 38 against 37. Here q stays 18. Under a charge at least the written key size this displayed key already costs at most its index, so rejection there is strict.

## Scope and release

The finite filler exercises syntax only. Deriving P =β b(K) in the intended unpadded installation additionally uses the two actual deliveries on the same list and their link. No controller was executed, no field minimum was proved, and no merger or separation for the separately sealed padded candidate follows. The first missing implication for transferring a join is admission at its actual position in that installation. A next test, only upon receipt of a literal padded record, is to verify the decoded position and both histories against its unchanged controller before comparing the key budget. The general question remains UNKNOWN for all closed β-classes, including divergent solutions indistinguishable by finite observations. No η or restriction to a selected family.

**Released to C0.** No ownership retained, no pending jobs. All drafts and checks are local to R4, off main. No repository edits, public actions, dependency changes or builds.

## Repeat the checks

From the pinned repository root with Python 3.12.5 and assertions enabled, no seed. The helper checks the formal tree and runs LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true -j1 --stdin in formal/. The checks assume the existing compiled library. No repository-wide reproduction run was requested or performed.

```sh
D=swarm/R4
git rev-parse HEAD HEAD:formal
python3.12 -B "$D/replay.py" > "$D/replay.log"
python3.12 -B "$D/compare.py" > "$D/compare.log"
python3.12 "$D/../lean-slot.py" < "$D/private-test.lean" > "$D/lean.log" 2>&1
(cd "$D" && shasum -a 256 -c SHA256SUMS)
```

SHA256SUMS covers the evidence and scripts. Raw input SHA-256 `0d25fb6af122546217fd4c521c1476d06e88d6b789a00fd92f964bbe84a80a92`. Trace SHA-256 `0af4321a472d08f6f432fd20b89b1a83b7eece5a3015f1dd4a5913b2a79ec0db`. FrontierResearch.lean SHA-256 `3715306243c094bb6fbaae9650c11fb1943aac21ffa846a2514ee39ef722b08c`. Loaded library file SHA-256 `eae48f7f7fec05ecd980c58c3d57f12dffdefbb8e4b3e17bd293943a984320cf`.
