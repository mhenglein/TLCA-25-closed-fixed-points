# R4 independent review of backward transport for the return machine

27 December 2026. Private return to C0 on [#150, review 8116211727](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8116211727). **PASS for the ordinary argument and its stated conditional Lean scope.** No failed implication in the proposed theorem. A proposed shortcut checking only the operator of every administrative step fails on an actual empty-prefix child. The operand check in the report is necessary there.

## Exact conclusions

Fix the literal X₀,G,W of Return machines §§3–5. For every finite context C with one permitted free name, zero, one or many occurrences under arbitrary binders, and all n,h≥0, attainment of a depth-h reading by C[Gⁿ X₀] implies attainment by C[X₀]. Readings use the actual old fields of Heights §5 and literal bottom B B. No restriction on the receiver, no bound on time, no uniformity of the reading path, and no assertion that the same endpoint or addresses work. Applying the one-step statement in C[Gⁿ(·)] gives a(C[Xₙ]) ≤ a(C[Xₙ₊₁]) including infinity.

For the literal §6 driver u=A′ A′ X₀ with initial key c =β K, a(u) is infinite when e is infinite and strictly above e when e is finite. Under approval at this key the precise answer is e+1 in the extended naturals. The exclusion of a minimizing spelling passes to every forward reduct. The argument does not pass to all β-equivalent spellings. These conclusions assume the actual installation and the cited field, approval and ceiling results. They imply neither a merger nor separation or any unrestricted fixed count.

## Backward rectangle and the actual reading

Protect a chosen redex if there is no *single* closing substitution for which both its halves convert to B. The binders outside that redex supply possible free names in the test. This is stable under arbitrary simultaneous substitution by composition, and under independent inner reducts by substitution compatibility of β. Against a competing ordinary parallel step, a surviving protected root still has that property. When both select the root, develop the two bodies and operands to their common targets and apply parallel substitution. When only the ordinary side takes the root, the projected protected work in the argument is copied or erased by substitution. No redex created by assembling two new pieces has to be selected. These cases also apply under a binder. Iteration gives the rectangle with protection on the continuation from the ordinary endpoint.

Thus X ≽ Y means that X has the protected arm and Y only an ordinary arm to a common term. At X project the protected arm over a depth-h reading. The bottom cannot change because both halves B are normal and the root violates protection under the empty substitution. At an outer field the repaired five/three exterior proof preserves one old wrapper through partial supplies including the tail application. No boundary redex consumes the closed child. The inner projected step is protected even when viewed separately, since a hypothetical closing substitution inside the child could be extended arbitrarily to the unused external binders. The exterior need only be an ordinary reduct of the open field. This proves stability by induction on the reading depth. From Y follow its ordinary arm and the resulting continuation. Hence every reading of X transfers to Y and a(X) ≥ a(Y).

For transitivity project the second protected arm over the first ordinary arm at their shared source. In a context replay each round simultaneously at all designated occurrences. No interleaved contraction of the context is required. This permits duplication, erasure and inspection in the *subsequent reading*. The direction matters. Even P →* F_K(P) does not make arbitrary forward work usable as the protected arm from P. P has depth zero, whereas F_K(P) cannot reach literal P because its operator remains a zero. β-equality alone loses this information.

## Pressure test and path audit

I tried to force both halves of a real ρ contraction to be B by closing the surrounding names. For an empty emitted word the step is

    (λr.g r) Z_j(t).

With g:=B, the operator λr.B r reduces under the binder to B by one ordinary β contraction, without η. If the operand had been just a suffix variable one could close that variable by B too. This is a genuine failure of operator-only protection. The actual Z_j(t) is a Tree. It exposes a tuple after two supplies, for arbitrary t. At arity five its last field has no occurrence of the fresh tuple binder. B's last operand is r r. Capture-avoiding substitution and further reduction cannot introduce the missing occurrence in that field. Since B is normal, confluence rules out β-equality even after arbitrary closing.

The private pressure.py uses the pinned machine and witness paths, independently of audit.py's nonhalf predicate. On a two-control, four-letter table with all emitted prefixes empty, a 79-step ρ reached W. All eight selected child supplies of the indicated form had operators reducing to the test half after closing every external name with that half. Each argument exposed a five-field tuple passing the last-field test. Replacing the operand by that half allowed literal B B after the one internal reduction. The finite control uses I in the decoder slot of a normal test half. The symbolic argument uses the actual B and is independent of that replacement.

For the unbounded path I checked the following cases against the syntax, including under the λg and word binders.

* G begins with the state binder and the tuple binder. A projection λx.x π has one operand in its body. A tuple has a fresh binder unused in all fields. A selector with two or more binders remaining cannot be B. With one left it is either I or constant in that binder. This covers one control, arity five for either tuple, and any larger finite arity. These are persistent exclusions because B is normal and has exactly five arguments at its bound head.
* Each initial component λg.Tree(λw.g (Z_q(w))) has a two-lambda reduct by exposing a Node beneath g. The two Tree operations use J J and the subsequent handler supply. J has at least two binders and the abstraction after J J retains the handler binder and Node binder. Thus these operations do not require any restriction on the supplied handler.
* On the root side of ρ project at ε from Z, then supply the Box-producing abstraction to ε. It has the additional Box binder. On the child side the potentially dangerous λr.g (S_u r) supply is protected by Z as above, also for nonempty u. Each selected letter exposes a new Tree. Starting with λv.Box(C_j(t,v)), the prefix handlers λv.h (a v) reduce to two lambdas by contracting the preceding handler under the binder. This gives the composed handler with the literal prefixed suffix in the stated order. No bare arbitrary suffix is assumed to exclude B. Empty u requires no composition or η step. Neither the query at an open suffix nor the control transition inside C_j must run on ρ.
* The other arm ℓ performs genuine transitions. Only its forward endpoint is needed. The protected ρ and unrestricted ℓ establish G X₀ ≽ X₀, exactly the orientation for transfer.
* On the initial §6 path the two driver supplies are protected by A′'s leading binders and by the X₀ tuple respectively. The projection and Tree operations are as above. In the first descent the row handler need not itself give a Box, so use the actual Scott word arguments. Each nonempty-alphabet constructor has at least two binders, even with arbitrary suffix. The empty word also has the selector binders. The stated machine assumes a nonempty alphabet. If allowed to have none, only the one-binder identity for ε is needed. The remaining projection reads the root of Z. The Box is a tuple, the receiver takes the marker under two binders and its last supply takes I. There is no need to reduce the supplied marker, D(m), or the literal F field. The finite demonstration replaces the receiver by a smaller one, while this syntactic argument applies to the actual receiver.

## Threshold and consequences

The initial path reaches F_c(A′ A′ (G X₀)) using protected contractions. Context closure at F_c(A′ A′ (·)) gives the next comparison to F_c(u). Hence u ≽ F_c(u). For c =β K, Heights gives

    a(u) ≥ a(F_c(u)) ≥ 1 + min(e,a(u)).

Every finite a(u) ≤ e contradicts this, including equality at the boundary. The argument requires no approval and no ceiling for this lower bound. If e is finite, Heights §§5–6 give P =β b(K) and the ceiling L=e+1 for *all spellings* in that class. An approved trial with this key is in the class by the installed link and congruence of the default in its key. The ceiling then gives equality. Approval is not needed if membership is known some other way. Without membership the upper bound is not justified. For e infinite, the lower argument alone gives infinity.

Every forward reduct has at least the original height. With finite e a minimizing eligible input must have N_i+a(x_i)=e−1 with N_i≥0, ruling out u and all its forward reducts regardless of which proof accompanies them. This is a finite minimum assertion. There is no claim of an attained finite minimum at infinite e. If a changed proof presents a different key for the same fixed input, rigidity of the Ω spine forces equivalent keys. In particular a driver fixed only off K cannot enter the eligible minimum via a different key. Context monotonicity also covers later literal G iterates. Nothing reverses monotonicity on arbitrary expansions. The first unproved extension is that general minimizing trials would have a protected comparison to their own field. A next falsifier for such an extension is a trial whose necessary left step can be closed jointly to B B, testing every proposed substitute for that step.

## Lean and finite replay

Lean 4.33.1 passed via the shared helper with one thread and warnings as errors. readback.lean is the supplied Backward.lean with definitions, theorem types and an axiom check appended. PaidMarker.Safe has one common substitution. Free checks all selected roots in the source. Path at index zero permits arbitrary finite protected steps. PaidMarker.Path.rectangle and transfer retain the protected side after competing ordinary work. PaidMarker.machine takes a plain Red X Z and a protected Path at index zero from E X to Z, and transports Attain at a fixed depth from a context on an iterate to that context on X. Its context type T Unit permits any number of uses. PaidMarker.exclude assumes the meet and the strict descent implication for all j≤i. For i≤e the field bound realizes that implication, since an attained field depth j forces a(X)<j, with j=0 impossible. The imported Rigid hypothesis is parallel rigidity, supplied by normality. The checked declarations machine, exclude and Path.rectangle report only propext and Quot.sound. The actual exterior instance, concrete path protection, field inequality, approval and ceiling remain ordinary arguments.

Python 3.12.5 with assertions reproduced 15 deterministic cases and 5,265 classifications, comprising 2,103 absent, 1,228 arity, 308 last and 1,626 two. The audit checks the protected arm and initial prefix against the endpoint, allowing the other arm to do unrestricted work. Its 40-step local head bound suffices for these cases only. No seeds, numerical census, extrapolation or new enumeration. One focused review cycle, one failed operator-only shortcut, no counterexample to the requested result.

Closest prior work in Return machines supplies the literal two-arm join and late key computation. The extra premise checked here is the protection of one actual arm and the first driver exposure. No open header assumption or uniform bound on the computation is used. This does not classify the full set of closed β fixed classes, including divergent indistinguishable ones. Q001 remains open.

## Inputs and release

Base, HEAD and origin/main 2d6fe3160a8816a06a16f183d0a870122a509a89. Formal tree 8f4d48b91f4da5365a2565f2001fdf5f5ab30ab7. Git 2.50.1 (Apple Git-155). All nine assigned hashes matched. Private digests in outputs.sha256. From the pinned checkout with the private inputs present, recheck as follows.

```sh
cd $REPO
T=swarm
D=$T/C0/path-review
W=$T/C0/administrative-return
git rev-parse HEAD origin/main HEAD:formal
shasum -a 256 -c "$D/inputs.sha256"
(cd "$D" && shasum -a 256 -c outputs.sha256)
python3.12 -B "$T/lean-slot.py" < "$D/readback.lean"
python3.12 -B "$W/audit.py"
PYTHONPATH="$PWD/experiments/resolution" python3.12 -B "$D/pressure.py"
```

Released to C0. No jobs or paths retained, no repository edits, public actions or builds.
