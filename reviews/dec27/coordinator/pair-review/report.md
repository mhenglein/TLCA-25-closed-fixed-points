# R4 independent review of specialization to B B

27 December 2026. Private return to C0 on [#150, review 8115957906](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8115957906). **PASS for the ordinary equivalence and the stated limited Lean coverage.** The proposed proof survives the right-operand test. There is a concrete failure if forward specialization is replaced by β-equality alone.

## Exact result

Use the given closed normal B=λr.r M r D I (r r), P=B B, the literal decoder and the repaired five/three list. Fix free names y, a closing substitution a for them, and c(y), R(y). Some open U satisfies both U(a) →* P literally and U =β Ω c V(c,R) P openly iff c =β K openly and one of the following holds.

1. F_K(R) =β P openly.
2. There is Q(r,y) with a free data head from y, Q(r,a) →* r with r left free, and R =β Q(B,y) Q(B,y) openly.

The first alternative implies R has a closed reduct, while the second precludes one. There is no assertion that R =β P in case 1 or that F_K(R) reduces to P. In case 2 it is an exposed reduct of the intermediate field Q that has the specified head. The starting U may be arbitrary. All terms and reductions are finite, modulo binder renaming, with full β including under binders.

## Independent pressure checks

**Right operand only.** Let N=λr.r M (d r) D I (r r), closing d by I. N specializes to B. The seemingly dangerous N N has an actual open reduction

    N N → N M (d N) D I (N N)
        → M M (d M) D I (M M) (d N) D I (N N)
        →* Ω K V(K,(d N)(d N)) (N N).

Here M ignores the two unwanted operands. The data enter the old field but persist in the terminal too. Since N is normal, every reduct of N N still has a rightmost N N beneath zero operators. Thus it cannot settle. This fails the open terminal requirement, even though its closing computation reaches the exact pair.

To stress independent inner steps, let S have the shape of B with D and I replaced by (λu.D)e and (λu.I)e, respectively, and u unused. From S S reduce only the D eraser in the left half and only the I eraser in the right, giving L R with L and R distinct. Contracting the root now gives J_L(R) (R R). Selecting the same two inner steps and the root in one parallel round gives exactly that result. The terminal is R R, not L R. This checks the occurrence used in the induction even when the head and argument have taken different paths.

**A genuinely weaker premise fails.** For any closed G choose distinct free d,x, set R=d d (G x), U=F_K(R), close d by λu v.P and x by I. Then R(a) →² P, so U(a) →* F_K(P) ←* P. But U(a) cannot reach literal P because its operator remains a zero while P has a lambda as operator. Neither alternative holds for this open R by the argument below. For an equation required only on this closed instance take instead U=P. This gives literal forward specialization and equality at that instance, again without either open alternative. These are boundary counterexamples, not objections to the theorem.

## Audit of necessity

1. **Exposure.** A variable-headed spine persists under all subsequent reductions. By confluence, quietness is β-invariant, as is absence of abstraction reducts. A quiet zero Z makes Z T quiet. Exact weak-head factorization of the specialized path to the application B B may stop at that very redex. The prefix lifts step by step because the first step enabled by substitution would require a data head in an open reduct. The untouched last application must come from an application, with the two specialized operands reducing independently to B. No assumption of initial self-application is required.

2. **Demand and last slot.** In L W quiet with L(a) →* B, exposing the specialized binder and then its body leaves the displayed r neutral under the closing substitution. A data head encountered under that binder would survive supplying W. The open spine therefore has head r with the appropriate arguments, including a last slot specializing to r r. Its first argument gives a quiet application of W. The same analysis on the right operand makes it demanding. A left prefix specializing to J(B) cannot expose a lambda openly, since such a lambda persists under substitution and would contradict the zero by confluence. Splitting a join at these zero operators identifies the last slot at the supplied right operand with the settling terminal up to β. For a slot X(r,a) →* r r, lift the head to r with one argument. Its argument with the actual half supplied must also be quiet by demand. Lifting that argument recovers the bare r. This gives X →* r r in the open, hence settlement of N N.

3. **Right rigidity.** Repeating the preceding analysis for N N gives N →* S with fixed last slot r r and a prefix headed by r. Every descendant of S retains the slot because its prefix stays variable-headed under the binder. For any two current halves, the developed left prefix specializes to J and the developed right half to B by confluence and normality. Plugging the latter into the former therefore produces a zero. After a root contraction the tracked pair comprises two copies of the updated right operand. If the root is left intact the two operands can develop independently. A surrounding zero cannot consume its argument. Induction gives a path solely through application operands to the tracked pair in every reduct. At a closed endpoint the final right operand must be closed, since that path crosses no binder. It is a reduct of N. Closing it changes nothing, so confluence with the normal B gives the open forward path N →* B. This proves the claimed reduct of U without changing its left half by speculative expansion.

4. **Selector.** In the actual four-slot prefix put R₀=M'(B,y). The first two supplies leave the spine

    R₀ M R₀ D I (R₀ R₀) Q(B,y) D'(B,y) I'(B,y) P.

Quietness passes to the prefix R₀ M R₀ D. On the specialized side r stays a variable. On the running side each data name stays a variable. Successively exposing the three binders and supplying M,R₀,D preserves that disjunction for every name. A weak-head step newly enabled by specialization would exhibit a variable head on the quiet side. At the final bare variable, a previously exposed binder has a different index and a data head again violates quietness. Hence M' →* M openly. This does not require the operand supplied at the second step to have been normalized earlier.

5. **Actual computation.** The second slot specializing to r has a reduct either literally r or headed by free data, which still specializes to r by confluence. Restore M and choose that reduct before opening the pair. With Y=Q(B,y), d'=D'(B,y), i'=I'(B,y), the resulting spine reduces as follows.

    B M Y d' i' P
      → M M M D I (M M) Y d' i' P
      →³ D I (M M) Y d' i' P
      →* Ω K V(K,Y Y) P.

The operative D comes from the right B. It ignores M M, d' and i'. Its unguarded s s uses the supplied Y twice. Guard restoration and literal insertion require no reduction of Y. The terminal P is the other pair. This validates the use of the actual retained-key terms, independently of any admission test.

6. **Old wrapper.** Cancel the Ω spine first to get c =β K, then replace c by K by congruence before comparing lists. This removes spurious free data in the key. After opening the list binder at a fresh name, the original wrapper is unique, its payload under a neutral head develops only internally, and no other part of the list acquires the input names. This uses the linear Y,T arguments and corrected T T rule of Heights §4 including partial supplies. An open X is allowed by applying the external invariant to a fresh hole and substituting capture-free. If one input cannot settle, at the common list reduct at least one free data occurrence survives. It lies inside both old wrappers. The wrappers must be nested or identical. The distinguished outer binder cannot occur in either pair or its fields, so strict nesting is impossible. The common pair splits at its neutral head, yielding equality of the old inputs. This reasoning does not cancel two arbitrary closed list inputs.

For Q=r the output is F_K(P) =β P. If F_K(R) =β P, confluence gives a closed reduct of the field and the surviving old wrapper then gives a closed reduct of R. For data-headed Q, Y Y retains that free head. The old-wrapper argument forces R =β Y Y. This gives exclusivity as well as necessity.

## Converse and actual machine

In the first case choose U=P and use c =β K and the stipulated open equality. In the second take U=(λr.r M Q(r,y) D I (r r)) B. Reduce Q(r,a) to r under the binder to obtain literal B B, or open first to obtain the displayed field and hence the required open β-equality. The control Q(r,d)=d r with d:=I gives R=(d B)(d B) and two genuine open copies. No equality after closed testing is used to infer open equality.

Return-machines §§4–6 define G as a closed tuple transformer. Before the two driver supplies the old operand in the modified receiver is exactly d d (G x), with d,x distinct. No reduct loses its head d. If it joined Y Y with Y data-headed, the persistent root applications give d d =β Y =β G x. Every reduct of d d retains d and G x has no d. Thus the equality is impossible even if G x diverges. The condition on c or any extra closed data cannot repair this under the fixed terminal assumption. The real machine applies the driver and its state to get A' A' (G X₀) and uses the argument join with W. Its actual closed comparison supplies no open header with the required literal specialization. The theorem excludes that proposed extra requirement only. It also excludes quiet unsettled R since a data-headed self-application cannot be quiet.

## Lean and control readback

PASS on the pinned compiled tree with Lean 4.33.1. The first job replays Pair.lean verbatim with only readback commands appended. The second reads the imported definitions and verifies by rfl that spine x 1 is x x. Red is a finite sequence of parallel β steps with body and argument work in the root constructor. Beta is full β congruence. Closed is T Empty. Rigid requires each parallel target to be the same term, which ordinary normality suffices to establish. Shape requires the r head, rigidity of the shell and zero after plugging the shell into the prefix.

* HaltBridge.bridge gives actual open spine recovery under demand and quietness. ClosedHalt.rightRigid needs a forward specialization of m to the shell and settlement of m m. Tail.advance in the mathematical sense is implemented by ClosedHalt.advance, allowing independent inner developments.
* ClosedHalt.pair uses a quiet zero operator, settling terminal, open Beta equation and forward reduction of the specialization. It returns an actual Red path to the mixed pair. ClosedHalt.selector uses Apart, quietness after three supplies and a forward specialization to choose.
* ClosedHalt.classify assumes Shape (run D I) and the same header premises. It returns a forward open reduction to the mixed expression with selector restored, forward reductions of the three specialized fields and the name-or-data disjunction. D and I are syntax under the binder and can in particular be the inserted literal closed terms. The reports for bridge, rightRigid, pair, selector and classify list only propext and Quot.sound.

No Lean theorem here instantiates the actual decoder and list, proves the full biconditional or covers the machine application. Those parts were checked by ordinary proof. Python 3.12.5 with assertions passed the supplied finite exterior controls for zero through three fronts. My pressure.py reuses its syntax functions for the three adversarial traces above. It is a consistency check on the supplied finite fixture, not an independent evaluator. The symbolic argument is independent of that fixture. No seed, search or runtime extrapolation.

## Recheck and release

One review cycle. The right-only candidate preserves its open tail, the unequal-copy test passes, and weakening to β-only fails decisively. No unresolved implication within the stated theorem. The closest predecessor assumed an open self-application. Here that shape is derived from a closed literal reduction and an open equation. The first missing implication for general trials is the existence of such an open presentation with the prescribed literal specialization. A next falsifier for any proposed bridge is the β-only instance above, where the closed header joins P but cannot reach it. No assertion about separation or any total count of closed solutions, including indistinguishable divergent classes. Q001 remains open.

Base, local HEAD and origin/main 2d6fe3160a8816a06a16f183d0a870122a509a89. Formal tree 8f4d48b91f4da5365a2565f2001fdf5f5ab30ab7. Git 2.50.1 (Apple Git-155). All nine assigned input hashes matched. Private digests in outputs.sha256. Readback commands ran via the specified helper with one thread and warnings as errors, without builds.

```sh
cd $REPO
T=swarm
D=$T/C0/pair-review
W=$T/C0/closed-halt
git rev-parse HEAD origin/main HEAD:formal
shasum -a 256 -c "$D/inputs.sha256"
(cd "$D" && shasum -a 256 -c outputs.sha256)
python3.12 -B "$T/lean-slot.py" < "$D/readback.lean"
python3.12 -B "$T/lean-slot.py" < "$D/meanings.lean"
python3.12 -B "$W/check.py"
python3.12 -B "$D/pressure.py" "$W/check.py"
```

Released to C0, no jobs or paths retained. Private drafts only, no repository edits or public actions.
