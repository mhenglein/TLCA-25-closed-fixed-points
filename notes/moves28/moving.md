# Moving a label and reversing a row test

28 December 2026 · [Plan](rows-plan.md) · [Construction](rows.md) · [Replay](rows-replay.md)

These are attempts to turn one jointly available tuple into more than one and only finitely many fixed programs. The original, overlapping accounts are in [the archives](../../results/moves28/rows). The symbols here distinguish the moving stream J from the identity I in [the completed construction](rows.md). In early versions of the completed construction the reference parameter was I. In the combined one it is A.

## 1. Moving the argument

Fix K and let s_a t = ⟨a,t⟩ be a Church pair. Put J = point(s_K), so J = ⟨K,J⟩. The sequence J, s_a J, s_a² J, … is constant if a = K and injective otherwise. Equality at two different levels gives K = a by taking second projections through the shorter stack and a first projection at the first discrepancy.

Try σ_a g = λt.g (s_a t) and

    H_a U g = Ω (g J) (L_{a,g}(U (σ_a g))).

The intended proof would force all unknown fixed U into a list of programs whose recursive calls can be matched by following the shifted argument. Outside K one hopes their calls retain distinguishable levels. The following tests isolate a missing condition.

1. For g_c = λu.c the calls g_c J and g_c (s_a t) both give c, and σ_a g_c = g_c by β under λt. Thus U (σ_a g_c) = U g_c with no residual label from this source. See MovConst in [the manifest](../../results/moves28/rows/checksums.tsv).
2. For g_U = λz.U (z π₁) we have g_U (s_a t) = U t. [MovRecover](MovRecover.md) checks the literal Church pair. σ_a g_U is convertible to λt.U t. There is no general η step here.
3. For each realized closed H_a, point(H_a) supplies a fixed program. The preceding calculation does not prove that **this** program is missed by every proposed printer. Even the self-application solution needs a proof of coverage. See MoveA probe 3.
4. Substituting a = K collapses every level already at J. Any proof using separation of levels on this branch fails its first test.
5. The call alone gives no classification of all U. A list can still depend on a through static text. Open g can behave differently from a closed constant. The failure concerns proofs tracking the label just through the calls. Freeze this version.

[Call3](Call3.md) gives a separate constant test. [HiddenCall](HiddenCall.md) inserts the label under a discarded redex and [ExpandCall](ExpandCall.md) changes its spelling by β-expansion. In these three **controls** the worker wrote application a t for the moving operation. Their checked expressions do not implement the Church pair. The constant and erased-redex calculations hold verbatim for an arbitrary argument term, and expansion respects the genuine pair by congruence. [EmptyCall](EmptyCall.md) uses a constant terminal response and verifies independence of the first input. It has no C021 compiler. See MoveA and MoveB for the original checks, including failed proof scripts and the repair of a bound variable.

## 2. A label independent of the recursive call

Instead use T(f,z) = C ⟨f,z⟩. [TagTwo](TagTwo.md) checks the exact kernel on pairs using a single collapsed block, with arbitrary parameters agreeing at the two keys. This approach yields the full [row theorem](rows.md) after changing all printed entries, and the [reference test](TestGate2.md) allows an arbitrary searchable saturated predicate. The direction is singleton on acceptance. This answers a different question from the finite exception needed for [C027](../../research/claims/C027.md).

## 3. Reversal controls

Fix the notation H_z, D, A of the row theorem. A diagonal proposal is B_q U = H_{q U} U, for one closed q. For each closed U we have the exact condition

    U fixed for B_q   iff   U fixed for H_{q U}.

This does not put U in a selected finite set. The reverse tests below apply even with the positive classification result in hand.

* At a key, a parameter T(Kᵢ,U) is constant modulo β in U. Thus the whole row has the corresponding count 1 or ℵ₀.
* At an off-key argument, equality T(f,U f) = T(f,I) would give U f = I. There is no such equality in a fixed equation merely because the same classifier is used twice. The two independent self-referential equations must first produce a comparison.
* Testing both orders at a key loses all payloads. In particular I and K₀ are distinct while T(K₀,I) = T(K₁,K₀). Replacing f in the first position by U f can move every test to the collapsed block, as witnessed by U = λz.K₀. This last U is an input control, with no assertion that it is fixed. See ReverseThree and ReverseV in the manifest.
* A searchable β-saturated test can single out a finite union of known classes and extra classes at the keys. For example, on arbitrary boxed inputs require the second projection to equal P, or the first to be a key and the second to equal Q. The projections are closed operations and all tests are finite positive conversions. Its classifier records an equality. It still needs an exact fixed-set construction to answer [#150](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150).
* A proposed positive waiting gate with one constant failure parameter W ≠ A has a direct obstruction, independent of realizability. If q U = W outside a finite set of β-classes then infinitely many of the injected fixed classes for H_W lie outside that set. All those classes are fixed by B_q. The same proof works with only cofinitely many members of the injection taking the value W. The case W = A does not give this inference. No total two-way equality decider is assumed.

In the archived ReverseA and ReverseB records some tests are extrapolations from an early Lean input. The verified source of the row dichotomy used here is Surface13. The reversal by a constant or erased failure label is frozen. A genuinely state-dependent parameter may differ on the hidden suppliers and is the next question. The global count is open.
