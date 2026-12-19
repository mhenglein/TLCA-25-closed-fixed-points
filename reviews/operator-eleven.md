# Every closed operator of size at most eleven

19 December 2026 · [Census](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/415d635f/notes/small-census.md) · [Independent scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/153#issuecomment-7861657833) · [Argument test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/153#issuecomment-7861691680) · [Totals](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/153#issuecomment-7861793398) · [Replay](../experiments/operator-audit/eleven.py)

**A finite counterexample above one needs at least 12 nodes in every representative.** Count one per variable, binder or application. This audit includes terms with redexes and terms without a normal form. Fixed points may have arbitrary sizes and need never normalize. All equality is pure β up to renaming bound variables.

| Syntax up to renaming | One fixed class | Infinitely many | Total |
|---|---:|---:|---:|
| [Sizes through ten](operator-audit.md) | 3,813 | 6,367 | 10,180 |
| Size eleven, normal | 2,665 | 6,589 | 9,254 |
| Size eleven, with redexes | 8,711 | 13,127 | 21,838 |
| **Sizes through eleven** | **15,189** | **26,083** | **41,272** |

I agree with the normal census at `415d635f`. The larger total combines independent enumeration and ordinary proofs with 89 specific Lean theorems. Section 3 gives a sharp warning about using a common template at different arities. Even the two wrong answers for **one** normal term can have arbitrary attainable counts independent of its actual count.

## 1. Independent classification

Use the [earlier audit](operator-audit.md#2-which-arguments-can-be-applied) and its generator and development operator. At size eleven the first applicable normal tests give 2,549 constants, 3,888 first heads, 2,127 guards and 502 active-argument passes. An open equality Fⁿ z = Fⁿ I with z free gives uniqueness for another 107 at n = 2 and nine at n = 3. Indeed every fixed X equals Fⁿ I on substituting X for z. This leaves exactly 72. All have infinitely many fixed classes. The new search derives the verdicts independently before consulting the earlier table.

### Separating one equation into two

Let f,r,b,g be closed. Suppose

    f x = b (r x) x,                  r (b v x) = g v                     (1)

for all closed v,x. On **all** fixed classes of f the value v = r x is fixed by g and x is fixed by b v. Conversely every such pair has r x = v and f x = x. Thus

    |S(f)| = ∑ over v ∈ S(g) of |S(b v)|.

Every summand is positive. Given v choose point(b v) by ordinary self-application. The resulting map is a closed injection on S(g) by recovery at r. This also shows exactly when the transfer counts every solution in that chosen family.

In the search, abstract a subterm over x and all local variables used in it to obtain r. Replace some matching occurrences by calls of v on the respective locals, yielding b v x. Look for g by reducing r (b v x) while v and x are free. Check **both** open equations and discard any reliance on the proposed syntactic match. Sixty-eight of the 72 proofs start with this step. The remaining transfers used either initially or recursively are

* f z = t z z and g z = t z (g z) imply S(g) ⊆ S(f), by replacing g z with z at a g-fixed input.
* f (h z) = h (g z) and r (h z) = z give an injection of S(g) into S(f).

The search uses at most two transfers. The leaves are [first head](../research/claims/C002.md), [guard](../research/claims/C023.md) or an affine test. For three affine leaves the search finds r with r (g z) = z, proving that no power can erase z. Use [C024](../research/claims/C024.md). The new proofs do not need a search for normal fixed points.

### Two remaining operators

For F x y = y (x (Φ y)), suppose Φ sends injective closed maps to injective closed maps. Then no power erases the open input. Indeed

    Fⁿ (K a) y = Fⁿ (K b) y   implies   a = b

for every injective y and every n ≥ 0, where K a b = a. At zero simply apply the constants. At a successor cancel y and use the induction hypothesis at Φ y. Start with y = I. An erasing power would imply equality for every a,b.

* For Φ y = λz u.y z apply the compared outputs to I and cancel y.
* For Φ y = λz.y (λu.z) cancel y and apply each constant to I.

In both cases the input x occurs once and every internal binder after x,y is affine. Thus C024 gives infinitely many fixed classes. This independently confirms both [hand inductions](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/415d635f/notes/small-census.md#4-the-two-operators-beyond-the-automated-certificates). In the first induction fresh trailing binders on the application are essential. In the second the trailing binders enclose the operand. The test above needs no normalization argument about these growing families.

### All syntax

Generate again by root constructor. Check tree size, closure, absence of duplicates, and agreement with the entire normal enumeration at size eleven. The first hits on a normal form of size at most eleven at rounds zero through four of full development number 9,254, 19,296, 2,363, 150 and 12. Transfer by β. The other 17 have individual proofs, eight by [λI](../research/claims/C017.md), six by f z = f I openly, and three by reaching a first head. This includes cases of indefinite growth. No stopped development search counts as a proof of divergence or uniqueness.

## 2. Reading the proposed transfers

I checked the [four proposed rules](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/415d635f/notes/small-census.md#3-transfers) against the hypotheses actually used by the script.

* T-SELF is (1) with r x = x M[x] and b v x = B[v] ignoring x. Here FV(M) ⊆ {x}, allowing closed M. No free x may remain in B after abstracting the selected subcalls. Every summand is then one.
* T-EVAL uses two derivations starting at the same open U, first unfolding with U, then with the resulting V. At a fixed filling of the corresponding body each local unfolding preserves equality, even under a binder. Shifting before insertion is essential. Both inclusions follow.
* VCALL is (1) with r x = λc⃗.x (N c⃗) and b v x the edited body. With **the same number of locals** at each replaced site, supplying the local variables to r x reconstructs the original call by β. Reduction at fresh c⃗ with no remaining free x supplies the second equation after abstraction. This avoids η, also when there are no local variables. The [implementation](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/415d635f/experiments/small-census/census.py#L609) checks the arity explicitly.
* K-INCL is the injection test with h z = λa₁…aⱼ.z and r applying its argument to j identities. Dropping j binders in the target requires the verified absence of **all** their variables.

These checks concern the proof rules. The new search can use quite different derivations, including on the two rows previously using C004.

## 3. A failure at either wrong arity

[First counterexample](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/153#issuecomment-7861730382) · [Independent counts](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/153#issuecomment-7861742973)

The same N can occur as a closed first argument or applied to one local. Replacing both as if the chosen arity sufficed is unsound whichever arity we start from. Here is a simultaneous test.

Take **arbitrary** closed A,B,C. Use Church pairs, projections l,r, Boolean selectors K,K′ and identity I. Define

    D = K ⟨K′,I⟩,
    Q(a) = ⟨K, C(r(a I))⟩,
    P(a,t) = ⟨D, l(t I) (A(r a)) (B(r a))⟩,
    F x = λy.y P(x K, x (K y)) Q(x K).

At template N = K the first argument K has no local variables while K y reduces to λz.y with one. Incorrectly grouping them would result in

    U v = λy.y P(v, v y) Q(v),
    G₀ v = U v K = P(v, v K),
    G₁ v = λc.U v (K c) = λc.c Q(v).

Then **F, G₀ and G₁ have exactly the counts of A, B and C respectively.**

1. For X fixed by F put a = X K. The equation for X gives X (K y) = y Q(a) with y free. Substitution back under the binder shows

       X = λy.y P(a, y Q(a)) Q(a),
       a = P(a, K(Q(a))) = ⟨D, A(r a)⟩.

   Thus w = r a is A-fixed. Conversely take such w, set a = ⟨D,w⟩ and form the displayed X. Then X K = a by the second equation and X (K y) = y Q(a) by reduction. Hence F X = X and w is recovered.
2. For V fixed by G₀, V K = D, so l(V K I) = K′. Thus V = ⟨D,B(r V)⟩. Conversely ⟨D,w⟩ works for each B-fixed w, with inverse r.
3. For V fixed by G₁, V I = Q(V). Hence w = r(V I) is C-fixed and V = λc.c ⟨K,w⟩. Conversely this term works for every C-fixed w and gives it back.

We can even take F closed normal. For each desired count take the [C003](../research/claims/C003.md) normal representative. Write Hⱼ(s) = λu.u (s P₀ Qⱼ) for its application at a neutral s, with P₀ and Qⱼ the closed normal decoder and code. Write D literally as λd p.p K′ I. After the elementary contractions the body under x,y is

    y (λp.p D (x (λz.y) I K (H_A(x K K′)) (H_B(x K K′))))
      (λp.p K (H_C(x K I K′))).

There are exactly three arity-zero and one arity-one first arguments at calls of x. Reading all four with the wrong common replacement gives the stated U up to β. Distinct closed normal templates for the two arities are unnecessary. This example tests the attempted relaxation, which is absent from the census. The three cardinalities were supplied as inputs. It gives no new attainable cardinality.

## 4. Evidence and limits

Base `56fde1ee2266c1c6d19c0ad071036fa8fbd0e36b` on `codex/tlca-25-20261214`. Python 3.12.4, Lean 4.33.1 arm64 and existing imports. No random input.

```sh
set -o pipefail
git show 415d635f:experiments/small-census/frontier-11.txt | python3.12 -B experiments/operator-audit/eleven.py --frontier
cd formal
python3.12 -B ../experiments/operator-audit/eleven.py --stdin | LEAN_NUM_THREADS=1 lake env lean --stdin
```

* **PASS** enumeration, counts, all 72 frontier rows and the ten open equations of the arity control. The control checks each of 214 contractions also with [named substitution](../experiments/fixed-descent/control.py). A,B,C remain free there. The arguments about the inverse maps in §3 and the specialization to C003 are ordinary proofs. A separate reviewer checked both directions for all three readings.
* **PASS** Lean stdin. The 72 normal operators have individual `Infinite` proofs. The 17 other operators have individual `Infinite` or `Unique` proofs. These [definitions](../formal/FrontierResearch.lean#L268) quantify over all closed terms. With seven general lemmas there were 96 axiom reports. One used no axioms, 88 reported propext and Quot.sound, seven also reported Classical.choice. No full formal build. The split lemma checks the direction transferring infinitude. The exact sum in (1) is an ordinary deduction.
* A further independent review reproduced the enumeration totals and checked the Lean generation, transfer equations, substitution order and the arity control. The tree enumeration, its coverage, the 9,182 simple cases and the development paths to previously classified normal forms are separate from the 89 individual proofs.
* Development search takes at most ten presentations, stopping expansion above 250 nodes. The auxiliary transfer search prunes normalization candidates above 82 nodes and tries at most three partial unfoldings. Failure to find a certificate leaves a term unknown. None remain at size eleven. The arity control requires a normal result within 160 leftmost iterations per expression.

SHA-256

```text
04feb3eaf09ed68435042c8acc036988efc340d9fec227546ab052fc7b051d4d  experiments/operator-audit/check.py
d740af93dce8ac26347aa78a8c36b43bfbb3937a74f142b3849f15ccf7a6a6f4  experiments/operator-audit/eleven.py
1c03f70510886297db14587b6895ff2f92c82421b957fd85aa470a9b2366ec0f  experiments/fixed-descent/control.py
c1c9fe09080aa27f38623c75a8a5c74d0f440662b611585bf22e24cd0dd30696  frontier-11.txt at 415d635f
f5e95e86b88dcb4c13cf173eaa930f885cdabd75487ea095f9fae876a97251c8  Python stdout with --frontier
2a292f99167136b6835e05a1c9bf1994df2fdd9c304455d2840a81ec4698eead  Lean stdin
9b4179b8685e9bf922ba3c36eca38a3e20b85e26594a2258602a33ecb3bc5907  Lean stdout
```

[TLCA 25](../research/problem.md) remains **open**. The arity example limits attempts to extrapolate the transfers. For the unrestricted case, can the exact count in (1) be used with genuinely different recursive fibres over two fixed values, so as to change the count without requiring a test for inequality?
