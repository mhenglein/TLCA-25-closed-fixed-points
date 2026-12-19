# Every closed operator of size at most ten

19 December 2026 · [Original census](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/9fa210732376774b9305c494c713fc3a39b07eac/notes/small-census.md) · [Independent scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/153#issuecomment-7860717169) · [New test](#2-which-arguments-can-be-applied) · [Replay](../experiments/operator-audit/check.py)

**Result.** If a closed operator has a finite number of fixed classes greater than one in pure λβ, every representative has size **at least 11**. Count one per binder, application or variable occurrence. This includes operators without normal forms. There is no restriction on the size, normalization or syntax of a fixed point.

| Size | Normal operators | One | Infinite | All operators | One | Infinite |
|---|---:|---:|---:|---:|---:|---:|
| 1–7 | 114 | 42 | 72 | 201 | 80 | 121 |
| 8 | 223 | 73 | 150 | 506 | 186 | 320 |
| 9 | 728 | 229 | 499 | 1,915 | 726 | 1,189 |
| 10 | 2,549 | 751 | 1,798 | 7,558 | 2,821 | 4,737 |
| **Total** | **3,614** | **1,095** | **2,519** | **10,180** | **3,813** | **6,367** |

The entries count closed syntax trees up to renaming, grouped by the number of fixed classes modulo β. Distinct trees in the same β-class can contribute separately. Infinite means countably infinite by [C001](../research/claims/C001.md).

The result combines ordinary proofs, exhaustive finite computation and focused Lean checks. Section 2 applies without a size bound. [The unrestricted question](../research/problem.md) is open.

## 1. Independent review of the census

At revision `9fa21073` I agree with the twelve conclusions through size nine and the statements of V, P and T.

* Section 2 proves V and P without classifying all closed subterms of reducts. For their first-head case use [C002](../research/claims/C002.md). The passive example λx y z.z (x (λu.y)) also follows, with position 2 active.
* In T, write X = λy.M[X/x] with y absent from M. Then X I = M[X/x] and X = λy.X I by the supplied vacuous binder. Conversely W = M[(λy.W)/x] gives a fixed X = λy.W with X I = W. No η step is needed.
* With W = X X the two self-application rows give X = λy z₁…zₖ.y W and W = λz₁…zₖ z₁′…zₖ′.W W. Substitution gives the inverse. In the first three evaluation rows the recovered X applied to I,I,K respectively gives λz.A, λz.A, λu.A. In the last two, substituting the recovered X into X X gives λu.A and λz z′.A. Each is the stated requirement on A. Substitution of that requirement recovers F X = X. The last two use self-application even though the table opens with a closed-argument convention.
* In the four constant-argument rows apply X to the displayed constant function. It ignores its argument, giving X, λz.X, X, λu.X respectively in the two proposed fixed sets. Replacing just that inner call gives mutual inclusion. This accounts for all twelve including the passive case.

The baseline in that note uses a **selection** of established results. In particular the [C023 guard theorem](../formal/FrontierResearch/Guard.lean#L198) does not require typing. It settles 50 of the 66 size-ten cases listed there. I used a separate enumeration and proof partition. I did not rerun the bounded normal-fixed-point searches to certify absence of witnesses.

## 2. Which arguments can be applied?

Write F = λx y₁…yₘ.T closed and β-normal, with T headed by yⱼ and x occurring. A neutral normal form is a variable applied to zero or more normal arguments. Choose a subset A of the positions 1,…,m as follows.

1. Include i whenever yᵢ has an operand anywhere in T.
2. At every maximal call x U₁ … Uₖ in T inspect each Uᵢ with i ≤ k in A. Require no leading binder on Uᵢ. Its head must either be a variable bound locally inside T, a yₕ with h in A, or x supplied with at least m arguments.

Use distinct binders. Check throughout the arguments, including those outside A. For the least set start with rule 1, add the positions h forced by rule 2 and repeat until stable. A forced leading binder or undersupplied x fails the test.

**Theorem.** Passing implies infinitely many fixed classes.

For fresh z take any n ≥ 0 and supply Fⁿ z with **any** finite list of normal arguments. Require a neutral argument at each supplied position belonging to A. We claim the result has a normal form containing z, neutral if at least m arguments were supplied. The arguments may themselves contain z. Rename binders away from the arguments and z.

For n = 0 the head is z. At the next step supply as many of the m variables as possible, using fresh variables for any missing arguments and retaining the corresponding binders. Leave extra operands aside. Normalize the body with Fⁿ z in place of x by recursion on the original subtrees of T.

* At a binder enter with a fresh variable. At a variable head other than x normalize the arguments first. A head with operands stays neutral by rule 1 or local binding. A bare variable may give an arbitrary normal form.
* At a call of x normalize its own arguments first by the same structural recursion. Every required one is neutral by rule 2, using the induction conclusion for a nested saturated call. Apply the preceding n case to the whole call. Its result contains z and is neutral at saturation. An undersupplied call can return a binder, but rule 2 prevents it from occupying a required neutral position.

The outer yⱼ has an operand since x occurs, so it remains neutral. Extra operands can now be applied. At least one outermost x-call survives, since along its enclosing path only binders and neutral heads remain. This proves the induction, including under missing binders.

For the count use the [last step of A038](../research/approaches/A038.md), without its affine premise. Put δ = λv.v v, Ω = δ δ, I = λv.v. Filling the normal form at z by Ω or Ω I gives rigid terms, meaning every reduction leaves them unchanged. They have different sizes since z occurs. Hence the identity varies on every iterate. Yet the rigid value at Ω cannot generate every closed term. The [alternative of C014](../research/claims/C014.md) gives the infinite count.

This proves V by taking every position active. The more general test allows nested calls and arbitrary normal syntax at passive arguments. For example λx y z.z (x (λu.y)) passes, whereas λx y.y (x (λu.y)) has a constant second power.

### A single power on Ω

Let G be arbitrary and b positive. Suppose Gᵇ Ω is convertible to λy₁…yₘ.T with yⱼ at the head, normal when occurrences of Ω are treated as inert constants. Perform rules 1 and 2 with **all** of these Ω occurrences playing the part of x. If the test succeeds, G has one fixed class precisely when

    Gᵇ Ω =β Gᵇ (Ω I),

and countably infinitely many otherwise.

Indeed the given target is rigid, so take a reduction to it. Track copies of the supplied Ω. No copy can supply a binder. Skip internal stutters, replacing those copies by a fresh x throughout, to get an open reduction of Gᵇ x. Surviving copies are whole Ω leaves, since Ω has no proper Ω subterm. With none the power is openly constant. Otherwise leave the other Ω leaves inert and repeat the induction on the marked template. Unmarked Ω heads always stay neutral and cannot discard operands. Rule 2 imposed even on unmarked sites suffices. The two fillings again give different rigid terms. Thus at unbounded multiples of b the identity varies and the iterate on Ω has a rigid representative. Variation there implies variation at every earlier depth by composition. C014 gives infinitely many **G**-fixed classes directly. Infinitude for a power alone would allow proper periods.

## 3. The remaining normal operators

Generate at depth d with variables numbered outwards to inwards by levels 0,…,d−1. Choose a leading binder count l, a head below d+l and an ordered argument list. Each argument costs its positive size plus one application, leaving size−l−1 as the exact budget for the list. This decomposition is unique. Descend to depth d+l for the arguments. Conversion to indices sends head h to d+l−1−h. At the top require depth zero.

The first successful test assigns the row. Through size ten there are 1,065 constants, 1,605 first heads by C002, 791 by Guard.Safe and 112 by §2. The guard rule on λx.M requires x in M and at every abstraction in M either a use of its own binder or a free occurrence of x in its body. Reuse of the same numerical levels in sibling subtrees does not affect the tests on enclosing variables.

The remaining 41 are checked individually on Lean stdin. For 29 the second power erases a free variable and for one the third does. The equality checked at n is Fⁿ z = Fⁿ I with z free. Specialize to any fixed input to see uniqueness, with existence by the fixed-point theorem.

### Seven rotations

If F z = A(B z) and G z = B(A z) with z free, the maps B,A are inverse on fixed classes. In four cases use

    F = λx y z₁…zᵣ.y (λu₁…uₛ.x Kₖ),          Kₖ = λv w₁…wₖ.v
    A = λq y z₁…zᵣ.y (λu₁…uₛ.q),              B = λx.x Kₖ.

The triples (r,s,k) are (0,0,1), (1,0,1), (0,1,1), (0,0,2). The rotated G has form λq z₁…zᵣ w₁…wₖ u₁…uₛ.q, covered by C002.

In three cases B x = x x. Write K y = λv.y. These are the reductions of G q = (A q)(A q) to a form covered by C002.

| A q | G q |
|---|---|
| λy.y (K y) q | q (K q) q q |
| λy.y q (K y) | q q (K q) (K (A q)) |
| λy.y (q (K y)) | q (K (A q)) (q (K (q (K (A q))))) |

### Four substitutions on the fixed promise

It suffices to give G,T with F(G z) = T z (G z) and G z = T z z at free z. Every G-fixed X then satisfies F X = F(G X) = T X (G X) = T X X = G X = X. All four G have infinitely many fixed classes by Guard.Safe.

| F x | G z | T z w |
|---|---|---|
| λy.y x (x (K y)) | λy.y z (y y) | λy.y w (y y) |
| λy.y (x (K y)) x | λy.y (y z) z | λy.y (y z) w |
| λy.y (x (K y) x) | λy.y (y z) | λy.y (y w) |
| λy.y (x (x (K y))) | λy.y (z y) | λy.y (w y) |

This finishes the normal table. On the original 59 rows without certificates the split is 46 guard, six active-argument, three rotation and four substitution. On the seven rows where a normal fixed point was known, four are guard and three rotation. All 66 therefore have **infinitely many** classes.

## 4. Including operators with redexes

Generate syntax independently using the root constructor. A variable at depth d has d choices, a binder descends at depth d+1 with one fewer node and a binary application splits the remaining budget into two positive parts at depth d. Keep the three additional representatives

    Ω,              λv.Ω,             δ R    where R = λv w.v v.

The first has infinitely many classes by [C017](../formal/FrontierResearch/Relevant.lean#L277), the second is constant. In the third, δ R → R R → λw.R R so applying it to anything returns R R, giving a singleton. Every tree in the table reached a classified representative in at most four full developments. The counts at first hit for rounds zero through four are 3,617, 5,950, 593, 18, 2. β-equivalent operators have the same fixed classes by congruence.

**Separate size check.** For the exclusion of a finite count above one there is also a short way to verify the coverage without trusting the development search. Take a least counterexample in the size range. At a redex (λx.B) A write k for the number of free x in B and a for the size of A. Contraction changes size by (k−1)(a−1)−3. Thus k ≥ 2, and |B| ≥ 2k−1 implies the redex has size at least nine. In particular B and A are normal by minimality. A proper containing context can only be a single binder.

* For k = 2, |B| = 3 we have δ A. If a = 4, contraction preserves size. A neutral A leaves a normal application under the possible outer binder. If A begins with a binder used at most once, the next contraction decreases size. Otherwise A = δ and the operator is Ω or λv.Ω. For a = 5 there is no enclosing binder. The first contraction adds one node. An affine first binder of A now saves at least three. If it is repeated then A = R or A = λv.v (K v). In the latter case A A reduces to A.
* For k = 2, |B| = 4, a = 4, the body is λw.x x or x (λw.x). The first gives a constant operator. The second gives A (K A). A is closed normal. Its first binder is affine or A = δ, in which case δ (K δ) reduces to δ.
* For k = 3 we have |B| = 5 and a = 3. A is one of the two projections. The first step adds one node, giving A A A or A (A A). The next contraction saves at least three.
* No k ≥ 4 fits. This exhausts the nondecreasing cases.

## 5. Checks and limits

Independent audit on `codex/tlca-25-20261214`, base `5f7c8d7a424d97708a4d90a4e651a9bf779fb057`. Two independent readbacks checked the argument conditions, saturation and persistence, the generator, translation to Lean, the twelve transfers and the single-power extension. The three additional representatives and the enumeration of all syntax were also reviewed.

From the checkout with the pinned toolchain and imports present run

```sh
python3.12 -B experiments/operator-audit/check.py
git show 9fa21073:experiments/small-census/frontier-10.txt | python3.12 -B experiments/operator-audit/check.py --frontier
export LEAN_NUM_THREADS=1
cd formal
set -o pipefail
python3.12 -B ../experiments/operator-audit/check.py --stdin | lake env lean --stdin
```

**PASS** on Python 3.12.4 and Lean 4.33.1 arm64. No random input. Each development search uses at most ten presentations and stops expanding a presentation over 250 nodes. An unclassified term is an error. The partition uses the first applicable rule and does not test overlaps. An earlier Lean run expanding whole traces by definitional equality was stopped for resource use. Giving explicit intermediate terms made the focused run short. The 41 individual statements, three exceptional statements and the three transfer lemmas reported only propext and Quot.sound. The kernel checks the β comparisons and counts for those statements. The enumeration, §2 and coverage are separate ordinary arguments and finite checks.

SHA-256

```
04feb3eaf09ed68435042c8acc036988efc340d9fec227546ab052fc7b051d4d  experiments/operator-audit/check.py
07d13baddb8014a6f503f1e4a02e429ddb9bceeec88b32f084c4beb1646c4741  frontier-10.txt at 9fa21073
bca5707b05f3d35cd10a205be7512fca851e376d178d5967b7d095bfa056146a  enumeration stdout
baaca1dd92c85015e8557159fff8977dfc565c14ff6eb308f586ae3c16b4414b  generated Lean stdin
```

**Next question.** Can the active-input test work with arguments in a larger class than the neutral forms, including arguments that interact and still restore a neutral result? The [universal normal encoding](../research/claims/C003.md) makes clear why a complete answer needs more than a size bound.
