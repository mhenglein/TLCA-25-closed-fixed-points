# Checks for the hidden periodic actions

16 December 2026 · [Note](../notes/hidden-orbits.md) · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7758284245) · Clean local base `a7c713bf8495115afbd83314d1385b991be5bd85`

## Review and changes

* An initial fixed field U let the update and state vary together. The permutation programs of §2 give a whole family of fixed points, so the simpler coding does not reflect failure of the range test. The replacement projects the recursive half itself from the emitted field. Only the value of that field **at an actual periodic hit** gives the half after substitution. The proof uses both required hits and does not infer an open identity from substitution alone.
* One reading checked (1), particularly pending applications under a binder, and extended the fixed-count argument to (2). Another checked the uniform lifting in a range and observed that one can take one common time for finitely many periodic hits. Initial pruned comparisons give two **different** halves. Firing once duplicates the second half. Comparing a general half with the displayed one at a hit also requires (1), since just comparing the values of B need not identify the open body.
* The [normal half](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7758500513) requires a decoder usable underneath unapplied binders. The marked reduction at a zero works as soon as P Z is in the indicated image. An independent reading supplied this stronger hypothesis and checked the periodic extension, including the zero predecessor. Another reading checked the single recursive stream in §2 and gave the invariant orbit set and finite-list recovery in §6. For the former, H z reaching a head z makes H Ω a zero, so cancelling all the appended U arguments in an eventual period is legal.
* The first finite test in [the comment](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7758556922) used a one-block classifier and required reading a normal projection through two zeros. Section 4 uses δ directly, placing its output under an injection N. Normality of E and preservation of λI on the right field of U give a stronger exclusion. Two readings checked the role of the first field and the prunings, including the evaluation of E C t K and all descents. In particular a descent into the operand discloses the closed half with fresh local binders, without disclosing the original state. The first statement excluded a second chosen point. The same argument starting with one point gives constancy of a power or a strict head, and another review confirmed the strengthened single-point conclusion.
* The last control in §5 uses the [waiting zero](../formal/FrontierResearch/AxisWeight/Guard.lean) idea on simultaneous inequalities and the particular outer L. A separate reading checked the strict descent for arbitrary Z. At pending occurrences the final normal tag cannot match any state with zero head. This control defeats a uniform strengthening to **all** inequalities. It has infinite count.

## Normal code test on stdin

Question · can one keep the half normal for an arbitrary F, obtain the exact direction of reduction and avoid making the state normal? From `formal/` with one worker use Lean 4.33.1 via `lake env lean --stdin`, importing `FrontierResearch.Directed.Delay`. The trial used the definition E F in §3 with the explicit `Directed.Delay.code F`. The call E F applied to x and y means (E F) x y. The code string inside A consists of Q J S K I. The first draft had a short-name conflict on code and required an explicit substitution calculation for Q under the two binders. Qualifying the name and using subSub, subRen twice and subId fixed these issues.

Checked without holes, for F,t : Closed

    normal (E F) = true
    Red ((E F) (E F) t) ((E F) (E F) (F t) (E F))

The second check first takes two steps at arbitrary x,y to expose x x (A(x,y)) x. It uses C C w C →* C to get (E F) C t →* C, then C I I Q →* Q. It finishes with [decodeRed and compileRed](../formal/FrontierResearch/Generator.lean#L70). Read back both types. Axiom output was propext for normality and propext, Quot.sound for the reduction. This checks just the stated normal construction. The periodic classification, stream, example and impossibility arguments are ordinary proofs.

## Finite tests of §4

From the repository root run

    python3.12 experiments/hidden-orbits/trace.py | cmp - results/hidden-orbits/trace.json

[Source](../experiments/hidden-orbits/trace.py) · [Output](../results/hidden-orbits/trace.json). Python 3.12.4. No randomness or external packages. All steps go through the [dual replay](../experiments/regular-separation/probe.py) using de Bruijn substitution and the [independent named substitution](../experiments/fixed-descent/control.py). The script checks literal normality, the first projection on free inputs and the exact unfolding to Wᵢ U by reducing only the emitted operand after the first two steps. Sizes 1 through 8 cover 36 choices with 696 checked contractions including the projections. For size two, enumerate every contraction through depth six at U and depth five at each Wᵢ, merging identical syntax. The test checks presence or absence of E E and excludes Ω K from reducts of U to those depths. Total 299 states and 566 additional contractions. These bounds are controls only.

SHA-256 of source, output and the two replay dependencies in order

    31822c4d076916ac7da50514fea9dd22ba7e7b29da75bc63d8104e97a9ce48fb
    b74a3754d1d970666751bad5beb3781d0a250b1e17f25809ccf7ff129e101ab4
    d410c4978ede2e9ac681f66f6e0c35c59d3935a39b7415149bd6c11fbe77f67b
    1c03f70510886297db14587b6895ff2f92c82421b957fd85aa470a9b2366ec0f
