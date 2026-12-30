# C0 / v2record · R4 · independent verdict · S26-2040

**The v2 9/20 script is a valid closed comparison and is rejected. The off-key 1/0 script is valid and approved.** The synchronized opening cancels on projection. The residual old operand is again E_K(X). Neither test witnesses a move to a print or settles separation.

[Assigned scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8106273346) at commit `2d6fe3160a8816a06a16f183d0a870122a509a89`, formal tree `8f4d48b91f4da5365a2565f2001fdf5f5ab30ab7`. The [blind verdict](../../../../reviews/dec27/coordinator/v2record/first-verdict.md) preceded any producer comparison. I used the sealed v2 constructor and B3's suggested positions only. No B3 implementation, logs or review drafts were used.

## Literal witness and same old operand

Use [candidate-v2.md](../../../../experiments/dec27/swarm/LB/candidate-v2.md) throughout, including outerJ distinct from Raw's j. In the notation of [raw.md](../../swarm/B3/raw.md), P=B B, X=B M B D I P, O_k(z)=Ω k V(k,z), E_k(z)=(λu.O_k(z)) I P, F_k(z)=O_k(z) P and dₙ=Cₙ(K). The name Y in the raw script for the second head reduct is avoided here. The exact join is

    x = E_{d20}(P)  ⇒⁹  F_{d20}(E_K(X))  ⇐²⁰  F_{d40}(x).

[The replay](../../../../experiments/dec27/coordinator/v2record/replay.py) uses named substitution, halting on any capture risk at a substituted occurrence. Every source and target is closed, including terms with an old insertion beneath a and h. Each compressed block represents either the fixed K or G_{tπ}(tr(C)) for the indicated closed U₀ or W₀. Only t remains free in the latter. Protection carries a further explicit reference to outerJ. No idle block is reduced. A protected block with I substituted for outerJ contracts exactly the I m redex created at each original application. Induction on the unprotected term proves this macro. Variables stay fixed, lambda descends into its body, and ((I mʲ) nʲ) becomes m n by developing both subtrees and the inner root. No newly created application is contracted. The s s insertion is outside this translation. This justifies the compressed steps, including steps below Raw's own binder. No full list or proof word was materialized.

[Traces](../../../../results/dec27/coordinator/v2record/traces.json) give the marked source positions, unmarked source and destination bit counts and compact syntax digests. Paths use 0 for operator, 1 for operand, b for body, and * for the complete guard selection just defined. The digest hashes the symbolic representation. Equality also compares the named terms directly. For the proof bits, mark a selected application 11 instead of 10, with unchanged length. All other nodes follow the v2 prefix grammar.

* Left round 1 takes the u supply at 0 and P at 00b1b011b1 under its operator, giving F_{d20}(X). Round 2 contracts B M inside X. Rounds 3-9 take the first seven transitions S₀(0) through S₇(0) in that same old operand. Round 7 restores guards while supplying r. Round 8 supplies s. Round 9 opens the new old P simultaneously with the t supply. Counts are 2, 1, 1, 1, 1, 1, 62,988,223, 1, 2. All terminal occurrences idle.
* Right after r rounds is F_{d(40-r)}(E_{d(20-r)}(Zᵣ)), where Z₀=P and Zᵣ=X for positive r. Each round removes one supply from each of four chains. The first round also opens the old P in x. Counts are 5 then nineteen 4s. The common endpoint has 1,608,366,500,313 bits.
* Restrict the right arm to the unique old hole of F, at 01b011b1. Its first step out of x has exactly the same P mark as the first left step plus two d₂₀ marks. The left-only u supply transports both marks once, and the shared opening has no residual. The corner is F_{d19}(X) via either pair of residual edges. The following nineteen pairs of key changes stay exterior to the old operand and commute with every remaining left step. The replay verifies the transported changes for every remaining old state, including X and S₀ through S₇. Hence with U=E_K(X) the projection is U ⇒⁹ F_K(U), first u alone then rounds 2-9 unchanged. Restricting the opposing projected path to its old operand gives twenty idles on U. This is a calculation of the selected histories.
* Off key use c=Ω, R=λz.F_Ω(z z), x=R R and T=F_Ω(x). One root step gives T and the right source is T already. The shared z references under the pair reach the same closed R. No η is used.

## Exact positions, including prior padding

For either literal word w of length n, let val(w) be its unsigned binary value with all leading zeros retained in n. The actual index for these two words is exactly

    i(w) = 2^n − 1 + val(w) + 30,321,527,901,930,490,590,497.

The n values are **44,315,133,411,257** for 9/20 and **2,667,827,912,284** for 1/0. The words are fixed uniquely by the v2 grammar, input macros and selected positions above. This symbolic expression avoids forming the enormous integers. Even the coarse bound n ≥ 97 suffices for the decisions.

Proof of the offset. Number all words by zero-based shortlex rank ρ=2ⁿ−1+val. Subtract ρ from the recurrence for the assigned index. The resulting offset is the running maximum of zero and charge(w')−ρ(w') over all words through w, including malformed words with charge zero. A shape parse alone can accrue charge. For n ≥ 11 put m=⌊(n−11)/4⌋. Two unary fields and p+q+3 trees, each at least three bits, imply p+q ≤ m. Only p ≤ min(8,m) needs checking.

For each such n,p the maximum bill uses q=m−p. Its first shape has every tree except the last equal to 000, then one variable absorbing the remaining n−11−4m bits in its unary index. This is earliest because 000 is the least possible tree, and at any prescribed final length a variable with prefix 00 precedes a lambda or application. For smaller q, bound the bill by m+p−1 and rank below by 2^(n+1)−1−2^(n−p), using only the initial p ones. [offset.py](../../../../experiments/dec27/coordinator/v2record/offset.py) checks these two inequalities for lengths 11 through 96, no word enumeration. For n≥97 the charge is less than 5⁸ n¹⁰ < 2ⁿ−1. The second inequality holds at 97 and persists since (98/97)¹⁰ < 2. The maximum shift is attained at length 71, p=8, q=7, eighteen 000 variables. Rank 4,717,718,768,054,198,861,823 and charge 35,039,246,669,984,689,452,320 give the offset displayed above. These open variables fail later validation but still move all subsequent indices.

[Size calculation](../../../../experiments/dec27/coordinator/v2record/mass.py) uses the pinned small key() and kernel() as inputs. It reconstructs the controller summaries via compositional Scott-data recurrences and matches all four specified K,H,U₀,W₀ digests and node counts. It tracks application count a, sum h of their binder depths, bit count and free multiplicities. An extra binder costs two bits plus one for each reference passing it. Protection adds (5+j)a+h bits at outer guard distance j from the block entry. After supplying I it adds 7a bits over the undecorated block. Each mark preserves length. Add p+q+2 for the header, c,x,T once and the full source of every round. The [small independent check](../../../../experiments/dec27/coordinator/v2record/small.py) also compares the arithmetic with direct de Bruijn lengths on three small inputs at three binder arrangements.

**Failure of admission.** The 9/20 gate needs j(d₄₀,K)>i+39. Forty direct spine steps reach K. This upper bound alone kills admission. In fact j=40, since all reducts of K are abstractions and the number of applications down the operator spine decreases by at most one per Par step. For a contracted root the initial spine length is one, and an uncontracted application adds one on both sides of the operator induction. Internal work cannot shorten this bound. For 1/0 the gate needs j(Ω,K)>i+3. Both halves of Ω are normal, its sole contraction reproduces Ω, and every reduct of K starts with a lambda. No finite meeting exists, so the off-key gate passes at its actual index.

## Checks and boundaries

[Lean](../../lean/coordinator/v2record/start.md) PASS, [readback](../../../../results/dec27/coordinator/v2record/observations.md#out-2). R4v2.commonStart proves the four Par edges of the first square for arbitrary closed head z, arbitrary unchanged prefix and tail under a, and hypotheses Par d d' and Par p x. Instantiate with Ω, the literal list contexts, d₂₀⇒d₁₉ and P⇒X. The body carries both copies of the key, under a and h for the inner copy. The terminal p stays fixed. The proof uses Par.root, application, lambda, renaming and cancel. Axioms reported are propext and Quot.sound. The theorem does not establish a residual algorithm, controller semantics, full replay or a count. The explicit mark calculation above identifies the projection.

Adverse tests rejected a substitution into the terminal instead of the old copy, a mark moved off the redex, capture of outerJ by the internal j at distance 13, and replacing one z with h under the off-key pair. The two capture mutations stay closed. The padding computation rejects a missing offset or either one-off shift. One v2 research attempt. Three setup corrections preserved in the *-initial files and logs. A direct 71-bit check caught a wrong shift for the unary q field, the input path needed one more parent, and Lean reserved the identifier prefix. The failed Lean run supplies no evidence. The earlier unpadded 8/18 control had a prescribed first position and a finite filler, so its successful approval does not transfer.

First remaining implication for the global route is how an actual approved minimizing trial beyond eight rounds could first meet a print in its own grid. This example fails the price gate and its projected operand repeats. The next falsifier for a supplied witness would be to check a claimed first change of ancestry at the exact same marked pair after projecting shared starts. This test proves neither merger nor separation. The total count of all closed β-classes including divergent and finitely indistinguishable solutions remains UNKNOWN. No general compiler proof or execution of the bounded search was attempted.

## Recheck

Python 3.12.5 with assertions, Lean 4.33.1 with the matching compiled FrontierResearch. No seeds, builds or word enumeration. From the pinned root use the following commands. The helper supplies the formal directory and LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true -j1 --stdin.

```sh
T=swarm
D="$T/C0/v2record"
git rev-parse HEAD HEAD:formal
shasum -a 256 "$T/B3/raw.md" "$T/LB/candidate-v2.md" notes/resolution/padded-minimum.md
cd "$D"
python3.12 -B offset.py > offset.log
python3.12 -B mass.py > mass.log
python3.12 -B small.py > small.log
python3.12 -B replay.py > replay.log
python3.12 -B "$T/lean-slot.py" < start.lean > lean.log 2>&1
shasum -a 256 -c SHA256SUMS
```

Input SHA-256 values in command order

    b25c884b83b49b9240d785d4dea34be520bd8043090d175a352a39d6e532d45e
    7c1fb9bb27714d08e006796d345c8acbd4b51fa22e254ca4fd729401ad86043c
    cbd6388fc1398c3cf3ba5d1ee2867dc064ff227270d8e57bb450217d084f9e33

SHA256SUMS covers successful evidence and the report. [traces.json](../../../../results/dec27/coordinator/v2record/traces.json) SHA-256 `3036934d4ff47cfa7eb6e808f3e2226d6ed31bf469878918260c82c69af87f83`. This is a private review only. **Released to C0, no ownership retained.** No public writes, repository changes or pending work.
