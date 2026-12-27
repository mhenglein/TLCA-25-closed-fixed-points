# R4 to C0 | one-chain audit | 27 December 2026

**PASS for the shifted words and the separate conditional reading. The two paid addresses do not coincide.** For every fixed m≥2 one ordinary literal trial suffices for all j≥0. The j-fold projected selection occurs at opening m(j+1) along the successive horizontal path. Its operator word matches the one from a separate visible copy. Even with the conditional transposition, the selection is in the ordinary sibling, outside the chosen print. The inference from matching operator histories to selection at that print is false.

[Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8109117260) · [Statement](../word-chain/statement.md) · [Blind first verdict](../../../../reviews/dec27/coordinator/chain-proof/first-verdict.md) · [Supplied proof](../word-chain/report.md). Base `2d6fe3160a8816a06a16f183d0a870122a509a89`, formal tree `8f4d48b91f4da5365a2565f2001fdf5f5ab30ab7`. All nine input hashes matched. The first verdict was written before reading anything else in word-chain.

## 1. Literal trial and the actual grid

Use the complete literal height schedule, with ordered histories as annotations. Off-key approval needs the absence of another rejection filter. It would not follow for a schedule imposing extra history tests. Write H(d)=F_K^m(d), C(d)=Z Z d, Z=λz d.z z (H(d)), Y(d,a)=R R d a, R=λr d a.Ω c V(c,r r d a) a. Use fresh binders and let y_k=Y(C(H^k(P)),P). H has exactly one d occurrence and C retains the original argument below its two head contractions.

The initial h supply sends x to y₀. On the left, m openings in the last P **inside C** give y₁. Each uses B B, B M, three M supplies, j, r with simultaneous restoration of the identity guards, s, t, u. Select the input redexes only and restore the guards under the remaining binders. Neither newly exposed P fires in that opening. The final three R supplies give F_c(y₁). On the right inside F_c(x), the h supply and the two C supplies reach exactly the same endpoint, since

    Z Z d → (λd'. Z Z (H(d'))) d → Z Z (H(d)).

This gives p=10m+4 and q=3. In particular c=Ω works when K is an abstraction. More generally any inequivalent closed key passes at its actual index, since the finite test cannot find a join. There is no claim to a numerical index or to approval for all c.

The common first h mark cancels in the first rectangle. The first C supply acts on Z Z only. The second inserts its argument once under the unique old chain of H. Thus supplying C earlier puts H on the outside of the existing chain, while the horizontal work introduces H at its innermost P. Every selected guard, head and start there transports once. The first R supply is disjoint from work in d, the second sends d to just one occurrence in the recursive call, and the third duplicates a different argument. The opposite residual is precisely the C work in that one old call. These are the selected residuals, up to vacuous rounds. Inductively A_k from y_k performs m inner openings then the three supplies to F_c(y_{k+1}), and B_k from y_k supplies C twice to y_{k+1}, k≥1. The last B B start of each block is therefore a descendant of the same selected step in A₀. It need not have been a redex in the original syntax of x.

## 2. Words, counts and addresses

Let o be the old child address in F, using 0 for operator or lambda body and 1 for operand. In y_k the two distinguished P's are at 011 followed by mk repetitions of o, and at 1. In F_c(y_{k+1}) the hidden exit is at o followed by 011 and m(k+1) repetitions of o. The visible terminal is at 1. One is under the operator and one under the operand. At the initial h supply only the two copy roots receive different prefixes. The two halves of each P have their original distinct letters in corresponding positions.

A root discrepancy cannot enter a selected operator of a script internal to the subterm. An interior contraction never uses that root, while a root contraction passes the discrepancy to the result root only. The first proper old exit consequently agrees in full. This argument would not allow using the subterm itself as a binder across its boundary. Here the h and a insertions move P whole, d moves C whole, and no such boundary supply occurs. Guard restoration and copying obey the same rule with the result prefix outside the insertion prefix. Relabelling commutes with those operations and with restriction.

Number U=y₁ afresh once. Its innermost hidden P under α has the complete first block exit from the original seed. Under β it is the unstarted seed up to its root. With v_n the zero-based blocks begun on the visible A-side terminal and w_k obtained on A_k after A₁ through A_{k−1} from fresh U, this proves by induction

    w_k[α] = v_k,       w_k[β] = v_{k−1}       (k≥1).

All operator words and both proper block exits agree as claimed. In particular w_k[α]=w_{k+1}[β]. The visible terminal can be opened separately for this comparison. It has not been opened by the horizontal selection itself.

**Independent check of order and growth.** Let l,r be the two current B binder words, with masses l₀,r₀ counting letters even inside brackets. All proper interior labels are single letters. Write b=1+l₀+r₀. The first and second x in the original x M x D I each insert a B with mass b. Denoting the three M binders by i,l',d, the ten spine operator masses are

    l₀, b, b+2, b+4, b+6, 2b+15, 2b+17, 3b+20, 3b+22, 3b+24.

For example, the j binder gets the third selector's result prefix, then the d-variable insertion prefix, then its own letter. The application supplying r is the last application of the second half's body, which already carries the result prefix of B M. The s binder therefore receives (b+2)+(2b+17)+1. Each next B gets the s-occurrence letter, A[s], and the supplied B, giving the same mass on both halves

    1+(3b+20)+b = 4(l₀+r₀)+25.

Their interiors are untouched copies of the previous right half. Each guard pays its individual j-use letter, A[j], and the supplied identity binder. [direct.py](../../../../experiments/dec27/coordinator/chain-proof/direct.py) derives these words directly from the raw leaf addresses, with independent linear token strings, before importing the producer for comparison. [All 780 words](../../../../results/dec27/coordinator/chain-proof/observations.md#out-3) across three complete fixture openings matched in order, as did both exit binders after each opening.

Thus on the nth start, counting from one, mass is (32·8^(n−1)−25)/7. Each binary bracket kind joins three words and adds one bracket, so the bracket count is (mass−1)/2. This verifies the stated 4^(n−1) lower bound. At j transports the excess m(j+1)−j is unbounded on this fixed trial. Two qualifications matter.

* Index m(j+1) counts openings on the horizontal path A₀,…,Aⱼ through nested old calls. Reaching the same row by only B₀,…,B_{j−1} and then firing Aⱼ gives the original selected operator word, as required by projection. Vertical transport itself does not multiply the bill.
* Mass relative to the original selection grows without bound. For fixed m the ratio of **consecutive** last-start masses tends to 8^m and is bounded. An unbounded adjacent ratio would require varying m.

## 3. Conditional activation and exact height

Assume merger and the inherited occurrence, delivery, height and complete-enumeration laws. Fix an actual earlier minimum front [e,v] with e=βK and height of v equal to L−1. Fix a finite reading v →* E[P] of that depth. In Q_c(z,t) the last front puts [e,t] at the chosen root and the incoming [c,z] in its first child. The genuine right exterior reaches Q_c(z,E[P]) by delivery and that reading. The reading is fixed before varying c.

With the two extra dummy supplies, x →² y₀, and four R supplies at any y_k without hidden work give Q_c(y_k,E[P]). In the script, doing the block first gives Q_c(y_{k+1},E[P]). The old right arm takes four supplies initially, plus the separate exterior work. Left length is 10m+6, right length is four plus that exterior length if serialized. Restricting to the old operand drops exterior-only rounds. The work in d still has one use, and the visible a in E[a] is separate from the a in the ordinary recursive call. In particular the E[P] on the A side comes from the a supply. It has no asserted equality of labels to the one obtained on the right from v.

For every c the script is literal and effective with that finite front and reading fixed. If no c=βK passed, searching the complete listing for its supplied text and running the finite exclusion test would decide the class of K. This uses the stated undecidability of that class and that there is no further filter. The later approval needs no prediction of its own index. For one such approval x=βb(K) by the link, and every y_k reduces from x.

For transposition take the same ancestor fronts in an open field at e, then take the back. Its root keeps [e,t] and its child receives [e,b(e)]. Join [c,y_{j+1}] with this latter pair and join the outer keys separately, leaving t untouched. Join exteriors openly to K where necessary. After j ordinary choices, this gives one first transposed field and L−1 more inside E[P]. Total depth j+L, including j=0. All preceding choices preserve their own designated old sites. The visible P can be opened after this reading with exactly the same proper initial labels. The horizontal start remains in the other sibling. Joining that sibling may reduce it but cannot move one of its selections inside the closed print. This is the precise failed implication about positions.

The first two and four supplies are free, by two initial binders or the argument I at the last supply. In particular with X denoting height,

    X(x)=X(y₀)=X(Q_c(y₀,E[P])) ≥ 1+min(L−1,X(y₀)),

using the genuine forward path from F_c(y₀) and the field bound. Immediate transposition gives X(x)≤L. Thus X(x)=L. Each y_k has height at least L by forward monotonicity and at most L by the same four supplies and immediate transposition. The j+L reading is shortest only at j=0. The later approval cannot minimize since the minimum score is L−2.

## 4. Verification and limits

[Lean readback](../../../../results/dec27/coordinator/chain-proof/observations.md#out-4) PASS with Lean 4.33.1. The [stdin file](../../lean/coordinator/chain-proof/readback.md) is the supplied Chain.lean plus three declaration checks. WordChain.offset uses propext and assumes the two infinite sequences of runs of a common plan, proper exits and the two initial root relations. The index n there corresponds to k=n+1 here. Its own labelled de Bruijn syntax handles open lifting and substitution, with Boolean A/R constructors and sequential internal steps. Flattening the join trees respects the stipulated prefix order. WordChain.excess uses propext and Quot.sound. Neither theorem constructs this list grid, proves projection, derives mass, validates a transposition or proves a global count.

All three supplied Python controls passed with Python 3.12.5. [chain.log](../../../../results/dec27/coordinator/chain-proof/observations.md#out-1) covers seven links at m=2 and three at m=3, with explicit corner checks for k=1,2. [reference.log](../../../../results/dec27/coordinator/chain-proof/observations.md#out-5) compares all ten first-opening rounds and the root and binder perturbations. [cross.log](../../../../results/dec27/coordinator/chain-proof/observations.md#out-2) checks the finite toy exterior for four links, with distinct addresses 0101001101 and 01001101. Its activated child is directly P in a stationary-index toy. It does not execute the actual minimum front or realize its depth. One blind attempt, no failed runs, no seeds or search.

From the pinned project root, using the shared helper for LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true -j1 --stdin in formal/

```sh
T=swarm
D="$T/C0/chain-proof"
W="$T/C0/word-chain"
git rev-parse HEAD HEAD:formal
shasum -a 256 -c "$D/inputs.sha256"
shasum -a 256 -c "$D/fixtures.sha256"
python3.12 -B "$T/lean-slot.py" < "$D/readback.lean" > "$D/lean.log" 2>&1
export PYTHONPATH="$PWD/experiments/resolution"
for n in reference cross chain; do python3.12 -B "$W/$n.py" > "$D/$n.log" 2>&1; done
python3.12 -B "$D/direct.py" > "$D/direct.log" 2>&1
(cd "$D" && shasum -a 256 -c SHA256SUMS)
```

Checksums · fixture hashes. Independent calculation SHA-256 `87bbb861f8ff4814bdd34c06cf5502d0b04dc4f4f90bb2272bcd8c86353925d3`. Compared with the prior selector test, this uses literal B B starts and a nonempty right restriction. The next falsifier for a proposed position argument is to mark the actual selected application and require its residual at the first chosen print in a minimizing switch. No inference about merger, separation or the number of all closed β-classes follows. **Released to C0. No ownership retained.** Private evidence only. No repository edits or public writes.
