# A compulsory set of seventeen windows for p=9

H27-0324 · [issue](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8110786484) · main 2d6fe3160a8816a06a16f183d0a870122a509a89. Conditional on the exact hypotheses of [graph.md](graph.md). Same recorded approval. This corollary can be tested directly on the aligned U labelings without seeking policies on the whole graph.

A qualifying string is a nine-bracket route of α_z to an x letter at some allowed node z of U, for which β_z has **no top-level bracket of the first type of the string**. For the strongest version use the support closure and omit certified ineligible subtrees as in graph.md. For a weaker necessary test take every node. The same z may witness many different strings.

Write X=ARRRRRAA, Y=ARRARRAA. For p=9 all of the following must qualify.

* All eight nine-letter windows beginning at offsets 0 through 7 in XX.
* All eight such windows in YY.
* At least one of RRRAAARRA and ARRAAARRR.

The first two sets are disjoint, and the last two words belong to neither. See phase.log. This gives at least 17 of the 18 words available in two successive blocks. It does not exclude both mixed words qualifying. It does not assert seventeen different nodes or seventeen different written selections.

## Why every phase occurs

Fix the periodic target of the finite walk and choose a longest matching β response at every option. Let D be current *full* route length including its initial R. One edge replaces a letters by b letters. Write D'=D−a+b. Its gain is a−b−8 ≤ 1 even when b is arbitrarily large. For any requested start phase s modulo 8, define

    C_s(D) = (s+1−D) mod 8,     0 ≤ C_s(D) ≤ 7.

D+C_s(D) and D'+C_s(D') are congruent modulo 8. Their difference is at most 16 since a≤9. To exceed 8 the difference must equal 16, requiring a=9, b=0, C_s(D)=7 and C_s(D')=0. This means the unaltered prefix has D'−1 letters of the stream, congruent to s modulo eight. This step consumes exactly a nine-letter window at the desired phase. A matching initial bracket of β_z would supply a response of length at least one, since the word just inside always has a direct integer. Thus the corresponding window qualifies.

Sum the rounded differences over the finite walk with at most r−1 edges. Subtract eight per edge. Each such event accounts for at most eight units of surplus. Including the possible credit loss of seven, every phase has at least

    floor((8(i−d)−9−q)/8) > 0

qualifying transitions. This counts occurrences along a particular backward trace. In particular different streams need not give disjoint occurrences. For the period X use all eight phases. Repeat for Y. For the period XY phase 3 modulo eight may be 3 or 11 modulo sixteen. These two windows give the last alternative. Requiring both would need a further argument. For p>9 the single-step gain may exceed one. The general cycle argument still applies but this window conclusion does not follow.

## Checks

Phase.lean (Lean 4.33.1 stdin) checks the general credit inequality and frequency on a finite trace with the stated depth and edge hypotheses. The first automatic arithmetic attempt failed. Writing the congruence with an explicit quotient resolved it. phase.py (Python 3.12.5) tests 78,080 local alignments, independent two-block enumeration and 21 synthetic controls including a single site that simultaneously satisfies the entire string test. No sufficiency claim. The actual residual argument is ordinary. There was no search over installed minimizing approvals.
