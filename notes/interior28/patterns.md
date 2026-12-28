# One position that tests a finite list of programs

28 December 2026 · [Question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-8159448123) · [Bare observations](bare.md) · [Lean](Paint9.md) · [Review](../../reviews/interior28/bare.md) · [Replay](bare-replay.md)

All equations are β on finite untyped terms. Let a be a closed zero. Suppose n ≥ 1 and H₁,…,Hₙ fix a, and take **any** common reduct V of Hᵢ a. Choose the reductions independently. In each reduction start with the whole input occurrence of a marked. A step within a mark advances it. Other steps can copy, move or erase it. No step contracts across its boundary as an abstraction supplied by a mark. At a position p of V let S(p) consist of all i such that an i-mark contains p, allowing equality with its root. Do not equate origins in the different reductions.

## 1. One simultaneous address

**There is an application position p of V such that**

    S(p) = { i | Hᵢ = I }.

In fact the result applies to any readings of V obtained using open reducts mᵢ of Hᵢ x with occurrences of x replaced independently by reducts of a. Here x is one fresh variable. The two sides of the statement can be tested very differently. The left side is a finite syntactic calculation. On the right, no decision procedure for the identity classes is assumed. The position is an existence result.

**Proof.** Hᵢ = I holds iff mᵢ reduces to x. In one direction use confluence and rigidity of the free variable. In the other use [the two substitutions](bare.md#1-one-bare-observation) at Ω and I. When mᵢ reduces to x, weak head factorization gives a finite path of head steps to x itself.

Trace the deterministic head steps on V simultaneously in the readings. A step in a reading is either a head step there, or the reading stays unchanged with a variable at its head. In particular any reading which still has a nonempty head path to x takes its next step. A reading already at x stays there. Conversely, as long as one of the finite paths to x is unfinished, its first head step can be played in V. This is because all the redex nodes of that step are exterior to the fillings. A reading incapable of reaching x stays incapable.

Take a finite upper bound k on the path lengths of those readings which reach x. No effective bound on unknown success is needed. After at most k steps all successful readings are x. At that time the root has exactly the desired mark set. This root is an application. When a reading is x the root is filled by a reduct of a. If there are no successes to start with, the original root works, since V is a closed zero by confluence.

Pull the root **application node** back along these steps, with its memberships. An application in the result of substitution comes either from the body or from one particular copy of the operand. The same choice of origin works for every reading. For an operand origin, no mark strictly inside the body can hide the replaced bound variable, since that mark is closed. A mark of the whole contracted region contains the origin regardless. For a body origin, one follows the body address even under new binders. A step deeper in an operator leaves the outer application and its operand intact. These cases prove that after a head step every target application has an earlier application with the same set of memberships. No arbitrary choice of a variable leaf as origin is required. This completes the proof at the initially specified V.

In [the Lean proof](Paint9.md), `origin` includes the bound-variable check under substitution, `fromStep` gives one address for all fills before a head step and `Progress.same` ensures deterministic projection. The induction in `cutAt` uses a budget k and all readings which, if successful, finish within k. At budget zero any unfinished successful readings are outside that promise. `budget` obtains a common finite bound for a finite family by classical cases. `simultaneous` states the result for actual open β reductions and the zero-fill relation. This avoids treating a term β-equal to I as a literal I redex.

## 2. A computable switch would force every subset

Let a,b be distinct closed zeros. A binary switch is a total computable operation taking a program index e to a name H in M, the operators fixing both. If the program on its prescribed input returns 0 the output must have H = I. If it returns 1 the output must have H ≠ I. In other cases the name may be arbitrary in M. The computation can equivalently be diagonal evaluation on e. Precompleteness of any nontrivial numbering in [§4](bare.md#4-what-this-removes) would supply this, by asking for fixed names for identity and one nonidentity on those commands.

**Theorem.** A switch gives one computable sequence H₀,H₁,… in M, all nonidentity, with this property simultaneously at both anchors. For every finite nonempty list of n distinct indices, every common reduct V at the chosen anchor and every choice of readings as above, **all 2ⁿ subsets occur** as S(p) at application positions. For n ≥ 1 and every nonempty subset one can even take the root of a surviving whole input mark.

**Numerical diagonal.** Use the ordinary program recursion theorem with parameters to make a sequence of programs eᵢ knowing how to compute all the names Hⱼ = switch(eⱼ). For clarity, write a program with index q that takes i as input. On i it searches for an event in the list below using the candidate indices obtained by specializing q at each j to a program ignoring its argument. Use a fixed point on the *numerical* q, so the specialized programs really perform this search. All see the same first success in one fixed dovetailing order. The switch is total independently of any such success.

* If Hᵢ = I has a finite proof, prescribe 1 at i.
* If, at either anchor, a finite family of readings omits some subset A at the application positions, prescribe 0 at the indices in A and 1 at the remaining indices of the family.

Default to 0 at other indices on a success. The tests are c.e. Enumerate finite reductions at the free variable, replacements of each occurrence by a certified reduct of the fixed zero, and the common resulting syntax. The zero is part of the mathematical premise. In particular this enumeration never tests whether arbitrary terms are zeros. The first event contradicts its own command. In the second event the actual identity set on those indices must be A, contradicting §1 for those same readings. Neither event occurs. This argument needs only computable output names, with no extensionality of the switch on program codes.

For nonempty A, shorten a witnessing address to the innermost enclosing marked root. All enclosing indices and only those indices still cover that root. The root is a closed reduct of the chosen anchor. Its being proper follows from nonidentity by §1's first equivalence. If two such addresses are comparable by prefix then their index sets are comparable by inclusion. Thus for n ≥ 2 the middle layer alone gives at least

    binomial(n, floor(n/2))

**pairwise disjoint** proper copies of reducts of the same anchor. Disjointness concerns positions, not distinct β-classes. Starting from any given reduct of the anchor one can join it with the finitely many Hᵢ a. At that common endpoint and **every further reduct** all these lower bounds hold, by extending the projected readings. The starting endpoint may depend on n.

## 3. Words on the same sequence

There is another simultaneous test. Fix one T as in [Bare observations](bare.md) with a outside its image. A word means any finite composition of the Hᵢ, including the empty word I. Call its support the set of indices used at least once. Add a third event to the search.

* Two words with different supports agree on some pair of inputs T u and T v respectively. Choose one index in the symmetric difference, assign it command 1, and give every other index in either word command 0.

On a success one side acts as identity. The other side is a positive power of a nonidentity member of M. By [the composition test](bare.md#2-two-maps-in-succession) it cannot send T u to T v in either orientation. Hence this event never occurs either. In particular the Hᵢ all differ, even on any one such observation. The argument says nothing about words using the same support in different orders.

## 4. Limits

This sharpens [the earlier necessary sequence](names.md#4-a-necessary-infinite-family-in-the-remaining-precomplete-case) and concerns the weaker switch premise. It differs from the [many projections at a collision](../resolution/painted-inputs.md#3-exponentially-many-projections). Here unrelated reductions are read at every existing common endpoint, the labels mean enclosure by whole zero inputs and the main extra premise is the ability to issue commands to an operator fixing the anchors. Arbitrarily many terms in a reduct by itself does not give a contradiction. Nor does a finite nonsingleton count give a switch by this argument. Under precompleteness itself one would already have the fixed point property. The useful next question is whether a single computable choice between two programs can exist on the remaining root-active anchors.
