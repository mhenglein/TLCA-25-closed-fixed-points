# X2 / S26-2040 | From an exhaustive triple to the spectrum

26 December 2026. Private conditional review for LX and C0, #150. All terms below are closed after abstracting the displayed arguments. All equalities are β alone, all fixed sets are on *all* closed classes. K is the equality tester's distinguished value, not the Church first projection.

**Verdict.** I did not derive an exceptional family from the list alone. The following weaker target suffices for the **spectrum** at three. Present the triple as the key row of a closed family R, and recognize just **one** specified key solution (K,C) on the promise R t z = z. This yields 2n and 2n+1 from n. It permits two compulsory solutions, so this construction does not deliver a singleton off K. For the requested **family** with the whole triple retained at K, recognize whether a promised pair is one of the two nondefault key solutions. This last condition is necessary and sufficient in the sense detailed below. No unconditional existence or impossibility claim.

## 1. Two failed extractions

Suppose S(F) = {A,B,C} with the three pairwise distinct. An external procedure can recognize the index of a promised F-fixed input by searching three conversion proofs in parallel. This promise says nothing about fixed inputs of a changed program. A closed discriminator returning different Church Booleans on this list is excluded by C008 (a distinguishing normal output would make S(F) infinite).

* C027 needs S(Q A) = {A,B}, S(Q B) = {B}. Its three words AA, AB, BB describe a relation on **all** potential heads and tails. A bijection of a supplied list with these words is insufficient. If Q A acts as F, C is also a head and has a continuation by self-application. A positive iterate of F still fixes C. Even an arbitrary enumeration of three classes by pair labels does not prove that the fixed equations are those for the chain. For the reversed singleton S(Q B) = {A}, the words would be AA, AB, BA. Swapping names alone leaves the singleton pointing to the branching parameter. An actual closed exchange on the letters permits reindexing. C028 assumes the reversed rows before using its extra unit or diagonal condition. A collision among four choices for a triple may give axes at one of three letters, with no row exclusion. C031 also starts with the reversed rows. Its third parameter arises under a missing count, its output may be B, and neither is identified with C. The reachable-output condition is additional.
* Use a single tester E(c,z,A,B,C) with output K precisely for z=B or (c=K and (z=A or z=C)). This is already the desired incidence relation **in conjunction with** F z=z. For a two-letter key row delete the z=C clause. For the C027 table use u=A in place of c=K in this latter test. The actual pair program on w is ⟨F(p w), E(c,p w,A,B,C)⟩ with p the first projection. Its solutions are exactly ⟨X,E(c,X,A,B,C)⟩ for X=A,B,C, by projection and substitution. At an off-key c the unwanted letters persist with a different second field. If the second update depends on both fields, each X still has at least one tail by self-application. This also covers divergent tails. Replacing K by (λd.K)Ω or any listed X by (λd.X)Ω changes no incidence. Testing literal syntax instead would reject a valid spelling. This failure uses the tester's equality property and does not assume it computes a Boolean.

Independent products ⟨F(p w),G(q w)⟩ have exactly the Cartesian product of the two fixed sets, by both projections and substitution, hence k^m for m copies, with a constant for m=0. This familiar consequence (A010) is the extent of the unconditional-in-the-list construction here.

## 2. A smaller conditional target at three

Write R_t z = R t z. Take S(R_K) = {A,B,C}. Pointwise agreement R_K z = F z suffices. Require a c.e. β-saturated D(t,z) true of every fixed pair off K but false at (K,C). No bound on those other fixed sets. Equivalently, on the promise R_t z=z decide whether (t,z)=(K,C). Indeed race equality to this pair against D, also accepting z=A or z=B on the negative side. Conversely enumerate fixed pairs where the promised decision is negative. The graph itself is c.e. and saturated. This is a relative decision about closed syntax, with no totality requirement outside the graph.

**Actual tester.** Use the archived one-block construction cited in retained-key, with its enumeration premise. A classifier for a nonempty c.e. saturated W identifies exactly the block W and otherwise only equal inputs (C021 kernel with all successes linked to a known member). For any predicate P(v), take W(w) iff p w=I or P(q w), where p,q project pairs. Compare the images of ⟨δ,v⟩ and ⟨I,I⟩ for δ=λx.x x. These inputs differ. Thus the images agree exactly for P. Apply the fixed equality tester to those images for the common K. One implementation uses a second one-block classifier on equal-projection pairs, with K its value on ⟨I,I⟩. The stream version of nested-lists §2 also tests equality by constant streams. Tuples encode several arguments. The tester in each use is a closed term compiled from a fixed predicate. It never quotes a live input.

For any c.e. saturated P(u,z), compile the one predicate P(u,z) or D(K,z) or D(t,z) with t a separate input. If T is that tester, set

    r = Y (λg u z.T u z (g u z))
    Q u z = R (r u z) z.

Here Y is any ordinary fixed-point combinator. For arbitrary u,z,

    Q u z = z   iff   R K z = z and (P(u,z) or D(K,z)).                 (1)

Indeed a fixed z with r u z unequal to K would trigger the last test and force equality. Thus r u z=K and by saturation the last disjunct implies D(K,z). Conversely either displayed disjunct already forces the key, giving fixedness. This is the archived exceptional-row feedback argument with no singleton assumption in (1).

Take P(u,z) to be z=A or z=B or (z=C and L(u)). Then S(Q u) is exactly {A,B}, plus C iff the c.e. saturated predicate L(u) holds. The value of D on A,B is irrelevant. In particular this produces an exhaustive two-class operator with known representatives even when D excludes only C.

**Count.** Given G with exactly n≥1 fixed classes and one known fixed X (use the ordinary self-application point), choose L empty for 2n or u=X for 2n+1. Use

    W w = ⟨G(p w), Q (p w) (q w)⟩.

Any fixed w equals the output pair. Projection gives x=p w fixed by G and y=q w fixed by Q x. Conversely every such pair is fixed. Projection separates distinct classes in either field. Thus there are two tails per head and in the odd case a third at exactly one head. Starting at a constant with one class and reading the bits after the leading 1 gives every positive integer. No comparison of unknown head classes or normalization is used. This adapts the dependent sum of C028. It needs no reversed rows, exchange, unit, or C031 reachability. It weakens the singleton requirement in the archived cover argument **for counts when the exceptional row is an exhaustive triple**. The constructed Q has both A and B at every parameter.

## 3. What is required for H

For this triple keep B as default. Require D to omit both (K,A) and (K,C) and cover off-key fixed pairs as above. Equivalently decide membership in those two pairs on the fixed graph, by the same race with z=B added. Use (1) with P(c,z) given by z=B or c=K. The resulting H has exactly {B} off K and {A,B,C} at K, with pointwise agreement with R_K there. Conversely given such an H, even allowing a moving unique off-key solution, take R=H and D(t,z) iff z=Y(H t), renaming B to that choice at K. This proves equivalence for existence preserving the given key action and allowing the default to be chosen. For the original goal with arbitrary key action, the archived version only needs two distinct fixed classes there and at most one class passing D there. No absolute minimality across different encodings is asserted.

From H, choose y=Y(H K) and any other fixed x at K. Apply (1) to H with D(t,z) iff z=Y(H t) and P(u,z) iff u=x and z=x. The two rows at x,y are exactly {x,y} and {y}. C027 then gives m+1 at length m. The converse from a spectrum of counts to this family was not used.

For a **reusable** premise at arbitrary finite k≥2, it suffices to isolate one specified pair on the promised graph each time. Include all k−1 other given letters in P, giving an exhaustive (k−1)-list by (1). Repeat for the new program until the two-letter case, where omitting one gives H immediately. At three, a single isolation already settles the counts but applying it again to the extracted pair is an extra premise. More generally a one-time extraction with k>3 and one omitted letter supplies (k−1)n+j for j selected heads out of n when a list of heads is available. It does not by itself supply small counts by that formula.

## 4. Falsifier for the missing premise

The first open implication is from the list to a family R with a relatively recognizable (K,C). Taking R_t=F always fails. Here is a stronger test for a proposed R. Under the one-omission premise, some off-key t has **no** fixed point s t for **any** closed s with s K=C, even if s could be chosen separately after seeing t.

Test the c.e. saturated predicate

    M(t) iff ∃ closed s. s K=C and R t (s t)=s t and D(t,s t).

Choose t=Y T_M where T_M returns K exactly on M. At K, M is false by omission and saturation. Hence t differs from K and M(t) is false. Coverage now excludes every such s simultaneously. In particular even the constant C must fail there. This diagonal strengthens the single-selector check for the proposed R. It uses no application-preserving return. For R_t=F the constant C works everywhere, contradicting the necessary test. Likewise adding a disconnected tester field with a fixed continuation at K realized by the same uniform expression cannot isolate that solution. Failure to find a selector does not supply D.

**Next test for C0.** For a proposed deformation R with key action F, try to prove that every off-key t admits some closed context s with s K=C and s t fixed by R_t, testing each proposed omitted letter in turn. Such a proof refutes that deformation even with nonuniform choices. Otherwise the unresolved positive requirement is a semidecision of the complement of (K,C) on the entire promised graph. No such deformation or procedure was inferred from the triple.

## Evidence and release

- Three focused tests, no bounded search. (1) Two-row and reverse selector audit, failed to extract coverage. (2) Single tester on the triple, exact unwanted solutions in the detached field. (3) Diagonal feedback, conditional counting improvement and obstruction above. The known Cartesian calculation and archived singleton cover are inherited results. No retry of list schedules or other workers' investigations. No counterexample to the general implication.
- Base and origin/main observed at 779e9762f19ac47d5ebc4315a6453ad8c396325a. Formal tree 8f4d48b91f4da5365a2565f2001fdf5f5ab30ab7. Git blobs C027 1725c05a13dd5ec833b18a79c31773b7644e731e, C028 99d56641fb37df330dbc296ba8d1521bcbd81930, C031 61b177af45ed341801b420b9ae11e66473c468ab, retained-key 9ae54d6de9a129d3e5ed4d6ae547f5a76ddb8a6a. Archived premises read separately at dce106aa6728b43870783176c4d4f3ebb250bf59 in notes/joint-images.md §§2,6, notes/exceptional-row.md and notes/nested-lists.md §§1–2. They are outside pinned main. The enumeration and tester compilation were taken as ordinary premises, not formally reverified.
- Reads used git rev-parse HEAD origin/main HEAD:formal, git status --porcelain -- formal, git show REV:path and git grep. Read back Fixed, pointFixed, Spectrum.fixedCongr, stepIff, every, criterion, otherWay, Forests.Reverse and RowSeeds/Necessary.lean. No new builds.
- PASS private stdin check from X2 via `python3.12 ../lean-slot.py < private-test.lean > lean.log 2>&1`. The helper verified the tree and clean formal inputs, then ran `LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true -j1 --stdin` from formal, toolchain v4.33.1. FrontierResearch.X2.filterIff checks (1) at fixed u for a closed q representing r u, assuming coverage, stability towards K and the tester equivalence. Axioms propext, Classical.choice, Quot.sound. It proves neither existence of R,D,q nor the arithmetic construction. Spectrum.stepIff and Spectrum.every were checked for type. SHA-256 input 08c1735f1bdf8693d9469494203aa4499e8e0fdca5f754909024f6a1796144dd, log 8f5c33e011ccde59b6929cb44af92937e8676af0da7e002749d3ccff9b5064ef, Spectrum.olean 5168b814bc79bab8c59bece3ef167fbce44d8fd999e37c5e03864d7d32eb88e2. Repo checks and reproduction NOT RUN for this private read-only review.
- Local only. No changes to main, formal files, publication state, issues or shared refs. X2 scope released to C0 for LX. No paths retained. C0 handles any public handoff.
