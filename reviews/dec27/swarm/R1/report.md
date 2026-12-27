# S26-2040/R1 | #149 | Independent reduction audit

**Verdict for C0.** Ordinary PASS on the challenged implications at commit `779e9762f19ac47d5ebc4315a6453ad8c396325a`. No counterexample to the universal reduction found. The specific arrow checked in Lean is **nonfixed-walk §8, grouped crossing balance and (7) imply detection and (9) for the particular activation lost**, conditional on the inputs below. I also obtain a useful consistency check from §7. A loss at the next first cut forces recovery at its last-pop cut. The pattern 1,0,0 is impossible under the laws. This last observation is an ordinary deduction only.

The question is whether every closed F and closed a,b with a ≠β b and U(a) =β U(b) yield a positive covered Fⁿ(x) and a finite tuple system bijective on all closed fixed β-classes. In the absence of a covered power, the one closed map λt.U(t) injects every closed class into S(F). A finite count would force a collision. None of these implications decides the remaining count.

## Where an occurrence matters

I wrote `first-verdict.md` before consulting `reviews/root-cover.md`. My checkpoint singled out the passage from a boundary lookup to a supplied use. The precise general implication audited is the following. For every activation α of P giving an edge to Q and every activation β whose group H is born before P, if Sβ(q(P)) = 1 then Sβ(q(Q)) = 1 or there is a positive path from H to Q **beginning with β**. Here β as an activation is unrelated to the reduction symbol. q is before the first push, r just after the last pop. Both are ordered by the group's pushes. Use a single representative of each activation, the latest lookup, belonging to its earliest push. S is its actual stamp at every raw cut. At eligible cuts all the activation's bits agree. A group can have several activations and groups can share an owner.

**Boundary and supply, §§2-3, ordinary PASS.** At cut t count a reference before entering its child. For x < t the traced occurrence at x is in the operator or one pending operand. Thus the triangular equation (1) counts it once. Each pending slot and all its lookups survive whenever x survives, so descending through the surviving equations recovers its bit at the projected cut even if visit t was deleted. Merely deleting whole bundles would be insufficient. For any escaping marks and any segment boundary in the first projection, attach a visit after a suffix-owned lookup to its push, other visits to their predecessor. Between jumps to old operands the syntax strictly descends. Each old jump strictly lowers the available old push times. This gives finite height, so unboundedly many distinct marks require infinite branching at some new push. Its chosen operand edges stamp their descendants. New operand edges retain stamps from the push, and an old lookup cannot remove a suffix stamp since its owner's pop predates the suffix. Equivalently a dependency path from a suffix lookup to this old lookup would need a final predecessor before that pop. Lift by the triangular equation. This proves unbounded selected uses for arbitrarily late moving owners on the chosen sequence, without fixing any one activation in advance.

For an external co-selected pair x < x' orient the match to the right. At every cut S(x') ≤ S(x) by (2). In the use block drops are paired strictly to the right from x to x'. The bits agree at both boundaries. If both ended at zero, the last drop of S(x) would require a still later drop of S(x') while S(x) was zero. But S(x,x+1)=1. Thus both end at one. If x' is the last event, the right cut must be x'+1. The cut at x' itself has S(x',x')=0 and need not align. This is why visible uses can be grouped at the end even when that event is a lookup.

**Cut identities to the graph, §§4-7, ordinary PASS.** For v ≤ w restrict (1) to successors before v. On a lookup x < v its triangular operator applied to S(·,v) − S(·,w) counts precisely w-selected uses y ≥ v whose owners were pending at x. There is at most one per owner. With l(b) < v for each crossing owner b, applying the same operator to S(·,l(b)) − S(·,p(b)) gives exactly the wait indicator. The diagonal is 1, giving (4). This needs completion only of the crossing waits. For the special cuts in J witnessed by an external transfer, an older lookup x in J still ahead of the cut cannot be selected at the witness endpoint. Its transfer would interlace the witness transfer. All prefix jumps at x vanish too. Thus passing the lookup does not lose a term of (5).

At an aligned endpoint the selected external uses are visible. Later selected uses force earlier ones in the same visible list, and matched endpoints agree. Hence each connected component is selected in full or absent. Reverse nesting across a birth boundary makes each such group consecutive among selected moving owners. At q(Q),r(Q) the crossing prefixes at the witnessing endpoint take whole moving groups, excluding then including Q. Nonzero jumps transport in pairs. This recovers mate agreement for earlier births, so the same grouping applies at both cuts. Subtract prefixes to get (5). For a use in Q's birth block the paired-drop argument on successive group pops gives (6). From its use-block endpoint to a later eligible cut, a nonzero crossing jump must move and its wait must end after that lookup, hence within its use block. Grouping (4) there gives (7). No global partition of owners is needed.

**The delicate step, §8.** Write δ(b,Z)=S_b(r(Z))−S_b(q(Z)) for the representative of activation b. A nonzero difference requires use by Z's birth block. If equal, (6) gives an edge. If earlier, subtract (7) and expand each recipient over its activations. Some recipient activation changes, and its use block strictly increases. Iterate up to Z's birth block. This proves detection with the prescribed first label.

For α:P → Q let v=q(P), t=r(Q). If β changes across Q use detection directly. Otherwise a loss at q(Q) leaves β absent at t. Every selected crossing of v at t strictly encloses the transfer of α's representative, so its wait is complete and its use follows that representative in Q's birth block. Earlier moving owners and those before P in its own birth block contribute whole groups. No group can straddle P in that selected list. Contributions of unmatched owners vanish. Apply (4) and group using (5) to obtain

    Sβ(v) − Sβ(t) = Σ actual crossing activations γ at t  δ(β,group γ).

If a crossing group was born before β's use block, both sides of its individual (5) contribution are zero by time order, even when β's group is ineligible there. Some summand is nonzero. Detection gives a β-first path to that group. By (2) selecting that same γ at q(Q) would force α there, impossible. Since γ is present at r(Q), it labels an edge to Q. Append it. A different activation at q(Q) cannot serve as γ. There is no assumption that the group bit records which lookup was chosen.

**Stronger check using §7.** For an earlier group H, the signed two-cut recurrence gives |A_H(r(Q))−A_H(q(Q))| equal to the number of paths H → Q. Every change of an individual activation gives such a path by detection. Conversely if β reaches Q, the group difference has absolute value one. Some activation changes and hence reaches Q. Two different first labels would give different paths, since each first child has a unique use block and H has at most one activation there. Thus the changing activation is β. In particular (9) plus loss at q(Q) forces Sβ(r(Q))=1. The triple 1,0,0 cannot occur. This uses the recurrence after proving (9) independently. There is no prohibition on different activations at unrelated later cuts.

**Infinite step, §§9-10, ordinary PASS.** Thin each owner and group to absence, a fixed choice, or choices escaping to later blocks. Finitely many groups per birth block convert the supplied owners into unbounded varying groups. From q(P) to late marks selecting varying P, the same enclosure argument gives a reached crossing group recurring with unbounded use blocks if β is eventually absent. Only finitely many groups start before q(P). This gives base inheritance, then (9) gives (10) along paths. A diagonal lower bound of descending ancestries uses first cuts of successively later members and (10). Minimizing over the countable groups gives a fork in the minimal ancestry. On a path from one child, the other reaches a varying group. Two sampled first cuts select different activations of that group. Apply (9) at the first intervening edge losing the first selection. Both children now reach the same vertex, contradicting §7. Neither a finite branch bound on lookups nor equality of whole activation histories is used.

## Remaining arrows

- **Collision to walk, root-cover §§2-3, ordinary PASS under the cited one-step projection and weak head factorization.** In U the only new label positions outside the successor are discarded arguments of K. No reduct exposes a free t as an operator. Thus independent tag work projects away. The common source and joined open focus give matched provisional runs. A bare distinguished name forces conversion of the two inequivalent labels. Inspect before the earliest fixed empty-stack push or at the display, continuing in an uncovered child or under a fresh neutral. A fixed positive-height push would require the fixed bottom frame. The resulting infinite nonfixed walk is excluded above. I read the one-step argument, without independently formalizing residual projection.
- **Covered U to covered power, §§4-5, ordinary PASS.** At a common reduct opposite colors can nest only in tags. At depth p greater than all ages, restoring outer opposite calls and comparing with all cuts of one color preserves Head and Active under contexts by the mixed-call weak head simulation. It does not give general open β equality. Independently cut a covering history at depth k. All surviving calls lie in sites since the open call's proper subterms are normal. Write Fᵏx =β B(D(x)). At the common fixed V, c=D(V) has closed unsolvable rows. For each slot open its full binder list with fresh names in H. In H(M(B(v),B(w))) a local head persists at c,c and a tuple head distinguishes the two partial tests by the closed unsolvable arity lemma. A lambda persists too. A permanent application without a variable head keeps its zero operator on filling, since a new lambda would first require an exposed variable. Hence the open body is active. Substitute D(x),c and use the contextual comparison, obtaining activity at H(F^(p+k)x) in every slot. Reinsert into B for exponent p+2k. With no sites the exterior already omits x. I checked the statement of HiddenDemand.Arity.terminal at source, without building it.
- **Cover to maps, guards-under-binders §§2-5, ordinary PASS conditional on the cited residual calculus.** Keep every binder even if unused. The opaque reading vᵢ y₁…yₐ receives substitutions in its arguments even if an ordinary internal step erases an inner mark. Agreement is required at each outermost site, since equality of enclosing contexts does not cancel. Exterior substitutions preserve site agreement, and internal residuals stay inside their enclosing marks. For L=2n−1 the n shifts give K. Comparing F(K) to K(F) makes the one new inside computation internal to outside sites. This yields F B =β B T and T D =β D F. K gives B D =β Fᴸ. Compose L shifts and compare the disjoint endpoint square with operand B(v) to obtain D B =β Tᴸ. Independent verification of the full residual cube infrastructure is outside this check.
- **Maps to all solutions, PASS.** For any closed x with F x =β x, T(D x) =β D(F x) =β D x and B(D x) =β Fᴸ x =β x. For every closed tuple v with T v =β v, F(B v) =β B(T v) =β B v and D(B v) =β Tᴸ v =β v. Substitution respects β in every coordinate. As a negative control F=λs.s e₂ e₃ e₁ on the three closed selectors eᵢ=λa₁ a₂ a₃.aᵢ has three distinct normal period-three points fixed by F³ and moved by F. This tests the iterate-only inference, with no claim of a cover for that example. The semiconjugacies exclude this mistake. With zero coordinates the unique tuple maps to a fixed B(), and every fixed x equals it. A zero-arity row uses no arguments.
- **Row elimination, root-cover §6, ordinary PASS.** Restore by D at the independently opened local names. Too few arguments leave a lambda, too many a permanent application with a zero operator. A local head persists. A permanent application without a variable head persists as above. Hence every nonactive row leads to an exactly saturated tuple call. L such steps would give a variable head in Tᴸ, impossible in D B. Substitute only that leading call in acyclic order, retaining the entire outer abstraction. Induction on distance to a terminal row gives equivalent fixed equations in both directions. No η, extensional test, or selection of a family of fixed points. Divergent classes agreeing at every finite observation remain distinct whenever β distinguishes them.

## Evidence and limits

The closest review at `reviews/root-cover.md` lines 126-156 reports Ray assumes single-edge inheritance. My independent input proves this implication from more local laws. It does not import Ray or construct the laws from a machine. In `private-test.lean`, R1.Data.detect and R1.Data.inheritLoss use only propext and Quot.sound. Path is inductive with the first activation fixed. Laws assumes bits, external births, monotone block numbering (extend over gaps), last-pop bound, future zero including equality, q ≤ r, sign (6), the finite difference of (7) expanded over activations, selected nesting and (2). inheritLoss additionally takes the actual crossing list, representative bounds, selection and grouped balance displayed above. No reachability, inheritance or fork exclusion is assumed. The scratch check imports Std only, executed from the matching formal tree through the required slot helper. It needs no project theorem imports or builds.

Three falsification cases in one cycle, with no repeated searches. Boundary lookup and changed activation survived. Period-three points disprove the weaker iterate-only inference. Lean run 1 failed on eliminating an indexed variable and unsupported tactic syntax. Run 2 corrected those proof commands and passed with warnings as errors. No mathematical hypothesis was changed. The pinned finite replay passed on 15 walks, 659 visits, 47,503 crossing checks, 150 special cuts and 52 inheritance instances. Additional in-memory assertions tested the actual moving-owner partition, unmatched zero jumps, grouped balance and the enclosing lookup implication on those same 52 instances. Of 51 losses at q(Q), none had nonzero balance. The sole nonzero balance had lookup 9 at cuts 12,17,33 with bits 1,1,0 and enclosing lookup 31 for group (5,8). This coverage caveat matters. The bounded search alone is UNKNOWN beyond these examples. No independent new machine implementation, no claim of end-to-end Lean verification.

**First unmechanized implication upstream of this test.** From raw visit projection, stamp equations and selected transfer geometry, derive the grouped crossing list and balance for q(P) to r(Q), including a lookup still ahead in the birth block. The ordinary argument above supports it. A targeted follow-up for C0 would instantiate `cross` and `balance` using prefix closure and group convexity, without positing a global owner partition. The first unresolved mathematical implication toward Q001 is whether a finite root-active system admitting two inequivalent closed tuples necessarily has infinitely many. None of these tests answers it.

### Inputs and commands

Checked HEAD and origin/main at the pinned base, formal tree `8f4d48b91f4da5365a2565f2001fdf5f5ab30ab7`, clean formal sources. Lean toolchain v4.33.1, Python 3.12.5, deterministic examples, no seed, 500-visit guard. From the project root, with D the private directory below, commands used include

```sh
B=779e9762f19ac47d5ebc4315a6453ad8c396325a
D=swarm/R1
git rev-parse HEAD origin/main HEAD:formal
GIT_OPTIONAL_LOCKS=0 git status --porcelain -- formal
git show "${B}:notes/resolution/nonfixed-walk.md"
git show "${B}:experiments/resolution/walk_cuts.py" | python3.12 -IB -
git show "${B}:experiments/resolution/walk_cuts.py" | python3.12 -IB "$D/check-balance.py"
git show "${B}:experiments/resolution/walk_cuts.py" | python3.12 -IB "$D/trace.py"
python3.12 "$D/../lean-slot.py" < "$D/private-test.lean"
# Helper runs LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true -j1 --stdin in formal/
```

Git blobs at B, in notes/resolution unless otherwise indicated

```
32b82103e53ca7f2155d326ebd43286e7b46ea71 root-cover.md
691730fd46650493b9bbef4c8018615c139df3b2 nonfixed-walk.md
73e9c2e341c88fafcadfc47fbb73439372431213 guards-under-binders.md
0564c46a519d97aa0f8d76bd4d3b06f686cdf8d1 overlapping-guards.md
f1984a06a89949ffd69e911ed8a41005559ef2a4 persistent-cuts.md
a828b25367f9a5b031698934ab7b1c4810a7a7c4 binding-choices.md
08eef1c6bebab7deeb43201de8a10b4dab0ebba8 first-choice.md
6a61f0527687c7d704354698ddd014956ecc5c4f binding-order.md
6f23d25acfd413ed61ad2ae56ec5e611477f9b3f cover-test.md
7b706dbbaf470dd7aa06a07f5f051228f8b56869 reviews/root-cover.md
cfc9e36a379fd5bde70fb30c4f5718e9860ea405 formal/FrontierResearch/HiddenDemand/Arity.lean
504f3db05b475cc8fa9e2bf7a826613916b6afa3 experiments/resolution/walk_cuts.py
```

Private SHA-256

```
15ed69e6d689c9197218683de29b15bb3023bd9f1ee368bf726cda4244ece1aa first-verdict.md
cbedb6447b53803f9fa1181c244a9d5e9f557559e97a4bab3b82f87cdad72e26 first-input.lean (FAIL)
0eb130c26429c59fe7c84d10e346db5e1637af79cfc7157603dbbde82431b433 private-test.lean (PASS)
6015ea0bfa22b9af72ea53ed40a1af5df9010a38f4110baff50b4a0054c54df1 lean-attempt2.log
d24e020294d04ad3c7e993e8086de9709557003da72c634c95a8cf138e6d6922 check-balance.py
18c3f938ddbed5b960241f0297b5c779af2bd32a80b5fa49d7aefec40e623bda trace.py
d00f8229aad7961f2dd1daf6c42829fe634d44f24788c4166a7489c9a500c70e controls.log
```

Released to C0. No retained paths or continuing job. All outputs private and local, absent from main. No repository edits, branch activity, external writes, messages or publication. Repository-wide checks and reproduce.py NOT RUN for this read-only audit.
