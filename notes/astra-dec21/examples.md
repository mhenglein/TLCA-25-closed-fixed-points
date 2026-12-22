# Rotation audit, exact recognition and two failed simplifications

22 December 2026. For the pass test, Forcing and SF, see [the leaf criterion](criterion.md).

## Finite-reduct recognition

On the promise that M has a finite graph of beta reducts up to alpha, breadth-first enumerate that graph to closure under *all* contractions, including under binders. There is a unique sink strongly connected component by confluence. Any representative R there is recurrent and is reached from every reduct. Test just the variable leaves of R. For each one form R_p by replacing that occurrence by the free x. Its graph is finite too. Every step on the masked side can be replayed on the original side with bare x replaced by the appropriate current local subterms. The correspondence starts with one bare position and can copy or erase positions. No step on the masked side crosses a variable as a binder. Substitution under local binders still maps each surviving bare variable to an entire actual subtree. Thus every reduct has size bounded by the largest graph vertex of M, since a variable has size one. There are finitely many terms of this size modulo alpha over one free name. Equivalently, enumerate the pairs of ordinary vertices and their disjoint sets of bare replacements.

A leaf passes iff its graph contains a root x-spine or an x-free vertex. So this procedure decides the open and pointwise universal properties on the promise. Without a termination guarantee, a cutoff is UNKNOWN. A weaker useful promise is that M is beta-equivalent to a term with a finite graph. Dovetail the graph closures on every enumerated reduct. Some common reduct with that term has a finite graph, and SF is invariant under beta by the open characterization.

## Testing only closed positions is unsound

Set B=λb.b b b, P=λa.B and M=P P P. Its full reduct graph consists of M and B P, alternating. Proper closed subterms occur only at the P's, their B bodies, the prefix P P and the B operator of B P. Masking any of these positions singly either reaches a root x-spine or erases. In M the middle P or its body is erased. For the last P itself one obtains B x. For the last B body one obtains B (λa.x), likewise exposing x. Changing the first P, the first B body, the prefix or the whole term exposes x immediately or on the first contraction. At B P the same last-argument calculation applies. Thus even the corresponding joint closed-position tests pass by the partition lemma.

In the last P change just the **open variable** at the first operand in b b b. Write Q=λa b.b x b. Then

    P P Q -> B Q -> Q Q Q -> (λb.b x b) Q -> Q x Q -> (λb.b x b) Q -> ...

Each stop has only one redex, never a free root and never x-free. This is a bad single leaf in a recurrent target. A concrete operator is

    F=λx.P P (λa b.b (x b) b).

F I=M. F(K I) reduces into the different cycle obtained with Q'=λa b.b I b, whose stops (λb.b I b) Q' and Q' I Q' cannot be M or B P. The closed outputs differ by confluence. This also illustrates why x b is legitimate under a binder.

## Testing only the first spelling is unsound

For the same P use

    N=(λv.v I I (v v v)) P.

N reduces to M by P I I ->* I. Yet Forcing(N) holds. Check its leaves only. The first v reaches the root, the first I is erased by P, and a changed leaf of the second I exposes x since B (λw.x) does. In v v v the first and last v are head-tested and the middle v is erased. If one of the three b leaves of P is changed, the first two arguments I I in the initial test give x I I, I x I or I I x respectively before the remaining argument. Thus x is exposed in each case even if a different duplicated copy would not expose it. The counterexample pinpoints the need for the all-reduct or cofinal qualifier.

## Saturated routing words

For k>=1 and any f:{0,...,k}->{1,...,k}, use

    P_f = λx1 ... xk. x_f(0) x_f(1) ... x_f(k)
    M_f = P_f applied to k further copies of P_f.

Then SF(M_f) holds **iff the forward orbit of 0 under f visits every position 0,...,k**. This is a test of k+1 slots. There are k! k passing words out of k^(k+1), since the first k visits after 0 must be a permutation and the final outgoing edge can point to any of the k argument slots.

### Why checking the saturated term suffices

At a saturated state with a normal operator P and k normal operands, its only redex is the first head redex. The deterministic weak head computation supplies k arguments, giving a new saturated state of normal tokens. For the homogeneous word it returns to M_f. If f(0)<k, interim unsupplied binder bodies can contain further redexes. Do **not** assume the orbit consists only of those k weak head stops under arbitrary reduction.

The complete blocks are cofinal. More generally, suppose a family of terms consists of states each having only its first weak head redex, with a finite deterministic weak head path through that step to another state, or an already normal state. From a state, every reduct by n parallel rounds can continue to a state along the indicated deterministic orbit. Induct on n simultaneously for all states. A first idle round is immediate. Otherwise its only possible contraction is that first head redex. Commute the remaining n-1 rounds through the rest of the finite weak head prefix to the next state. From the given endpoint this reaches a reduct of that next state in at most n-1 rounds measured **from the next state**. Now use induction. For the commutation a head redex in one parallel round either contracts or remains the next head contraction. No redex strictly above it contracts in that round. Parallel substitution gives one parallel round from its contractum, and induction gives the prefix and then the strip of rounds. This is also the prefix projection argument of notes/recursive-receivers.md §8 at 9080c109. The endpoint with head x in a masked state may be taken as final, since its remaining tokens are normal.

In particular M_f is recurrent, independent of the position of its head. For a finite vector of possibly different such words the eventual cycle of saturated states consists of recurrent representatives. Its preperiod states reach the cycle.

### Proof of the test

Apply the leaf theorem at the recurrent representative. A leaf change is in one token, replacing x_f(j) by x. Write Q for this changed token. All reachable saturated entries are P_f, Q or bare x. If x is the operator the test succeeds. Otherwise one block with operator P_f makes the new entry at slot a the old entry at slot f(a). With operator Q it does the same except that slot j receives x. There is no inspection of an argument before moving it.

If every slot is visited, let i be the initial slot of Q. After at most k updates Q reaches the head, by following 0,f(0),...,f^k(0) backwards through the copying rule. At its next update it emits x at slot j. That x reaches the head in at most k more updates, or another emission reaches it earlier. Overwriting an x produces another x. Thus the bound is 2k+1 blocks.

If a slot j is omitted, choose i on the eventual cycle of 0 and install Q at i with its changed leaf j. On the forward orbit of 0 the copying rule is unaltered and those entries remain P_f or Q. Some cycle slot always carries Q. Every saturated state therefore still contains x, and none has head x. By cofinality above, no intervening reduction can erase x or expose a root x-spine, since these properties persist. This proves necessity.

### Rotation family and sharp cost

For P_k=λx1 ... xk.xk xk x1 ... x_(k-1), f has sequence

    0 -> k -> k-1 -> ... -> 1 -> k.

All k+1 slots are visited. Here f(0)=k, so even the intermediate partially supplied bodies are normal. The full reduct graph has exactly k states, with the head operator waiting under k,k-1,...,1 arguments respectively. Each last operand is literally P_k, so distinct k give disjoint graphs. These are root-active closed zeros.

For the literal masks one can bypass the leaf theorem to obtain the same upper bound. If a prefix of the outer spine is masked, x is already at the root. Otherwise each token is a masked P_k. A token at the head may have a masked binder suffix or body prefix, giving x within at most k contractions. Otherwise its head is the original xk, and its marked operand leaves emit x-spines. An x-spine stays headed by x under all substitutions for local names. Follow the first nontrivial initial token along the rotation. It is encountered within k updates unless already overwritten by an x-spine, which can only give earlier success on that path. The next update emits an x-spine or exposes one, and k more updates suffice. Thus every nonempty mask reaches the root in at most k(2k+1) individual weak head contractions. The bound is attained by modifying just the first operand leaf inside the first argument token. It takes k blocks to bring that token to the head, one to emit x at slot 1 and k more to bring that x to slot 0. For k=1 this is delta (λb.b x) -> (λb.b x)(λb.b x) -> (λb.b x) x -> x x. Thus the count in single head contractions is quadratic. The first visit is not in general the final exposure.

### Finite extensions

A saturated vector of different k-argument words has an effective finite transition. Cycle the vector, then run each leaf test on one cyclic representative, adding the changed token Q and the symbol x to the alphabet. At a block boundary a root x passes. Absence of x and Q passes by erasure. Otherwise a repeated state refutes the leaf test by the same cofinality proof. This also handles terms with infinite full reduct graphs, for instance P=λa b.a a a in P P P gives (λb.P P P) P and allows unbounded nesting by reducing in that body. These are ordinary proofs. See the [finite tests](mask-checks.md) for cross-checks.
