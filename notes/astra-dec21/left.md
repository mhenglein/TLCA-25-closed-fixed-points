# One missing marker to the left of the input gives a closed injection

22 December 2026. Ordinary proof in pure finite λβ with the same F throughout. The [leaf criterion](criterion.md) has its own Lean evidence. [Cofinal omission](covered.md) weakens the sufficient closed test below.

## Statement

Let F be closed and suppose the weak head evaluation of F z on a fresh variable diverges. In particular every F value on any argument is a zero, with no abstraction reduct. A rigid marker A is a finite closed term for which every one-step reduct is itself up to alpha. Any closed beta-normal term works, as do Omega and Omega applied to a closed normal numeral.

Suppose some open reduct m of F z has the following property.

    In every reduct q of m retaining z, there is no literal subtree A
    strictly to the left of the first free z.                                (L)

Order disjoint subtrees in left-to-right syntax order, visiting the operator before the argument and descending under lambdas. The marker is closed, so its root cannot contain a free z of q.

Then either F z reduces to a closed term (giving a unique fixed class) or there is a **single closed beta-injection of all closed classes into genuine fixed classes of F**.

In particular it suffices to have one closed input v for which some reduct N of F v avoids A as a literal subterm in every further reduct. The input v may have an abstraction reduct. If F merely has a closed zero in its range, F z cannot reach an abstraction. The other possible head, z with finitely many operands, already gives infinitude by [C002](../../research/claims/C002.md), or by fixing every K-fixed class as in the [original Ω check](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7931322940).

## From a closed hit

Use Mask.pullRed on F z against F v to get m with Mask z m N. For any reduct q of m, Mask pushes forward to a Mask z q N' with N reducing to N' (Recurrence.push). Any occurrence of A in q to the left of the first z survives *at that very position* in N'. Indeed if it were hidden inside a masked spine, the leading z of that spine would occur earlier still. It cannot itself contain a hidden spine, being closed at that position. All exterior constructors in its path and all its own constructors are therefore unchanged. This proves (L). A beta-equal presentation of the target works by first joining onto the avoiding cone. Only one such cone is needed.

## The driver

Assume no reduct of F z loses z. Choose all binders freshly, including each binder inside m. Write simultaneous capture-avoiding replacement of the free z as m[...]. Put

    D_t = λu p d. m[d A t d],                 X(t) = D_t A t D_t.

Here u,p are unused. The occurrence of d inside the brackets is deliberately bound by the displayed lambda d. All other binders avoid d. Each t is closed, with no normalization or zero assumption. Abstracting t in this finite expression gives a closed program. Three head steps give literally

    X(t) ->* m[D_t A t D_t] = m[X(t)] =beta F(X(t)).

Hence X(t) is a zero by confluence, since F has divergent weak head on every input. It is important that A occurs before t in **every recursive call under d**. An external last tag alone would not ensure this order.

## All finite reducts, including reductions under partially supplied binders

For every reduct q of m, form a half with body q[d A t_j d] where t_j is independently any reduct of t at each free z position. Use fresh d distinct from all local binders. Attach any one of the three prefixes λu p d, λp d, λd. Denote the resulting half by D3,D2,D1 respectively. At each use in a formula choose q and all its fillings independently.

A call term is any of the following three forms, with t' any reduct of t.

    D3 A t' D3,                    D2 t' D3,                  D1 D3.

Build a finite tree of terms with these calls as terminals. A node has the form q with every free z occurrence filled separately by a child. Since q needs z and has divergent weak head, these positions exist and are proper. All terminals are beta-equal to X(t) and by induction so are all nodes. In both assertions one may restore every tag and template by conversion before reading the three head steps or the fixed equation. In particular every child is a closed zero.

This grammar is closed under **each** beta step.

* In a half, give each d A t_j d its own mark. None supplies a binder, and no exterior step can substitute for the local d before that binder fires. Internal steps only change t_j, up to stuttering of A. Exterior steps project to q with z free and can copy or erase whole marked occurrences. The independent reductions of t_j are expressly allowed. This accounts also for the half on the right of a pending call.
* The first two head contractions remove the unused parameters. When the third fires, the right D3 is substituted for d. The result is a node q with D3 A t_j D3 terminals, exactly the first call format. The final d in every call is essential for this.
* At a node an exterior contraction projects to one of q and substitutes closed child terms without capture. No contraction uses a child as a binder, by zerohood. A step internal to a child is dealt with by induction on the finite grammar tree.

Thus every reduct of X(t) is covered, including a common reduct with any other tag. No assertion that arbitrary beta-equivalent spellings are in the grammar is needed.

## Read the first marker

In a half, the first free z of q has been replaced by d A t_j d. The first occurrence of A is precisely that displayed A. A competing occurrence strictly before the substituted position contradicts (L). No proper ancestor containing this A can itself be literally A, by size. Inside the inserted spine the only earlier leaf is the bound variable d. An arbitrary t_j can contain any number of A's, all later. The same analysis applies to an enclosing half binder. Thus in each call term its first A is in the left half, before all exterior arguments.

At a node the first child contains an A by induction. An earlier exterior A is again excluded by (L), and a proper ancestor of the child cannot be A since it contains an A already. This shows inductively that the first A of **every reduct** lies at the displayed position in a neutral spine

    ((d A) t_j) d

under a binder for d. In that actual syntax go from the A up two application nodes and read the right operand t_j, a closed reduct of the original t. This rule depends only on the common term, without needing its grammar derivation. At a join of X(t) and X(s) it gives the same closed term, so t=beta s. Congruence gives the converse.

## Consequences and limits

* If F hits a zero with a beta-equivalent lambda-I presentation (every binder used), use A=K=λa b.a. Every reduct of that presentation is lambda-I and has no such subterm. If F z is known divergent, it suffices that the output have a lambda-I presentation at one input v, which may itself be an abstraction. Every output is a zero under this hypothesis. Compare C017 and notes/one-power.md §1 at 9080c109. The latter uses a lambda-I value at a power on Omega. The conclusion here concerns the original operator from the one range hit.
* Every target with finitely many reducts has a permanently absent normal marker by a syntax size bound. Thus even a *failing* mask test at a zero of this kind gives unique or infinite on any hit, with no assumption that the hitting operator is lambda-I. This includes the k-argument rotations with the last input as head and arbitrary slot routing, even the nonforcing examples.
* At finite nonuniqueness with a zero in the range, every open reduct of F z retains z and, for every rigid A, has a further reduct with A strictly to the left of **all** free z occurrences. For any finite family of closed rigid terms use A=λs.s A_1 ... A_n. It too is rigid, so one further reduct contains the whole family disjointly there. Projection gives copies in the cone of every closed range value. These are simultaneous occurrences on demand. A claim of eventual persistence under *every* further reduction would be stronger and has not been used.
* The bare criterion (L) can fail for a template printing universal data before the input. This proof does not cover that case. No general fixed-count conclusion is claimed. It uses no lift of pointwise equality to open equality.

## Visible version using route-c-visible.md

There is a useful variant using the [visibility convention](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/035ddde76467804d0f2853a3f99fce4d6f773ea5/notes/route-c-visible.md). At each literal Omega w ignore w, even under lambdas. In Omega w u the extra u is not ignored by that occurrence. Visibility is tested on the root of each subtree.

Keep the divergent head assumption. Suppose (i) every reduct q of m has a visible free z and (ii) in every such q there is no visible rigid marker A strictly to the left of the first **visible** z. Then the injection above still works. In particular (i) holds if any two closed outputs of F differ in the auxiliary comparison of route-c-visible, since one reduct with all z ignored would give agreeing closed instantiations outside ignored operands. This comparison is used only for the hypothesis.

For a detailed size safeguard replace A by B=λs.s A C, where C is closed normal and long enough that B is larger than literal Omega. B is rigid. Its displayed A is visible inside it, so (ii) holds for B as well. Use B throughout the driver. When a q is filled by children, or by the spines d B t_j d in the half, each filling is larger than Omega. It cannot itself be Omega or fit in any subterm of a newly formed literal Omega crossing its boundary. Thus an ignored operand of the exterior that covers a filling already covered the original site, and visibility descends unchanged inside a filling at any visible site. The same size check excludes accidental Omega across the half prefixes or the applications between terminals. The B at d B is not an ignored operand. A visible first z therefore gives a visible marker in a half, and a visible first child gives one in a node. Use the proof above with the **first visible** B throughout. Structural visibility at a shared endpoint is independent of which history is used, so its neighbouring tag is read unambiguously.

For (ii) a sufficient closed test is that some reduct N of F v at any input v has no visible A in any further reduct. Project as above. If a visible B in q precedes every visible z, a mask cannot cover it because the leading z of such a mask would be visible and earlier, or the whole mask including B would be ignored. Its closed syntax cannot itself include hidden heads. If projecting q to N' newly hides this B behind a literal Omega w, the newly made Omega on the operator side must contain a change. The corresponding position in q has a masked z-spine strictly earlier than B. This z is visible because a pre-existing ignored region cannot cover the whole application or its right operand without also ignoring B, and an ignored region internal to the changed operator would preserve its enclosing literal Omega and its application. No such application can fit as a subterm of literal Omega. More directly, take the earliest changed position in that operator in q. If it is ignored internally, its unchanged enclosing Omega application cannot be part of the resulting Omega. Hence a change there entails a visible z before B, a contradiction. So N' would have a visible B and hence a visible A.

At finite nonuniqueness, when the closed output comparison is nontrivial, **every** reduct of **every** F v therefore has a further reduct with any prescribed finite list of disjoint visible closed rigid terms. Indeed choose B to carry the entire list as separate arguments of its variable head. The premise about the outputs holds for any two distinct fixed points which are distinct also in the visible comparison. The [two-colour proof](covered.md#visible-refinement) strengthens this to permanent display in some further cone. The Route C result has a stronger eventual-persistence conclusion for its own tests on D2. This version permits an arbitrary range input, as well as a raw open test to the left of every visible input occurrence.

## All saturated routing words, including infinite reduct graphs

The test (L) applies with the specific marker I to **every** homogeneous or mixed k-argument routing target in [examples.md](examples.md), whether or not its orbit covers the slots. Here is why the possible internal reductions for f(0)<k are harmless for this further claim.

For a fixed k>=1, use open syntax with two grammatical classes. A token is a variable or k lambdas followed by a state. A state is either a variable with k token operands, or a block of j lambdas followed by a state, applied to j token operands, 1<=j<=k. Parenthesizing, the second alternative is

    (λx_1 ... x_j. S) T_1 ... T_j.

Simultaneous substitution of tokens for free variables preserves both classes. In particular the variable operator in the first alternative can become a k-lambda token, which is exactly the second alternative with j=k. For closure under contraction, supplying the first operand in the second alternative leaves j-1 lambdas with their remaining tokens, or the substituted state when j=1. All internal contractions are covered by induction, including those under binders. Every saturated routing target is a state. No state or token contains literal I, since the body of every lambda is either another lambda or a state, and a state is an application. Thus all their reducts avoid I.

All these targets are zeros, by the endless head blocks or the cofinality proof in [examples.md](examples.md). So on a hit F v=M_f, the hitting F has one or infinitely many genuine fixed classes, even when the head-exposure test fails. When F z diverges at weak head and no reduct loses z, the construction gives a closed injection with A=I. This conclusion requires neither a zero v nor a lambda-I hitting F. It covers the passive counterexample P P P with P=λa b.b b b in particular.
