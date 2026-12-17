# When checking the stored keys forces infinitely many solutions

17 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7809272475) · [First escape](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7809674680) · [Price](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7809805033) · [Simplification](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7809907521) · [Iteration](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7809988051) · [Review](../reviews/fresh-guards.md)

The [two-list proposal](key-projection.md) has two versions. One places a restriction on the work done inside stored keys when repeating a fixedness proof. The other accepts the negative trials without that restriction and has at most two fixed classes. **The restricted version has countably infinitely many closed fixed classes.** In fact there is a closed injection of the entire closed β-quotient into them. All terms are finite. No normality or solvability assumption is made on the input.

The obstruction also applies to the following much weaker restrictions.

* One may give away all work on selected printed terms, provided their own repeated comparisons have bounded costs at the sites. This permission can be iterated to any finite depth, chosen **separately for each trial**. Use the precise bounds in §§3–4.
* One may even let costs and depth grow along the repetitions at any common linear rate. A finite count requires trials exceeding **every** such rate. Only the root thread needs to obey the combined bound, and only on an infinite subsequence.

The proof uses a new sequence of keys. Each stores its predecessor in a part that can be read back from **any** join. Thus reaching the i-th key from the default costs at least i even with unlimited free work. At a supposed merger we must either beat a minimum price or follow an actual recursive program past every affordable key. The obstruction to extending the result is concrete. The unrestricted program can use the very same recursive programs to violate the bounds. These are ordinary proofs. Whether the unrestricted version has one or two fixed classes, and [TLCA 25](../research/problem.md), remain open.

## 1. Operators and prices

Use the conventions from [Key feedback §§1–2](key-feedback.md#1-the-two-lists-and-the-upper-bound) and [Key projection §§1–3](key-projection.md#1-reductions-to-keep).

    Ω = (λv.v v)(λv.v v),       I = λv.v,       K = λu v.u,
    ⟨l,r⟩ = λs.s l r,          B = G[Ω],       F[x] = ⟨G[x],J_B[x]⟩.

Square brackets indicate literal insertion. These are the installed lists, using their normal generators. Write = for β-conversion and →* for reduction. Each field has under its binder a rooted ordered tree of payloads wrapped in a letter a kept free in the body. Initially there is one payload, the input. A front block inserts a new front print at a node and moves its former payload to a new first child. A back block appends a child with a back print. The old payloads persist exactly once under their wrappers, subject only to internal reduction. The second list J carries a parameter, the thread, initially B. Each stage and terminal generator carries it and passes it to the next calls. Each new J print is a literal pair with the current thread as first field. The programs producing the second fields may be arbitrary as long as they preserve that form and the generator conventions.

In G use the spine numerals Nₖ = λh.h I … I with k+1 separate operands, and successor s(t) = λh.t h I. Use

    V(t) = t I C t K,           C = λu w.w decoder(u) I

with the normal protected decoder for each end and literal release as in [Serial projection §1](serial-projection.md#1-two-prices-and-the-needed-inequality). All backs release Ω. Front k releases Ω, a special pair with first key B, or a trial x. Thus each released term y satisfies G[y] = B by the link with Ω. Indeed the two payloads of a link join in their lists at that level by opposite blocks. The equality lifts by moving the old inputs into the first child at all preceding levels.

### The cost

A parallel round develops any subset of initially present redexes, inside first. Charge it one if at any selected redex the abstraction and operand can both be made β-equal to I by a single closing substitution for free names. Otherwise charge zero. Use the minimum d(M,N) of the cost from M to a common reduct with N, allowing infinity. This is a price on spellings. We use the [projection rules](stored-keys.md#1-the-price-and-a-serial-test). An old free contraction stays free on residuals because any specializing substitution would pull back. Thus projecting a path over reduction cannot increase its cost. In particular one may advance M for free in a bound on d(M,N), and

    d(M,N) ≤ d(M,T) + d(T,N).

Generator blocks and the normalization of the indicated successors are free. For a block the operator has two leading binders until the last step. At that step its body has no weak head form under any closing of the local names, by the stage calculation. A numeral differs from I. In an exterior expansion normalize the index after each update. A G expansion keeps each newly printed slot raw at that numeral.

### Reading joins

Here are the facts about d used below.

1. A priced path from a finished forest can be continued to a finished one, keeping the same upper bound on the cost inside each old payload, and from each original thread to each of its descendant threads and new first fields. Use the [scheduled waves](stored-keys.md#1-the-price-and-a-serial-test), developing all old redexes on a paid round and only the free ones otherwise, then completing the generator blocks. The development of a larger set extends that of the chosen subset. Project the remaining schedule across the extension. Each old closed payload receives at most one round per original round. A thread at the birth of a new slot has only its earlier advances, and then advances internally. The completed path may add arbitrary free steps. We use closed site terms so there is no loss of an exterior substitution when restricting the price.
2. In such a finished endpoint from a field J_y[z], the outermost stage still has a thread reduced from y. The unique old payload is reduced from z. The same old input rule holds in G. Factor the other path to the exact endpoint by the [forest proof](finite-without-return.md#reading-a-finished-forest). At the full head arity only whole front blocks were taken. Those pass the thread unchanged at the head steps. The restricted suffix reduces it in its own operand. At each front the old wrapper goes into the new child, and the tail induction tracks it to an actual slot. The arities with thread are six and four as in [Key feedback §2](key-feedback.md#2-making-the-keys-visible). These readings cost nothing on that unrestricted arm.
3. In particular if d(B,G[v]) ≤ n and v has a pair reduct, the old v meets a front print. The other positions available from B have value Ω or are front prints. If v before exposing its first binder can never end in operand K, this comparison gives a front k with literal release x and

       k+1 + d(x,v) ≤ n.                                                (1)

   Indeed the raw print needs k+1 consecutive I I contractions before passing the guard. There is only one redex at each such stop, and the last operand is K. The remaining spelling reduces to x, so use free advance on that arm. The Ω releases cannot meet v. This proof also applies if one starts from a G expansion of B with some slots changed. The old v must meet a remaining raw print, a changed slot, or Ω. In a remaining raw slot the comparison costs at least d(B,G[v]) even before dropping the guard. Use [exact orientation](serial-projection.md#5-unbounded-distance-bounded-saving) to put that very join into a single link at its address, using only free exterior steps from B and all back decoding on the other side.

## 2. The mandatory cost of one more layer

For each trial x printed at k require a reduction to a pair whose second field is a finished J with outer stage thread c satisfying d(B,c) ≤ k. This is the initial bound alone. We add conditions on repetitions later.

Use arbitrary closed tags u,t and put

    D = λd y z.⟨G[d d y z],J_y[d d y z]⟩,          Q(y,u) = D D y (Ω u).

Before its first abstraction every reduct on the head path ends in Ω u. An application endpoint still has a reduct of Ω u as last argument by [exact head factorization](../research/claims/C019.md). Such an operand cannot be K. The forced first binder is that of the pair

    ⟨G[Q(y,u)],J_y[Q(y,u)]⟩.

Consider any driver v with this last-operand exclusion and a literal first abstraction ⟨G[v],J_y[z]⟩, where z need not be v. Every abstraction reduct descends from this very pair. We have

    d(B,G[v]) ≥ 1 + d(B,y).                                             (2)

Take a finite minimum n on the left. By (1) a special pair output would give d(B,G[v]) ≤ n−1 by first projection, impossible. For a trial x at k, advance x on the priced side to its pair and use §1 on J. This gives d(c,y) ≤ n−k−1. Adding the initial bound proves (2).

The value Q(B,u) is always fixed by F. First suppose G[Q(B,u)] = B for at least one tag and fix such a u. Below we handle the other case too. Use literal terms

    H[y] = G[Q(y,u)],              W₀ = B,             Wᵢ₊₁ = H[Wᵢ].

All Wᵢ equal B by congruence. Repeated use of (2) gives d(B,Wᵢ) ≥ i. In fact d(B,Wᵢ₊₁) ≥ 1+d(B,Wᵢ). The upper bound i d(B,W₁) also holds by applying contexts and the triangle inequality. Only the first step needs any particular witness of conversion.

Fix an integer L ≥ 1. Write Hᴸ[y] for L nested insertions. Use the following second driver, keeping u fixed.

    R = λr y z.⟨G[r r y z],J_y[r r Hᴸ[y] z]⟩,       Zᵢ(t) = R R W_{Li} (Ω t).

Its head opening gives

    Zᵢ(t) →* ⟨G[Zᵢ(t)],J_{W_{Li}}[Zᵢ₊₁(t)]⟩.

Thus Zᵢ(t) is fixed. Use W_{Li} = B and W_{Li} = W_{L(i+1)} in the respective positions. There is no requirement of a forward reduction from W_{Li} to W_{L(i+1)}, or from Zᵢ(t) to F[Zᵢ(t)]. As for Q the last operand excludes an early meeting with K. For a fixed t suppress it and put

    hᵢ = d(B,G[Zᵢ]).

By (2), hᵢ ≥ Li+1. If one is finite all are, since the Zᵢ are convertible. In that case put

    h = minᵢ (hᵢ − Li) ≥ 1.

This minimum is attained on the nonnegative integer lattice. We will contradict it under the repetition conditions.

## 3. Repeating a fixedness comparison

For a closed q take two specified paths, as in [Key projection §1](key-projection.md#1-reductions-to-keep).

    a : q →* T(U),                   b : q →* U.

T(U) is a pair with a finished J having a selected old wrapper with closed payload U. Every other payload is exposed as a pair. Its first field and all thread parameters in the J exterior are the **sites**, closed terms. We call the parameter at the outermost stage the root thread. Define paths on q by

    e₀ = identity,       eⱼ₊₁ = b followed by (eⱼ/a) restricted to U.

Here eⱼ/a is residual projection, performing just the surviving old steps in their copies. The wrapper travels whole. Restrict through it to its actual internal path. At each j supply a continuation of eⱼ/a completing the J exterior, preserving this very endpoint in the selected payload. New auxiliary pairs receive a bare thread as first key, and previous pairs and all selected wrappers survive. One may also advance site terms in the completion. Use these chosen completions in what follows. The bounds below are mathematical hypotheses. A printer claiming them must use sufficient finite tests.

**One step.** Suppose that after eⱼ we can reach a reduct of Zₗ at extra cost ≤ n. Project this path from q over a, first completing the eⱼ/a part as specified. The suffix still costs at most n by residual projection. Complete its J field by the scheduled waves. On the Zₗ side the first pair is forced. Thus

* the root thread c of the specified completion satisfies d(c,W_{Ll}) ≤ n,
* either some site c′ of that completion satisfies d(c′,G[Zₗ₊₁]) ≤ n, or after eⱼ₊₁ we can reach a reduct of Zₗ₊₁ at extra cost ≤ n.

Indeed read the old Zₗ₊₁ in the finished target. At any auxiliary pair we can strip its first field, giving the first alternative. This includes a new print using a prior thread. Otherwise restrict to U and prepend b. The exact prefix is eⱼ₊₁ by construction. No statement about uniqueness of a transported route between unrelated histories is needed.

### Allowing replacements

Use prices Cᵣ on arbitrary closed targets V, starting at C₀(V) = d(B,V). Recursively let Cᵣ₊₁(V) be the minimum of Cᵣ(V) and all costs

    g + d(S,V).                                                         (3)

Here g is a nonnegative integer. Take for S any exterior expansion of B in G. In arbitrary raw print positions, replace the payloads by closed terms q having comparisons as above, with **every** site of their specified completions at **every** j satisfying Cᵣ(c) ≤ g. The old Ω stays unchanged. The same g pays for all replacements at once. These prices may be smaller than directed costs. The only triangle rule needed is

    Cᵣ(V) ≤ Cᵣ(Y) + d(Y,V),

by applying the triangle rule for d at the chosen starting term. We do not assume effective minimization.

**Two bounds.** For every r ≥ 0 we have

    Cᵣ(Wᵢ) + r ≥ i,                Cᵣ(G[Zᵢ]) ≥ h + Li                     (4)

for every i ≥ 0, the second under the finite-minimum assumption. Both hold at zero.

For the first bound at rank r+1 consider Wᵢ₊₁. In (3) let n = d(S,Wᵢ₊₁) be finite. By §1 a raw match costs at least d(B,Wᵢ₊₁). A replacement q must meet Q(Wᵢ,u) within n. Use j = 0 and the thread argument in the one step above, which works for any forced pair with the displayed J thread. This gives Cᵣ(Wᵢ) ≤ g+n. Thus g+n+r ≥ i as required. W₀ is automatic.

For the second bound at rank r+1 suppose g+n < h+Li with n = d(S,G[Zᵢ]). Again a raw match is impossible. From the changed q meeting Zᵢ apply the one step successively with l = i+j. Departure to an auxiliary would give

    h + L(i+j+1) ≤ Cᵣ(G[Zᵢ₊ⱼ₊₁]) ≤ g+n < h+Li.

So we can keep going for all j. The root thread gives

    L(i+j) ≤ Cᵣ(W_{L(i+j)}) + r ≤ g+n+r

for all j, impossible. The unchanged Cᵣ alternative in (3) respects both bounds by induction. This proves (4).

The loss of one per rank at W is sharp. Use the direct comparison for Q(Wᵢ,u) with b empty. All its sites are Wᵢ. From a single front expansion of B replace the new print by this Q. In Wᵢ₊₁ use one back, decoding the new back to Ω. These two fields agree. Thus Cᵣ₊₁(Wᵢ₊₁) ≤ Cᵣ(Wᵢ). In particular Cᵢ(Wᵢ) = 0 and

    minᵣ (r + Cᵣ(Wᵢ)) = i.

## 4. The count and the cost on every representative

**Theorem.** In addition to the initial bound of §2, suppose there is a common nonnegative integer b₀ with the following property. Each ordinary trial x at its print address k has a comparison of §3 such that in the specified completion at repetition j,

1. each site c has Cᵣ(c) ≤ k+b₀j for some finite r, which may depend on c and j,
2. for infinitely many j the root thread c has r+Cᵣ(c) ≤ k+b₀j for some finite r.

Then the fixed count is countably infinite. The alternatives of a special pair with first key B and of Ω remain as in §1.

**Proof.** Take L = b₀+1. In §2 with the chosen u and any tag t suppose the minimum h exists. Take i attaining it. By (1) and the special-pair exclusion in (2), a trial x gives a comparison to Zᵢ at cost n with

    k+1+n ≤ h+Li.

Apply the one step at all j. By condition 1, departure to an auxiliary would give at its rank r

    h+L(i+j+1) ≤ Cᵣ(G[Zᵢ₊ⱼ₊₁]) ≤ k+b₀j+n ≤ h+Li−1+b₀j.

This is impossible. Thus condition 2 and (4) give at arbitrarily large j

    L(i+j) ≤ r+Cᵣ(W_{L(i+j)}) ≤ k+b₀j+n,

also impossible. The same proof works if the bound on the right of condition 2 is any function with limit inferior after division by j strictly below L. The bound in condition 1 must still hold whenever a departure is possible.

Consequently G[Z₀(t)] differs from B for **every** t. In the remaining case of §2, where no u was available, G[Q(B,t)] differs from B for every t instead. In either case we have a single closed program Y(t) with the following properties. It is fixed. Its first binder exposes a literal pair with first field G[Y(t)]. Its last pending operand is Ω t. And Y(t) cannot equal any G print or Ω, since then G[Y(t)] would equal B.

For t and v inequivalent suppose Y(t) and Y(v) join. Take an endpoint of least size. At an application the pending operands join, impossible by cancellation of the rigid Ω head. At a binder strip the pair and compare the first fields. By [old wrapper persistence at the exact endpoint](growing-inputs.md#2-size-and-cancellation), the old Y(t) and Y(v) give a strictly smaller join. To recall the argument, the whole old a Y(t) persists with internal work, also in a partly applied generator. This follows by the successive head stops, with that argument passed once, even under the pending last binder. Complete both readings to a common finished field. An old input cannot meet a print. Thus the finished old wrappers must be the same. Under the same continuation their free heads have the same source occurrence in the original endpoint, so the operands already agree there. Alternatively use the induction on the exact target in [Ordered links §2](ordered-links.md#2-actual-joins-including-unfinished-reductions), which finds the matched payload comparison inside the target. Both arguments contradict minimality. This proves the closed injection. The upper bound is countability of syntax.

### A lower bound on every presentation

For the Z case fix any closed q = Z₀ and **any** comparison of §3 whose completed sites are β-equal to B. Let n = d(q,Z₀). No departure in the one step is possible even without any uniform prices. Such a departure would give G[Zⱼ₊₁] = B. Thus at every j its root thread cⱼ satisfies

    d(cⱼ,W_{Lj}) ≤ n,             r+Cᵣ(cⱼ) ≥ Lj−n    for all r.

Changing the fixed representative or the proof can change n. It cannot remove the slope. The proof allows any L > b₀, so when u is available there are unprinted classes with arbitrarily large required slopes.

### Which restricted programs this excludes

The [graph and open tests](key-projection.md#4-uniform-bound-on-the-projected-return) give C₀(c) ≤ k at every site for every j, after the stated padding. Thus b₀ = 0 works. This conclusion also covers any smaller set of ordinary trials with those same properties in its own installed program. The argument allows arbitrary changes of the actual code implementing the verified tests. It requires the literal release, links and exposure bounds for that program. In particular the count here is for all closed solutions of the restricted version with spine numerals.

A fixed common price bound b₀ for each right path b works if **all** initial sites of that comparison satisfy d(B,c) ≤ k. In that case eⱼ costs at most jb₀ by projection and restriction to a closed old input. For the restriction one tracks steps from within the surrounding wrapper. Its bound names stay free inside the field and no exterior substitution enters the closed U. The projected paths across a cost no more. Complete by the scheduled waves, obtaining condition 1 at rank zero and the same bound for condition 2. A uniform **finite** bound on the repetition costs for each trial separately, covered by k, likewise suffices. Another instance is a single finite r chosen anew at each trial with every site at Cᵣ ≤ k for all j. Use the limit inferior version of condition 2.

These conclusions require no assertion that a noncomputable cost can be used as a test by the decoder. The theorem applies whenever the actual trials have the stated witnesses, whether or not the witnesses are part of their codes.

## 5. The original obstruction inside an index

The first question was whether repeated projection can prepay a long fresh guard at an unbounded sequence of addresses. The following two tests on that idea were useful. They can certify bounded costs, so by §4 even a printer covering every trial that passes them would need an additional mechanism for coverage of the full fixed set.

### A changing open base

Let N be open with two substitutions giving different spine numerals up to β. For a fresh h the weak head of N h must be one of its parameters with some operands. Divergence or a binder would persist at both substitutions. A head h would have a fixed arity. Substituting I for h therefore still leaves a neutral head. Thus all j additional I operands in

    sʲ(N) I →* N I I … I

survive open reduction after peeling the successors. This also holds when work under binders precedes peeling, by joining that work with the open weak head at which those operands are present.

Write B(N) for installation at this base at both initial indices. For a substitution ρ giving N₀ and **any** open B(N) →* w,

    d(B,wρ) ≤ 1.                                                        (5)

Complete to an open forest by cofinal waves, allowing the two copies of an index to reduce independently. In a new print, expose the neutral head above, keeping the visible extra arguments and the final C, decoder index and K. Any further open work reduces only the arguments at this head. At specialization the portion from N I can still reduce to I, and the separate decoder index normalizes to the proper numeral. Use the same exterior expansion from B. In the concrete raw V(Nⱼ) perform the free numeral step and one I I contraction. This leaves precisely the j extra operands followed by C, Nⱼ and K. All these charges can be simultaneous. Normalize all remaining generator indices on the specialized side as well. This proves (5). At base Nₘ the analogous bound is m+1. The one-step possibility in the argument is real for N(y) = λh.y (h I), using y = I or λx.x I. We do not assert a matching lower bound on d for that example.

In particular the bound applies if an open update P of the parameters satisfies N(P(z)) = sᵈ(N(z)) with d positive, and some filling gives N₀. Compose the filling with P for the second assignment. The same reasoning applies around a finite cycle of updates. This extends the [literal open-base observation](key-projection.md#3-replaying-a-comparison-at-a-free-base). It requires an actual open reduction. A mutable stream separately supplied to the print as in [Repeated splits](repeated-splits.md) would invalidate the argument.

### Requiring both origins at once

Number both the applications and binders of x, retaining those numbers on copies. At each surviving position of U read its two numbers α(p),β(p) via a and b respectively. Draw the edge α(p) → β(p) in the graph for its kind. For a site c of the a result take the origin sets of all its applications and binders there. For each step on b, start at the pair of origins of its redex application and abstraction. Ignore certified free steps. In the product graph advance both coordinates by **one edge each**. A visit counts if both coordinates are in the corresponding sets of this same site.

If no reachable directed cycle can reach a visit, the number of possible pairs of step and generation is finite. A walk reaching a visit has length less than the number of product vertices. A charge inside any copy of the site during eⱼ/a must come from one of those pairs. Indeed in a surviving redex both old nodes are retained. Its application may receive prefixes, but substitution does not change which application it is. A step projected over a into U keeps both readings. Prepending b changes each original number as indicated, by first numbering U afresh exactly as in the [binder argument](key-projection.md#2-which-origins-can-reach-a-site). On reaching a closed site, any surviving projected step internal to it uses two origins there. During completion through the scheduled waves the original sites travel as units. Develop only free steps in a site except in counted groups, as in [Key projection §4](key-projection.md#4-uniform-bound-on-the-projected-return). Thus one may add this finite count to its initial cost from B, using the maximum over sites for padding. This tests the whole calculation, even after a print is released.

For a strict comparison of the tests use triples ⟨p,q,r⟩ = λh.h p q r with projections π₁,π₂. Let

    v = (λu w.⟨u,w,w (u I)⟩) N₀ N₀,
    Y = λy r.⟨G[y y r],J_{B(r π₁)}[y y ⟨r π₂,r π₁,I⟩]⟩,
    x = Y Y v.

For a open x and use the projections, normalizing only the retained numerals in the indicated positions. The thread is B and the old J child is U = Y Y ⟨N₀,N₀,I⟩. For b normalize the register to the same triple, doing u I first. Hence x is fixed, using v = ⟨N₀,N₀,I⟩ and the displayed opening. On b only two steps need charging, the inner and outer I I. At the inner one the binder comes from the body of the register program, which has no surviving origin in U on a or at a site. At the outer one the binder comes from the first numeral and the application from the second. Each numeral position swaps registers on every transition through U. Only the first numeral supplied the site. Each coordinate of this last paid step can visit the site at arbitrarily large generations. Their parities are opposite. No pair can visit. Nor can either of the original numeral arguments be replaced by a fresh variable in a replay of b, as both are used as operators. This is a test on the specified presentation. It does not preclude a simpler one in the same class.

## 6. The unrestricted printer can pay at every level

In the unrestricted version keep the initial exposure and padding rules, the residual comparisons and all negative searches of [Key projection §4](key-projection.md#4-uniform-bound-on-the-projected-return), dropping the graph and lift restrictions as there. In that very program **all** Q(B,u) can be printed against Ω. Use the literal opening, old child Q(B,u) and empty b. The J field has no auxiliary payloads and bare B. The early descents can keep the same child. At any pending application stop the last operand has no binder reduct, precluding the exact protected redex Q E of [Key feedback §2](key-feedback.md#2-making-the-keys-visible), where E is closed normal and the letter Q there has a different meaning. After a pair appears there is no return to an application at the root. Thus all the finite root tests are negative. The index scheme permits arbitrarily large padding for those fixed data.

Fix u and L. In fact all Z₀(t) can pass the unrestricted negative trials too. To spell out how their comparisons can pay, let Y(y) be R R y (Ω t). Take any finite join

    δ : B →* r₁,                 γ : Hᴸ[B] →* r₁.

Use b given by δ in Y(B). For a open the first pair and use γ on the register of the selected Y(Hᴸ[B]) in J. These paths have exactly the common old input Y(r₁). Take the root threads unaltered in the completions. Then eⱼ is a path πⱼ inside the register of Y(B), with endpoint rⱼ, starting at r₀ = B. More precisely

    π₀ = identity,              πⱼ₊₁ = δ followed by Hᴸ[πⱼ]/γ.

Opening Y copies the register path into all its uses, and in the selected child applies it inside Hᴸ. The residual over γ gives exactly this formula. The other side of the square gives Hᴸ[rⱼ] →* rⱼ₊₁. By induction W_{Lj} →* rⱼ, and the J stage thread after eⱼ/a is rⱼ. By (4) it satisfies

    r + Cᵣ(rⱼ) ≥ Lj          for every finite r.

Thus the actual projected comparisons can supply unbounded work at any prescribed linear rate. This does not need ever larger indices for an initial release. The first equality H[B] = B already follows from **one** link for Q(B,u). Iterate that equality in contexts to obtain the initial join by confluence.

These comparisons also give the required negative tests. Along the supplied splits one can open Y at the current register, with the same final operand Ω t, and perform only register reductions in the selected child. In the notation of [Stored keys §2](stored-keys.md#2-the-same-child-at-each-comparison) the spelling sᵢ is Y(rᵢ₊₁). Its next split uses γ/Hᴸ[πᵢ₊₁] in the selected child. The early choice sees the wrapper with that child before further register work. Its completion to the required spelling is the indicated residual suffix. No auxiliary payloads have to be introduced. Every early child is of the form Y(y) with y = B, so is fixed and cannot reduce to the protected redex by the same last-operand test. The finite root searches therefore terminate negatively. All comparisons, exposures, computations and the finitely many required squares can be supplied before padding. Consequently these classes are sent to the default in that version. No proof of prior separation was used.

### Where the argument stops

The [first proposed escape](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7809674680) used an already decoded print holding a growing datum from [Serial projection §5](serial-projection.md#5-unbounded-distance-bounded-saving). The size argument there charges ordinary rounds. The [attempt to use only paid rounds](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7809805033) would have required aligning whole routes of two joins. The W sequence replaces both steps. It handles the initial comparison at one thread without a limit on free computation. Its exact cost in (4) also shows why allowing arbitrarily many finite levels per trial does not suffice.

The distance **to** a stored key and the saving from **using** it in a comparison to the protected point are different quantities. Our proof excludes the stated bounds on the former as a route to a finite example. It does not force a saving on the latter. Even the open question of advancing a single fresh guard at arbitrarily high addresses would miss the repeated use of one link in §6. The next test is whether such iterated substitutions at a single address can force a departure when the target is the particular protected point, or can be allowed for free without enabling a merger. The latter would still need to cover arbitrary fixed inputs. The full spectrum remains open.
