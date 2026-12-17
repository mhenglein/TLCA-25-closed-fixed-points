# Giving each fixedness proof its own recursive level

17 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7824034584) · [Repeated projections](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7824164816) · [Returns](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7824252508) · [Review and checks](../reviews/level-proof.md)

Can one activated level per proof keep P distinct from the default in [the exceptional family](nested-lists.md#6-what-the-narrower-schedule-still-requires)? We analyze both directions using the same recursive syntax, with two different programs for approving proofs.

* The full test uses the **entire** written proof. It has one fixed class away from K. Even at K it forces approved inputs with arbitrarily high costs of comparing them with iterates, **allowing any new parameter at every step**. This persists throughout large finite neighbourhoods of spellings in the default class. If P merges, a minimizing trial satisfies a further such test measured from P itself.
* The restricted test keeps P distinct from the default. It also admits **countably infinitely many** closed fixed classes at every parameter. This includes K. In this program there is just one class admitting the cheap comparisons used for approval.
* A constant size fixedness proof can project through arbitrarily deep recursive levels. Placing the trial beyond the size of its proof does not prevent these openings. The example does not force a match with the printed alternative.

A distinction in the **full** program would give every positive finite count by [Nested lists §1](nested-lists.md#1-from-the-proposed-count-to-the-first-obstruction). We have no such distinction. [TLCA 25](../research/problem.md) remains open. These are ordinary proofs in pure β on all closed terms including those with no normal form.

## 1. The two programs

Use literal terms up to renaming. Write = for β-conversion and →* for forward reduction. Let j(x,y) be the least **sum** of parallel lengths to one common reduct, with infinity if there is none. Use [parallel rectangles](join-cost.md#1-what-changes-when-we-apply-f), so j obeys the triangle inequality. For example, advancing x by k rounds keeps the bound on the arm from x and adds at most k to the other one. Write I = λv.v and Ω = (λv.v v)(λv.v v). Use Church pairs nested to the right.

Let K be a closed term with an abstraction reduct testing arbitrary c.e. saturated predicates by equality, as in [Nested lists §2](nested-lists.md#2-changing-parameters-simultaneously). Use a separate list L with the literal normal generators, guards and sparse dispatch of [Fixed endpoint §§2–3](fixed-endpoint.md#3-charging-a-match-between-different-colours). L(x) denotes the inlined binder with payload x in its old wrapper. Write t₀ = λh.h I and tᵢ₊₁ = S(tᵢ) for S(t) = λh.t h I. These terms normalize to different numerals. Use

    J(t,c,v) = L(⟨t,c,v⟩)
    D = λr i p z.J(i,p,r r S(i) p z)
    R(t,c,x) = D D t c x       Rᵢ(c,x) = R(tᵢ,c,x)
    A_c(x) = J(t₀,c,R₁(c,x))       P = J(t₀,K,Ω)
    b(c) = V_c V_c                 V_c = λv.A_c(v v).

The operator in row c is λx.A_c(x). R(t,c,x) has four weak head steps to its first binder J(t,c,R(S(t),c,x)). The parameter and the last operand are untouched. Use the literal templates, including in proofs submitted for approval. The default b(c) reduces in one step to A_c(b(c)).

Fix B ≥ 2. Use only these nontrivial instructions. In the table the first column is the **recursive level**, a field of the packet. Each instruction has one separate **list address**.

| Level | Two linked payloads | Saving |
| --- | --- | --- |
| 0 | ⟨t₀,K,Ω⟩ and ⟨t₀,K,R₁(K,P)⟩ | B |
| approved i ≥ 1 | ⟨tᵢ,cᵢ,Rᵢ₊₁(cᵢ,uᵢ)⟩ and ⟨tᵢ,cᵢ,Rᵢ₊₁(cᵢ,b(cᵢ))⟩ | Wᵢ |

Use a reflexive filler with first field a different normal tag, say I. Set Wᵢ to a positive computable integer as large as required below. At each i encode a trial with a literal parameter cᵢ, an input uᵢ and an actual finite proof uᵢ = A_{cᵢ}(uᵢ), recording its joint price pᵢ by the supplied paths. Use an encoding in which i exceeds the script size. Require syntax, closedness and all proof checks before approval.

**Full.** Approve unless a proof of cᵢ = K has been found by stage i of a fixed exhaustive search on that spelling. Take Wᵢ > pᵢ. Every actual proof at an off-key spelling is available.

**Restricted.** Without the key cutoff, require an extra proof of price Cᵢ for

    uᵢ = A_{d₁}(… A_{dₘ}(uᵢ) …),       m ≥ 1,       Cᵢ < mB,

for any closed parameters d₁,…,dₘ. Require Wᵢ > max(Cᵢ,pᵢ). The original fixedness proof is still mandatory. The additional word need not repeat cᵢ.

### Implementation and coverage

The syntax construction is the [self-referential dispatcher](fixed-endpoint.md#literal-dispatch-and-sparse-addresses) with one change. Among the available padding numbers at an instruction take the **first** meeting both savings. At a specified address one need only check smaller padding numbers at that instruction. The proof scripts are finite, and a template on its own index builds the literal list and the recursive calls without running them. The decoding costs from the first binders to the intended literal pairs are computed from the packet texts independently of the padding. Taking a larger address always suffices. These choices preserve totality. In particular no computation of Wᵢ needs the cost of the final self-referential dispatch.

Each instruction links its two packets under L. Level zero gives A_K(P) = P. At an approved i, fold the two J values to Rᵢ, then put the same earlier levels around them to obtain A_{cᵢ}(uᵢ) = A_{cᵢ}(b(cᵢ)). Hence uᵢ = b(cᵢ). This uses both fixed equations and no separation assumption. In the full program the fixed class at every c ≠ K is therefore unique. In the restricted program, in every row including K, all fixed inputs having the extra proof give the default. The default itself has such a proof. If a spelling of a fixed class has it, then every spelling does. Indeed repeat the word l times at cost at most l Cᵢ by congruence and triangle, paying twice the fixed conversion cost of changing spelling only at the ends. Take l large.

## 2. The comparison down the recursive levels

We use two precise facts about this list.

1. In a join between inlined L outputs the old tokens and raw prints have [matched expansions](ordered-links.md#2-actual-joins-including-unfinished-reductions) with a join of the same budgets at every matched position. This includes an unfinished endpoint. A front adds the first print at its address and moves the old token to a new first child. A back adds the second print in a new last child. The current root is position zero. At the first different numbers of fronts at address k, the old tokens on opposite sides must compare to opposite ends at k, possibly using further links at later addresses. This is the [ordered tree calculation](ordered-links.md#1-where-the-old-input-can-go). Old-to-old at the same position gives the corresponding join **inside** the endpoint.
2. At an old packet facing a print, the print is compared to a literal pair. Hence the [forced prefix calculation](fixed-endpoint.md#forcing-both-charged-prefixes) gives a join to the actual specified packet with the booked saving on the **sum**. The unnormalized spine may cost one on the other side. At list address k the compulsory prefix costs at least k+3, and decoding from the first binder may cost b on the other arm. Thus k+2−b suffices. Pair fields inherit the two resulting budgets, without adding costs across siblings.

Fix the literal parameter c and a term X. For the moment let

    D* = min { Wᵢ + j(X,v) | i approved, cᵢ = c, v ∈ {uᵢ,b(cᵢ)} },

with infinity for an empty set. The parameter comparison in this definition is β-equivalence. The minimization is mathematical, with no decision procedure assumed.

**Positive levels.** For every i ≥ 1 and all d,y,

    j(Rᵢ(c,X), Rᵢ(d,y)) ≥ min(D*, j(X,y)).                                (1)

Consider an actual join. At a common application, [weak head factorization retaining the budgets](../formal/FrontierResearch/Directed/Budget.lean#L84) leaves the last operands on both sides. All head stops before the first binder still have those operands, and the restricted suffix reduces them separately. We get a comparison of X and y at the given price.

At a binder, factor both sides to the indicated first binders. Use the old token from the X side. At old against old, project the comparison of Rᵢ₊₁ calls. The endpoint is strictly smaller as it lies inside the original endpoint. At old against a print its level must be i by numeral equality, and cᵢ = c. The new comparison is of Rᵢ₊₁(c,X) with Rᵢ₊₁(cᵢ,v), saving Wᵢ. Both cases follow by induction on total budget, then endpoint size, simultaneously for all i. In the print case the induction bound plus Wᵢ is at least D*, since Wᵢ + j(X,v) ≥ D*. There is no requirement that i decrease, and no normalization of old successor arguments during the induction.

**Root.** For X = P and c = K we have

    j(X,A_d(y)) ≥ B + min(D*, j(X,y)).                                   (2)

The old packet on the A side cannot meet the Ω packet since its last field has a binder reduct. It must meet the level-zero print with R₁(K,P), saving B. Apply (1).

We will also compare A_c(X) with A_d(y). Their two old packets **must** meet each other. If the positions differed, at the first different front counts both old packets would have to connect to the ends there by the later links. All links preserve the first numeral or the filler tag, so this is the unique level-zero address. No later link has that numeral. One old packet must therefore already have last field equal to Ω, which is impossible. This proves

    j(A_c(X), A_d(y)) ≥ min(D*, j(X,y)).                                 (3)

There is no saving claimed in (3). Repeating the level-zero address would invalidate this particular proof.

## 3. Uniform delayed fixed points

For each c, h ≥ 2 and normal numeral n̄ we make a fixed X = Xₙ at c satisfying

    j(X,A_d(y)) ≥ h + min(D*, j(X,y)).                                   (4)

The delay must survive reductions under binders and also inside c. Use the following literal construction. Protect a term at a neutral guard e by replacing each application M N recursively by e M′ N′, leaving normal subexpressions unchanged. Use fresh binders throughout. At e = I the inserted identities all come off in one parallel round. Thus c has a normal code C = λe.c′ such that C I reaches the literal c within two rounds.

Put τ = λj.j n̄, g(w) = w (λk.I), and let Iᵏ in a spine denote k separate operands, k = h+2. In the open binder A_{p I}(x) protect at g(w), then substitute simultaneously

    p ↦ g(w) p,            x ↦ g(w) d Iᵏ d p w.

Write N for this body under k unused binders followed by d,p,w, and put

    Xₙ = N Iᵏ N C τ.

N is closed normal. The extra guards on p and d are essential to the forced calculation. Each of the h+5 supplies has just the head redex available. In particular even after d and p have been supplied the recursive call and the decoder are both blocked by w. The last supply gives a binder. Each g(τ) reaches I in two steps. In one further parallel round remove all guard heads, leaving the recursive call Xₙ intact, and in two more decode C I at both parameter positions. This gives literal A_c(Xₙ). Thus Xₙ is fixed. In a join against A_d(y) the binder is compulsory. Deduct h+5 on the X side, then advance the binder by at most five, paying on the other side by the rectangle. Apply (3) to obtain (4).

**Uniformity at K in the full program.** For any closed C in this expression, even one that is not normal, we have a fixed point at C I. Only the forced price needs normality. The equality

    N Iᵏ N C τ = b(C I)

is a c.e. saturated predicate of C and holds for every closed zero C, since C I is still a zero, K has a binder reduct and uniqueness holds off K. By [zero avoidance](zero-return.md#2-all-zero-arguments), the predicate holds everywhere. For a single predicate, if it misses a term, use a self-referential wait returning that term on acceptance and Ω on seeing a binder reduct of itself. Neither event is possible by saturation and confluence. Thus it misses a zero. This proves Xₙ = b(c) even at c = K, including for the normal codes used in (4).

## 4. What the minimizing trial must do

Suppose (4) holds, also allowing (2) at h = B. For a word T of m ≥ 1 layers A with arbitrary closed parameters, induction gives

    j(X,T(y)) ≥ min(D* + h, m h + j(X,y)).                               (5)

An escape to a trial pays its saving even if it happens in the first layer. There is no claim that it pays all m savings. If D* is finite take any attaining i,v. For every y with j(v,y) finite,

    j(y,T(y)) ≥ min(m h, Wᵢ + h − j(v,y)).                               (6)

Indeed j(X,y) ≤ D* − Wᵢ + j(v,y). Use the triangle inequality through y on the left of (5) and subtract j(X,y). A negative lower bound poses no restriction.

In particular v cannot be b(cᵢ), by its one-step return. The minimizing end must be uᵢ. Also j(uᵢ,b(d)) ≥ Wᵢ + h − 1 for **every** d, applying (6) to the one-step return. These conclusions keep the literal spelling of the trial. The freedom to change the spelling of a fixed class in [the previous test](parameter-proof.md#1-the-same-two-lengths) would lose this bound.

### The full schedule

For each c and each h ≥ 2 use §3. D* is finite. Otherwise X = b(c) gives a finite least price a = j(X,b(c)), whereas (4) and b(c) → A_c(b(c)) give a+h ≤ a+1. Thus **in every row** there is an actual approved trial at a spelling of that parameter for which (6) holds. In particular pᵢ ≥ h since Wᵢ > pᵢ. A finite set of indices cannot suffice as h increases.

For example, take Wᵢ > (pᵢ+1) f(i) + pᵢ for any specified positive total computable f. For every h there is a trial as above with

    j(y,T(y)) ≥ m h      for all 1 ≤ m ≤ f(i) and all j(y,uᵢ) ≤ f(i).

In particular the high prices occur throughout these neighbourhoods even within the unique fixed class off K. Yet along powers in their own row, the upper limit of the price divided by m is at most one. The literal default has an m-step forward return at power m. For a different spelling pay at most twice its fixed distance to the default in addition, by triangle and congruence. Thus no finite choice of the horizons forces an asymptotic lower bound greater than one.

For the protected P at K the same conclusions (5)–(6) apply at h = B **if P = b(K)**. Conversely finiteness of D* for P implies P = b(K), since every candidate v at a key alias equals b(K). The unconditionally forced trials at K for delayed Xₙ need not minimize for P.

### The restricted schedule

Use X = P at K. A finite D* would contradict (6) at uᵢ with the additional submitted word, since Cᵢ < mB and Wᵢ > Cᵢ. Thus P differs from b(K) by (2) and its one-step return. The same argument gives D* infinite at every Xₙ in every row for h ≥ B. By (5), j(Xₙ,T(Xₙ)) ≥ m h for **all** m. Thus in the restricted program the lower bounds on average cost can hold indefinitely and be arbitrarily high.

Compare two such probes in one row, at the same h and different numerals. At any common application before the binder the last operands would have to agree, impossible by the normal tags. At a binder deduct both compulsory delays before doing either decoding. The two A layers thus have a join at least 2h cheaper. By (3), with D* infinite for the first probe, this gives the original pair a strictly cheaper join. Applying this to the minimum price rules out equality. There are countably many terms, so **every row has exactly countably infinitely many fixed classes**. This argument requires no normal form for a row parameter or for a solution.

## 5. What a single proof can open

There is a direct counterexample to bounding the recursive levels visited by repeated projections by the size of the proof. Fix c. With s a fresh variable write

    W₀ = λs z.R(s,c,z)
    V(w) = λs z.J(s,c,w S(s) z)
    O = λd w.w t₀ (d d V(w))          Uₙ = O O Wₙ,

where Wₙ is W₀ with n successive R calls opened below the two binders, following the old input each time. Do not normalize successors. Applying Wₙ under V takes V(Wₙ) to Wₙ₊₁ in two steps. Hence a single fixedness proof uses

    a : U₀ →* R₀(c,U₁),             b : U₀ →* U₁.

For a supply O with O and W₀, then apply W₀ on the outside and inside V. For b open the first R call in W₀. The R₀ presentation is convertible to the stated A layer in four steps.

Let eₙ be the n openings from U₀ to Uₙ in its last operand. Project eₙ over a, meaning follow just the residual contractions on the other path after commuting the reductions. The n openings are copied by the supply of w. In the outer copy they get arguments t₀ and the new recursive call. In the inner copy they get S(s) and z. Substitution of these arguments carries each of the four head steps of an opening to the corresponding step at its new arguments. Thus the endpoint on the R₀ side is exactly

    J(t₀,c,J(t₁,c,… J(tₙ₋₁,c,Rₙ(c,Uₙ₊₁)) … )),

with no J outside R₀ for n = 0. The projected path inside the surviving last operand is U₁ →* Uₙ₊₁. Prepending b gives eₙ₊₁. This proves the unbounded claim by iteration of the **same two paths**. Starting from the exposed A form one may complete the first common opening on both paths, which leaves that last-operand recurrence intact. No new trial needs to be evaluated for this example.

## Resumption

Freeze the level bound based on proof size and the restriction by cheap words alone. The latter protects P at the cost of losing uniqueness in every row. A minimizing full trial cannot be disposed of by changing the parameters of a bounded number of iterates or by a bounded change of its spelling. The exit estimate only excludes a change to another trial **within its budget**. When a comparison ends at a pending application, the original last operands can meet without any such change. The next question is whether an actual proof at a late alias of K can keep doing this while also supplying the comparison to P required for a merger. A proof relying just on high costs must distinguish this from the unavoidable high costs within the default class.
