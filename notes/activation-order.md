# What a repeated proof can do before release

19 December 2026 · [Question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7859059302) · [First test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7859139116) · [Checks](../reviews/activation-order.md)

Consider the two lists of [Key projection §4](key-projection.md#4-uniform-bound-on-the-projected-return), in the version with the **unrestricted** negative trials. The first list has the spine numerals, no extra stream and normal programs at a free address. Its guard forces a long sequence of consecutive identity steps before any result can be released. The second list carries copies of a key from the first.

* Prescribe **any finite β path** starting at the default key B. One closed fixed input, with a single comparison, makes its repetitions follow that very path inside a stored key, one parallel round per repetition. The return on the input side takes **one parallel round**. The sites can start at literal B. This holds for simultaneous choices of reductions under binders and for paths that go past release.
* For any finite selection of the actual guards one can use only **two individual contractions** in that return, one at a single I I. Every guard passes its entire chain, one forced identity step on each repetition until done. The initial key uses free exterior expansions and the numeral step. One may prescribe independently which repetitions advance each guard.
* For a fixed target A the maximal saving on directed distance to A is attained, if the distance is finite. This applies also under an assumed merger. The comparison realizing the saving can depend on a proof of that merger.

The arguments use finite pure λβ. The [Lean stdin check](../reviews/activation-order.md) covers the distance formula (4). The register and its applications are ordinary proofs. All variables shown bound can be renamed fresh. No normalizability of inputs is assumed. The two lists still have an upper bound of two **closed** fixed classes. We have neither a merger nor a separation for the unrestricted program. [TLCA 25](../research/problem.md) is **open**.

## 1. What is repeated

Write ⟨u,v⟩ = λc.c u v, I = λv.v, K = λu v.u, L = λu v.v and Ω = (λu.u u)(λu.u u). Use the literal templates

    B = G[Ω],                   F[x] = ⟨G[x], J_B[x]⟩.

Here G is the first list. J_y[x] has the second list's initial stage and terminal with the extra parameter y. Each initial copy of y is called a site. An exterior block passes this parameter on, and new payloads in J use it as their first field. The original x travels in its wrapper exactly once. We use just the initial field, so no new payload is required in the comparison. The initial term B is closed.

Take paths

    a : x →* T[U] ←* F[x],                  b : x →* U,                   (1)

where T exposes a pair and the second field with U in its old slot. The right arm uses b there. Write p/a for the residual of a path p over a from their common source. Use ordinary β residuals with each parallel round given by a set of old redexes developed inside first. A contracted occurrence cancels itself in projection. An operand's steps copy to every substituted occurrence, and disappear at unused arguments. The [repetitions](key-projection.md#1-reductions-to-keep) are given by

    e₀ = id on x,        eᵢ₊₁ = b followed by (eᵢ/a) restricted to U.      (2)

In particular eᵢ/a also acts inside the two starting sites at T[U]. The following constructions compute that action before any additional work on those sites.

## 2. Any finite path

Take a finite sequence of closed terms

    M₀ ⇒ M₁ ⇒ … ⇒ Mₙ,                B →* M₀,                            (3)

where each ⇒ is a specified parallel β round, possibly empty. Take n ≥ 1 by adding an empty round if needed. For convenience Mᵢ = Mₙ at later indices, with empty rounds.

Use a list of n Church pairs with a tail W which opens once to ⟨Mₙ,W⟩. In detail, put

    D = λd.⟨Mₙ,d d⟩,      W = D D,
    r = ⟨M₀,⟨M₁,…⟨Mₙ₋₁,W⟩…⟩⟩.

Use literal insertion for the pairs. Define a closed program with a final inert argument o = Ω u for any closed u.

    Y = λy p t.⟨G[y y p t], J_{p K}[y y (p L) t]⟩,       X(p) = Y Y p o.

Take x = X(r). As a, expose the pair by the three controller steps. In each initial site perform the projection r K to M₀. In the designated J child project r L to the tail of r and open its W once. Set

    rᵢ = ⟨Mᵢ,⟨Mᵢ₊₁,…⟨Mᵢ₊ₙ₋₁,W⟩…⟩⟩.

The child is U = X(r₁). On b, in each of the n displayed entries of r perform its specified round in (3), all in parallel. This gives precisely U, since the last entry now reads Mₙ. No step is needed in the final W on b. From F[x] use B →* M₀ at the sites and b at the old input. The first field G[x] is identical. This proves (1), and hence actual fixedness, without any conclusion about the targets.

**Claim.** The path eᵢ acts just in r, reaching rᵢ. Entry j, numbered from zero, receives the first i rounds starting at Mⱼ in (3). The W at the end is untouched. On either site eᵢ/a gives exactly the first i rounds from M₀.

For the induction project the entry paths over the three steps of Y. They are copied into p K, p L and the unchanged copy of X(r) in G. In p K only the original entry zero survives. In p L the remaining entries survive with index one less. The final opening at W is disjoint from every such path and supplies the new last entry with the empty path. Thus after prepending b the first of the i+1 rounds is the given one in each entry. The other i come from the entry immediately to its right, or are empty after saturation. This proves the claim by the elementary residual rules, including the asserted order of rounds. For the literal trial convention, split b into **individual steps** of the inside-first development. Keep the empty steps on projection. After grouping the surviving steps of each repetition at a site they give the specified parallel development, since the controller copies, selects or discards the whole entry. Use the individual length in the trial bound on its index. The repetition argument continues beyond any prefix requested in that finite test. The first-field copy was irrelevant to the restriction. The argument makes no inference from equality of final unlabelled terms alone.

**Upper bound test.** These comparisons also provide the [unrestricted negative trials](stored-keys.md#3-the-negative-trials) in the indicated version. The repeated squares open X at its successive registers and project the paths just described. Until the first binder all controller head stops end in o, which has no abstraction reduct. Thus they cannot reach the protected application with last argument the closed normal abstraction E of [Key feedback §2](key-feedback.md#2-making-the-keys-visible). After the first binder they cannot reach an application. The early descent can take the literal old wrapper in the installed initial field. Its payload still has the form Y Y p o, possibly with a projection pending in p. All register steps are internal to that argument. This verifies the same exclusion after any finite number of early descents. Each child represents x since p equals r modulo β. Take the finite number of squares and negative searches required by the trial. There are no auxiliary old slots. Include the paths to the two starting sites and use an index large enough for the finite data, as in the unrestricted schedule. Thus these examples all represent the default S there. Their distinction is between actions of comparisons on syntax.

## 3. One shared contraction

Suppose every round in (3) replaces any number of disjoint occurrences of the **same closed redex** V by its contractum V′. This may include steps under binders. In each entry j of r, replace the selected occurrences for that entry's one round by the fresh variable z. Do not change W. Write r[z] for the resulting list. Now start with

    p₀ = (λz.r[z]) V,                x = X(p₀).

Take b to contract V, then perform the outer substitution in p₀. These two steps still make one parallel round. Take a as in §2, substituting the unreduced V at the root of p₀ at each projection before projecting. The common child is still U = X(r₁), and the sites still start at M₀.

On projecting b past this first substitution the substitution itself cancels, and the contraction at V projects to **all and only** the selected sites in the unmasked list. Thus in the first repetition we get exactly the same rounds after the substitution as in §2. In later repetitions the paths after b are paths in r₁, also exactly as in §2 by induction. In particular one charged contraction per return suffices even when the entries are very large. Both lengths in (1) on the x side are bounded independently of n, counting **individual** steps. On a there are three controller steps, three root substitutions in copies of p₀, three projections of three steps each and one opening of W.

### Actual gates

Use the [unthreaded spine guard](serial-projection.md#1-two-prices-and-the-needed-inequality)

    Nₖ = λh.h I … I       (k+1 operands),       Vₖ = Nₖ I C Nₖ K,

with the corresponding closed normal C in G. At a free numeral parameter the print has no redex. At the actual numeral, after the first step the head is I supplied with k+1 copies of I, then C,Nₖ,K. Until these k+1 copies are consumed the only redex is the head I I. A parallel round can take at most one such step.

Choose any finite set of front addresses. In B push the original Ω down to just past the largest one by successive front expansions, normalizing indices. Each requested raw print is now present in a separate persistent wrapper. Take just its numeral step. This gives M₀. These operations are free at the [identity price](stored-keys.md#1-the-price-and-a-serial-test) below. In particular Nₖ differs from I since even N₀ has one operand.

For each k choose any k+1 distinct repetitions, numbered from one, and activate that guard on precisely those repetitions. Use the largest chosen repetition as n and the indicated disjoint steps in (3). Apply this section with V = I I and V′ = I. On each site the path from M₀ through the successive projections enacts the whole schedule, in the sense that eᵢ/a gives its prefix through repetition i. Thus the same two-step b and length bound on a work even for arbitrarily large finite sets of distinct addresses, with arbitrarily large gaps between advances. No additional stream is supplied to a print. The terms in the **comparison** do depend on these choices.

An open lift of a given site with the base still a variable as in [Key projection §3](key-projection.md#3-replaying-a-comparison-at-a-free-base) cannot cover even one of these nonempty schedules. On such a lift the entire path out of that site can be run with the initial numeral still free. Exterior completion at a free base and subsequent specialization give a common extension at zero cost from B. To avoid inferring a positive cost merely from a particular path, one can also check the supplied path to the site. At address zero the first numeral step already applies that base. For positive addresses normalize down to the displayed head with k+1 identity operands. With z still free the peeled applications instead stop at z I with the remaining k operands. The contraction of the base numeral (or its use as operator during normalization of a successor) cannot be replayed with z free. In this observation require the actual path to M₀ and the lift of that path specified in the cited test.

## 4. Directed saving at a single target

For closed M,N let d(M,N) be the least cost to a common reduct, counting only the steps from M, and infinity if none exists. Use ordinary parallel rounds, or charge one per round containing a redex with abstraction and operand simultaneously specializable to I modulo β. The [projection argument](stored-keys.md#1-the-price-and-a-serial-test) applies in either case. It gives the triangle inequality, and further reductions of M preserve each upper bound.

Let Z be **any** target with h = d(B,Z) finite. Choose a minimizing path from B to a common reduct of B and Z. Starting the construction of §2 at literal B, include every round through that endpoint. For i ≥ 0 let Wᵢ be the term in the first site after eᵢ/a, and let hᵢ be the cost of the first i rounds on the prescribed path, held at h after its last round. Then

    d(Wᵢ,Z) = h − hᵢ,           d(B,Wᵢ) = hᵢ.

The two upper bounds follow from the paths and both are exact by the triangle inequality. In particular **every integer saving from zero through h** occurs in order, with possible repetitions, on a single fixedness comparison whose b is just one parallel round. No presentation can save more. This uses the actual sites of (1), with no further work on them. The path can be very far from a shortest path in number of individual steps.

Take Z = A = G[P] for the protected point. Now h is finite exactly in the merger case. If finite, the comparisons attain the whole saving at this very target. If the sites of a comparison reached from B have any finite remaining cost to A then h is finite by concatenation. This equivalence uses existence of a comparison and does not place it at any specified trial index. For a target equal to a reduct of B we need no merger assumption to apply the result.

### One choice for all targets

For ordinary parallel rounds the maximizing comparison does **not** need the target or any proof involving the target. Given any integer n ≥ 1 take the first n full developments of B, each time developing every old redex. Write ∂ for a full development. Then for the **same** comparison, every Z and all i ≤ n,

    Wᵢ = ∂ⁱ B     literally,         d(Wᵢ,Z) = max(d(B,Z) − i, 0).        (4)

Use ∞ − i = ∞. Indeed d(B,Z) ≤ j iff Z reduces to ∂ʲ B by the [parallel triangle](replication-rate.md#4-comparison-costs). Apply the same test at ∂ⁱ B with j−i when j≥i, and use further full developments if j<i. The reverse bound uses the i rounds from B. For infinity, a finite comparison at Wᵢ would give one at B. This proves (4) simultaneously even on infinite families of targets. For a **fixed finite price horizon** a single comparison can therefore give the whole saving on all reachable targets. There need be no fixedness test on the targets themselves.

For the price allowing arbitrarily many free steps, the proof gives no such horizon from n alone. For a fixed Z of finite price, the unreduced result after the last step of a minimizing path has some finite ordinary round depth from B. Thus a sufficiently long list of full developments will bring the remaining price to zero too. This observation makes no claim on the intermediate savings at that price.
## 5. Why a finite list cannot just be rotated forever

The register in §2 becomes constant after n shifts. There is a restriction even on a recycling scheme using full G fields. Suppose a finite controller holds finitely many **finished** G fields in separate positions. Normalize their indices. Require the following specific form of a and b.

1. On the a arm the controller routes an input field to each site and each register position of the old child. It may use more copies of an input or omit some. A path inside an input passes unchanged to each copy before the further operations on that copy. Projection from a finite tuple to another finite tuple of selected components has this property.
2. The old child uses the same controller with its register fields updated. The b path works **only inside those register fields**. In them and in the copies on a use just sequences of complete front or back blocks, normalizing new indices, and arbitrary reductions **inside** wrapper payloads. Keep the indices, normal generators and payloads separate. In the shared endpoint the register positions correspond as whole fields, with the same finished parse.

Take d to be the maximum tree depth of any stage in those finite fields, including inputs and endpoints. Count the root at depth zero. In every repetition of (2), every **new** guard born in the exterior of one of these fields has address less than d. This says nothing about new guards inside computations in payloads.

Here is the residual check. From a common finished source, two such paths of maximum depth d have residuals of the same form and bound, allowing reordering of disjoint steps. In the elementary grid two identical blocks at one call cancel. Different calls commute, including a front at an ancestor and a block in its old tail. The front passes the old tail linearly. It creates a first child and shifts old children horizontally, without increasing their depths. A back appends a child. Thus in either order the second block still adds a child at its original depth. This uses the [literal list blocks](finite-without-return.md#2-normal-generators). Normalizing a new index is confined to the newly made syntax on that block, with the same normalization on both copies of an identical block. At the same node the old terminal survives a front unchanged. A move inside an old payload passes to its unique copy through a block, even when the wrapper moves to a deeper stage. It has still used the **original** address of its guard. Two internal paths in the same payload give internal residuals. This proves the assertion by successive squares. In (2) the preliminary routing copies or drops whole paths. Prepending b joins paths on the same register positions. Induction gives the common depth bound, and a block at address j creates a child at depth j+1.

For this class of controllers, no single finite comparison realizes the schedules of §3 on unboundedly many newly generated addresses. A register holding an **operator** at a fresh index need not fit the routing hypothesis. Indeed [Stored keys §4](stored-keys.md#4-a-register-that-advances-the-stored-keys) generates arbitrarily deep fields by exactly such reindexing. Its open argument does not pay the arbitrarily long serial guards here. Nor does the depth bound preclude [repeated use of one earlier decoded output](fresh-guards.md#6-the-unrestricted-printer-can-pay-at-every-level).

## 6. Limit and next test

A free address, serial activation and a bound on the number of return contractions alone do not give a uniform bound on savings. The list in §3 stores the finite schedule in its **syntax**. Its stored fields may already extend out to the largest requested address. There is no bound here on the index k at which its own trial is approved. In §4 the path realizing the full saving may use a proof of the merger, or the full developments may have to continue up to an unknown price. Neither argument supplies a trial that can cause that merger. The finite path result is compatible with the operator accepting every unwanted fixed class while keeping P distinct from S.

The local tests to set aside are the charge of a round alone, the number of contractions alone, the absence of an independently reducible subterm at the guard, a prescribed finite set of activation times, and a finite horizon chosen before the proof. The global question is whether a saving at the **protected** key can exceed the allowance of the actual trial that would have to pay for it. That question includes changes of representation inside already decoded prints. Even a proof excluding arbitrary advances in just the fresh guards would leave that part.
