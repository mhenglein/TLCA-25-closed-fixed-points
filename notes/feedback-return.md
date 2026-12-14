# Iteration and the two return laws

14 December 2026 · [Issue 122](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/122) · base `e1e1c6e0375402dc161f81149f4854e544c414ae`

## Plan before implementation

For [C016](../research/claims/C016.md) at n = 1 use pure [closed untyped λβ](../research/problem.md). Keep the data equations. Weaken the range equation to eventual entry under iteration. A common positive power would suffice for C016. Pointwise entry for an operation reversing data would already control all its fixed classes. Try to obtain entry, recover a single retraction, or obstruct it for all exact classifiers.

1. Examine arbitrary closed iteration both fixing and reversing data. Test mixed symmetric inputs from [A077](../research/approaches/A077.md). Check if a weaker commutation condition, only after further iteration, already forces a miss.
2. Change both maps. Put a recursive call and a separate test in each slot. Use the [partition theorem](../sources/README.md#an-involution-on-a-range) on one enumerable block, with an index fixed by effective self-reference. Schedule a late iterate of each closed input for entry. Test whether the delay can have a uniform bound by counting how many distinct starting terms can use one scheduled entry.
3. Verify the kernel of the recursive call by descent on a common reduct, including stops at pending binders. Check the two laws and the total fixed count first on the resulting range, then on an exact copy obtained by varying the starting terms. Include inputs without head normal forms. Look for an obstruction to changing the maps while retaining the exact classifier.
4. Separate ordinary proofs, Lean dependencies and bounded controls. Check the statements, axioms and kernel replay in a separate build. Bounded misses are UNKNOWN. Keep [Q001](../research/questions/Q001.md) separate.

## Result

**C016 at n = 1 remains open.** Three different statements emerged.

* For **any exact classifier**, one zero input tests a whole family of necessary inequalities. If an iteration eventually reaches the data, a single depth works for all the symmetry tests in §2. This includes changing the input by arbitrary closed maps fixing the two distinguished data. A single depth for **entry** would solve C016.
* With a **weaker kernel**, a closed example reaches data on every input. No common power works, even with free choice of reversing steps. A different closed map does give a retraction. The action on these data has infinitely many fixed classes and infinitely many proper cycles.
* A subrange of that example has **exactly the required kernel** and both prescribed answers on data. It leaves infinitely many fixed classes outside. For the starting classifiers in §6, **no replacement** can send T(I,I) into that subrange while fixing it pointwise. This includes arbitrary finite sequences of maps fixing or reversing data. The proof needs a hypothesis on the starting labels.

### Conventions

All terms supplied as inputs are finite and closed. Write = for β-conversion up to bound renaming, →⁎ for finite reduction including zero steps. Use capture-free substitution, with application associating left. There is no η or ω-rule. A zero is a term with no abstraction reduct. Write

    I = e₀,    eⱼ = λx.x(x(…x)) with j+1 copies of x,    δ = e₁,    Ω = δ δ,
    ⟨u,v⟩ = λs.s u v,    π₁ t = t (λa b.a),    π₂ t = t (λa b.b),
    W = λu a b z.z (u u b a),    T(a,b) = W W a b,    L = λx z.z x.

A slot term is any member of a class T(a,b). By [slot recovery](../formal/FrontierResearch/Slots.lean), equality of slot terms is equality of both entries. L T(a,b) = T(b,a), hence L² X = X on slot terms. Each slot term has a head normal form and has no normal form. Powers start at zero with the identity.

Write p = (u,v), p⁎ = (v,u), c(p) = C ⟨u,v⟩, Z(p) = T(c(p),c(p⁎)), D = { Z(p) }. Membership in D is a positive test, meaning computably enumerable on syntax. One can search for two closed terms and a conversion proof. Equivalently D is the range of P X = Z(π₁ X,π₂ X).

The exact kernel E identifies all diagonals, joins (I,δ) with (δ,I), and otherwise uses coordinatewise equality. Exactness means c(p) = c(q) iff p E q. E respects reversal. The two L-fixed data are A = Z(I,I) and B = Z(I,δ). The sought laws for closed U,V are

    ∀ X, ∃ q, U X = c(q) and V X = c(q⁎),
    ∀ p, U Z(p) = c(p).

Together they force V Z(p) = c(p⁎) by reversal of the kernel. The [C016 equivalence](../formal/FrontierResearch/Projection.lean) gives a closed retraction onto D exactly when both laws are possible for the given exact C.

## 1. How much entry is needed?

Let H be closed. Assume either H X = X throughout D or H X = L X throughout D. In either case it preserves D and H² fixes D pointwise.

* If one m works for all X, meaning Hᵐ X ∈ D for every X, then H²ᵐ retracts onto D. This includes m = 0. Conversely a retraction witnesses m = 1. Hence this bounded version for an exact C is equivalent to the two laws.
* Suppose only that each X has some m. Every H-fixed class belongs to D since all its iterates equal itself. In the reversing case with exact C this gives exactly A and B on **all** closed inputs, already a negative answer to Q001. In the preserving case all data are fixed. No conclusion of eventual entry for L after H follows from this reasoning.
* A bound for all **zero** inputs also suffices. If Hᵐ misses D at some Y, choose a term x by [totalization and program self-reference](../sources/README.md#simultaneous-labels-and-retraction). Search for Hᵐ x ∈ D and an abstraction reduct of x. On the first success return Y or Ω respectively with deterministic tie breaking. A success contradicts the miss at Y or confluence with Ω. So x is itself a zero miss.

For each waiting argument here, a proposed index e gives closed syntax w(e) totalizing the output on e of the program with index e. Compile an index ignoring its input and making the indicated searches with w(e). Apply Kleene's theorem to this total index transformation. On a successful search the chosen term converts to its result. No behavior on divergence is assumed.

## 2. A uniform cutoff for symmetry

Fix **any** exact C. By [A077](../research/approaches/A077.md) choose the mixed inputs Qᵢ = T(c(pᵢ),c(pᵢ)) before choosing any maps. They are L-fixed outside D. For each i there are two extensions of β, each a congruence preserving A ≠ B, making Qᵢ equal to A and B respectively. The sequence is computable after fixing the single protecting term. Consequently, if a closed M fixes A and B and M Qᵢ belongs to D, it cannot be L-fixed. It would equal A or B, contradicted by the opposite assignment. Its cycle has period two. Different indices give disjoint cycles even for different such M.

**One zero test.** There is a zero x, chosen before G and K, such that

    G x ∈ D,    G (K A) = A,    G (K B) = B
           imply    L (G (K Qᵢ)) ≠ G (K Qᵢ)   for every i.

In particular G need not respect D. To choose x, search for any i,G,K and finite certificates of the three premises and the forbidden equality. On success return K Qᵢ. The new value of x puts G (K Qᵢ) in D. Apply the preceding argument to M t = G (K t). In parallel return Ω on an abstraction reduct of x as in §1. Both possible successes give contradictions. Thus the same x works for all three choices. Identity as G would fail the conclusion with K = I. Consistently x is outside D.

Now let H satisfy the action assumption in §1. If Hᵐ x belongs to D, **the same m** gives

    ∀ k ≥ m, ∀ i, ∀ K fixing A and B,    L (Hᵏ (K Qᵢ)) ≠ Hᵏ (K Qᵢ).

Indeed take G = Hᵏ. With eventual entry one can search for such an m by testing all powers at this one x. This controls the whole family, without assuming the entry times of K Qᵢ are bounded. It rules out any iteration preserving symmetry on even one of these tests at arbitrarily late depths, allowing the test to change with depth. In particular a map commuting with L on slot terms and sending slots to slots fails this test at K = I.

**Further steps.** Fix H as above. A stronger ordinary version allows comparing any two finite words in H,L with opposite actions on data, applied after Hᵏ to K Qᵢ. Count L as a reversal and count H according to its given action. If Hᵏ (K Qᵢ) were a datum it would lie on a proper cycle, on which the words differ. In the waiting program search for k,i,K with K fixing A and B, a hit Hᵏ x ∈ D and an equality of such outputs. Return K Qᵢ on success. Thus eventual entry again supplies a single cutoff. Here the waiting term may depend on H. For a fixed i, after actual entry at Qᵢ one may even postcompose both Hᵏ (L Qᵢ) and L (Hᵏ Qᵢ) with any common map acting either way on D. They remain distinct since L Qᵢ = Qᵢ and the two outputs are opposite members of a proper data cycle.

These are necessary conditions. A nonsymmetric result can still be outside D. There is no step from the symmetry cutoff to a bound for entry.

## 3. A delayed return with a different kernel

Choose a closed test J, specified in §4. These are finite templates.

    κ = J I,      cell(g,X) = ⟨g X,J X⟩,
    S(g,X) = T(cell(g,X),cell(g,L X)),
    D₀ = λt x.t t (S(t t,x)),        d = D₀ D₀,
    U X = cell(d,X),                 V X = cell(d,L X),
    R X = S(d,X),                    F X = L (R X),
    ρ(X) = ⟨d X,κ⟩,                  Y(X) = T(ρ(X),ρ(L X)).

Abstraction in X gives the closed maps. There is no recursive occurrence of D₀ in its own definition. In reduction arguments R X abbreviates the literal S(d,X). On slot terms X,

    R (L X) = L (R X),       Y(L X) = L (Y(X)).

Both follow by L² X = X. The first R-step sends **every** X to a slot term. For arbitrary X one has the stronger directed fact

    d X →⁎ d (R X) →⁎ d (R² X) →⁎ …

by two head contractions per step. Consequently Y(Rⁿ X) = Y(X) for slot terms X, using commutation for the second entry.

**Exact comparison for d, for every J.** For arbitrary X,X′,

    d X = d X′   iff   (∃ j, Rʲ X = X′) or (∃ j, Rʲ X′ = X).

The displayed reductions prove sufficiency. For necessity take a common reduct of smallest size, counting variables, applications and abstractions. A reduct of d X is an application with last argument reducing from Rʲ X for some j. Indeed weak head factorization gives a head prefix followed by reductions below the root. The prefix has completed some number j of rounds, possibly with the first contraction of the next round. The pending binder still has the same argument. This proves the assertion even for stops between contractions.

Read the last argument from both histories. A zero exponent on either side gives the desired comparison. If both are positive, this last argument is a common reduct of R M and R N at the penultimate inputs. The [size bounds for T and pairs](../formal/FrontierResearch/TwoClasses/Return.lean) extract a strictly smaller common reduct of d M,d N by following the first slot, then the first pair component. They track actual reducts through pending binders. The directed reductions above make it a smaller common reduct of the **original** calls, impossible. The proof needs no converse to congruence for arbitrary application.

Call a term a start if it cannot equal any T(⟨a,b⟩,⟨c,e⟩). On starts the comparison gives injectivity of d, since a positive iterate has exactly that displayed form. Examples include every T(eᵢ,b), since a Church pair cannot have normal form eᵢ.

Define the wide labels cᵥ(a,b) = ρ(T(a,b)). Equivalently apply λt.⟨d T(π₁ t,π₂ t),κ⟩ to the pair. The wide data Dᵥ are exactly Y(X) for slot terms X. Equality of wide labels is the forward comparison above at the two starting slots, by pair projection. The kernel respects reversal by commutation. It separates even the labels of (eᵢ,eᵢ) for different i, so fails E.

## 4. Scheduling every input

Fix a computable enumeration s₀,s₁,… of literal slot terms T(a,b) for all closed a,b, covering every slot class. Use a J satisfying exactly

    J X = κ   iff   X = I,  or X ∈ Dᵥ,  or for some i
                        X = R^(i+1) sᵢ  or  X = L (R^(i+1) sᵢ).

Both R and Dᵥ depend on J.

**Existence in ordinary λβ.** For each program index e form the β-closed enumerable set Bₑ generated by its outputs that are closed terms, also including I. Apply the [effective partition theorem](../sources/README.md#simultaneous-labels-and-retraction) with just this one block, or the full equivalence with that block and singleton classes elsewhere. Obtain closed syntax Jₑ effectively with Jₑ X = Jₑ I iff X ∈ Bₑ. This works for every index since there are no competing blocks. Compile a program listing I and, for each i, the three terms

    Y(sᵢ),    R^(i+1) sᵢ,    L (R^(i+1) sᵢ)

using the syntax computed from Jₑ. The program writes finite applications without running the test or deciding membership. The index transformation is total. Kleene's theorem gives an index enumerating exactly that list using its own Jₑ. Conversion closure of the first column is Dᵥ. The claimed equivalence follows at this index. No least fixed point of a relation is assumed. This avoids the issue in [A017](../research/approaches/A017.md) of additional links identifying competing classes. We only require the displayed equivalence, even though the partition theorem supplies more.

**Eventual entry.** For X = sᵢ, step i+1 is on the list in both orientations, so

    R^(i+2) X = Y(R^(i+1) X) = Y(X).

Every slot term has such an index up to conversion. For arbitrary X use the argument on R X. If Z = Y(X) with X a slot term, the finite path X to Z gives Y(Z) = Z. Both Z and L Z are in Dᵥ, so R Z = Y(Z) = Z. This proves stability without presuming that a limit of reductions is a term.

Any finite path with a free choice of R or F at each step reaches either Rᵏ X or L (Rᵏ X) at step k ≥ 1. Prove it by induction, using commutation and L² only after a slot has appeared. Since Dᵥ is invariant under both orientations, all such paths on a given X enter at the same first time and stay in Dᵥ.

**No uniform bound.** Write Bⱼ = T(eⱼ,eⱼ). For each n, all sufficiently large j miss Dᵥ through step n on every path.

To prove this, a periodic R-point belongs to Dᵥ by eventual entry and is therefore fixed. Suppose Bⱼ first enters at step k+1. It starts outside Dᵥ. At step k the first test field must already equal κ by slot and pair projection at the next step. But Rᵏ Bⱼ is a slot term, so cannot equal I. It is outside Dᵥ, hence must be a scheduled entry. It is L-fixed since Bⱼ is. Both scheduled orientations thus give

    Rᵏ Bⱼ = R^(i+1) sᵢ,      d Bⱼ = d sᵢ.

The comparison in §3 and the start condition give sᵢ = Rᵐ Bⱼ for some m ≥ 0. If i ≥ k, we have repeated step k strictly later and it is periodic, impossible. Thus i < k. Each i serves at most one j by injectivity on starts. For entry by n we need i+2 ≤ n, a finite list. This also bounds the number of exceptional j by max(n−1,0). In particular there is no common power, even allowing the path to depend on the input.

**No computable rate.** Let t(j) be the first entry time of B(j) = Bⱼ. Although t(j) tends to infinity, there is no total computable selection j(n) with t(j(n)) > n for every n. Indeed, program x to search for any n with Rⁿ x ∈ Dᵥ and return B(j(n)). A hit is impossible by the claimed delay, contradicting eventual entry. This is the [common miss argument](general-return.md#5-why-the-tag-choice-cannot-be-replaced-by-a-computable-schedule). In particular the last exceptional index has no computable upper bound as a function of n. A computable upper bound on each individual t(j) exists by searching the enumeration for Bⱼ.

**A different retraction.** The closed operation X ↦ Y(R X) maps all inputs into Dᵥ, since R X is a slot term. On Dᵥ it is the identity by stability. The two maps X ↦ ρ(R X) and X ↦ ρ(L (R X)) meet the joint law for the wide labels, and return the prescribed entries on data by slot recovery. Thus failure of all powers leaves a different retraction possible.

## 5. Counting all classes and imposing the exact kernel

R fixes precisely Dᵥ. F fixes precisely its L-fixed members by the path argument. More explicitly

    F M = M    iff    M = Y(T(a,a)) for some closed a.

In fact F fixes Y(X) for a slot term X iff d X = d (L X). By §3 this means forward comparability. If X and L X meet in this way at a positive exponent k then R²ᵏ X = X by commutation and L² X = X. Thus R X = X by eventual entry, whence X = L X as also in the zero-exponent case. Slot recovery gives exactly the claimed diagonal. Conversely each such diagonal works directly.

In particular Y(Bⱼ) are pairwise distinct fixed classes. More generally all Y(T(eᵢ,eⱼ)) are distinct for distinct ordered pairs, by projection and injectivity on starts. F exchanges the two orders. The total number of fixed classes is countably infinite, as is the number of proper cycles. Every fixed class has a head normal form since it is a slot term. Ω and all other unsolvables are excluded as fixed points. Terms inside the slots and the original inputs were unrestricted. L after the retraction in §4 has the same fixed classes.

**An exact copy.** Take a closed classifier G with g(p) = G ⟨u,v⟩ realizing E, whose labels are all zeros. For example, applying Ω to the output of any exact classifier preserves its kernel because every reduct of Ω M is Ω M′ with M →⁎ M′. A second example for which §6 also applies is given there. Put

    X(p) = T(g(p),g(p⁎)),     c(p) = ρ(X(p)),     Z(p) = Y(X(p)).

Use λt.⟨d (Pᴳ t),κ⟩ for C where Pᴳ t = X((π₁ t,π₂ t)). Each X(p) is a start, since a zero cannot equal a Church pair. Thus

    c(p) = c(q)   iff   d X(p) = d X(q)   iff   X(p) = X(q)   iff   p E q.

The final equivalence uses both original kernel directions, slot recovery and reversal invariance. These data belong to Dᵥ. R fixes them and F reverses them. Therefore the displayed U,V both have their prescribed values at every Z(p). On these data the fixed classes of F are exactly A and B. Yet every Y(T(eᵢ,eⱼ)) is **outside** this copy. Membership would force T(eᵢ,eⱼ) = X(p) by start injectivity and hence a zero label equal to eᵢ. In particular every Y(Bⱼ) stays outside forever under every sequence of the two steps. This falsifies the joint law on the copy. It gives the total count separately from the restricted count.

## 6. Can new maps rescue the copy?

Use the symmetric relation ≈ from [the marked comparison](paired-return.md#2-following-a-hidden-input). A match is built by corresponding variables, applications and binders, or a comparison of two whole slot shapes where one side has I in both positions. Terms are related if they have matched reducts. We use the following checked facts.

* [Replay](../formal/FrontierResearch/PairedReturn/Marks.lean) makes ≈ stable under separate conversions, and M T(a,b) ≈ M T(I,I) for any closed M.
* [Reading](../formal/FrontierResearch/PairedReturn/Read.lean) projects matched pairs to matched components. In comparing slot shapes, both positions match unless the whole-mark alternative occurs. If neither first position reduces to I, the [first position comparison](../formal/FrontierResearch/PairedReturn/Descent.lean) gives matched reducts strictly smaller on the left.

Require the following extra property of the original labels.

    For every q there is p with X(p) ≉ X(q).                              (M)

**Descent.** For arbitrary J, d X(p) ≈ d X(q) implies X(p) ≈ X(q). Choose a comparison with least left endpoint size. Neither call can reach a binder by the last-argument proof. A slot shape always can, hence the final application splits and its last arguments match. Compare the corresponding iterates.

* If both are original terms this is the desired comparison.
* If one is original and one has advanced, compare their first slots. Neither a zero nor a pair can reduce to I. A matched comparison between a zero and a Church pair is impossible. The pair immediately has a binder. A whole mark would require the zero to have a binder reduct.
* If both have advanced, project the first slot and then the first pair component as in §3. Neither first slot can reach I. The resulting comparison of calls on the preceding inputs is reachable from the original calls, strictly smaller on the left. This contradicts the choice of endpoints.

Consequently c(p) ≈ c(q) implies X(p) ≈ X(q) by pair projection, and Z(p) ≈ Z(q) does too by first-slot comparison. This argument uses no clock assumption.

If M T(I,I) is any c(q) and M Z(p) = c(p) for every p, replay gives c(p) ≈ c(q) for every p, contradicting (M). Thus even the first map cannot be repaired. The same argument on Z values precludes a hit at T(I,I) by **any** map fixing the data. A finite word of arbitrary closed maps each acting as identity or reversal on D has one of these actions. Squaring the word fixes D and preserves a hit. Even a word chosen specifically for T(I,I) therefore fails there.

**Inhabited hypotheses and repeated layers.** For (M) take [the controlled labels](paired-return.md#5-reversal-c016-and-the-count) as g. These are recursive calls on pairs and hence zeros. Use the first stage enumeration there with only diagonal pairs and the two orders of (I,δ), realizing E. Use a constant as the second classifier, which respects E. The [kernel proof](../formal/FrontierResearch/PairedReturn/Labels.lean) needs no further links for that conclusion. The [probe comparison](../formal/FrontierResearch/PairedReturn/Obstruction.lean) says X((I,eᵢ)) ≈ X((u,v)) for i > 1 forces v = eᵢ. Taking i = 2,3 proves (M).

One may first replace g(p) by d X(p) with **any** closed J. These new labels are zeros and still have E as kernel by §3. A matched comparison of two new data gives matched first slots, since these zeros cannot reduce to I. Descent then gives the comparison of old data. Thus (M) persists. Repeat with any finite list of tests before making the final copy. This enlarges the excluded family without assuming the test fields are injective. There is no proof here that all exact classifiers have (M) or admit this presentation.

## 7. Evidence and limits

[Lean source](../formal/FrontierResearch/FeedbackReturn/) accompanies the ordinary proofs. The effective existence of the clock and the initial stage enumeration use the ordinary source arguments. No conclusion about priority or independent review follows.
