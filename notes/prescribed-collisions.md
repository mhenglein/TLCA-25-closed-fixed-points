# Prescribing which recursive calls agree

17 December 2026 · [Question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7816221257) · [Arity selection](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7817879717) · [All delays](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7818037038) · [Review and checks](../reviews/prescribed-collisions.md)

Consider the bare fixed calls of [the one-application test](background-calls.md#1-where-the-two-open-readings-come-from). How much of their collision pattern is forced by the fact that the operator itself uses each input only once? We give two different answers in finite untyped λβ.

1. **Any prescribed equivalence.** Fix r ≥ 1. Use the first r physical call formats below, with arbitrary closed tags. For every computably enumerable equivalence on these pairs of format and tag, containing β within each format, there is a closed **injective** F with exactly those collisions, even between different formats. Every remaining format injects all closed classes into Fix(F). Those images are disjoint from the programmed ones and from each other.
2. **An entire family can fail.** There is a different closed injection F where **all** the formats below, all the [delayed solutions](finite-sites.md#1-a-literal-restart-after-a-chosen-delay) and all the [C025 delays](../formal/FrontierResearch/Directed/Delay.lean) give one fixed class A. For the first two families even the normal decoder can vary, subject only to the indicated forward reduction. Replacing just one dummy I by K gives a closed injection of all closed β-classes into other fixed classes. In this example, for every operation returning A at the all-A tuple, a single finite word describes exactly when its value on fixed inputs is periodic.

In both examples every value is a zero, with no abstraction reduct. At free z every reduct of F z contains just one **live** z, meaning an occurrence that cannot be erased on giving it a private name. No normality of a tag or fixed point is assumed. Both fixed sets are infinite. These results refute a way of detecting infinitude from a chosen family, even in the case of one live input. They give no finite example. [TLCA 25](../research/problem.md) remains open.

## 1. The call formats and the list

Write I=λx.x, K=λx y.x, δ=λx.x x and Ω=δ δ. Application associates to the left. The notation Iᵈ in an operand list means d separate copies. Let Lₘ have m leading binders and return its second argument applied to I. Take Q closed normal, Q I →* F. At each d ≥ 0 put

    P(d,t) = λx.x L_{6+2d} Q t Iᵈ (x x),       U(d,t) = P(d,t) P(d,t).

Keep track of Q when it varies. Mixed heads satisfy

    P(d,v) P(d,t) → P(d,t) L_{6+2d} Q v Iᵈ U(d,t)
                  →* Q I U(d,t) →* F U(d,t).

The L receives two lots of 3+d arguments, leaving U(d,t). In particular every U is fixed. In the mixed formula the operand's tag is the one retained. Replacing any dummy I throughout a format by K does not affect the calculation. These are genuine finite terms, not recursive equations used as definitions.

The [earlier printing construction](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2814db686a2ed6cbe7afd20aafdc1a5a0cd69277/notes/printed-answers.md) prescribes a kernel on one family and controls productive choices by two tests on other operators. Here we prescribe **cross-format** identifications as well. The second example instead controls arbitrary forward decoders for this particular operator, and changes a single dummy. We make no claim about unspecified pointwise choices.

Both operators use the [normal generators of A123](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2814db686a2ed6cbe7afd20aafdc1a5a0cd69277/notes/finite-without-return.md#2-normal-generators). The following details specify them and the comparison used here. At a free index i let s(i)=λu v.u (i u v). Write k̄ for a Church numeral. Choose expressions E(i),D(i) normal at free i. They will have closed values at numerals. All names have fresh binders. With free wrapper letter a use

    f = λp q i y z.p p q i (a E(i)) ((p p q s(i) y (q p q s(i))) z)
    g = λp q i.(p p q s(i) (a D(i)) (q p q s(i))) (q p q i)
    Gₖ = g f g k̄
    Hₖ(M,T) = f f g k̄ (a M) T,         Bₖ(M) = Hₖ(M,Gₖ)
    J(M) = λa.B₀(M),                    F = λz.Ω J(z).

Indices in the last display are arguments, not implicit lambda applications. Insert all definitions literally. A forest at level k is Hₖ(M,T) with closed payload M and a tail T at k. A tail is Gₖ or V T′ with V a forest at k+1 and T′ a tail at k. The two head expansions, normalizing indices after the steps, are

    Hₖ(M,T) →* Hₖ(E(k̄), Bₖ₊₁(M) T),            Gₖ →* Bₖ₊₁(D(k̄)) Gₖ.       (1)

The first takes five head steps, the second three. Thus J(E(k̄)) = J(D(k̄)). At level k expand opposite ends to the same tree. To transport the equality down one level, use the first expansion at the lower level on both sides. The rigid head Ω adds no identifications. Its sole step has target Ω itself. Thus the immediate application in Ω J(M) never fires. Every reduct has that same operator with a reduct of J(M) as argument, so a join of two such terms gives a join of their arguments.

### The list kernel

For this subsection **only**, a finished forest has arbitrary closed payloads, treated as atoms. For example Ω is already a legal payload. No reduction to a call or wrapper is required. The equivalence on closed inputs given by J is exactly the least equivalence R on **all closed terms** containing β and the listed edges (E(k̄),D(k̄)). No compatibility with contexts is imposed on R. Here is the argument used below. For any abelian-group weight w invariant under this equivalence, set

    Hₖ(M,T)       ↦ w(M) + score(T)
    Gₖ            ↦ 0
    V T′ at k     ↦ score(V) + score(T′) − w(E(k̄)).                        (2)

Both expansions preserve the score. For arbitrary reductions use two facts.

* A full development contracts every old redex inside out. Advance each old forest and tail node by a complete block of (1), developing old payloads once, normalizing new indices and leaving new payloads in place. This extends a full development because f and g are normal and the only structural redexes are f f and g f. Finish the inner nodes first. This works under binders. By the [parallel triangle](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2814db686a2ed6cbe7afd20aafdc1a5a0cd69277/notes/replication-rate.md#4-comparison-costs) the full development map preserves reduction, and every n-round reduct reduces to the n-fold development. Hence the waves just described are cofinal. Every finite path can continue to one of them.
* For a reduction to a finished forest use [exact head factorization](../research/claims/C019.md), allowing successive indices on the source side without normalizing them. The head repeats its five steps with arities 5,4,3,2,1. The remaining internal reductions preserve the current spine length. A finished forest with five arguments requires a block boundary, and the payload under a and the tail then reduce separately. A tail application keeps its two children because its operator never exposes a lambda. A G source reaching a finished tail application must first finish the three steps. At earlier stops the immediate operator can expose a lambda, impossible at that target. For G against G both scores are zero. Induct on the size of the finished target, using its smaller child and tail positions. A reduction M →* M′ of a payload preserves w directly since β is included in R. This applies even to an input that never reaches any other constructor. This proves preservation. Unnormalized indices still denote the indicated numerals, so the hypothesis on w suffices.

Continue a join to a finished forest by the first fact and apply the second on both arms. Indicators of the equivalence classes give the kernel. Also each wave on the initial forest with free payload z retains exactly one z. The variable stays in an old payload moved once in (1). It is live, since the same cofinality rules out erasing it. Two individually live occurrences in any reduct would have separate descendants at such a wave, impossible. The same facts hold for F z because Ω only repeats its own redex, and any reduction before applying the outer binder can be followed by applying it. This proves the asserted live count.

## 2. Programming finitely many arities on all tags

Let ≈ be the given equivalence on (d,t) for d<r. Enumerate its edges by a total computable sequence, with repetitions allowed. There are infinitely many reflexive instances. Extend ≈ to all remaining d by separate copies of β and no cross-links. We build a single literal F and a particular Q. At the two ends of each index the list will print U of the respective format and tag.

### Finite syntax without a circular definition

Temporarily use a free parameter b and put q(b)=λj.j b b j. In the bare halves use q(b) for Q. For each side σ in {E,D} of the enumeration choose separate programs vσ(i) for its tag and cσ(i) for the r-way selector λh₀ … h_{r−1}.h_d of its format. Write v,c for this side's programs. The two computations of codes are total on numeral indices. For example schedule one finite trial per index, with a fixed reflexive pair at invalid trials. The programs need only be β-correct on these numerals, hence also on their pure successor presentations. Totality of the **codes** makes no termination claim on the terms they describe. Use ordinary representation of computable functions on numerals and the [interpreter](../formal/FrontierResearch/Interpret.lean). Make them normal at free i by recursively translating each application M N to i I I M′ N′. The guard clears at every numeral. For this side the printer is

    Hndⱼ = λh.h P(j,v(i)) P(j,v(i))
    i I I c(i) Hnd₀ … Hnd_{r−1} I.                                         (3)

The final I is a separate last operand. Use these two printers inside templates f(b), g(b). These remain normal at the free name b. Now define the **closed normal term**

    B = λb h z.(h δ δ) (λa.h f(b) f(b) g(b) 0̄ (a z) (h g(b) f(b) g(b) 0̄)).

This is syntax with free b in those templates captured by the displayed binder. The a binder also supplies the wrapper inside the templates. Instantiate f,g by b:=B to obtain the list of §1 and take Q=q(B). All those instances are still normal, since b in the halves occurs only as an argument of j. In particular

    Q I →* B B I →* λz.(I δ δ) (λa.I f f g 0̄ (a z) (I g f g 0̄)) →* F.

So the list really prints the indicated calls of this very F. In (3), on a numeral, the prefix through the handlers takes head steps to the selected handler itself. To see this first use distinct free letters as handlers. The expression is convertible to the selected letter. Factorization forces the exact letter by head steps alone. Substitute the handlers back. The final I then gives I P P and the desired U. This works also at any pure successor expression sᵐ(k̄), with v at that expression as the tag. A printed tag need not reach a normal form.

By (1) and fixedness, every printed edge has β-equal endpoints. The kernel in §1 is therefore just β, and F is injective on closed classes. Every prescribed equality of bare calls is realized. This direction alone says nothing about accidental collisions.

### Excluding accidental collisions

A tempting argument assigns different weights to the desired classes of calls and appeals directly to (2). That would assume the result. The all-input J theorem in §1 already applies, but it cannot distinguish any two proposed unequal terminals until we have proved them unequal. Now start a **different induction**, needed only on the waves from terminals. Use a smaller grammar of finished expressions, with a score defined from syntax alone.

* A terminal is a literal U(d,t) at **any** d with exactly the Q just constructed. It has the basis vector of the stipulated ≈-class of (d,t) in the free abelian group. A tag can be any closed term, even one containing other calls. Do not assign scores recursively inside it.
* A wrapper is Ω applied to the abstraction over a of a finished forest at level zero. Its payloads are finished expressions, recursively. Use (2), with the subtracted vector at k the common prescribed vector of the two printed pairs there.
* A finished expression is a terminal or a wrapper. Syntax distinguishes these since a terminal has an abstraction as immediate operator and a wrapper has Ω. The number of extra arguments in the half distinguishes terminal formats.

We claim that **any reduction between finished expressions preserves score**. To allow a head block to add prints before they are finished, enlarge just the **source** descriptions. In a forest or tail allow independently any pure index sᵐ(k̄) for the represented level k+m. Allow a raw printer (3) at such an index as a payload, with the vector of its specified output. At the root of a newly released wrapper also allow the extra leading I before f f g and the extra leading I before g f g in its tail. Such a wrapper is scored as the ordinary initial wrapper. Other payloads in source trees are finished expressions. In particular we need no invariance under arbitrary changes in an unfinished body.

Prove the claim and its forest, tail and payload versions together by strong induction on the size of the **finished target**. Here is the complete head check. When we force a prefix to a smaller description at the same target size, we use the *rest of this case analysis* on the remaining path, not an induction call on that size.

1. A raw printer must first reach its literal U along the head prefix just proved. Before consuming the last I its immediate operator can still expose an abstraction. Thus a wrapped target is impossible there. A terminal target is impossible too, since its right half cannot be I. At I P P the operator I P still exposes an abstraction, and the spine has two arguments. A terminal has only one. So we are at U with exactly the required vector, using β-stability on **raw tags** to identify v(i) with the enumerated tag.
2. From U to a terminal, the very first stop is allowed. The two copied tags may reduce independently and their common target tag is β-equal to the source tag. Nothing else can change inside the normal halves. From the original term the head path has the following arities, counting the operands on the exposed spine.

       1, d+4, 7+2d, 6+2d, …, 2, 2, 4, 3, 2, 1, 3, 2, 2, …

   After two steps L has 7+2d operands. In order these are L, Q, the retained tag, d copies of I, L L, Q, the other tag, d copies of I, and U. The next 6+2d steps consume its binders. Each step except the last reduces the arity by one, leaving at least two arguments. The last gives Q I U of arity two again. Neither the tags nor their internal reducts are ever used as operators in these steps. The Q step gives I B B I U, then B B I U, then its two successive binder applications, ending at the z binder with just U left. The second arity-one stop has operator λz.(I δ δ) (λa. …). Even after internal reduction its body cannot have head z. Its left side stays I δ δ or Ω, and every further head step at Ω is a loop. No later stop yields a terminal.
3. For U to a wrapper, the immediate operator can expose an abstraction until the outer z has been supplied. This property persists along any restricted suffix by confluence. The first possible stop with an inert operator is **already (I δ δ) (λa. …)**. Its left child reduces to Ω without changing the right child. The next and all further stops have literal Ω and that same argument. The right child must reduce to the target argument. Open its binder. The source is the guarded initial forest with old payload U. Its score is exactly the terminal vector, and the target forest is strictly smaller than the target wrapper.
4. A wrapper cannot reduce to a terminal. Its binder and Ω are permanent. Compare bodies on a smaller target. For a forest use the head block argument of §1. An initial guard I adds a stop with six arguments, so must be contracted. Every subsequent full block produces the stated source description, now with a raw print at its actual pure index. Its algebraic score is unchanged by the cancellation in (2). At a finished boundary the restricted suffix gives reductions of the payload and tail to smaller finished targets. For a tail use the two cases of §1. In particular guarded G must consume its I and finish the block before it can give a tail application with a forest operator. G against G costs no induction since both have score zero. A tail application cannot reach G by the immediate-operator test. In the application case both children give smaller targets.

These cases suffice by exact weak head factorization. The factorization leaves actual reductions of the arguments. It does not say that partial generator states are finished. Every index that has to be read before a recursive call of the proof is either present on the original finished side or comes from an unabbreviated head expansion. We never need a partially normalized index to remain a literal numeral after arbitrary reductions.

To clarify the quantifiers, neither the finished grammar nor the source grammar is asserted closed under one step. A reduct can be in the middle of any computation. The induction is on a **pair of endpoints** with a reduction of arbitrary length between them. Factor once to obtain a forced head prefix and a suffix below it. Only the prefix endpoint needs a source description. The suffix at a compatible boundary is a tuple of reductions with the prescribed smaller finished endpoints. It can perform arbitrary work in between. In particular there is no normalization assumption on printer computations away from the selected indices, on reducts underneath the lambdas, or on tags.

**Cofinality with terminals.** One wave extends a full development of a finished expression. At a terminal perform the complete development inside both occurrences of the tag, identically, then contract its root. These are all old redexes. Finish this unfolding to Ω J(U′) with the new equal-half terminal U′ in the old field. At the old forest nodes use the waves of §1, including the same procedure recursively at old payloads. Ω develops to itself. Finish every newly printed expression at its numeral to a literal U by (3), leaving its tag as computed, with no normalization required. There is no crossing of a payload and a wrapper variable. This gives the next finished expression. The parallel triangle again gives cofinality.

If two terminals are β-equivalent, continue an arbitrary join to a finished target along a wave from one side. Both terminal scores equal the score of that one target. Distinct basis vectors cannot agree. This proves

    U(d,t) = U(e,v)    iff    (d,t) ≈ (e,v).                                (4)

For the reverse direction, on unlisted formats use congruence on the tags. On listed formats use the realization of every enumerated edge. In particular the construction works for any computably enumerable equivalence initially prescribed on normal tags alone, by taking its equivalence closure with β on all closed tags. Distinct normal forms are not joined by β, so this changes no prescribed normal-tag comparisons. We assert a kernel on these calls, not a classification of all fixed points.

## 3. A different list collapsing every delay and arity

Here we drop the task of distinguishing different prescribed answers and require a single class A across an unbounded choice of lengths. Use §1 with new normal generators. Give one list end a fixed reference call, and let the other enumerate all the following **literal terms**.

* U(d,t) for all d and all closed t, with every closed normal Q satisfying Q I →* F.
* Wₖ from [Finite sites §1](finite-sites.md#1-a-literal-restart-after-a-chosen-delay) for every k and every such Q.
* The [C025](../formal/FrontierResearch/Directed/Delay.lean) solutions Xₖ for this F, using the actual normal data of its compiled syntax.

Use the reference U(0,I) with the normal guard decoder Q₀ constructed from F by that first section. For the last family recall J₀=λu v.u v and S=λa b c.a c (b c). With Q* the data of the bracket abstraction of F, write

    Hₖ = λv q.q J₀ S K I (v Iᵏ v q),       Nₖ = Hₖ under k unused binders,
    Xₖ = Nₖ Iᵏ Nₖ Q*.

Here Hₖ denotes a half, separately from the forest node of §1. As in the [restart proof](../formal/FrontierResearch/Directed/Delay.lean#L52), Xₖ →* F Xₖ keeps the last call literal. All three kinds are fixed. The first two require a forward decoder, not just an arbitrary β-equal operator.

### Finite self-description and forward printing

This is a **new pair of printers**, not (3). Here is the syntax construction in detail. Fix an effective encoding of finite nameless terms, including one designated free variable p. Write inst(n) for the closed tree obtained by parsing n as a one-parameter template and substituting the Church numeral n̄ for p, with default I on any parse failure. This total computable function is defined on ordinary numbers before choosing any lambda program. Define two total functions of the numbers n,k. One computes the code of the reference call from inst(n). The other reads k as a tagged finite trial, using that reference as default. In the first two formats a trial includes the code of the closed normal decoder Q and the entire certificate of Q I →* inst(n). Check these as finite syntax. Construct the **whole** U(d,t) or Wₖ′ tree with exactly this Q, the indicated d or k′, and in the U case the supplied closed tag t. For the third format construct the full Xₖ′ from the compiled data of inst(n). Enumerate all finite trials. In each case output the code of the normal bracket data for the resulting tree.

In particular the index encodes the certificate, not just a candidate. A trial never waits to find out whether the decoder will work.

For each computed syntax tree produce the normal Church data of its bracket abstraction, then give it J₀,S,K,I. As in the [forward compiler proof](../formal/FrontierResearch/Generator.lean#L52) this gives the **literal** output by reduction. More explicitly the recursive construction of the Church data at a numeral has an available normal result, so confluence gives a reduction to it before decoding. Guard every application of the two printer programs by i I I at the free index i, just as in §2. Thus substitution of the closed numeral for p preserves normality at free i. At a supplied numeral all guards can first be reduced away. These programs depend on the substitution routine and the menu, with no initial knowledge of their own text. In particular choose finite lambda representatives of these already specified number functions, followed by the normal-data constructor and decoder. Only their two inputs are needed. In the literal forest and wrapper of §1 use p for their first input and i for their second, and guard the applications as described. This produces one finite open tree F(p), regardless of its own encoding. Now take e to be its code and set F to F(ē), that is, inst(e). The syntax computed in the printers is exactly this F. No step consults whether F has two fixed classes or whether two calls are unequal.

The list identifies every entry with its reference by (1) and fixedness. Call the common class A. Again the list kernel is β, so this F is injective.

## 4. A different dummy gives an injection

Keep the F and Q₀ of §3. Take

    R(t) = λx.x L₈ Q₀ t K (x x),             Z(t) = R(t) R(t).

This is format 1 with its dummy I replaced by K. All Z(t) are fixed by the same head calculation. The function abstracting t is a single closed term. We prove that its image misses A and that it is injective on closed β-classes.

### Cofinal comparisons

From the reference call or from one Z(u), use the waves of §1 and continue each new list output to the prescribed literal term of §3 by forward printing. Allow as terminals the three listed kinds, or the one Z if we started with one. A bare terminal and Z admit a full development followed by a fresh wrapper with the updated old terminal, exactly as in §2. The decoder Q is normal. At Wₖ the only old redex is the first forced tick. At Xₖ the only old redex is the first dummy contraction, or H₀ N₀ at k=0. Each can finish to F applied to its literal restart and hence to a wrapper. Thus these waves extend full development. There is exactly one Z terminal if we started with Z(u), since the old payload moves once in a complete block. Its tag is a reduct of u. All other terminals are from the list. More explicitly, define a stop by starting with a listed terminal or the designated Z, then allowing a wrapper over an arbitrary finished forest filled **only by smaller such stops**. A wave sends every old terminal to one new wrapper with a single old terminal, and a print introduces just a listed terminal. The structural expansions preserve each old payload once. Induction from the reference or the one designated Z gives the assertions above. In this particular grammar there are no other raw leaves. We claim cofinality at these particular stops only.

At such a stop an occurrence R(v) R(w), even with different closed tags, can occur only at the Z terminal itself or **inside a tag**. In the forest skeleton the only structural redexes f f and g f contain the wrapper variable a free as subterms. Ω is the wrong redex. All generators, indices and decoder components are normal. In a bare call the whole redex has the wrong number of arguments in the halves or a literal I instead of K. In Wₖ it is a redex with operator I, and in Xₖ the contracted lambda has at least two leading binders. The same reasoning checks a whole unmodified reference seed U(0,I) except that it may occur at a corresponding bare terminal.

Changing closed terms inside the tags of any listed bare call leaves class A. Even if the two tags are now different the operand tag determines the new class, by §1 and the universal listing. Changing tags of the single Z terminal likewise yields some Z(b) by the mixed formula.

### The two exclusions

Mark the whole Z(t) through any finite reduction. Steps inside its tags leave the other syntax of the two halves unchanged. At contraction of R(v) R(w) mark the successor R(w) R(w) in the head contractum, one generation later. Exterior steps copy or erase marks as usual. These rules also handle tags that themselves contain other, untracked copies.

Take n at least every generation used on this path. In the target replace the surviving marks at generation j by F^(n−j) y for an arbitrary closed y. The result equals Fⁿ y. Indeed the same reading at the start gives Fⁿ y. A contraction of a tracked call respects it by the head equation with the successor replaced by an arbitrary term. All other steps commute with replacement or leave the reading unchanged. We will use this on one arm of a join. No survival assumption is needed. If all marks disappeared the same cut would identify the one target with Fⁿ y for every y, itself impossible by injectivity. At a listed leaf the tag changes are harmless by the mixed calculation, even if a change occurs in only one half. At a wrapper the same classes in each payload give the same wrapper by congruence. This proves invariance under these edits throughout a reference stop by induction on its finite construction.

If Z(t)=A, continue a join to a cofinal stop on the reference arm. The other arm's marks all lie in listed tags. The cut just described therefore gives A at **every** closed y. This contradicts injectivity of Fⁿ, including n=0. In particular this first exclusion did not assume two distinct fixed points.

If Z(t)=Z(u), continue to a cofinal stop on the Z(u) arm. A mark at its distinguished terminal identifies the tags by a common reduct. Otherwise put A at all surviving marks, using any one closed spelling. This is the cut at y=A since F fixes A. The other reading still gives some Z(b). To see this, every listed terminal remains in A and the sole Z terminal becomes Z(b). All the old wrappers with just one such field fold to Z(b) by the single-field calculation below, since F fixes it. This contradicts the first exclusion. Conversely β-equal tags give equal outputs by congruence.

## 5. Why two changes do not suffice

We include the argument over **all** closed fixed inputs. It adapts the [ordered-word obstruction](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2814db686a2ed6cbe7afd20aafdc1a5a0cd69277/notes/fixed-changes.md#2-the-whole-fixed-set-at-the-repeated-answer) to the wrapped operator and unbounded menu of §3. A periodic value here means a closed term fixed up to β by some positive power of F.

For a finished forest of §3 list its closed payload classes in preorder, omitting A. A tail lists its child forests in order. Between β-equal finished wrapped forests of level zero the words agree. This time use concatenation in the same finished-target induction as §1. A front expansion moves an old letter to a first child and a tail expansion adds an empty letter. In the induction all printed outputs are already known to have class A, so their words are empty even with the unnormalized source indices. The wrapper Ω keeps its single argument. No commutation or permutation of letters is used.

An empty word or one letter v folds to the initial forest on A or v respectively. Fold the children first. Remove trailing default children one at a time by the tail expansion in reverse, converting A to the required print. If the nondefault payload occurs in a child, that child is now first and unique and the root is default. Use the front expansion backwards to promote the payload. This proves the assertion at all levels by induction. With Ω and the binder at level zero the result is F A or F v.

A tower has fixed leaves and internal nodes built as wrapped finished level-zero forests with smaller towers as payloads. Read the leaf word by concatenation, again omitting A. The word is invariant between β-equal towers. Pad leaves to the same height using fixedness. At each layer the previous paragraph's one-layer equality identifies the list of nondefault payloads. Compare those matched towers by induction. A dropped payload is equal to A, so comparison to a padded A at smaller height gives the empty word. Conversely a tower of word length at most one folds from below to its sole surviving fixed leaf or to A.

Applying F to a tower gives another such tower up to β, by adding a single-payload initial forest. We test periodicity **of terms already given as towers**. We do not need, or assume, a normal form for an arbitrary periodic value. In the comparison to F T′, that term has a one-payload forest with the arbitrary closed atom T′, so the one-layer word argument applies even before we know anything else about T′.

A tower is periodic **only** at word length at most one. For a periodic value T choose its periodic predecessor T′ on the same orbit. Unless T is already a leaf, compare its top forest to F T′. There can be at most one nondefault payload. If present that payload equals T′, hence is periodic, so apply induction to the smaller tower there. The other payloads are A. This proves both directions without claiming every periodic point is a particular terminal.

Finally let H return A at the all-A tuple. Write each input as the reference seed U(0,I) and mark those closed calls by their input coordinates. Continue a join to a cofinal reference stop. On any fixed tuple, reading each surviving seed by its corresponding input preserves that reading through every step, since the successor equation is F X = X. A marked seed at a whole terminal replaces that terminal by the specified fixed input. All other marks are inside listed tags and changing them still gives A. For detail, start the marks only at the actual inserted inputs, never at incidental identical subterms in H. The root contraction of a marked call renews the mark at its successor. That step reads as the fixed equation, exactly as in the generation cut. The two tags are I and have no internal step. At an exterior contraction each copy gets its original coordinate, and erasures require no output position. No marked call can be the lambda consumed there. This proves the reading rule by induction on the one chosen finite reduction, independently of the new tuple. By the stop grammar, begin at the leaves of its reference endpoint. A listed terminal reads A except when its whole root is marked, in which case it reads that coordinate. At a wrapper take the same forest of the readings of its smaller stops. Thus one finite tower with leaves A and input coordinates represents H on the entire fixed set.

It follows that one finite word of coordinates controls the periodicity test. Substitute inputs, delete the letters at A, and test length at most one. If two separate changes from A to a fixed B ≠ A each give B, both coordinates occur exactly once. Changing them together gives length two and **no periodic answer**. This applies even if the two changes are tied to different literal recursions at one observed site. Such two-axis operations exist, for example a forest with default root and two consecutive single-payload children.

## 6. Scope

The exact kernel (4) concerns a prescribed finite set of arities with arbitrary tags. It does not assert that an arbitrary equivalence can be prescribed across unbounded arities. The second construction uses only one class on its entire listed family. That family is much larger, and includes all the delayed calls from the [new price test](finite-sites.md#2-paying-only-for-restarts). Hence that test can have arbitrarily many independent histories and no bound on the necessary depth, even for a closed injection with just one live input.

For a general proof one still has to use more than the pattern of collisions of the tested families. In particular, the escaping syntax of §4 is protected by the finite forms of the list outputs here. An arbitrary operator need not respect that protection. One possible next test is to force an escape when even the choice of which dummy to reserve must be made **after** seeing the operator. Nothing here assumes a classifier distinguishing the two desired fixed points.
