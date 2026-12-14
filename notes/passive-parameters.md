# Closed parameters in non-erasing fixed-point constructions

14 December 2026 · [A146](../research/approaches/A146.md) · [Plan](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/139#issuecomment-7713702321) · [Lean](../formal/FrontierResearch/PassiveParameters/) · [Checks](../reviews/A146.md)

## 1. Result

Write Ω = (λx.x x)(λx.x x), P(X) = Ω (λu.X) with u fresh, and eᵢ = λx.x(x(…x)) with i+1 occurrences of x. A **zero** is a closed term with no abstraction reduct. A λI term uses every bound variable. We use [full β on finite terms](../research/problem.md). The **operator** may have special syntax. Its fixed points range over all closed terms.

For example, take any U, put A = P(U), and consider

    G = λx. x x (A x).

G has infinitely many closed fixed classes, even when U generates every closed term inside its reducts. The unused binder in A survives in every reduct of G. No λI expression represents G, so [C017](../research/claims/C017.md) does not apply directly. The example uses A as a function.

**Finite test.** Take any finite list L of closed zeros. Use a λI expression with some leaves filled by members of L or their reducts. The result G must be closed. For each U in L do one complete development, contracting all the redexes present at the start, from inside out. From the result require some forward reduction, possibly empty, to a λI expression with the following leaves.

* Members of the **written** list L may occur any number of times.
* Optionally use P(W) with W in one β-class chosen for this return. Different returns may use different classes.

Then every F =β G has countably infinitely many closed fixed classes. This includes an empty list. No bound is needed on the lengths of the return paths. The test asks for finite evidence. We make no claim of a decision procedure.

Sections 2–4 give the Lean results and their proofs. Sections 5 onward give ordinary extensions. In particular we allow parameters with abstraction reducts when finite open iterations never apply them. The requirement on returns is sufficient. We have not proved it for arbitrary parameters.

## 2. The whole parameter at a collision

Let S be any reduction-closed set of zeros. A **frame** is a λI expression with some closed leaves in S and, at separate positions, some marked leaves P(W), W =β X. X is the label. All leaves are inserted without capture. Either sort may be absent. A term displays X if it has such a presentation with at least one marked leaf. We call X visible in S if some member of S displays X. This concerns a presentation of the entire member. A mark buried somewhere inside an opaque S leaf does not count.

[Frames](../formal/FrontierResearch/PassiveParameters/Frames.lean) uses the flag b to record the presence of a mark. A slot has flag False, a mark has True, and application takes a disjunction. The ambient type in Visible allows matching below arbitrarily many binders. It contributes no free names to the closed member. [Plain](../formal/FrontierResearch/PassiveParameters/Collapse.lean) permits a presentation for each label, with either flag. A single unmarked presentation suffices.

**Reduction.** Every reduct of P(W) has the form P(W′) with W →* W′. The only step within Ω returns Ω. Neither kind of leaf can become an abstraction. Hence a redex is inside one leaf or is a redex of the exterior expression. At an exterior contraction the body still uses its bound variable, even after parallel steps inside the body. Substitution keeps all marks in the body and at least one copy of every mark in the argument. It also keeps every old free variable in use. This is a simultaneous induction on the frame for a parallel step. At a binder, lift the substitution by keeping the newest name fixed. These are the three conclusions of [fill and advance](../formal/FrontierResearch/PassiveParameters/Preserve.lean). Iteration preserves a positive flag.

**Comparison.** Suppose two frames give the same term, with labels X and Y in different classes. Follow a mark of the first frame down the syntax tree of the second. An opposing slot stops the comparison. Then that entire closed slot, as it stands, is displayed by the first frame below the path taken. If there is no such slot, an opposing P(W) cannot split into an exterior application in the first frame. Its right child would be an abstraction with an unused binder. It cannot be a slot, a mark or a λI abstraction. The same argument works with left and right exchanged. Two whole marks at the same position would have the same contents, contrary to X ≠β Y. This proves [Project.project](../formal/FrontierResearch/PassiveParameters/Project.lean), which allows different sets of slots on the two sides and needs no reduction closure at the comparison itself.

For the fixed points put

    D = λd p.G(d d p),      H = D D.

H T →* G(H T) for every closed T. If F =β G has only finitely many fixed classes, [A073](../research/approaches/A073.md) gives a closed z such that every closed map with fixed value at z takes all its fixed values in one class. Apply this to H. For each X choose Y ≠β X and join H P(X) with H P(Y). Both start with a mark, and the reduction and comparison results apply. Thus **every closed X is visible in S**. Missing just one X suffices for infinitude. See [Collapse.covered and infinite](../formal/FrontierResearch/PassiveParameters/Collapse.lean).

This proof also explains a failed shortcut. Even if a slot never equals P(X), it may equal Ω P(X). A mark in the left argument of a still larger term could likewise meet a whole opposing slot at any earlier position. Merely choosing X outside a finite list of payload classes does not resolve this.

## 3. Saving a round

Take S to consist of every reduct of an entry of L. Choose one return path per entry as in §1, with an arbitrary label when the return has no marks. Fix X different from all chosen labels.

Suppose a term V reached in i+1 parallel rounds from U in L displays X using S. Idle rounds are allowed. Write the first step U ⇒ U′. The [triangle property](../formal/FrontierResearch/FastestPoint/Development.lean) completes U′ to the full development of U. Continue to the chosen return W. The [parallel rectangle](../formal/FrontierResearch/Directed/Budget.lean) gives Z with

    V →* Z,         W ⇒ⁱ Z.

On the first side X survives. On the second, every surviving list leaf has taken at most i rounds from its written entry. In particular a duplicated argument has the same earlier history in each copy, and later steps in two copies count in parallel. [Budget.track](../formal/FrontierResearch/PassiveParameters/Budget.lean) changes the set of available leaves after each round. The comparison of §2 now supplies an entire leaf reached in i rounds from the list and displaying X using S. This step is [cheaper](../formal/FrontierResearch/PassiveParameters/Budget.lean). Repeating it reaches a display in a written entry at cost zero.

For any fixed finite syntax tree, each position can be P(W) with W =β eᵢ for at most one i. This follows from injectivity on the written contents and distinctness of the normal eᵢ. The finite list and the chosen return labels therefore miss every sufficiently large i in this initial test. By descent the corresponding labels are invisible throughout S. [Finite.misses and infiniteOfReturns](../formal/FrontierResearch/PassiveParameters/Finite.lean) conclude the proof. In fact the H P(eᵢ) for all sufficiently large i are pairwise inequivalent by the same comparison. [C001](../research/claims/C001.md) supplies countability.

Using arbitrary reducts of list entries as the leaves of **the return** would give i additional rounds starting from those reducts. It would not give i rounds from the list. Likewise, allowing the starting point of the return to be U instead of its complete development would allow a tautological one-slot return.

## 4. Controls

[Controls](../formal/FrontierResearch/PassiveParameters/Controls.lean) proves the following cases.

1. Each entry is recurrent, so every reduct returns to it. Its complete development can therefore return to that same literal slot.
2. The entries are P(U) with any finite list of closed U. Each development is itself a mark with suitably reduced contents. It needs no slots in its return.
3. In the example of §1 every reduct has the same form, with U replaced by a reduct. The λI property survives reduction, so confluence rules out any λI representative. For U from [AllPoints](../formal/FrontierResearch/AllPoints.lean), every reduct of U generates every exact closed term. Joining any representative of G to this displayed form proves the same generation property for that representative. The proof of infinitude uses case 2. This is a test of the distinction between a subterm and a whole display.

## 5. Parameters that can become abstractions

The following arguments are ordinary proofs. Let G(a) be a λI expression with free names among a₁,…,aᵣ. Fill aᵢ by any closed Aᵢ, requiring F =β G(A). Declare some names unrestricted and require their fillings to be zeros. For the remaining names, called passive, require

    in every reduct of G(a)ⁿ w, no passive name is the immediate
    function of an application, for every n ≥ 0 and fresh w.             (1)

The power means n iterations on w. Names bound inside the expression are distinct from the free names. Check (1) **before** filling. We do not require any syntactic restriction inside a passive filling.

Use a slightly different seed, with g as an explicit argument.

    D = λd g p.g (d d g p)        R = D D
    M(a,z) = R G(a) z             H = R G(A).

For all closed t, H t →* G(A) (H t). Consequently a finite fixed count again forces H t to have a single class for all t.

**Passing from powers to the seed.** Work entirely before filling a or z. We show that no passive aᵢ occurs as immediate function in any open reduct of M(a,z) for z fresh. To prove this, mark the initial R with generation 0. Both halves are normal. The only contraction inside a unit is its root, with result λg p.g (R g p), marking the new R one generation higher. A unit is a closed application, so a contraction cannot use just its head as an abstraction across the boundary. Exterior steps copy whole units, preserving their generations.

In a finite calculation take N strictly larger than every generation used, including at intermediate steps. Replace each marked unit of generation i by

    λg p.g^(N−i) (y p)

with y fresh. This uses both binders. To check successive terms, induct on the length of the given path with the marked positions carried along. At an unfolding the new translation reduces to the old one by supplying g,p to the translated successor. At every other step, including one inside G, the same exterior redex contracts in the translation. At a substitution the translation of the filled body is the substituted translation, by structural induction treating each unit as closed for this substitution. The variable y is fresh and remains free. This copies each argument unit with exactly the same index at every substituted occurrence. Redexes disjoint from the units leave the marks alone. These cases give conversion along the translated path in the required contexts. The arrows need not point the same way. The translated open endpoint is λI, since the open calculation began in λI, λI survives contraction, and every replacing expression is closed except for fresh y and uses its binders. It converts to G(a)ᴺ (y z). An occurrence of a passive name as immediate function at the endpoint would survive translation, as no such name is in a marked unit. By confluence it would then persist along the path **from that endpoint** to a common reduct with G(a)ᴺ (y z). In a λI reduction a subterm aᵢ T with free head aᵢ cannot be contracted at its root, and an enclosing substitution keeps at least one copy. But y z is neutral with fresh head. Track the inserted occurrences of y z from the single initial w. There is no step inside one and its root is never an abstraction. Every step therefore comes from contracting the corresponding redex before insertion, with substitution copying or dropping whole occurrences. By induction each reduct is the instance of one of G(a)ᴺ w. The inserted tree has no aᵢ and cannot turn a different head into aᵢ. This proves the assertion.

**Frames with passive leaves.** Use individual fresh names for occurrences if needed. Identifying copies with their old name maps every step back to a step and preserves any violation. Thus splitting does not compromise passivity. Call a frame passive at the indicated slots when none of their names occurs as immediate function in any open reduct of its skeleton. For the marks use further free names with zero fillings. A reduction in a filled term either takes place within one filling or comes from the skeleton. A crossing redex would need a slot at an operator position and a reduct of its filling that is an abstraction. No slot has both properties. More precisely, keep one open syntax tree with the original names, plus a separate table of the current filling at **each occurrence**. Initially the entries at a given name agree. A step inside a filling updates only its own entry and preserves its path from the initial filling. For an exterior step, contract in the tree with the original names. Copy the table of the argument separately into each substituted position, keeping independent paths thereafter. Since the fillings are closed, the intervening binders do not affect these entries. This inductively produces a single genuine open reduct even when the fillings at two occurrences of a name differ. At a parallel step the argument table has already been updated in the inside-out calculation, so the copies inherit the same bound, as in §3. Guarding in §6 is applied to the tree with original names, never inferred from a change of names at separate occurrences. A subframe inherits passivity because every reduction inside it is permitted in the whole term. A matched closed subterm has no free names contributed by surrounding binders, since all fillings are closed.

**Comparing marks.** Choose i,j distinct, large enough that neither λu.eᵢ nor λu.eⱼ is β-equal to any Aₖ. Each parameter excludes at most one index by confluence and the distinct normal forms. Use P(eᵢ) and P(eⱼ). The extra way to split a mark in §2 would use an entire passive slot as its vacuous right binder. The choice of indices excludes it. More generally, if the opposing mark is P(W) for an arbitrary W and sits above the mark being followed, its left child Ω has no marked subterm. Its right child has an unused binder and hence can only be a whole slot in a split frame. A whole slot contains no distinguished mark of that frame. Thus this orientation does not need freshness of W. A slot **above** the whole mark remains possible, even with the freshness exclusions. For instance a passive slot at λq.q (Ω P(eᵢ)) can cover the entire displayed expression. At such a slot we take the whole corresponding subframe as a display and use the reduction path of the slot. This is precisely the case requiring the descent in §3. A direct meeting of two whole marks still requires equivalent contents.

It follows that the finite test of §1 remains valid for G satisfying (1), allowing nonzero passive entries, provided the return frames are passive at all their nonzero slots. More precisely, one can declare every entry with an abstraction reduct passive everywhere, require (1) for these names and require passivity on each chosen return skeleton for them. Extra entries not in G are allowed. If the given operator starts with reducts as fillings, use a β-equivalent operator with the written entries **before constructing the seed**. From then on retain the actual forward path of every slot from its written entry. No conversion is used to reset a cost during descent. Take i large enough to avoid also the finitely many contents classes in the returns and the finitely many initial positions in the list. If a second index is needed take j with the same exclusions. Project a collision as above. The projected subframe remains passive, so the proof of §3 continues until it produces an impossible initial display.

One can also stop at any passive entry that has a reduct λv.B with v unused. Such an entry needs no return. If a display were reached from it, confluence would preserve a display in an abstraction with unused binder. No marked frame of this shape exists. A whole slot is unmarked and an exterior binder uses its variable. For example this covers arbitrary constant abstractions in passive positions, however their bodies compute.

## 6. What finite count forces without any returns

Keep (1), using only names that actually occur in G. Write C for the class of H I, I = λx.x. Under finite fixed count at least one parameter Aᵢ has a stronger property than visibility. There is **one** λI expression B(a,z) with the following properties.

* Every parameter name and z occur. The indicated parameter names remain passive. The input z is never an immediate function in any open reduct.
* Every z occurs at the end of an application L z, with L having free names only among a and L =β R G(a) as an **open** equation. The same is true in every reduct of B, with at least one occurrence left.
* For every closed t, B(A,t) =β Aᵢ. In particular Aᵢ is represented by a λI context using the parameters and one or more copies of the fixed class C.

The last assertion allows several occurrences of the same parameter. This is one fixed expression for all t. The conversion of B(A,t) to Aᵢ has not been asserted with t free.

**Why the whole application survives.** We give the syntax invariant in detail. Fix a set of background names, a term Q over them, and an input name z outside them. The guarded terms are built from variables other than z, ordinary application and abstraction (renaming binders fresh), and complete applications L z as follows. Ordinary syntax may use locally bound names, but the free names of L must be background names. In each line below U has only background names and U =β Q.

1. L is R U.
2. L is (λg p.T) U where T has free names only among g,p, is guarded for input p with background {g} and base g, and T =β g (R g p).
3. L is λp.T where T has only background names and p, is guarded for p with the given background and base Q, and T =β Q (R Q p).

The clauses are inductive on finite syntax, since the tests on T concern proper parts. In each case L =β R Q. In particular L contains no z and the applications protecting different occurrences of z are disjoint.

The grammar is preserved by substituting for background names with expressions on a new background, updating Q at the same time. This follows by induction, keeping p and g fresh. Clause 2 changes only U. Clause 3 uses induction for T, and all displayed conversions persist under substitution. Renaming the input works in the same way. Substituting a guarded term for an ordinary local variable also preserves guarding. That variable is absent from each L, so this substitution only affects the ordinary syntax.

Check one β-step by induction on the guarded expression and the indicated proper parts. In ordinary syntax a root contraction uses the local substitution fact. A complete application L z is never itself a binder, so cannot supply a binder across that boundary. Reductions in U preserve its conversion. Unfolding R in line 1 gives line 2 with T literally g (R g p). Reductions in T in lines 2 and 3 preserve the inner invariant by induction. Supplying U to the first binder in line 2 gives line 3 by the background substitution fact, since U =β Q. Finally contracting (λp.T) z in line 3 opens the guarded T with its input renamed z. These are all cases. Starting with Q = G(a) and M(a,z) proves the assertion for that seed. The λI property independently ensures that at least one z survives.

**Finding B.** Choose distinct i,j as in §5, now also excluding P(eᵢ) and P(eⱼ) themselves from the parameter classes. These marks are rigid and pairwise inequivalent, so only finitely many further indices are excluded. Under finite count join H P(eᵢ) and H P(eⱼ). Lift each path to an open reduct of M(a,z) as in §5. In the first one, follow a surviving occurrence of z down the comparison. The first opposing parameter catching it is a whole closed slot and must be a **strict** ancestor of that occurrence by the extra exclusions.

Take B to be the corresponding subexpression of the first open reduct. It has no free names from surrounding binders because its filled term matches a closed slot. Every z in B has its immediate parent inside B. Thus B contains complete applications L z and is itself guarded. Each L is λI and converts to R G(a), also λI. Two convertible λI terms have the same free names, by confluence and preservation of free occurrences. Hence L uses every name in G. Passivity follows by restriction to the subexpression. The guard and λI arguments apply again under further reductions of B.

Write Aₕ for the parameter caught on the other side. Replacing each reduced parameter leaf in the first frame by its initial term gives B(A,P(eᵢ)) =β Aₕ. With the parameters filled, every L t in B has class C for every closed t, by the single-class conclusion of §5. Replacing the disjoint applications proves B(A,t) =β Aₕ for all closed t. The argument even permits independent closed choices at their separate occurrences. This proves the claim with parameter index h. If the list is empty, the required collision is already impossible.

## 7. Exact inputs inside a parameter

Continue under the hypotheses of §6, with h as there. Let Dⱼ take j successive complete developments, with D₀ the identity. For any positive k, one can choose a **single** open expression N(z₁,…,zₖ) such that for every V =β Aₕ and every list of k closed written terms T₁,…,Tₖ,

    V →* Dⱼ(N)[T₁,…,Tₖ]             for every sufficiently large j.     (2)

Every designated input still occurs, as a **whole argument** of some L with L =β H after the other inputs are supplied. Every original parameter also occurs as a separate leaf Dⱼ(Aᵢ). These conclusions refer to the indicated construction of the target. They do not assert that a position can be uniquely recognized from unmarked syntax. One threshold suffices for any finite collection of requests. It may depend on the collection.

**Nesting.** Start with B from §6, using z₁. At a chosen occurrence of aₕ insert a fresh copy of B using z₂. Continue inside the latest copy until k copies have been used. Finally fill all remaining parameter names by A. This gives N. The innermost copy still uses every name in G. From inside out, after **any** closed instantiation of the inputs each inserted expression has class [Aₕ]β. Hence the result has this class too.

Consider the open development of N with its k inputs kept as names. No step crosses a filled parameter boundary. For a passive position this follows from §5, with all the other fillings viewed as leaves. For a zero position it also holds for an inserted copy. That copy has no abstraction reduct even with its inputs free, since substituting closed inputs would give an abstraction reduct in the class of a zero. The zero property is invariant under β by confluence. These arguments apply recursively to the copies. Inside each skeleton the guarded application proof and preservation of every free name still apply. A complete development on the filled term acts separately on the skeleton and all the fillings. Indeed contracting a pre-existing exterior redex substitutes already developed arguments. A new redex at the boundary could only arise from an abstraction in operator position, excluded above. Thus each layer uses the same j, including the literal Dⱼ(Aᵢ) at the leaves. For a call L zₛ in any layer, filling its background by the developed children and supplying the other inputs gives L =β H, since those children have the original parameter classes. This proves the assertions about the target.

**Exact syntax.** We use the one-input fact of [A144, §4](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/8114b204558cfcb90df1fb94a07859d2596de88c/notes/literal-coverage.md#4-exact-instances-of-one-open-term). If m(x) has one β-class of values on all closed zeros, each representative V of that class reduces to Dⱼ(m)[T] for every sufficiently large j at any given closed T. To recall why, join m[Z] with V for zero Z and complete the parallel rounds from m[Z]. Development separates over a zero filling, so V reaches an instance of an open reduct of m with a reduct of Z. The property of being an available filling here is computably enumerable and persists by forward reduction of every copy. The [normal-code argument](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/8114b204558cfcb90df1fb94a07859d2596de88c/notes/literal-coverage.md#2-a-test-using-four-normal-arguments) therefore supplies every written T. The open reduct advances to every sufficiently late development. This last step uses reduction inside substitution and does not develop T.

For multiple inputs set πₛ = λv₁…vₖ.vₛ and put m(x) = N[x π₁,…,x πₖ]. Its whole closed range has class [Aₕ]β by nesting. Each x πₛ is neutral and normal, so Dⱼ(m) is exactly Dⱼ(N) with the same substitutions. Apply the one-input fact at λb.b T₁ … Tₖ and reduce only the selector applications. Each gives its literal Tₛ. This proves (2). Taking the maximum of finitely many thresholds gives the finite version.

**Consequence.** If for each parameter one can choose a representative and a closed term it never generates, then F has infinitely many fixed classes. The term may depend on the parameter. Indeed (2) with k = 1 contradicts this at h. In particular the conclusion applies when each parameter has a normal form, under the hypotheses of §5. No return certificate is needed for this argument.

One may in particular ask for V itself as any of the Tₛ. This forces a separate literal V in addition to the developed parameter leaves. The argument has not replaced those **other** leaves by their original terms. This is the difference between (2) and the return required by §3.


## 8. Cutting away both sets of marks

There is another consequence for the class C of §6. It has a representative that is a λI expression on the **original parameters alone**, with their passive positions respected. No mark or extra constant is needed. In fact one can start from any representative of C and reach a term with this shape, allowing reducts of the parameters as leaves.

Join the two marked solutions used in §6. Advance the join, if needed, to a common reduct with the prescribed representative. Keep the two frames at the resulting term. Take the outermost positions among the union of the two sets of parameter slots, counting equal positions just once. They are disjoint. Every mark on either side is covered by a slot from the opposite side by the comparison in §5. At every selected position use one of the available slot labels.

Outside the selected positions only ordinary syntax remains. For any remaining binder, its bound variable occurred in the original frame and cannot be lost by cutting out closed subterms. Thus the exterior expression is λI. To check passivity of a retained slot, look at the frame that contributed it. Splitting names first is harmless. The new exterior comes from this frame by collapsing other subtrees to fresh names, leaving the chosen occurrence untouched. Any violation at that name would replay on refilling the other subtrees. A binding inside a collapsed region cannot contain the retained occurrence, and the removed regions have no free local names. Thus every chosen passive occurrence stays passive. Replacing the reduced leaves by their written originals gives the asserted representative by conversion.

The cut works with the same parameter list on both sides. It does not produce a fixedness equation on the free parameter names. In particular a larger slot of one frame might have replaced a subtree with several smaller slots of the other. The collision gives a conversion involving the particular fillings at that position.

**Boundary.** A finite count for a presentation in §5 would therefore require both the plain fixed representative and the repeated exact returns of §7 inside some parameter. The linear saving in §3 uses the literal list on every returning branch. A display in §7 may contain arbitrarily advanced copies of the other parameters, including the returning one. Whether the two necessary conditions together force an impossible return, or admit a finite example, remains open. The argument gives no classification of finite sizes greater than one.
