# What can normalization hide before substitution?

17 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7817027447) · [Projection](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7817132203) · [Three](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7817179933) · [Whole fields](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7817367239) · [Review](../reviews/normal-inputs.md)

**Replacing any number of disjoint normalizable terms by their normal forms in a context can cost at most three extra choices in a display of the gate Q D.** Three are sometimes necessary. The context, its arguments and the whole term need not normalize. The same bound applies to an entire list field even though its body never normalizes, under an open presentation hypothesis (§4).

The obstacle in [Earlier releases](earlier-releases.md) was a display which moved through arbitrarily many substitutions before taking a stored value. The new result controls all the substitutions at once when the program in storage can normalize before they are performed. We also give an implementation and an example showing why the choice of free parameter matters. These results restrict the possible source of an unbounded loss. They do not classify all fixed points. [TLCA 25](../research/problem.md) remains open.

## 1. A projection for any literal target

Use finite untyped λ terms and pure β. Decorate them with an inert unary constructor □. An **internal** reduction is β, also inside □, with no contraction across □. Equivalently write □a as k a for a permanently fresh free variable k. Call a decorated term normal when it has no internal redex. Erasure drops the decorations. The notation below for putting boxes on a term allows repeated boxes at any nodes.

**Finite target set.** Fix a literal term R. Make a finite set by putting at most one box at each node of R in all possible ways. For those decorations which have a normal form take the erasure of that normal form. Denote the set by L(R). No algorithm for deciding which decorations normalize is required. Repeated boxes do not change the set, since reducing inside them commutes with merging adjacent boxes and a nonempty run blocks exactly the same redexes.

If disjoint subterms Yᵢ with normal forms Nᵢ are filled into a context C, then

    C[Yᵢ] →* R      implies      C[Nᵢ] →* R′ for some R′ in L(R).

This works under binders, where the surrounding names must be held free in normalizing each subterm. Open substitutions **after** normalization are also allowed. For example write W[t/x] by applying λx.W to t. In using the implication from a substituted input to a substituted output we will explicitly guard the substitution, so a detour via an application cannot introduce a spurious earlier stop.

### Crossing an edge

Besides internal steps permit

    (□ⁱ(λx.a)) b  ↝  □(a[x := □b])                               (i ≥ 1)

at any position. Its erasure is an ordinary contraction. Every reduction of an erasure lifts to internal and crossing steps, by inspecting the operator root at each redex.

A simultaneous crossing relation also allows recursive crossings in the two components of this rule before the displayed substitution. Include ordinary structural rules on variables, applications and binders. A simultaneous crossing erases to a forward reduction, by working inside first. It preserves internal normality. The substituted argument has a box at its root so cannot create a new internal redex. The result has one too, protecting the context.

**Projection.** If a term crosses and also takes an internal parallel step, the crossing result takes an internal parallel step to a simultaneous crossing of the internal result. Induct on the crossing. Ordinary application and binder cases are structural. At an internal root contraction use the substitution lemma for simultaneous crossings, proved by induction with fresh binders. At a crossing root the internal step must preserve the application, boxes and binder. Apply the induction hypotheses to the body and operand and substitute the latter parallel step, still under its box. This proves the square even for nested copies. Iterate along any internal reduction.

Consequently if the original term has a normal form, the result of a crossing does too and its normal form is a crossing of the previous one. At an internal step the normal form is unchanged by confluence. To prove the finite-target claim put one box on the operator of each application in the outside context, leaving the selected subterms undecorated. The internal normal form erases to C[Nᵢ]. Lift the path to R. The normal form at its end now gives R′ and the sequence of erased crossings gives the required reduction.

### Keeping an arbitrary common reduct

Write → for an internal step in this paragraph, ⇒ for an internal parallel step and ↝* for any finite sequence of simultaneous crossings. Given a mixed path m to n and m →* p, there are x,y with

    p →* x ↝* y ←* n.

Furthermore **any** x →* x′ can be used instead, with y →* y′. The latter assertion follows by the projection square, one crossing at a time. We do not require a normal form here.

Write a* for one full internal parallel development. A simultaneous crossing from a to b gives one from a* to b*. Indeed full development commutes with substituting a boxed argument, developing it once as well. No application with that argument at its head becomes an immediate redex. A crossing also leaves unchanged whether the root is an abstraction. These facts prove the assertion by induction, using closure under substitution for an ordinary root contraction.

Induct on the mixed path. Start with x = y = p. For a new crossing at n project along n →* y and append the resulting crossing. For n ⇒ n′, the [strip lemma](../formal/FrontierResearch.lean) gives n′ →* v ⇐ y, whence v ⇒ y* by the [parallel triangle](../formal/FrontierResearch/FastestPoint/Development.lean). Take x*,y* as new witnesses.

**Open substitution.** Suppose W reduces openly to a normal form N. In W replace each free parameter by its desired value with a box at the root and on the operator of every application inside the value. Such a replacement is internally normal, even for a divergent value. At the resulting instance of N the entire term is internally normal, since none of the substituted terms can provide a binder across its box. Apply the projection above. For any reduction from Wσ to a literal R **the actual Nσ** reduces to an element of L(R).

## 2. Three choices suffice at the terminal

Use the [list and gate](earlier-releases.md#2-the-list) with closed normal generators f,g and normal first address t₀. Recall

    B[x] = λa.f f g a t₀ (a x) (g f g a t₀),
    Q = λe.e I e,          D = λi r a.i f f g a t₀ (a (i Q r)) (i g f g a t₀),
    P = Q D,               P →* B[P].

A display of depth h follows h wrappers in successive finished fields and reaches literal P by reduction. There is no reduction restriction on the other slots. A holder a x in a field travels intact under exterior reductions, up to work in x. It is retained in a finished continuation by [the list reading](finite-without-return.md#reading-a-finished-forest). The field binder stays and the body at its local variable has no weak head form.

**Every member of L(P) has a display of depth at most three.** We check the branch through the old wrapper. There are two copies of Q in the written expression Q D, the first operator and the one in D. Their boxes can differ. Both D and Q are already normal. Ignore boxes wrapping an entire expression when working inside it.

* If the initial application is blocked, erasure gives P. Otherwise a Q acting on a decorated D produces D I D with the possible boxes from the two occurrences of e and the inner application. If the first D cannot take I, erasure finishes one opening and gives the next P.
* If D takes I but cannot take the second D, normalization can work under the remaining binder r. On the old path it can advance I Q r at most to r I r. Erasure and supply of D give a field with old argument reaching either P or D I D. The latter needs at most one more choice.
* If both applications succeed, work at the old slot inside the field. The I there either leaves the inner Q blocked, in which case erasure can stop at P, or passes that Q to its argument. That argument is the **same decorated D** as in the initial application of this round, possibly with more boxes at its root. A blocked D cannot go through the two applications again.

After one complete field the next Q is the one internal to D. If a second field is completed, that internal Q is still the same. If its next call on D is possible without a root block on D, the very same decorated call recurs inside a permanent old wrapper. It would recur indefinitely, precluding internal normalization. More formally reduce that call to the field containing itself. If it had a normal form, the full field would have the same one, containing a normal form of the call strictly inside it by wrapper persistence. This contradicts size. Thus at most two fields are completely installed this way, with at most one more choice for a partially opened call. The case blocked at r cannot first occur after two fields since the first D would then have to consume I a third time.

These arguments allow completing the old path first. Exterior steps, also under the remaining binder r, erase to ordinary work around the permanent wrapper. One can keep its payload as a variable while joining the exterior to a finished field. Reductions in a closed payload need never be continued merely to finish the exterior.

**For a whole display**, mark the selected P after exhibiting the h wrappers in one nested term. In a boxed normalization of that term the selected application lies in a closed payload of the last permanent wrapper, or at the root if h = 0. Its own boxing must normalize. Normalizing it first and erasing gives the same old route with that normal form at the end, up to independent exterior completions. It follows from §1 that a display of depth h before simultaneous normalization yields one of depth at most h+3 afterwards. This statement also holds for Wσ and Nσ in the open substitution case.

## 3. Three are necessary

Take the list with the always negative selector in [Earlier releases](earlier-releases.md), so the raw prints give S and there is no display from S or any raw print. Put a variable z at the indicated positions.

    Q′ = λe.e I (z e),
    D′ = λi r a.i (z f) f g a t₀ (a (i Q′ r)) (i (z g) f g a t₀),
    Y = λz.Q D′,                      C[y] = y I.

C[Y] reaches P by clearing all z guards after substituting I. Write B′ for B with z guarding the same two heads f and g. The normal form of Y is

    λz.B′[B′[(z D′) I (z (z D′))]].

Indeed the first Q gives the first field with Q′ D′. This gives a second with Q′ (z D′). The last Q′ can still fire. All further openings are blocked. Substituting I and clearing the guards gives B[B[D I D]].

An earlier display cannot do better. The outer two binders are present after applying C and its initial pending I cannot meet D. Projecting the head guards of either stage in front of any competing display merely gives the ordinary stage and terminal with the same old argument. A fresh departure cannot reach P. The terminal (I D) I (I (I D)) cannot reach Q D, since its immediate operator reduces to D I with two leading binders, incompatible with Q. After these initial steps its only possible first field is the ordinary opening with old P up to guards and inner reductions. Thus the least depth is three. The [literal replay](../experiments/normal-inputs/trace.py) uses ordinary λ syntax, with z represented by the outer binder.

## 4. A whole generic field

Let n be a free address and x a free old input. Assume every address at n and its successors and every corresponding raw print have normal forms **at this free address**. Assume also that finishing an open field works in the ordinary way by front and terminal blocks. This holds for the normal six-argument and four-argument generators of §2, since they do not inspect the address before exposing the next group of arguments. Suppose

    W(n,x) =β λa.H(n,x,G(n))                                       (1)

openly. W need never reduce to that literal term. Supply a closed address t and an arbitrary closed input X. Use any specialization for which the usual list rules and the normal indices apply. Then

> If W(t,X) has a display with first choice followed by h more choices, there is a display of depth at most h+3 from X or from a raw print at t or one of its successors.

**Proof.** Take an open common reduct in (1). Substitute boxed values as at the end of §1. Lift the given display from W(t,X) to a mixed path ending at a decorated display n′. Apply the common-reduct projection, taking p to be the boxed instance of the open common reduct. The internal reduct obtained on this side is still an instance of an open reduct of the right side of (1), since the substitutions were internally normal and boxed at their roots.

Continue that open reduct to a finished forest and normalize all its indices and payloads, keeping n,x free. For existence use the [cofinal waves](finite-without-return.md#cofinal-finite-forests) from the literal field. Each wave expands each existing stage and terminal by a full block, extends full development inside existing arguments and can normalize the newly introduced data. The parallel triangle gives a continuation to enough such waves. Alternatively finish first and then normalize the payloads independently. There are only old x and raw prints up to reduction. In the boxed instance all these payloads and indices are now internally normal.

By the last assertion of the projection lemma we have a sequence of simultaneous crossings from this finished instance to some v with n′ reducing **internally** to v. On the finished side the crossings can occur only inside payloads and indices. The only boxes were inserted there and each exterior application retains its unboxed operator root. Thus every payload in v is still internally normal. On erasure each is a reduct of X or an actual raw print.

On the display side the first selected wrapper survives. Its occurrence in v is an exterior wrapper of the finished side. To check the location, erase boxes. The local head a cannot occur inside any closed payload, generator or address. A proper stage prefix can reach a binder and a stage or tail has no weak head form, unlike a wrapper with its rigid free head. Thus the whole marked application must be at an actual wrapper position. Its selected argument is now internally normal. It was reached by internal reductions of a boxed display with h choices, so §2 supplies the bound. This proves the assertion. If starting with a depth-zero display one may first open P and take its old slot to obtain a one-choice display.

**Several layers.** In (1) one may also take any fixed finite nesting of generic fields with separate free addresses, ending in a free old argument. Normalize the data at all layers, leaving only the nested old fields unfinished internally. For a route through these layers, apply the same matching at each old choice until a first departure or the innermost argument. There is a single application of the terminal bound at the first such payload. Nothing is charged for passing each of the earlier fields. This requires an open presentation of the nesting and a displayed prefix long enough to make the indicated choices.

## 5. Normal programs and the parameter problem

Use the spine indices tⱼ = λh.h I … I with j+1 operands, iterating s(n) = λh.n h I. Install

    V(t) = t I C f g t I

and likewise for U with its own C. This notation means that the occurrences of f,g in the generator template are the variables p,q before installation. The closed C can contain any desired finite controller on parameters p,q,t. Write C = λp q t i.M′, replacing each application A B of the controller M by i A′ B′ recursively, with i fresh. Then C is normal and C p q t I reduces to M. In particular fixed-proof checking and decoding do not by themselves require leaving reducible applications at a free address.

With n free, sʲ(n) I normalizes to n I followed by j further identity operands. The application is still neutral. The operands f,g,C,I are normal, and the separate index argument normalizes too. Thus the hypothesis holds at every successor. The moving stage in [Earlier releases §2](earlier-releases.md#2-the-list) could not work here with one open slot β-equal to this V(n) as a function of n. For any specialization of such a slot a depth-zero hit would force an installed display at depth at most three by §1–2. More generally §4 rules out a cheap first choice in **any** spelling of the open field when both X and every installed print have sufficiently high minimum. This does not assume a bound on time spent reducing the spelling before the choice.

### A failing implementation

Normality at a free address does not imply normality at every other generic presentation of the allowed addresses. For a concrete failure use ordinary Church inputs and the right successor

    s(t) = λh x.t h (h x),       T(i) = λh x.h (i h x),
    e(t) = t (λ_.I) I.

Take the normal form of T(Church zero) as the initial address. Directly s(T(i)) =β T(s(i)) by reducing under the binders to the same syntax. At sʲ(n) for free n, e stays neutral after normalization. But e(T(i)) →* I openly. Use e(t) C f g t I with a normal C as above. For example take C = λp q t i.i M (i Z₀ Z₀ F (i Q D)) t as in [Earlier releases §2](earlier-releases.md#2-the-list). Use the same tests on Church indices and put t I I in front of the test in M, keeping t last. Use e(w) for the reader guards. Thus C is normal and the front gives A(t,z) at t = T(i) before testing. The moving-stage construction therefore works at the free parameter i, putting T(i) in the stage and passing s(i) to the stored child. At the open join the child indices have the indicated common reduct, and the closed reads are unchanged with zero-based address j encoded by Church j+1. The unbounded loss survives. The hypothesis of §4 at the new parameter fails because A(T(i),z) retains the nonnormal z in the read branch behind the still neutral i I I.

This bypass cannot simply be copied to the spine guard. If a term A with free parameters has A I =β I openly, and some closing substitution gives a positive spine numeral, its closing substitutions giving such numerals have **only one possible arity**. Indeed the open head run must expose a binder rather than call a free variable. Under that binder the head run must reach a variable. Otherwise supplying I could not give I. Its head must be the bound variable since a free head would block the open calculation on I. This head has fixed arity on all substitutions. This observation concerns the guard only. It does not prove open normality of the entire expression at a different parameterization.

### Remaining gap

Is the three-choice estimate, or **any fixed constant**, available for the spine implementation at all parameterizations giving unboundedly many different indices? A free-headed expression can have nonnormal operands even if its closed numeral instances normalize. And even a positive answer needs a way to analyze **arbitrary closed fixedness proofs** which may work directly at closed addresses. No approximation by a lift of every fixed spelling to an open program is assumed. [Printer prefix](printer-prefix.md) shows the danger of that assumption on a related list.
