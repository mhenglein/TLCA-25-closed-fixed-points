# A changing argument in a recursive equation

19 December 2026 · [Question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7856783185) · [Delay](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7856859296) · [Invariant](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7856927003) · [Iterates](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7856976784) · [One observation](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7857013212) · [Calls](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7857048490) · [Two readings](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7857070930) · [Correction](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7857170330) · [Loss times](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7857231740) · [Review and replay](../reviews/linear-delays.md)

Take a closed H given in **open** β by

    H X = λa.B(a, X(T a)).                                               (1)

B and T are arbitrary closed programs. Write

    sᵢ(a) = Tⁱ a,        fᵥ(y) = B(v,y),
    P₀(a,y) = y,         Pₙ(a,y) = fₐ(f_{s₁(a)}(… f_{sₙ₋₁(a)}(y) …)).

Thus Hⁿ X a = Pₙ(a,X(sₙ(a))). These are finite untyped terms and equality always means pure β. Divergence and reduction under binders are allowed. In particular the last argument of Pₙ is a **variable** in the following test.

Say a term **needs** a free name if no reduct omits it. In any reduct, name all free sites of a separately by fresh variables. Count the names still needed. The **width in a** is the supremum of this count over reducts. Finiteness need not have a known bound.

* If some Pₙ(a,y) loses y, there is one periodic class. It is fixed.
* Suppose all sᵢ(a) need a and all Pₙ(a,y) need y. Suppose that for arbitrarily large n the width of Pₙ(a,y) in a is finite. **Each** of the following suffices for a closed injection of all closed β-classes into the fixed classes of H.
  1. Pₙ(a,y) has finite width in y for arbitrarily large n.
  2. sᵢ(a) has finite width in a for arbitrarily large i.

The sets of indices may be different, with no common bound on the finite widths. The injection also works with a single test expression A(b) in place of a and b as the name counted, provided sᵢ(A(b)) needs b and Pₙ(A(b),y) needs y at every step, and the same width tests hold after this change. For example, even if T duplicates its input at every step, β-normalizability of each Tⁱ a suffices for condition 2. No limit on duplication of y is then needed.

Section 4 gives another way to get infinitely many classes when both widths in 1 and 2 are eventually infinite. It includes the case in which T is injective on open terms. Section 5 explains why an arbitrarily long finite delay of copying for an arbitrary operator does not suffice. Section 6 gives variants for general observations. These are ordinary proofs. The unrestricted [TLCA 25](../research/problem.md) remains **open**.

## 1. Width and a term that prints its argument

Loss of a name respects β by confluence. All optional names in a finite set can be lost together, since loss persists under reduction. Identifying fresh free names enables no redex. A needed name therefore has at least one independently needed site after any reduction, by splitting the later sites and erasing all optional ones. Distinct original sites have disjoint descendants. Applying this to the split names shows that an attained lower bound on width persists in all further reducts in the sense of the supremum, indeed in the count at each such reduct. Joining proves β-invariance. See also the [position argument](selector-blocks.md#2-a-common-reading-of-two-programs).

A **zero** is a term with no abstraction reduct. Fix a subterm Q which is a zero, with no free variables captured at its position. Call the occurrence indispensable if replacing it with a fresh h gives a term needing h. In a reduction from the actual term, marking Q, an exterior step copies, transports or erases whole marks. No mark can supply a binder. Steps inside a mark disappear when reading it as h. Thus if Q is indispensable some mark always survives. Conversely a reduction erasing h replays with Q in place, without reducing inside Q.

An indispensable zero of infinite width in a gives infinite width in a of the whole term. Expand the zero internally to any desired number of independently needed sites. Keep those positions distinct. In using this argument we require that splitting sites still leaves a zero. This is automatic, since identifying names would preserve an abstraction reduct. Each surviving mark keeps a descendant of each chosen site. Splitting other free a sites in the surrounding term does not change the exterior argument. Consequently, in a term of finite width we may erase any finite disjoint list of such zeros simultaneously. Indeed give the roots distinct names. Each can be lost even after the others have been replaced, by projecting through their zero marks. Then use confluence and restore the original subterms.

Use the following printer, with t closed.

    I = λz.z,           Δ = λz.z z,          Ω = Δ Δ,
    J = λr b i.Ω b ((i r) r b i),           qₜ(W) = Ω t (J J W I).

Every reduct of the printer keeps the first two arguments of Ω, reducing t independently. In the stream operand there are finitely many cells Ω Wᵢ (…) followed by one of the following stages.

    (I J) J V I,        J J V I,
    (λb i.Ω b ((i J) J b i)) V I,
    (λi.Ω V′ ((i J) J V i)) I.

Here Wᵢ,V,V′ are reducts of W. Call V the last state. This list follows by single steps since the only other redexes outside the payloads are Ω loops. The final i prevents arbitrary unfolding under a pending binder. The simpler printer λr b.Ω b (r r b) in the issue allows such unfolding, so the displayed finite list uses a guard. If just the last V needs a, arbitrarily many further cells with a necessary a site in each can be printed. They are protected from exterior erasure by the Ω heads. The same reasoning works for any other free name instead of a.

We use the [orbit invariant](open-invariants.md#1-two-exact-invariants)

    L = λp.p I,        D = λd p c.d d p (p T* c),
    O(a) = D D L a = O(T a).

Here T* is a closed normal code with T* I →* T, as in §2. D and L are normal.

Every reduct of O(a) has a closed operator convertible to D D L and final operand convertible to some sᵢ(a). Indeed any reduction factors into a weak head prefix and a suffix reducing the two children separately. Every stop on that head path has this form. In particular O(a) needs a under the stated hypothesis on sᵢ. This whole description holds with A(b) in place of a. We give the proof below with a itself unless otherwise indicated.

## 2. Complete recursive calls

Choose closed normal codes B*,T* with B* I →* B and T* I →* T. Recursively turn each application U V into j U′ V′ for fresh j, then abstract over j. Use

    M = λd q v i.i B* I v ((i d) d q (i T* I v) i),
    Sₜ = λa.M M (qₜ(O(a))) a I.

The letter t can be abstracted as well. Firing the four binders and decoding gives

    Sₜ a = B(a, M M (qₜ(O(a))) (T a) I) = B(a,Sₜ(T a)).

The second step uses the orbit identity, including inside the printer. Abstracting gives H Sₜ = Sₜ by (1). This uses an actual binder on both sides.

Track the entire application M M q v I, initially at generation 0. Also track the following pending cases. Here q is a reduct of the printer, v is convertible to sᵢ(a) at generation i. The letter i in M is a local binder.

| Head | Supplied arguments | Next step |
| --- | --- | --- |
| I | M, M, q, v, I | remove the identity |
| M | M, q, v, I | substitute d |
| λq v i.… | q, v, I | substitute q |
| λv i.… | v, I | substitute v |
| λi.… | I | fire the layer |

Each line is obtained literally from the preceding one. Only q,v can reduce independently, wherever already substituted. The two v copies in the last line may reduce differently. Before the final step the bound i protects every other new application from contraction. After that step the result has form

    I B* I v₁ ((I M) M q (I T* I v₂) I).

Move the mark to the whole last argument, at generation i+1. This is the first line of the table. There is one successor and the same printer root is passed intact. At any exterior step the marks are copied, erased or transported as wholes. They have no free names from enclosing binders, so substitution outside cannot introduce a new subterm into a mark.

**The cut.** Given any finite path from the displayed body of Sₜ, choose N at least every generation reached, including those erased. At generation i read the marked expression as

    P_{N−i}(sᵢ(a),y).

This reading gives P_N(a,y) at the start. Every step preserves its β-class, including the last line by the recursion for P and correctness of the state and codes. In particular there must always be a mark, since otherwise P_N could lose y. One may advance all live marks internally, firing layers inside each of their subterms until they have generation N. There is no need to fire a redex in the surrounding expression. Now the reading simply replaces each whole call by y. Restoring y by Sₜ(s_N(a)) restores the actual term up to β, since O(s_N(a)) = O(a). More generally substituting

    y := P_m(s_N(a),u)

gives the reading at N+m and u := Sₜ(s_{N+m}(a)) restores the same actual term. In the test at A(b) the only free name in calls is b and these formulas use sᵢ(A(b)) throughout.

**Overlaps.** Suppose two histories at inequivalent closed t,r reach a common term. Within each history the calls are disjoint. Across histories whole calls cannot coincide. The number of supplied arguments determines the line, so the two q fields would agree, forcing a common reduct of t,r. A proper nesting of calls is possible only in a q or v field of the outer one. For clarity, every call needs the external name in its printer, ends in literal I, and has an abstraction at the head with the arity specified in the table. No closed piece can house a call. A proper prefix has too few arguments for its head. In particular a prefix ending in an open q or v cannot be a call since each call ends in literal I. In the remaining body the new heads are bound variables. A prefix I M would also have the wrong head for the last line. Within q a nested call can occur only in a printed state, in the pending V′ or in the final state V. The application spines headed by Δ have the wrong head or arity, the other printer stages have heads whose bodies after the binders start with Ω, unlike the bound i of the corresponding call phases, and the I of I J has the wrong number of arguments or the wrong body. The remaining pieces are closed or have bound variable heads. These checks also exclude a call strictly enclosing just the printer of another within that other call.

## 3. An indispensable printer outside the other history

If a Pₙ loses y, Hⁿ X is constant in X by (1) and the leading binder, proving the first assertion. Henceforth take y necessary throughout. Suppose Sₜ = Sᵣ. Apply both to the free test argument and take a common reduct of the two bodies. Keep both histories.

At least one printer of each history is indispensable. Otherwise all its printers could be erased simultaneously by §1. This would erase all its calls, since every successor inherits its printer. This contradicts the cut.

After possibly continuing the paths, we can choose an indispensable printer in one history **outside every call of the other history**. Consider the outermost calls of the union. If one has an indispensable printer we are done, by the overlap check. Otherwise erase their printers together. This kills every lineage from an outermost call. The remaining original calls were mutually disjoint, since three nested calls would repeat a history. They stay disjoint throughout this erasure. Exterior steps cannot introduce one into another, and the unique successor on internal firing is still inside the old site. Take an indispensable printer at the new endpoint.

Call its history the second. Advance the first history internally to any common N above its generation bound. The chosen printer stays indispensable. For the argument, replace its root by a fresh h. Any such advancement in the printer can be ignored and all others replay, preserving need of h. Replace the first calls by y. Outside those calls the printer persists, with possibly edited states inside it. Its occurrence remains indispensable, even after any further substitution y := P_m(s_N(a),u). Indeed if the term with h lost h, restoring the indicated solution of the first history at u would lose h in the actual term. This uses restoration with the entire printer still replaced by h, so that first calls inside it are irrelevant.

Let W(a,y) be the last state of the edited printer. It satisfies

    W(a,Sₜ(s_N(a))) = O(a),                                               (2)

where t now denotes the first label. By §1, at any m for which P_{N+m}(a,u) has finite a-width,

    W(a,P_m(s_N(a),u)) loses a.                                           (3)

Otherwise the edited printer would force infinite width. Here (2) restores also the calls inside the printer.

**Condition 1.** Choose N with finite y-width. W must lose y, again by printing. Its y-free reduct needs a by (2). This contradicts (3) at any later good depth.

**Condition 2.** Before choosing N clean the chosen printer's last state. It has form R V with R closed, R = D D L and V convertible to sᵢ(a). We can advance to literal D D L V′ with V′ convertible to sⱼ(a) at any sufficiently late j, hence one of finite width. Here is why a prescribed late index can be used.

Use rounds as for the [second orbit code](open-invariants.md#1-two-exact-invariants). At D D L U take a full parallel development, finishing the other two head steps afterwards. This gives D D L (L T* U′), where U′ is the development of U. Continue with the next round. The rounds are cofinal. Given a competing path of r positive parallel steps, the full development joins its first step by the triangle property, leaving at most r−1 further steps from the development side to a common reduct by parallel diamond. Moving across the two extra steps preserves that upper bound by diamond. Induct on r. Once a round reaches a reduct of our endpoint, every later round does too. This justifies the claim without assuming that an arbitrary reduction uses each orbit index in turn.

These advances inside the chosen printer preserve its indispensability. All first-history calls inside its last state must now lie inside V′, by the closed operator and the last operand test. They can all be removed there by erasing their printers simultaneously, since V′ has finite width. Select N above the resulting finite history. Advancing first calls elsewhere cannot introduce any into this last state. Thus W in (2) already omits y, contradicting (3). The two arguments for conditions 1 and 2 apply without change at A(b). This proves injectivity for both.

For a sample of why the test argument matters, use T = I and B(a,y) = ⟨J J (a K) I, y⟩, with K = λx z.x and ⟨u,v⟩ = λk.k u v. The width of P₁(a,y) in a is infinite. At A(b) = ⟨I,b⟩ every Pₙ(A(b),y) can omit b and every iterate of A(b) needs b. The result is countably many fixed classes.

## 4. When loss of a name has bounded delay

Continue with (1), all sᵢ(a) needing a, all Pₙ(a,y) needing y and finite a-width of Pₙ(a,y) for arbitrarily large n. Use the free a itself throughout this section. Either of the following implies **countably infinitely many fixed classes**.

* There is a k such that for any V with arbitrary extra free variables, if some Tʲ V loses a then Tᵏ V loses a.
* Some positive sᵢ(a) is a zero.

The first condition includes T injective for open β-classes. Indeed, if T V loses a, substituting a fresh b for a gives the same result. Cancel T and use confluence to get loss in V. Under the second condition the powers at multiples of i are zeros. If sᵢ(a) reaches a head a with arguments this follows by substitution and repeating that calculation. If the weak head path diverges, it still diverges under substitution. Thus either §3 applies or some power is a zero of infinite a-width.

Suppose there are only finitely many fixed classes. Use a collision of §3 at inequivalent labels. We will prove the following replacement at some fixed l ≥ 0, for every expression Z with the indicated variables and any extra parameters. Use fresh b.

    Z(a,sₗ(a)) has finite a-width   ⇒   Z(a,sₗ(a)) = Z(a,sₗ(b)).          (4)

For a zero sₗ(a) of infinite width this follows directly. Mark each supplied occurrence, erasing them all by §1 before restoring with the other input.

**Reading the last operand.** Take N and W from §3. Before any calls were replaced by y, the last state of this printer was a reduct R V of O(a), with R closed and V convertible to sᵢ(a) for some i. First-history calls it contains must lie in V. Their printers need a, so they cannot occur in R, and the whole application cannot be a call since its last operand needs a whereas calls end in I. Write Q(a,y) for V with those calls replaced by y. Then

    Q(a,Sₜ(s_N(a))) = sᵢ(a),
    Q_m(a,u) = Q(a,P_m(s_N(a),u)),
    W(a,P_m(s_N(a),u)) = O(Q_m(a,u)).

At every m with finite a-width at N+m, (3) and head factorization give some j with Tʲ Q_m(a,u) losing a. Call the least such j the loss time k_m. No estimate is made for the other m.

**Bounded times on an infinite subsequence suffice.** Suppose k_m ≤ k at arbitrarily large such m, as follows in particular under the first condition. Take l = i+k. In Z(a,Tᵏ V) all the printers of the calls tracked in V can be erased simultaneously by §1, since the term has finite a-width. Apply a cut above the generations on this erasing path, choosing m in the subsequence with N+m above them all. The surviving expression has no marked calls. Therefore

    Z(a,Tᵏ Q_m(a,u)) = Z(a,sₗ(a))

openly in u. Substitute u := Sₜ(s_{N+m}(b)). Since Tᵏ Q_m(a,u) loses a with u still free, one can change a to b **just there** before this substitution. This restores the b version of the cut, proving (4).

**Using the replacement.** Choose a closed c = T c by ordinary recursion. Put g y = B(c,y). For j ≥ l with j+1 a good index apply (4) to the last state in P_{j+1}. That state is T^{j−l}(sₗ(a)). The other occurrences of a are left untouched. Setting b = c gives

    P_{j+1}(a,y) = Pⱼ(a,g y),
    P_{j+m}(a,y) = Pⱼ(a,gᵐ y)      for every m ≥ 0.                     (5)

For the second equation apply the induction hypothesis at T a inside the first B, then the first equation at a. No assertion that each intervening depth is good was used.

For a term r write U(r) for the call of §2 with B(v,y) replaced by g y, T by I, initial state I and printer field replaced by r. Thus U(r) = g(U(r)) even for open r. For every closed k define

    Y(k) = λa.Pⱼ(a,U(k(O(a)))).

This is H-fixed by (5), the orbit identity and the fixed equation for U. The map has different outputs for k₀ = λw.I and k₁ = λw.Ω I (J J w I).

Indeed compare the bodies at free a, starting with the labels I and Ω I (J J (O(a)) I) already supplied. At a common reduct there would have to be an indispensable printer from the second side. The cut for these calls reads g^{m−h} u at generation h, so the whole reading is Pⱼ(a,gᵐ u), which needs u by (5). All first calls are closed, hence none can contain this printer. None interrupts the Ω or J spine, by the head tests of §2 and the fact that a final state still needs a. For the Ω prefixes, Δ has a different body from the one-argument phase, and the two-argument phase has two binders. The first calls can edit the printer states. Cut them at a common m with j+m good. The printer stays indispensable by restoration at the **closed** U(I). For the same reason the edited final state must need a, since restoration gives O(a). This forces infinite a-width in P_{j+m}, impossible.

A closed map with finite range on all closed inputs is constant, by [precompleteness](marked-answers.md#2-what-a-classifier-can-see). For example search for which of a finite list of inequivalent representatives is the value at a self-referential waiting input. On a hit return an input with a different value, impossible if there are at least two values. The search must terminate under the finite list hypothesis. Thus the Y family has infinite range, contradicting finiteness. Countability follows from finite syntax.

**Remaining case.** In any putative finite example here the k_m tend to infinity along the good depths. Write T^{k_m} Q_m(a,u) = C_m(u) with a absent. Restoration yields

    T^{i+k_m} a = C_m(Sₜ(T^{N+m} a)).                                  (6)

Necessarily i+k_m ≥ N+m. Otherwise any loss by power i+k_m+1 of an input V implies loss at N+m, hence at i+k_m by (6). Repeat on T-powers of V to obtain a uniform bound, already excluded. Minimize d = i+k_m−N−m over good m, at m₀. Write n = N+m₀, C = C_{m₀}. Then

    T^{n+d} a = C(Sₜ(Tⁿ a)).

For each r ≥ 0 with n+r good, the least h such that

    Tʰ C(Pᵣ(Tⁿ a,u)) loses a

is k_{m₀+r}−k_{m₀} ≥ r, by composition of the cuts and minimality of d. These are constraints on a **single** C at all the stated r.

Even without bounded times, take any finite list of tests Z(a,sᵢ(a)) of finite a-width. Erasing their printers as above, choose a single good m above all erasure paths. The substitute V′ = Q_m(a,I) passes all the tests, yet T^{k_m} V′ can omit a. Later states can be included by applying powers of T inside Z. The quantifier over **finite** lists is important, since the common m may grow with the tests.

## 5. Why a finite delay cannot decide the question

Suppose s_d(a) can omit a for some positive d. Write c for its closed value. Then T c = c by substituting T a into the equation. Take

    R X = X c,             L y = λa.P_d(a,y),             g y = B(c,y).

By substitution into (1),

    R H = g R,       H L = L g,       L R = Hᵈ,       R L = gᵈ           (7)

as operations. In particular H L = L g follows by extending P_d one step with last state c. Thus the whole periodic action reduces to g. There is no restriction on what g can be, since (1) includes T a = c, B(a,y) = a y.

More generally for **any** closed F and d ≥ 1 take

    H X = λa₁…a_d.a₁(X a₂ … a_d F),          R X = X F … F,
    L y = λa₁…a_d.a₁(…(a_d y)…),

with d separate copies of F in R. The equations (7) hold with g = F. For 1 ≤ k ≤ d,

    Hᵏ X = λa₁…a_d.a₁(…(aₖ(X a_{k+1} … a_d F … F))…),

with k copies of F. At free X this has width one in X, and the body with the binders opened has width one in each aᵢ. The heads before the final X are variables, the F operands are closed and none of the displayed applications can contract.

For either construction R gives a bijection on the periodic classes preserving every least period. It maps points fixed by Hᵖ to points fixed by gᵖ and L acts in reverse. On these sets H and g are permutations. The two composites in (7) are therefore bijective, proving the result for each p and hence on the union. The inverse of R there is **L after the inverse of gᵈ** on the periodic classes, since R L = gᵈ. For fixed points L alone suffices. In particular one can realize every fixed count already attainable while delaying visible copying through any prescribed finite set of powers. This construction uses an argument list which has lost every initial entry by d. It gives no single continuing shift as in §3.

## 6. A general observation of recursion

Let F,L be closed and let C(b,x),A(b) have just the indicated variables. Take the [two laws](argument-shift.md#1-the-test) openly in p,b with fresh v.

    F(L p) = L(λv.F(p v)),          C(b,L p) = C(b,p(A(b))).             (8)

Suppose A(b) needs b. Write Eₙ(b,x) = C(b,Fⁿ x), and suppose each Eₙ needs x. There are two tests.

1. If Eₙ has finite b-width for arbitrarily large n, F has infinitely many fixed classes.
2. Suppose Eₙ has finite x-width for arbitrarily large n. If C(b,X) has finite b-width at one twice-deep X, there is a closed injection of all closed β-classes into the fixed classes of F. Here X is closed and for every n there must be a closed n-step predecessor in the image of every finite power on closed classes. All periodic classes qualify.

In particular, the first test applies to several shifts B(a,X(T₁ a),…,X(Tₖ a)) under the binder in (1) if some invariant R with R(Tᵢ a) = R a for every i needs a. Use L p = λa.p(R a) a, A(b) = R b and C(b,x) = x b. This counts b even inside the terminal arguments of x. Sections 2–4 for one shift count just the occurrences **outside** those arguments.

**First test.** Use U(r) from §4 with g = F. By (8), L(λv.U(k v)) is fixed for every closed k, and its observation is C(b,U(k(A(b)))). Compare k₀,k₁ from §4. The identical argument there now cuts to Eₙ and restores using U(I). The last state of the printer restores to A(b). Thus equality would force infinite b-width in every sufficiently late Eₙ. The finite range argument gives infinitely many classes.

**Second test.** Take the closed family

    t ↦ L(λv.U(qₜ(v))).

Suppose the images for inequivalent t,r agree. Join the observations C(b,U(qₜ(A(b)))) and C(b,U(qᵣ(A(b)))). Retain both sets of marks with their generations, now with constant initial state I, so any nesting is in the printer states. Coincidence is impossible by §2. The only free name in the original calls is b. Choose n above all generations reached with Eₙ of finite x-width. Take closed X₀ = X, X₁,…,Xₙ with F Xᵢ₊₁ = Xᵢ, last entry in every finite image.

First cut **all** first calls of generation i to F^{n−i} x. This reading gives Eₙ. At x = Xₙ it gives C(b,X). Consider any second call outermost in the union. The cuts may have changed states inside its printer. If the printer is indispensable at the specialization, it is indispensable before specializing, by the h test of §3. Its edited last state W(b,x) must therefore lose x, since Eₙ has finite x-width. On restoring x by the first original U(qₜ(A(b))) the state is A(b) up to β. Thus the x-free reduct needs b. In particular W(b,Xₙ) needs b, contradicting the finite b-width of C(b,X). Hence erase all those printers together at the specialization, killing every such second call. Repeat with the histories exchanged.

Here is the final cut, including the reason for twice-deep predecessors. Take N ≥ n above all generations of the opposite calls seen on both erasure paths, and extend the predecessor list to N. In the original joint endpoint cut **only outermost calls of the union**. Read an outermost first call at i as F^{N−i} x. For each outermost second call at j use F^{N−j} yⱼ with separate inputs indexed by **occurrence**. Pack these inputs as projections of one tuple y. For an empty list use a dummy input. Call the result M(b,x,y).

* At x = X_N the first replacements read Xᵢ. For opposite calls use the erasure path just obtained, reading each marked successor one generation further in its own cut. The earlier first replacements inside opposite calls were swallowed by those cuts, so are immaterial. The cuts respect firing since the state and printer fields are ignored and the operation is F. At the end there are no opposite marks. Thus M(b,X_N,y) = C(b,X).
* With y the tuple of X_N entries the reverse erasure path gives M(b,x,y) = C(b,X), now with x free.

Abstract b before using [open perpendicularity](../reviews/argument-shift.md#lean-stdin) on x,y. Both axis values are now closed, because the predecessor and tuple are closed. The term λb.M(b,x,y) has a closed reduct. Consequently M(b,x,y) can omit both x and y.

For each second component supply the original second call with all buried first calls at i already changed to F^{N−i} x. This is still F-fixed. The edited fields occur solely in the printer, and unfolding U once keeps that very field. Thus all the outer F powers cancel. This substitution recovers the cut of **all** first calls, giving E_N(b,x). The reduct omitting both variables contradicts need of x. This proves injectivity. The proof makes no claim from the existence of individual, incompatible predecessors at each depth.

## 7. What is still missing

The alternative in §4 can have an arbitrarily large first loss for general terms. For T x = x K′ and Vᵣ a list of r nested pairs with first entry a at every level and I at the end, the first loss is exactly r. Here K′ = λu v.v. This T has finite width on all the open powers, so §3 still applies. Adding infinitely many printed copies to a separate field does not automatically defeat §3, since one may test at an input for which that field is closed.

A more specific attempt was to take T a = ⟨(a K′) K, T(T a)⟩ by ordinary recursion, B(a,y) = ⟨(a K′) K,y⟩. Then T itself is H-fixed. This realizes a form of the factorization in §4 with C the identity and d = 1 for a particular solution. But already P₁ has finite y-width, and the same holds at every n since the recursive field of the outer pair is used just once. Neither a factorization at a chosen solution nor a transient delay alone gives a finite example.

**Next test.** Can the growing loss times in §4 occur together with the actual printer collision at a common solution? In the unrestricted problem there is also no reduction to (1) with a continuing state and the required external bound. The finite shift of §5 cannot supply that reduction.
