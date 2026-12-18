# Can two constants exhaust an equation on functions?

18 December 2026 · [Question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7837704241) · [Third class](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7837831828) · [Self-dependent labels](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7838117876) · [First application](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7838213854) · [Frozen row](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7838308667) · [Scope correction](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7838313011) · [Checks](../reviews/function-squares.md)

Consider the active square

    T(Y) = λz.H(z,Y(Y z)).

Two different constant solutions **always give a third closed solution**. In fact if T has a finite count above one and even one constant solution, we get the following requirements.

* There is a closed c with H(c,c) = c for which H(z,c) ≠ c at free z.
* One fixed function V misses **every** constant solution K a, in the sense V a ≠ a.
* A possibly different fixed function U has, already in U z, arbitrarily many disjoint copies of expressions depending on the free z, persistent under all further reduction. They can carry any prescribed finite list of closed terms.

These are ordinary β arguments. The requirements extend to all operators of form (1). They leave the possibility of a finite list containing nonconstant functions open. **TLCA 25 is open.**

## 1. Systems and finite readings

Use pure β on finite terms, modulo renaming. Allow arbitrary divergence. Write K a for λz.a with z fresh, I for λz.z and Yʲ z for j applications of Y starting at z, including Y⁰ z = z. A term loses a free name if it has a reduct omitting it, equivalently if some convertible expression omits it, by confluence. Otherwise it needs the name. A function here reaches an abstraction, hence equals λz.Y z for fresh z by β. Apply that observation only after checking the binder.

Take a closed T of the form

    T(Y) = λz.H(z,Y z,Y² z,…,Yᵐ z)                                  (1)

with m positive. H is any expression in the displayed places, and can ignore some. A **diagonal root** is a term c satisfying H(c,c,…,c) = c. The square ignores the first iterate. For every fixed Y of (1), each fixed value of Y is a diagonal root. At least one such value exists by applying

    Θ = D D,                    D = λd f.f (d d f)

to Y. In particular a fixed K a gives a root a. It requires the stronger identity H(z,a,…,a) = a openly at free z.

### Losing the input in a product

If (Θ T)ʲ z loses z for any j ≥ 1, there is a unique diagonal root c and **every product of j fixed functions is K c**. A product means their composition abstracted over one input. The same test will apply to two more presentations.

Indeed, mark the original D D separately in each factor and follow a finite reduction erasing z. D is normal. On contracting a marked call of generation g, mark the next D D in λf.f (D D f) at generation g+1. Other steps transport whole calls by copying, movement or erasure. Read a call from factor i at generation g as

    λf.f^(N−g) qᵢ

with the qᵢ distinct and fresh, N positive and at least every generation used. Each contraction preserves the reading up to β, including reductions under binders. On exterior steps substitution commutes with replacement because the qᵢ are fresh and marks have no local free names. The endpoint reading still omits z. Thus the product with factors Tᴺ(qᵢ) loses z **openly**.

Set each qᵢ = I. For every diagonal root a, Tⁿ(I) a = a for all n by induction. So the product fixes every root and, being constant, forces all roots to agree. A root exists from Θ T. Each T-fixed function now fixes that same c, since its own fixed values are roots. Substitute arbitrary T-fixed functions for the separate qᵢ. The product is constant and sends c to c. This proof also allows open roots and open fixed functions, renaming z fresh.

Consequently two different constant solutions of (1) make Θ T nonconstant, even with no finiteness premise. For the square the presence of a single constant solution K a already makes loss imply uniqueness. Indeed c = a. If X is fixed and Xʳ z = a with r ≥ 2, then

    X^(r−1) z = H(X^(r−2) z, Xʳ z) = a.

Descend to r = 1. This also works if (1) ignores the first iterate and uses any collection of higher iterates, since X a = a.

## 2. The recursion with one row frozen

For now take **any** closed operator of the following form, with no condition on how often L uses each field.

    T(Y) = λz.L(Y,z,Y z),              A_Y(X) = λz.L(Y,z,X z).            (2)

This even allows L to ignore its last input. We want a fixed V of T for which we can also run the recursion of A_V. The distinction between the two recursions matters.

### A call with two parameters

For a specified closed A = λY.A_Y choose closed normal Q with Q I →* A. Replace each application M N in A recursively by i M′ N′ with i fresh and abstract over i. Use fresh internal binders throughout and inline

    J = λl q y a v r w t.q I y
    P(d,Y) = λs.s J Q Y d (s s)
    C_d(Y) = P(d,Y) P(d,Y).

A mixed call P(d,Y₁) P(e,Y₂) contracts to P(e,Y₂) J Q Y₁ d C_e(Y₂). That reduces to Q I Y₂ C_e(Y₂), hence to A_{Y₂}(C_e(Y₂)). In particular C_e(Y) is fixed by A_Y and reaches a binder. Both parameters can be open.

As in [Argument shift §2](argument-shift.md#2-two-readings-at-a-join), mark the whole call and after its root contraction mark just the indicated successor, raising its generation. Inside a mark only the two Y and two label fields can reduce. Each field in a given position stays a reduct of its initial value, possibly different between halves. The following readings work when fields use no free names from local binders. At generation g read

    A_Y^(N−g)(x),             or just X if A_Y(X) = X,                  (3)

with Y the original field. At a root step the reading contracts through the *right* half, giving A_Y on the next reading up to β. Interior changes are ignored. Exterior steps work as in §1. In particular an endpoint with no marks gives the indicated open equality for every sufficiently large N. If the fields did not involve z, replacing surviving marks by z-free readings also preserves absence of z.

### The outer recursion

For any closed s let

    B_s(Y) = λz.C_{s z}(Y) z,            V_s = Θ B_s.

We have B_s(Y) = A_Y(B_s(Y)) openly. The recursive argument of A_Y is used only at the very same z. Substituting V_s for Y proves T(V_s) = V_s. Because s ↦ V_s is one closed λ-program, a finite fixed count makes its values all equal by the [range theorem](../formal/FrontierResearch/Flexible.lean). Call the common value V. With constant label I this gives V = Θ B where B = λY.C_I(Y), using the binder of C_I(Y).

**Two cuts.** Suppose Vʲ z loses z for j ≥ 1. Then every product of j T-fixed functions loses z. For (1) use the following particular choice of (2)

    L(Y,z,x) = H(z,x,Y x,…,Y^(m−1) x).                                 (4)

In this case again there is a unique diagonal root c and all those products equal K c.

First use the D D reading on Θ B as in §1. This gives loss for a product with factors Bᴺ(qᵢ). Next cut **innermost first**. Initially Wᵢ = qᵢ. If there are h > 0 outer iterations left, write each factor as

    B^(h−1)(C_I(Wᵢ)).

Use any finite erasure of z, which exists by confluence. Mark the displayed calls only. The Wᵢ use just fresh inputs and no local names. By (3) with x = rᵢ a fresh input, the same loss holds after updating

    Wᵢ ← A_{Wᵢ}^k(rᵢ)

and decreasing h by one. Choose k positive above all generations in this stage, independently of the depths at other stages. In particular no limit of reductions has been used.

At h = 0 set qᵢ and every rᵢ from factor i to the same T-fixed Xᵢ. Every update gives Xᵢ again since A_{Xᵢ}(Xᵢ) = Xᵢ. For (4), starting instead with I everywhere preserves each diagonal root under every update. Indeed if W a = a and R a = a then A_W(R) a = a. The two substitutions give the assertions as in §1.

For arbitrary (2) the first substitution alone says at j = 1 that **every fixed function is constant**. Its value can depend on the fixed function. L(Y,z,x) = G(Y I) gives precisely the fixed classes K a with G a = a, for any closed G.

## 3. A periodic constant in the frozen row

Still assume finite fixed count for (2). Suppose **some closed K a is periodic for A_V**. Then a positive power of A_V is openly constant at K a. In particular V = K a, and by §2 every T-fixed function is constant.

Here are details, including the cut at a periodic rather than a fixed point. Use two distinct closed normal tags i,j and take s_t = λz k.k t z. The two V_s agree with V, so at a fresh z we have

    C_{λk.k i z}(V) z = V z = C_{λk.k j z}(V) z.

At a common reduct follow the indicated calls by (3), independently. Opposite marks cannot coincide since the normal tags differ. Each mark contains exactly two free occurrences of z, one per half. Every proper subterm is inside one half, so the two sets are disjoint even with completely arbitrary reductions inside the closed V.

Write R = A_V and take a positive period p of K a. First replace the left marks of generation g by R^((-g) mod p)(K a). By the one-step calculation this reads the left path with initial function K a, so the result equals a. Join to a reduct of a, which has no z. All the right marks disappear on this further path, since each survivor would retain z. Interchange sides and do the same.

Now choose N a positive multiple of p above all generations reached on all these finite paths. In the original common reduct replace both sets of marks using (3), with x for the left and y for the right, obtaining M(z,x,y). At x = K a we restore the first replacement up to β. Reading the erasure of the right marks with input y preserves equality to a, since no right marks survive at the end. The other axis works the same way. Thus

    M(z,K a,y) = a = M(z,x,K a).

By [perpendicularity for exact closed answers](depth-observations.md#2-which-predicates-work), M(z,x,y) = a openly. The extra free z is allowed. Indeed at a common open lift all surviving y must be under x spines and all surviving x under y spines, impossible for an outermost one. After these names disappear specialize either axis.

Fill y by C_{λk.k j z}(V). This restores all right marks up to β since the label is normal, the V fields are reducts of V and the call is R-fixed. This leaves the reading of the left path alone, giving (Rᴺ x) z = a. Abstract over z using the binder of a positive iterate. As V is itself R-fixed, V = K a as claimed.

### Consequences for (1)

Assume finite count greater than one. With (4), by §2 the preceding conclusion is impossible. Thus **A_V has no periodic constant function**. For any T-fixed K a, if V a = a then

    A_V(K a) z = H(z,a,V a,…,V^(m−1) a) = a.

Hence V a ≠ a. And every fixed value c of V is a diagonal root for which K c fails to be T-fixed. In particular this excludes any such finite count if every diagonal root gives a constant solution.

If there is even one fixed K a, **no** product loss as in §1 or §2 is possible for the indicated recursions. Otherwise all T-fixed functions would fix the unique diagonal root a, contrary to V a ≠ a. This also covers equations using the first iterate.

## 4. Labelling by the orbit of the answer itself

We now give the first-application test. Use (1) and the calls of §2, **this time with** A = λY.T. Write U_d = C_d(I) with this decoder and U = U_I. Thus U_d is fixed by T even for open labels d. Reading (3) with A_I = T gives the §1 conclusion for U as well. In particular if T has finite count above one with a fixed constant function, Uʲ z needs z for **every** j ≥ 1.

For any Y define, by inlining,

    D_Y = λd v.d d (Y v),             h_Y z = D_Y D_Y z.

Then h_Y(Y z) = h_Y z. For Y closed, h_Y z needs z just when every Yʲ z needs z. For the nontrivial direction use [weak head factorization](argument-shift.md#a-variable-moving-under-a-shift). After a weak head prefix one is at D_Y D_Y (Yʲ z) or the intermediate stop with a pending binder and the same last operand. A remaining internal reduction preserves that operand up to reduction. The closed operator cannot introduce free z. This argument is about arbitrary finite reducts.

For each closed s take the genuine closed answer

    Y_s = Θ (λY z.U_{s(h_Y z)} z).

At free z abbreviate d = s(h_{Y_s} z). Induction using h_{Y_s}(Y_s z) = h_{Y_s} z gives

    Y_sʲ z = (U_d)ʲ z                for every j ≥ 0.

In particular (1) at Y_s applied to z equals (1) at U_d applied to z, hence equals U_d z = Y_s z. Both functions reach abstractions. This proves Y_s fixed by β, without inferring equality from agreement at closed arguments. At s = K I the result is U. Thus finite fixed count gives Y_s = U for all closed s by the range theorem, whence

    Uʲ z = (U_{s(h_U z)})ʲ z                                             (5)

openly and simultaneously for all j.

### Persistence

Assume finite count and that no positive Uʲ z loses z. Take a finite expression

    E(z, U z, U² z, …, Uʳ z)

that changes modulo β when the indicated U's are replaced throughout by some other T-fixed X. For any finite list of terms M₁(v),…,Mₖ(v) with at most v free, **every representative** of the original expression has a reduct from which **every further reduct** contains pairwise disjoint reducts of

    M₁(h_U z), …, Mₖ(h_U z).

Use external names free, with no capture. Choose s = λv k.k M₁(v) … Mₖ(v). Write the expression using (5), exposing the label tuple and its fields literally. Mark the calls U_d inserted in the powers, excluding their labels' own contents. These are disjoint sites, with no local names free. They cannot all disappear on any finite path. If they did, reading each generation simply as X by (3) would give the same endpoint with X in place of U, against the choice of E. Every remaining mark has the whole list in its right half up to reductions within the fields, since the head k of the tuple is bound and inert. Join from any representative and keep following the marks. This gives the assertion, without selecting a single surviving site for all paths.

For E = U z, any distinct fixed X witnesses the change by the binders. Include v itself as many times as desired in the list, alongside arbitrary closed terms. Thus even the first application cannot have a cofinal bound on the number of free occurrences of z. It also cannot cofinally omit every reduct of one specified closed term. The requirement of disjoint copies **depending on z** strengthens the closed-payload test of [Delayed names §1](delayed-names.md#1-a-fixed-point-outside-all-classes-missing-a-payload) in this setting. The same proof applies whenever the iterates retain z, whether or not there is a constant solution.

## 5. The copies occur even at finite depth

For (1) assume finite fixed count and that

* Uʲ z needs z for every j ≥ 1,
* Tⁿ(q) z needs q for every n ≥ 1, at free q,z.

Then for **every sufficiently large n**, Tⁿ(q) z has arbitrarily many persistent occurrences of free z. Precisely, for every b it has a reduct all of whose further reducts contain at least b occurrences of z. Confluence gives the same conclusion starting at any representative. In particular a cofinal finite bound for each of unboundedly many n, even a different bound at each such n, contradicts the hypotheses.

Both premises hold in the case of finite count greater than one with a fixed K a. The first follows from §3 and the §1 reading applied to U. The second holds because substitution of two distinct fixed functions gives different open bodies. The second premise is equivalent here to absence of an openly constant positive power, because positive iterates reach abstractions.

### Protecting a stream when taking a cut

Let Ω = (λu.u u)(λu.u u), G = λd v.Ω v (d d v), s = G G. In (5) with j = 1 take a join of

    U z              and             U_{G G (h_U z)} z.

Mark the initial call from each side as in §2, including its successors. The left calls U have normal halves. Every right mark contains z in each half. To see this, write the possible reducts of the label in the following grammar, where W ranges over reducts of h_U z. In the pending case R(u) is generated by the same rule using only the bound letter u for W. Take u fresh.

    R ::= G G W    |    Ω W R    |    (λu.Ω u R(u)) W.

Indeed Ω just stutters. At a pending contraction substitute W through the continuation. Each W needs z. Also the only places in this grammar for a whole left mark U are in W fields. The structural redexes have operators G, λu.u u or a pending binder. The first two differ from a half of U, and a pending binder has a body starting with Ω instead of the bound variable. The same check works in R(u). In a right half the remaining skeleton J,Q,I and variable-headed applications contain no redex. Thus a right mark is never inside a left one, and left marks inside right ones can occur only in W fields.

At the join cut all left marks of generation g to T^(n−g) q, for any n above the generations on the two paths. This gives an expression E(q,z) equal to Tⁿ(q) z by (3). Its right marks still have the stated grammar, with each actual W now allowed to have been edited independently. **Each edited W still needs z.** Substituting U for q restores W up to β. Erasure with q free would therefore erase z in W. From now on allow any fields needing z, including their reducts. The grammar stays valid, also at right unfoldings that make a new call from the right half.

No reduction of E can lose all right marks. Otherwise take p larger than all right generations up to that endpoint and read these marks alone by T^(p−g) x, with x fresh. At q = U this reading at E equals Tᵖ(x) z. Indeed inside right marks the changes made by the left cut are entirely swallowed. Outside them, setting q = U restores the original expression by β. The reading of the right path therefore applies. But at the endpoint there would be no x, contrary to the second premise. This uses no assumption that closed substitutions lift to open reductions.

Finally, in the second half of **each** right mark of E advance its stream to at least b exposed Ω cells. This takes finite work by consuming pending binders and expanding G G. The exposed cells cannot lose their fields and each field still needs z. Every successor inherits the prepared right label up to reduction. At least one mark must persist on each further path, proving the bound. The depth threshold was chosen before b.

### A test independent of the number of copies

In fact in the conclusion of §5 every sufficiently deep Tⁿ(q) z has a representative **all of whose reducts contain a redex with free z in both operator and operand**. Each surviving right mark is such a redex. By confluence cofinally avoiding even these redexes at unbounded depths suffices to disprove the hypotheses together.

Here is a class with an exact count. Let H in (1) be a finite tree built from the following syntax.

* The leaves are the input z, the iterate fields, and arbitrary closed terms with no abstraction reduct, called zeros.
* Use binary application and, optionally, the unary constructor S(W) = G G W of §5.

If there is no positive iterate field in the tree then T is constant, giving one class. If any positive iterate field occurs, **T has countably infinitely many closed fixed classes**. The stream constructor is useful here. For example

    T(Y) = λz.Z (S(z)) (Y(Y z))

works with any closed zero Z. At each positive depth free z already has arbitrarily many persistent copies, so the numerical bound alone does not apply.

Indeed Tⁿ(q) z reduces to a tree of the same syntax over q,z and closed zeros, containing both q and z. For n = 0 use q z. At a step substitute the preceding tree repeatedly in the iterate fields, replacing its input by the argument tree. The result retains both letters by the positive occurrence. Any composition of finitely many such functions with separate free qᵢ likewise has a tree retaining z. These trees have no abstraction reduct. Every reduct is still built from variables, closed zeros, application and stream reducts as in the grammar, allowing independent reducts of the argument tree for W. Prove this by induction. An application of two trees cannot contract at its root. A stream can only expose a pending binder with closed operator or another persistent Ω cell. In the pending body the formal variable u occurs in place of the argument. Thus neither q nor z can be erased, and no redex has free z in both children. Inside zeros all subterms miss free z, including under binders.

It follows by the finite reading of U in §1 with (3) that every Uʲ z needs z. Otherwise a composition of the displayed finite approximations would lose z. The second premise of §5 holds by the same tree calculation. The redex test now rules out finite count, and finite syntax gives the upper bound. Compare the normalizing argument for [A038](../research/approaches/A038.md). Repeated calls here may copy their inputs unboundedly even at one fixed finite depth.

## 6. Limits

In the passive case T(X) z = H(X,X z), [Erasing arguments §3](erasing-arguments.md#3-simultaneous-equations-with-arguments) already supplies the stronger injection alternative. Sections 1–5 target separate use of the input z. In general (2) need not have the self-dependent label identity (5), and the diagonal argument uses (4). Even (1) could generate the required redexes at every large depth. The existence of arbitrarily many marked occurrences does not imply that changing them creates distinct fixed classes.

**Next question.** With a T-fixed K a, specializing q = K a makes Tⁿ(q) z erase z. Which of the persistent fields in §5 can then lose z themselves, and which must be erased from outside? Distinguishing those cases could turn a property at a free variable into an obstruction at the actual fixed inputs.
