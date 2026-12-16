# Losing an argument at one observed point

16 December 2026 · [Question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7785403883) · [Reset](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7785477788) · [Variable](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7785565963) · [Shift](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7785686727) · [All shifts](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7785762406) · [Overlap](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7785840482) · [One loss](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7785879058) · [Open test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7786027001) · [Checks](../reviews/argument-shift.md)

A changing argument can obstruct a finite count even if the operator uses it **outside** the recursive calls. For example, take any closed L and set

    F x = λa.L a (x (a I)),                  I = λx.x.

Suppose some closed periodic X of F has X b convertible to a closed term for fresh b. Then either a positive power of F sends a free variable to a closed class, or there is a closed injection of the entire closed β-quotient into the fixed points. No equation saying that F sends constant functions to constant functions is required. We can even use a single observation of X b that loses b, with the constant conclusion then applying to the observation.

The homogeneous count follows already from [Erasing arguments](erasing-arguments.md). The test here concerns one hit without the open preservation premise there. It gives a further necessary condition on a proposed finite example. It does not classify all operators. **TLCA 25 is open.**

## 1. The test

All terms are finite, with equality by pure β. A term **loses** a free name if a reduct omits it, equivalently it is convertible to a term omitting it. Otherwise the term needs the name. Use these definitions for divergent terms too. An equation with free names holds in open syntax.

Let F and T be closed. Take expressions H(b,x) and A(b) in the indicated variables. Assume these two equations with p,b free, using fresh v.

    F(T p) = T(λv.F(p v)),             H(b,T p) = H(b,p(A(b))).             (1)

Assume A needs b. A closed X is twice deep if for every i ≥ 0 there is a closed Y with Fⁱ Y = X and Y in the image of every finite power on closed classes. All periodic classes qualify. Suppose

    H(b,X) loses b                                                        (2)

for one twice-deep X. Here are two sufficient conditions on A, either one enough.

* For some m, every reduct of A(b) has a further reduct with at most m free occurrences of b.
* There is a closed normal D such that every reduct of A(b) has a further reduct containing no copy of the two-half call of §2 whose two labels each contain both D and free b. Require the exclusion for arbitrary labels, allowing different labels in the two halves.

There is a third condition in §3. Under any of the stated conditions, **either**

    H(b,Fⁿ z) has a closed reduct for some n ≥ 1, with b and z free,       (3)

**or** there is a closed injection of all closed β-classes into the F-fixed classes. Thus failure of (3) under the hypotheses gives exactly countably many fixed classes. The two outcomes can coexist, for example with H constant and F x = λa.x a at the identity shift. In (3) the value equals that of (2), by taking an n-step predecessor. In particular (3) gives the same value at every point having an n-step predecessor.

If H(b,Fⁿ z) merely loses b, (3) follows directly at that n, for n positive. Indeed take a reduct M(z) omitting b. By (1) iterated, H(b,Fⁿ(T p)) is convertible both to M(T p) and to M(p(A(b))). The former omits b. If M needs z, the latter needs b. The application p(A(b)) at a fresh head p cannot supply a binder, so a reduction lifts with z free, up to internal reductions in copies of A. Every surviving copy still needs b. This proves the claim. The point of (2) is that initially no such loss is given on open iterates.

## 2. Two readings at a join

Use the [bare calls](replication-rate.md#1-calls-and-two-ways-to-use-the-input) with a closed normal code Q for which Q I →* F. One can recursively replace each application M N in F by j M′ N′ and abstract over j. Put

    L₀ = λd q a v w r.q I,        P_d = λs.s L₀ Q d (s s),        U_d = P_d P_d.

Names internal to P and L₀ are fresh for the written labels. A mixed call P_d P_e contracts to P_e L₀ Q d U_e and reduces to F U_e. Also U_e = F U_e, so every mixed call with this right label is fixed. The labels may be open.

In the bounded case let r = m+1 and D = I. Under the second condition take its D and r = 1. Use r separate copies of v in

    d(t,v) = λk.k D t v … v,            Y(t) = T(λv.U_{d(t,v)}).

Equation (1) makes every Y(t) fixed. Assume Y(t) = Y(u) for inequivalent closed t,u. We derive (3).

**Marks.** By (1) take a join of H(b,U_{d(t,A(b))}) and H(b,U_{d(u,A(b))}). On each side separately mark all copies of the indicated U inserted for the input. A mark starts in generation zero. Its only internal reductions away from the root are within its two labels. At a root step keep the new U at generation one higher, dropping the mark on the rest. Exterior steps copy, move or erase whole marks. In particular the marked application cannot supply an abstraction to a surrounding redex. Its only possible free name is b, kept free throughout. Each surviving half contains the chosen D, a reduct of the corresponding closed tag, and r reducts of A(b), each still needing b.

At the join the two sets of marks have no coinciding sites since at such a site t and u would have a common reduct. A proper nesting must be inside a copy of A(b) in a label. Indeed the heads k and s are variables, the other label data are closed, and a contained mark needs the free name b in each half. Advance every A field of every outermost mark to the promised further reduct. In the bounded case any surviving nested mark alone would have at least 2r occurrences of b. In the second case it is expressly excluded. Multiple copies can be advanced independently since the surrounding tag head is bound and uncontracted. Thus we may take the two sets disjoint, with the marks still tracking the actual reductions. This is why a bound on a cofinal set of reducts suffices. One small initial spelling would give no such guarantee.

**Reading a history.** Let p₀ bound the generations reached on the two paths. Choose X₀ = X, X₁,…,X_{p₀} with F X_{i+1} = Xᵢ and last entry in every image. Read each first-side mark of generation g at the endpoint as X_g. The changed term represents H(b,X). Indeed at an unfolding a changed right-hand side reads F X_{g+1} up to β, and all other steps commute with the reading or take place in ignored labels. By (2) this changed term reduces to one omitting b. Track the untouched second-side marks on this path. All must disappear, since even one surviving mark retains b. The same holds with the sides exchanged.

**Cutting.** Now choose N ≥ max(1,p₀) at least the greatest generation seen on either additional path too. Extend the history to N. In the original joint endpoint replace all first-side marks of generation g by F^{N−g} x and all second-side marks of generation j by F^{N−j} y. Denote the result by M(b,x,y). With x = X_N the first replacements are the earlier X_g up to β. The second replacements respect the erasing path, since an unfolding reads F applied to the cut one generation later. At its end there is no surviving copy to replace. Accordingly

    M(b,X_N,y) and M(b,x,X_N) both have closed reducts.

By [open perpendicularity](erasing-observations.md#3-one-finite-image-suffices-for-the-a137-obstruction) M(b,x,y) itself has a closed reduct. This applies in the presence of b, as checked with the actual substitutions in the [Lean test](../reviews/argument-shift.md#lean-stdin). The proof pulls both specializations back to the open term, joins them and uses the two different hidden heads to conclude that all substitutions give literal equality at that reduct.

Set y = U_{d(u,A(b))}. This restores every second-side mark up to β by fixedness and congruence, even with its labels independently reduced. What remains reads the first path with just the cuts on that side, giving H(b,Fᴺ x) up to β. Thus (3) follows. This proves the injection when (3) fails.

## 3. When the calls can overlap

Suppose now X is periodic. Let Θ be the least equivalence on closed terms containing β, compatible with application in both arguments, and identifying every U_d with every phase of X, for **closed** labels d. This is an auxiliary relation. No such equations are allowed in the conclusion. Consider a third sufficient condition.

* The values A(B) on closed B are not all equal modulo Θ.

Use r = 1, D = I. In §2 keep the two sets of marks at the join, possibly nested. On the first specialized path replace **all** first-side marks by the corresponding periodic X_g. Every maximal second-side mark still has the required outer shape. In its labels the A fields may be changed by these replacements. In each such field, after closing b by any B, the replacements preserve its value modulo Θ. In fact the changed sites are calls with closed reduced labels. Each is equal by β to the corresponding U for its right label. They may be under binders but have no free name from these binders, so application compatibility suffices by abstracting over the sites. The changed field thus still needs b. Otherwise it would be convertible to a closed term, the same for every B. Consequently every surviving maximal second-side mark still carries b and all of them must disappear on the erasure path. The same proof works in reverse.

In forming M cut **only maximal marks of the union**. On setting x = X_N this gives the same cuts as on the specialized path. Changes inside maximal second-side calls have been swallowed by the cuts there. The other specialization works symmetrically, so M again has a closed reduct. For the last restoration step take a separate y for each maximal second-side mark from the outset, or project a tuple in place of y. Fill each such input with its own original call in which every buried first-side mark has been changed to its prescribed cut F^{N−g} x. This is still a fixed mixed call, even with x free. The restoration therefore recovers **all** first-side cuts. The result is (3) in pure β.

### A variable moving under a shift

For F x = λa.L a (x(σ a)) let h satisfy h(σ a) = h a openly. The expressions

    T p = λa.p(h a) a,       H(b,x) = C(b,x(e(b))),       A(b) = h(e(b))

satisfy (1) by substitution, for arbitrary closed L,σ,h and arbitrary expressions C,e in the indicated variables. The same argument works with any finite list of calls at expressions sᵢ(a) having h(sᵢ(a)) = h a, and observations at several inputs giving the same A. Calls can be inside binders if the identities hold openly there.

For one shift take the [open orbit invariant](open-invariants.md#1-two-exact-invariants)

    Dσ = λd u.d d (σ u),                  h a = Dσ Dσ a.

This has no abstraction reduct. Every reduct of h(e(b)) has a closed operator convertible to Dσ Dσ and a final operand convertible to σʲ(e(b)) for some j ≥ 0. Indeed the weak head prefix alternates the two stops of the definition and the suffix preserves the final application. Thus A needs b precisely when **every** σʲ(e(b)) needs b. If every such iterate has cofinally at most m occurrences of b, then so does A. One first joins the final operand with the corresponding iterate and then takes its small advance.

For periodic X we can replace the third condition by variation of **each** σʲ(e(B)) modulo Θ on closed B. Indeed any nested first-side mark in an A field must be inside its final operand, as its operator is closed. Denote the edited operand by W(b). The edited field is convertible to h(W(b)). If this loses b, some σⁱ W(b) is convertible to a closed term by the preceding head argument. But on closing b the latter value represents σⁱ⁺ʲ(e(B)) modulo Θ. This contradicts variation at i+j. Here one must test the shifted inputs, since the invariant itself can forget differences between them.

In particular σ a = a I and e(b) = b give the bound m = 1. This proves the opening example with C(b,y) = y. Abstracting back over b in (3) uses the binder already provided by the positive power, without η. More generally, if e(b) = b and X is a constant function on a free argument, a finite count above one requires either some σʲ b to lose b, or **both** of the following.

1. For every m some σʲ b has a reduct beyond which more than m occurrences of b are unavoidable.
2. At some j the closed values of σʲ b all coincide modulo Θ.

These requirements alone do not give a collision. They say where the two ways of controlling nested labels can both fail.

## 4. Tests and limitations

### A use outside the recursive call

Take projections K = λu v.u and K′ = λu v.v with pairs ⟨u,v⟩ = λk.k u v. Use Ω = (λv.v v)(λv.v v). Set

    B(w) = W W w,                   W = λr w.Ω w (r r w)
    Y = λv.B(v K),                 X = λa.⟨a,Y⟩
    F x = λa.⟨a, λv.Ω (v K) (x (a I) K′ ⟨v K,a⟩)⟩.

X is fixed since the recursive use reduces to B(v K) and B(w) unfolds to Ω w (B(w)). X b cannot lose b. Take just the observation H(b,x) = x b K′. It gives the closed Y on X. No positive n gives (3). Indeed normalize the projections and the pair selections at each layer in H(b,Fⁿ z). The outermost term starts with λv. Each Ω head holds the rest in its second operand, ending in the call

    z (b Iⁿ) K′ ⟨v K,b Iⁿ⁻¹⟩,

where the exponents denote that many separate operands. All these heads and the free z persist by rigidity. By confluence there is no z-free representative. Thus §3 gives a closed injection. Testing the shape λa.⟨a,y⟩ as an open preserved family would fail. Substituting it with y free at the input leaves y ⟨v K,a⟩ in the second field. The omitted a cannot disappear there.

### Replacing a buried call can remove the argument

The obstacle in §3 is real for individual choices of tag. Fix any normal closed D,t and positive r in §2. Use F x = λa.x a and the identity shift. Let R z = Ω (U_{d(t,z)}) using the bare calls for F. Let S(b) be the bare call for **R** with free label b. Then

    S(b) →* R S(b) → Ω (U_{d(t,S(b))}) =  A(b).

The last symbol defines the literal presentation. Every reduct of S(b) retains b. To verify this, if an input w needs b, then U_{d(t,w)} needs b. Otherwise on a path losing b all tracked calls must disappear and cutting at some positive N shows that Fᴺ z loses z. But Fᴺ z = λa.z a. Ω preserves its operand. Thus every Rⁿ z needs z. Apply the same cut argument for R to obtain the assertion on S(b). Consequently A needs b and has no abstraction reduct.

Inside A advance every copy of S(b) in the two labels to A(b). The resulting expression is literally Ω (U_{d(t,A(b))}). Here one nested call has exactly the type of label that was to be protected. Replacing this call by a closed fixed X, for example I, removes all b. This works for each choice of D,t,r **made before** constructing A. It does not exhibit the obstruction for all tags at a single A. The test F fixes all abstractions and has infinite count.

### Why increasing costs alone did not suffice

The initial attempt used Xᵢ →* J(Xᵢ₊₁) and a list J linking every Xᵢ to Xᵢ₊₁. A large cost to expose a later Xⱼ does not carry over to an earlier representative. Go down by front expansions to the level of the link on the old input. At this level expand the front if that prints Xᵢ, otherwise the tail. Starting at J(Xᵢ) take the complementary expansion. With literal prints the same forest now contains the selected Xᵢ untouched and Xᵢ₊₁ as an auxiliary. This gives a finite returning proof that can repeat without taking another step along the sequence. With convertible prints the link still gives a finite proof at i. Compare [the list equations](finite-without-return.md#2-normal-generators) and [the distinct histories](diagonal-test.md#1-what-survives-at-every-depth). Also every open conversion at a variable has a fixed upper bound on the lengths of a pair of paths to a join that works after every substitution. Growing costs cannot be compulsory for that same uniform comparison.

For the actual operator F x = λa.G(x(σ a)), if some Gⁿ z loses z then Fⁿ is constant. If some σⁿ a loses a, every periodic class is a constant abstraction, by taking a sufficiently high multiple of its period. The action on constant abstractions is exactly that of G, so the unrestricted counting problem remains there. Otherwise let h be the invariant in §3. Take a bare solution V(z) of G with label z. It needs z by the cut argument. The whole family λa.V(t(h a)) is F-fixed. At t = I its body needs a by inert substitution, since h a is a zero needing a. At t = K I its body can omit a. The [finite range theorem](../formal/FrontierResearch/Flexible.lean) gives infinite count. The stronger injection in this case already follows by [Erasing arguments §1](erasing-arguments.md#1-the-test), since Fⁿ z = λa.Gⁿ(z(σⁿ a)) and the variable-headed input is inert. The homogeneous case is an independent check.

**Next question.** Under (1) and (2) with (3) false, could *every* choice of the normal marker and number of copies be defeated by calls inside the same A? For the periodic case it would also be necessary to erase variation under the specified theory. No necessity of the local form (1) for arbitrary F is known.
