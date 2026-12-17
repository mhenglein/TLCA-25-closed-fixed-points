# Shortest returns with certified auxiliary values

17 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7790829336) · [Reader](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7790900860) · [Checks](../reviews/certified-histories.md)

**Result.** No total computable bound on the affirmative shortest depths of [History cycles §5](history-cycles.md#5-a-limit-even-without-a-numerical-formula) is restored by requiring the following extra data in the one-field problem.

* Actual fixedness proofs, a designated return, an exposed auxiliary with a proof that it is the default S, and any fixed finite number of further returns with the same data.
* A uniform algorithm giving β-proofs that **every** printed endpoint of the installed list equals S, including on the instances without a finite depth.

The construction uses an extra stream parameter in normal generators. The minimum over installed prints can exceed the shortest input depth by arbitrarily much. We determine the entire fixed set size of the examples, one in the affirmative case and countably infinite otherwise. Both counts include terms without normal forms. In §5 we check a separate obstruction to using these examples to force a merger of the actual two-list program. [The spectrum](../research/problem.md) remains open.

These are ordinary proofs in pure finite λβ. Literal syntax is taken up to renaming. A field is a list under its binder. A display follows a single wrapper in a finished field, repeating this with its payload any finite number of times, and ends by reducing to literal P. Count the wrappers followed. Reductions can be made before and between choices, with surrounding names free. A display of depth zero is allowed. In a threaded field the two parameter positions in each node are unrestricted by the *shape* test. They need not agree syntactically.

## 1. Install a reader at each address

Fix a machine on a given input. Number the successive bounded tests by m ≥ 1 so that a first successful test k means it stopped after k−1 transitions. Fix u ≥ 2. Use ⟨a,b⟩ = λs.s a b, I = λv.v and K,E the first and second projections. The following templates for the list use the [normal generators](finite-without-return.md#2-normal-generators) with Church numerals, successor s, field variable a and two extra parameters c,r. Write

    Hₜ(w,v) = f₀ f₀ g₀ t c r w v,       Gₜ = g₀ f₀ g₀ t c r,
    Bᵣ[x] = λa.H₀(a x,G₀).

Here numeral subscripts mean the corresponding Church numerals, and c will be L below. The blocks for a stage and a terminal respectively are

    Hₜ(w,v) →* Hₜ(a V(t,c,r), H_{s(t)}(w,G_{s(t)}) v),
    Gₜ      →* H_{s(t)}(a U(t,c,r),G_{s(t)}) Gₜ.

That is, f₀ abstracts f,g,t,c,r,w,v over the first right side with f,g replacing the installed f₀,g₀. Likewise g₀ abstracts f,g,t,c,r over the second. They are normal at free a. All children receive the same c,r, and new indices can be normalized. A finished field uses the usual finite forest and normalized indices. The only new freedoms are the separate spellings of the two parameters, never used to drive a block. We use Cᵣ(y,x) for the first expansion of Bᵣ[x] with the new front payload set to y.

### Finite controllers

The following definitions use f₀,g₀ as given normal templates. To avoid circular notation make B(c,r,x) the initial field with those parameters, so Bᵣ[x] = B(L,r,x). Set

    Q = λe.e I e,        D(l) = λi t.i l l I (i Q t),
    Z₀ = λz b x.⟨x,z z b (b x)⟩,
    z(l) = Z₀ Z₀ (l l I) (Q D(l)),
    L = λl v x.B(l,z(l),x) guarded by v as below,
    F = L L I,           P = Q D(L),        z = z(L),
    A(c) = λs t.c c I (s s t),             S(c) = A(c) A(c) I,     S = S(L).

In the body defining L guard only the initial head applications of the stage and terminal, writing v f₀ f₀ and v g₀ f₀, and use v Z₀ Z₀ and v Q D(l) in each z(l). Leave l l I and the old wrapper alone. Thus L is normal, as is D(L). With v = I clear these inserted identities to recover the literal field without developing its original redexes. Write ẑ = I Z₀ Z₀ F (I Q D(L)) for the parameter before clearing. In particular

    F x →* B_z[x],        P →* F P,        S →* F S,
    Z(x) = Z₀ Z₀ F x →* ⟨x,Z(F x)⟩,         z = Z(P).

For P use D(L) I D(L), then I L L I (I Q D(L)). For S perform two head steps. Nothing in the generator bodies needs the syntax of L, only a variable c.

### What the programs do

* The terminal U always returns S(c). The front V at index zero does the same.
* At either 2m−1 or 2m a failed bounded test also gives S(c).
* At 2m−1 on success read entry um of r, numbering from zero.
* At 2m on success check finite data coding a closed y and a β-proof F y = y. Repeat each datum at unboundedly many m. An invalid proof gives S(c). A valid one reads entry um of Z₀ Z₀ (c c I) y.

The check can be installed by ordinary recursion on program indices as in [Key feedback §1](key-feedback.md#1-the-two-lists-and-the-upper-bound). Given a proposed code for the mode and data programs, generate f₀,g₀ and hence L and F by finite syntax operations. Check a finite derivation against that literal syntax. Take a fixed index for this effective operation, including the given machine and u as parameters. The data program produces a term equal to y by the [interpreter](../formal/FrontierResearch/Interpret.lean). No fixedness search is run by a trial. Use indices and program compilers chosen once for the construction.

Here are details enforcing the order of the computation. Take the following programs normal at free t. A three-way selector M(t) implements the cases above, N(t) gives λc b.b c … c with um operands at either relevant address, and Y(t) gives the certified data or a default. Use the Church numeral protector t I I on applications in the programs, taking a final application headed by this protector when necessary. At a numeral the programs are β-correct. Define

    h = λh r b.b (h h (r E)) (r K),
    R(t,r,p) = p N(t) K (p h h r) E,
    V(t,c,r) = M(t) (λp.p A(c) A(c) I)
                    (λp.R(t,r,p))
                    (λp.R(t,p Z₀ Z₀ (c c I) Y(t),p)) I,
    U(t,c,r) = t I I A(c) A(c) I.

Here p N(t) applies p to the entire N(t). The expressions are normal with t,c,r free. At a numeral the selector applied to three fresh variables has weak head the prescribed variable with no arguments, by confluence and head factorization. Substitution of the actual branches therefore exposes the specified body with p = I. The last I stays pending until then. For U the head t I I reduces to I. In the reading branches the last E stays pending while N(t) hands um copies of K to the reader. Equivalently, reduce the numeral program to the displayed normal form first. To use this shorter description for **lower bounds**, one needs the order argument in §3.

## 2. Uniform proofs and a short comparison

In the installed list the odd read at z gives Fᵘᵐ P, and the even read gives Fᵘᵐ Y(t), writing the exponent as the product u times m. Both are fixed, by the unfolding of P and the checked equation respectively. Each of them equals S. Indeed the two block rules realize the link between the front and terminal endpoints at the specified index. At that level expand a front on the terminal payload side and a terminal on the front payload side, reaching the same field. Lift the equality by expanding both fronts at each preceding identical level. Thus F applied to the front value agrees with F S. Both inputs are fixed. This gives a finite proof for **every** address, by a single total algorithm. It also works at ẑ and on certified reducts of these installed parameters.

If the machine stops then every fixed y is S. Its proof is considered at some sufficiently late even trial, and Fᵘᵐ y = y. This proves the upper bound on all closed solutions. The odd trials alone would already identify P and S upon a halt. Thus the example makes no claim to protect these two points in the affirmative case.

Define J(r) = ⟨P,r⟩ and Wⱼ to have j such stream cells with entries P,F P,…,Fʲ⁻¹ P, followed by Z(Fʲ P). In particular W₀ = z. Advancing the stream gives Wⱼ →* Wⱼ₊ₗ. On the other hand Jˡ(Wⱼ) →* Wⱼ₊ₗ by opening the new entries zero through l−1 times, the old entries l times and the last stream argument l times. These reductions do not inspect a trial.

Take the literal controller

    t₀ = λt r.Cᵣ(S,t t (Jᵘ(r))),          X(r) = t₀ t₀ r.

In two steps it exposes Cᵣ(S,X(Jᵘ(r))). In particular the comparison at X(z) has a left path to C_z(S,X(Wᵤ)) and a right path to X(Wᵤ). The old wrapper is the child and the auxiliary S is explicit. From F X(z) expose the front at zero, reducing its print to S, and take the same right path inside its old wrapper. This proves fixedness. Any fixed finite number of levels works by joining Jⁱᵘ(z) to z at Wᵢᵤ within level i, including in each threaded argument. An exposed front at zero always gives S. All these comparisons can be computed without knowing whether the machine stops.

## 3. Exact depths

Let d denote minimum display depth or infinity. The following uses actual terms, with no quotient by conversion when measuring d.

**Reading a finished field.** Every selected payload from the initial field is a reduct of the old input or of a raw endpoint at some level, with the initial parameters. The same holds from C with both old inputs. Use [exact weak-head factorization](../research/claims/C019.md) and the [finished-forest proof](finite-without-return.md#reading-a-finished-forest). At a stage the pending arities run from seven down to one. The finished stage requires seven. A nonempty tail has a stage with no abstraction reduct as its operator. At a terminal the immediate operator still reaches a binder until completing the five steps that produce such a tail. Recurse on the smaller children. Indices can be left as iterated literal successors in the source readings, since intermediate reductions of parameters and indices can be replayed in their copies. At the initial field of F q the two identity guards add a pending stop with eight operands at the stage and one with six at the terminal. They cannot supply a finished stage or a new tail at that stop. Use ẑ for the initial stream in this case. All raw reads below therefore allow the unnormalized numeral, as well as its normal form.

**Before and after the sentinel.** The final I or E at the guarded tests cannot become D(L). To check the read precisely, run N(t) on two fresh variables c,b. The first head is b with exactly um operands each reducing to c by confluence with its normal form. Substitute K for c and the indicated reader for b. Each supplied operand on the reader spine reduces to K. Its weak head action on two fresh variables selects the first with no arguments, so substituting the branches continues with the literal tail call. The final E then selects the first field of the remaining stream by the K projection. At the last dispatch the additional stops are E U′ (r′ K) and I (r′ K), with E U′ reducing to I, different from Q. In projecting a cell the trailing K cannot be D(L). The other pending projection stops have as last argument a stream tail, which reaches a pair with a rigid body under one binder, incompatible with D(L) under two. This works also for the initial I guard of the even stream and for ẑ. These checks use factorization at each last pending application, so work under binders or in the discarded branches cannot furnish an earlier literal P.

The head calculation consequently enters exactly the chosen entry. At ẑ its starting gate may still be I Q D(L), which reduces to P. The old entry of a stream Z(q) after i skips is Fⁱ q by literal substitution. In exposing F q up to its field the last operand stays q until the field binder. The relevant q cannot reach D(L). It is a fixed term, or an iterate on one, and so has a reduct with a field binder and a body with infinite weak-head computation. This applies even if the certified y has no normal form. At S the initial last argument is I, then the computation continues at F S. For X(Jʲ(Wᵢ)) the last argument at a pending stop is a stream reducing to a pair, also incompatible with D(L). Thus the first field reached in the respective calculations may be used in lower bounds. Any remaining internal reductions can be prepended when considering a display from a selected payload.

**If k exists**, the minimum d over S and all installed prints is uk. Include both initial stream versions and both index conventions. The odd read at address 2k−1 attains depth at most uk by following old inputs. S and default prints must take a level to S or to another print. In a successful read the first um layers are F applications. Departure from the old input within those layers would give an installed print with strictly smaller d than the proposed minimum. Hence no minimizer can use such a departure, and the minimum is at least uk. In particular d(S) = uk+1 by using the odd print at address 2k−1. Exterior expansions can reach that address without spending more than one choice.

At Jʲ(Wᵢ) the odd read for m ≥ k gives P if um ≤ j and F to the power um−j on P otherwise. Choices through its F layers cannot improve on the cost uk by going to other prints. Even reads still have the initial um layers, and default readings lead to S. Starting at X(Wᵢ), follow l old children before choosing a different slot. The parameter is J to the power ul on Wᵢ. A lower bound for the depth is

    l + 1 + u max(k−l,0).

Indeed even a newly created front can do no better than the odd print for k. Any actual reductions of the stored stream give reducts of the reads considered here. At l = k take that print. This proves

    d(X(Wᵢ)) = k+1       for every i ≥ 0.                                 (1)

In particular at i = 0 the terminal P was there already in the initial Z(P). For the displayed shortest path the first s transfers through the comparison of §2, 0 ≤ s ≤ k, give routes of depth k−s+1+us. After k−s old children the read skips u(k−s) prepended cells and looks up entry us in the original z. This is the actual shift of [History cycles §4](history-cycles.md#4-actual-repeated-histories). In Jᵘ(z) →* Wᵤ the original stream argument receives u openings. On the other arm exposing the stream to Wᵤ passes this argument unchanged into the corresponding F iterates. The controller passes the stream as a whole, and the reader's K choices are independent of its entries. Thus these steps commute by substitution with taking the chosen read, and the us further levels can follow the old inputs. This calculation concerns choices, not a claim that every transferred route is shortest.

**If there is no k**, all prints lead to S. A shortest finite display among S and these prints would require a shorter one in the same set. The same argument including every successive controller call rules out a finite display at X(z).

Consequently any total computable bound on the finite values in (1), even supplied the proofs of §2 and the endpoint algorithm, would decide halting by bounded simulation. The same conclusion holds on supplying any further data computed totally from these examples. This is a uniform statement across operators. A bound partial on the negative instances is not excluded.

## 4. The full count on the other branch

Assume the machine never stops. Then the count is exactly countably infinite. Use the [delayed probes](stopping-printers.md#1-delaying-a-tagged-solution) for the literal template B_z[x]. Take normal code C for λx.B_z[x], coding applications with a parameter instantiated at J₀ = λr s.r s. For g unused initial binders take

    U = λr p t a.p J₀ (r Iᵍ r p t) a,      N = λu₁ … u_g.U,
    V(t) = N Iᵍ N C t,                    t = λa b c.a b c v.

Superscript g denotes g separate copies. V(t) is fixed and the tags reflect equality of arbitrary closed v. Up to exposing an abstraction every weak-head stop has last argument t. At the binder the spelling is λa.C J₀ V(t) a, which reaches B_z[V(t)] within a constant number c of parallel rounds independent of g,t. This uses open decoding before substitution. A path to a binder must spend at least g rounds on the initial guards. Before the last one fires the only possible work outside the tag is the next spine step. At that point the tag may have advanced to t′. Advancing the remainder to B_z[V(t′)] is free on the **source** of a directed comparison by projection.

Take ordinary directed parallel costs d here, unrelated to display depth. Let M consist of S and all raw endpoints at L,z or L,ẑ, permitting the iterated unnormalized numerals. Every member at an abstraction endpoint has passed through the same weak-head exposure of F S, by §3 and the failed selectors. Thus the endpoint is a reduct of the guarded field there. That field reaches literal B_z[S] in boundedly many steps, say at most c after increasing c. No bound on the time to choose S is used. Before reaching the binder the possible last arguments in these head calculations are I or S. Neither can become a tag, by the head shapes. For S use its field reduct.

Choose g > c. Minimize d(V(t),w) over hits with w in M, varying the tags, if there are any. A common reduct has to be a binder. After spending the guards on the left and projecting across the bounded right installation we have a comparison of B_z[V(t′)] to B_z[S] at a strictly smaller cost. Complete the left side by ordinary forest waves and read its old payload. For this threaded list also develop parameters in parallel before copying them. Every resulting right payload is a reduct of S or a raw member of M by §3. Thus d(V(t′),w′) is strictly smaller for some w′ in M, impossible. Now minimize over hits at two inequivalent tags. Again the endpoint must be a binder. The same calculation with the right installation of the probe gives either a hit in M or a cheaper hit at inequivalent tags. This proves the injection. Countable syntax gives the upper bound.

## 5. Why a direct transfer to the first field fails

Return to the **different** two-list operator of [Serial projection](serial-projection.md). Use its price counting transmissions of both marks, the gate of [Key feedback §2](key-feedback.md#2-making-the-keys-visible), and the orientation with the trial at the front in G. Use P,R,A,B from those notes under a collapse. Here R →* P is the call made in the opening of P. Take

    hᵣ = min { d(V(Nⱼ),R) | j a G front address }.

It is finite by the extraction to P and R →* P. This minimum explicitly permits endpoints before reaching P from R. One cannot replace R by P on the right of a cost bound in that direction without proof. The [serial extraction](serial-projection.md#2-counting-only-transmissions-of-both-marks) applies to this minimum itself. A matching raw front still has to pass the k+1 compulsory identity steps since no earlier spine ending in K can be a reduct of R. Thus some printed x satisfies d(x,R) ≤ hᵣ−k−1.

**First-field test.** Suppose a sequence of closed spellings Xᵢ has no root reductions to literal P. Require at each Xᵢ a specified split exposing a pair with first field the literal installed G[Xᵢ₊₁], the only old wrapper being the input. Require also that the corresponding early input on this choice is Xᵢ₊₁ itself and its completion leaves the interior untouched, as in the [forward cut](labelled-cut.md#2-direction-of-the-cut-comparison). In particular one can use controllers exposing the literal old input after head steps and removal of initial identity guards as in [Serial projection §4](serial-projection.md#4-putting-this-register-in-a-single-actual-g-print). There is no condition on the second fields beyond the availability of the splits. Then

    d(X₀,R) ≥ hᵣ.                                                          (2)

This blocks a minimizing trial of this form even if a changing register is installed at every key in its second field. The hypotheses concern the actual presentations. A β-equation identifying a changed occupant with Xᵢ₊₁ does not suffice.

**Seeing the old input at no charge.** The protected first field is g(I) R. The bracket compilation g is of G = λx a.C(a) (a x) D(a), using σ = λx y z.x z (y z) and κ = λx y.x. Here C(a) is the installed stage prefix with the last two operands pending, and D(a) is the terminal. There is no other x. First remove the I guards on the leaves. This costs zero since neither σ nor κ is I. Apply the outer bracket to R by the tree rules for [x]. At an application node use the first two σ steps then the last with operand R. The earlier operators have two or more binders. The last operand R cannot equal I by its pair reduct. The κ steps are free too. At [x]x = σ κ κ use the same rules, with the two final κ applications giving R. The last redex there has vacuous binder. We obtain the inner bracket expression with R substituted and without working in R.

Open its top σ at the first two arguments. Under the resulting binder a expose the application C(a) (a R) as syntax, then the application a R, leaving the translation of a pending. More precisely, use the two partial σ steps and a final application to a at each of these two nodes. At the final steps the operators are convertible respectively to λa.C(a) (a R) and λa.a R. The first body reaches a binder for the remaining tail. The second has a rigid extra operand. Neither operator can equal I. For the x leaf under the inner bracket use κ R a, again free. The indicated occurrence now has shape

    ((σ κ κ) a) R.

This partial opening avoids charging an identity applied to a free variable. The marked whole never supplies an abstraction and can reduce to a R. Complete the rest of the ordinary bracket translation when identifying the canonical route, retaining R in its old slot.

**Comparison.** Transport a witness costing less than hᵣ on the X side from the canonical route of R, now always using the first field. Project over the supplied split and finish the G exterior on the X side. The right abstraction is reached by the forced gate exposure followed by work in the fields. Project the partial opening just proved across that first-field work. The added path from the common field is free by preservation of freedom under residuals. Finish again on the X side, projecting over exterior waves as in [Serial projection §2](serial-projection.md#2-counting-only-transmissions-of-both-marks). Exterior blocks and index normalizations in G are free. The field is still reached at cost less than hᵣ.

The marked whole travels as a unit except for work inside it. Its head argument a remains local. In a finished field such a whole cannot occur in any normal generator or numeral since R has no normal form. A stage, terminal or nonempty tail has no weak head form, and the proper stage and terminal prefixes can expose an abstraction. Thus any exterior surviving copy is at a wrapper. One strictly inside a payload cannot become an exterior wrapper. Compare to the ordinary installation by a common marked completion. Old wrappers remain distinct and none is created from the interior of a payload. Exactly one marked exterior wrapper is therefore present, with content reduced from R. Inside this copy the transport is the canonical continuation, by the same labelled squares as for the marked a R of [Key feedback §4](key-feedback.md#4-routes-under-a-directed-bound). Prefixes on the whole marked application do not enter R.

At that position the X side cannot have Ω or a terminal print. A new front would give a comparison from a raw print to a reduct of R costing less than hᵣ. Thus only the old input remains and it inherits the route at no greater price. Here the exterior completion on the X side puts all scheduled internal work after the raw front's installation, as in Serial projection §2. The finite display on the canonical route ending at P, transported with its chosen histories, would shorten at every early input by the forward cut. This contradicts the root exclusions. For the finite display property use the same projection from R →* P as in Key feedback §4. When P opens, the first field too has the prescribed installation with R →* P at the old wrapper, and the preceding marking verifies the canonical continuation there.

**What remains.** In §§1–3 the parameter of the very field being followed changes before the new choice. Having a β-proof back to the installed value is not having an unchanged installed field. Even a proof for every individual print cannot repair this difference. In the two-list problem a general comparison may advance the slots in **both** fields. The next question is whether, at the minimizing comparison to R, one can always keep at least one exact continuation through such changes, allowing a change of field at a later step. A proof must keep the identity of the canonical route through the changes. There is no such proof here.
