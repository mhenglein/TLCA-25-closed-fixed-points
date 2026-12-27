# Which running inputs can specialize to the literal P?

S26-2040/C0, 27 December 2026. Claim 8115759418. Local analysis on 2d6fe3160a8816a06a16f183d0a870122a509a89. The question concerns the ordinary installation in Heights and a possible modification of Return machines. No separation or total count is claimed.

## 1. Statement

Use finite untyped terms up to renaming bound names. Arrows below permit zero or more beta steps. Equality =β is pure beta, including for open terms. Use the actual B, D, M, I, K, P=B B and

    B = λr.r M r D I (r r),           M = λi l d.d,
    F_c(R) = Ω c V(c,R) P

of retained-key §1, with the original list of heights §§1,4. These use literal insertion. The hypothesis on the list can be weakened to the single old wrapper property below. The terminal is separate. Call a term quiet if no reduct is headed by a free variable with any number of arguments, including zero. A term settles if it has a closed reduct, equivalently if beta-equal to a closed term.

Fix a tuple of free names y, a substitution a of *closed* terms for all of them, and arbitrary terms c(y), R(y). There is **some** term U(y) with

    U(a) →* P literally,                  U(y) =β F_c(R)              (1)

if and only if c =β K openly and at least one of these alternatives holds.

1. F_K(R) =β P openly.
2. There is a term Q(r,y), headed syntactically by a member of y, such that

       Q(r,a) →* r     with r free,         R =β Q(B,y) Q(B,y).       (2)

The alternatives are mutually exclusive. In the first R settles. In the second it does not. This makes no assertion that R itself equals P in the first case. Also the first alternative concerns equality, not a forward reduction of F_K(R) to P.

In particular **no** U can satisfy (1) with R(d,x)=d d (G x) as in return-machines §6, for any closed G, even with arbitrary additional free parameters, arbitrary closed terminal data, and no budget at all. The term has no closed reduct. If it equals a variable-headed self-application Y Y in beta, join them. Both roots and the two operands survive on both sides, since the operators are variable-headed. Thus d d =β Y =β G x. This is impossible as G x has no d. The same proof excludes every unsettled R that is quiet, since a quiet R cannot equal the variable-headed right side of (2). In these statements d and x are distinct free names.

This rules out a scheme requiring a single open header whose halted instance specializes to the exact P. It removes the predecessor's separate assumption of an open s s result. It does **not** show that arbitrary approved trials can be opened in this way. In particular an equality U(a) =β P, with no path to the literal term, is insufficient, as is an equation only for selected closed data. Ordinary arbitrary trials use closed inputs and can take long joins in either direction.

## 2. A more general decomposition used in the proof

Work first with any closed normal B=λr.J(r) (r r), where J(r) is headed by r and J(B) is a zero, meaning it has no abstraction reduct. A leading lambda is allowed in a quiet term but not in a zero. Being quiet and being a zero are each invariant under beta by confluence. A closed term is quiet. For a zero Z, every reduction of Z T acts separately on its operands.

Suppose U(a) →* B B and U =β Z T for a quiet zero Z and some T settling to a closed term. We prove that U has an **actual reduct**

    (λr.J₁(r,y) (r r)) B,        J₁(r,a) →* J(r),     head J₁ = r.    (3)

No half is given at the start. In particular a component which is quiet only after substitution cannot replace the open condition on Z.

**Exposure.** Factor a reduction to B B into a weak-head path followed by reductions inside the last application. This is exact weak-head factorization, which can stop even at a redex. The path lifts to U. A first step enabled by substitution would need a free head from y in an open reduct, impossible since U is quiet. At the end, a whole free variable is excluded for the same reason. So U →* L N with L(a),N(a) →* B.

Here is the observation used to split each half. If L(a) →* B and L W is quiet, then

    L →* λr.J₁(r,y) T₁(r,y)

with J₁ headed by r and the two fields specializing by reduction to J(r), r r. Indeed first expose the abstraction using the same lifting argument. Under its binder expose the variable head of the specialized body. An intervening head from y would survive applying the abstraction to W. A head r stays a variable in the specialization. The spine is therefore already present openly, with reductions still possible in its arguments. This also shows that L demands its first argument, in the precise sense that for every v, quiet L v implies quiet v. Moreover W applied to at least one argument is quiet. Use the first argument of the spine, which exists because of the last field.

Apply this to L N. Apply it again to N with the argument just found. Thus N also demands its first argument. Put Z₁=J₁(N,y) and T₁'=T₁(N,y). The operator Z₁ is a zero because after a it reduces to J(B), a zero. Opening L gives U →* Z₁ T₁'. By confluence at the two zero operators, T₁' =β T, so it settles and is quiet.

**Restoring the last slot.** If X(r,a) →* r r and X(N,y) is quiet for a demanding N, then X(r,y) →* r r. Expose r with one argument by lifting as above. That argument after plugging N is quiet by demand. Expose its head in the same way, yielding the bare r. This is also the n=1 case of HaltBridge.bridge. Hence T₁ →* r r and N N settles.

**The right operand cannot hide data.** We prove independently that whenever N(a) →* B and N N settles, N →* B openly. Repeat the preceding half analysis on N N, now quiet because it settles. Opening its left produces a zero operator by specialization, so the last argument settles too. Restoring the last slot gives

    N →* S = λr.J₂(r,y) (r r),         J₂(r,a) →* J(r),   head J₂ = r.

Now S S still settles by confluence. Track a rightmost subterm A C with both A and C reducts of S, with only zero operators to its left on the path back to the root. This is true initially. Those operators cannot take an argument. Before the tracked root fires, both halves can reduce arbitrarily. Every reduct of S is still λr.J'(r,y) (r r) because the head r is stable and r r is normal. If the root fires, the new left operator is J'(C,y), a zero, and the new right subterm is C C. For a parallel root step use the corresponding updated J' and C. To see the zero claim, specialize. Every reduct of J₂ specializes to a term reducing to J since J is normal, by confluence. Similarly C(a) reduces to B since B is normal. Thus J'(C,y) specializes to a term reducing to J(B). This proves the tracking statement through any finite reduction, with arbitrary inner steps.

At a closed endpoint the tracked C must be closed, since the path enters only operands of applications. Thus N has a closed reduct. Specializing that reduct changes nothing. It reduces to B by confluence and normality. This proves right rigidity and (3).

## 3. What the actual decoder reads

Take J(r)=r M r D I. Its head condition and normality are immediate. J(B) reduces to Ω K V(K,P) and hence is a zero. For Z=Ω c V(c,R), T=P the premises of §2 hold. By examining the variable spine of J₁ in (3) we get

    U →* (λr.r M' Q D' I' (r r)) B,                                (4)

where each field specializes under y:=a with r kept free, to M, r, D, I respectively. No equality of D' with D or I' with I is asserted. They may depend on r and y.

M' actually reduces to M openly. Write R₀=M'(B,y). The first two head steps in (4) yield

    R₀ M R₀ D I (R₀ R₀) Q(B,y) D'(B,y) I'(B,y) P.

In particular R₀ M R₀ D is quiet. To lift the three leading binders of M from M'(r,a), proceed one binder at a time. In the specialized reduction r and every new binder stay variables. On the other side r is B and the binders are successively supplied M, R₀, D, with data y held free. A first step introduced by the specialization would require a data head, which on the other side contradicts quietness. At each abstraction, continue in the body with the next supply. At the required final bare variable the same argument applies, and no other preserved variable can have become that final one. Thus M' →* λi l d.d. This is an argument about actual open terms, not extensional equality on three test arguments.

As Q(r,a) →* r, lifting its weak-head path until a substitution would be used gives Q →* r or Q →* Q' headed by a free data variable. In either case the reduct still specializes to r by confluence. Rename this reduct Q. Substituting B into (4) and using M openly gives

    B M Q(B,y) D'(B,y) I'(B,y) P
      →* D I (M M) Q(B,y) D'(B,y) I'(B,y) P
      →* Ω K V(K,Q(B,y) Q(B,y)) P.                                 (5)

The ignored fourth and fifth inputs of D can be any terms. The decoder D is from the right half. No reduction of a supplied Q(B,y) is needed. This is the precise point where using the left D' as the decoder would give a wrong equation.

## 4. Reading the old packet and the converse

Join the header in (5) with F_c(R). Splitting at the zero operators gives c =β K. Replace c by K throughout the second header by congruence, then compare the two lists. The needed property of heights §4 is that the original wrapper a₀ [K,X] survives exactly once with only internal reductions of X. The other wrappers come from templates independent of X. Here a₀ is the outer list binder opened fresh. For clarity, the Y,T arguments there are linear and no free linear name can enter an F,G or index argument, including in an unfinished supply. Substitution thus leaves a single old occurrence. Its variable-headed wrapper cannot enable an exterior redex. The same argument applies when X is open.

If one X never reaches a closed term, choose a surviving occurrence of any free data name in a common list reduct. All data names on both sides come from the old packets. Along the path from that occurrence to the root the old wrapper on each side must coincide. It is an application with operator the distinguished outer name a₀. Inside this wrapper the pair and its fields contain no a₀, since their source did not. Thus neither wrapper can strictly contain the other. The matching pairs split at the fresh pair head and yield equal second fields modulo beta. This proves precisely the cancellation needed for unsettled data. It does not give cancellation for two closed packets. If both settle, no such cancellation is used.

For Q=r, (5) is F_K(P)=β P and the first alternative holds. For data-headed Q, Q(B,y) Q(B,y) has no closed reduct, so the preceding argument gives (2). This also rules out overlap of the alternatives. F_K of a nonsettling term has no closed reduct by the same old wrapper property.

Conversely, in the first case take U=P. In the second take U equal to (4) with M'=M, D'=D and I'=I, and the specified Q. Specializing first and reducing under the binder gives B B literally. Opening first gives (5) and hence the required equality. For example Q(r,d)=d r with d:=I realizes the nonconstant possibility R=(d B)(d B). This is a genuine open example and is not a closed fixed-point trial. To make it useful one would still have to connect the two copies back to the input by a sufficiently short script and control the actual key.

## 5. Checks and limits

Pair.lean is a self-contained stdin input over FrontierResearch.UniformViews.Expose. Within the included HaltBridge part, no application-specific premise is used. ClosedHalt.rightRigid formalizes the tracking and closure of N. ClosedHalt.pair gives (3). ClosedHalt.classify gives (4) with M already restored and the Q dichotomy, including the actual specialization of all three remaining fields. Its hypotheses on the decoder are exactly the structure Shape together with the syntactic arm run. The two parameters D and I in run are terms under r, so they also admit the closed actual fields inserted there. No postulate for list injectivity or arbitrary input returns appears. The concrete computation (5), old wrapper argument, corollaries and converse are ordinary mathematics.

The finite Python control uses de Bruijn indices with named free inputs, the actual exterior f and g, finite replacements for the two print programs and a small normal test key. It checks the closed trace and the open converse at literal syntax, ignoring modified left D and I, then up to three successive front expansions of both the positive control and an excluded machine shape. It does not run the enumerator or establish the theorem. The unbounded conclusion uses the proofs above.

Next question. Does the possibility Q Q actually let a return machine take a uniformly short comparison, or does the requirement of *two copies* force an early literal B in the original comparison? This is a question about the next comparison, beyond the single specialization proved above.
