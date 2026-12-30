# Head contractions at the actual tester keys

27 December 2026. Private S26-2040/C0, claim 8116821991, base 2d6fe3160a8816a06a16f183d0a870122a509a89. All equalities are finite pure β on terms up to renaming. In particular open equalities hold with the named variables free. No extensionality, test of Böhm tree equality or decidability of convertibility is assumed. The argument is ordinary, with the two Lean checks specified below.

## 1. Statement

Use retained-key §1, heights §§1,2. Write

    [c,X] = λh.h c X,      I = λx.x,       δ = λx.x x,       Ω = δ δ
    B = λr.r M r D I (r r),           M = λi l d.d,
    P = B B,                H = B M B D I,
    F_c(X) = Ω c V(c,X) P,           P =β F_K(P).

D is the actual normal term λj r s t u.j δ δ Kʲ Vʲ(K,s s). The decorations use the j application translation, with s s inserted after translation. The proof uses the normality of B and the initial head calculation. A zero has no abstraction reduct. A closed value gives P if some finite stack of closed arguments, possibly empty, turns it into a term β-equal to P.

Call a head step chargeable when its actual contracted redex L N has a **single** closing substitution for all exterior names with L and N both β-equal to B after closing. This includes surrounding binders. A weak head step is a root contraction or one reached by descending through operators only. Say protected for unchargeable.

**Command result.** Suppose neither closed c nor closed X gives P. If a term with arbitrary exterior names is β-equal to v [c,X] openly, then every weak head step from it or any of its reducts is protected. The same holds for a term β-equal to h c X. The letters v and h are exterior names in the respective statements. A computation to the packet binder between these two exposures also uses only protected weak head steps. Thus a protected path can expose v (λh.h C Y), with C =β c and Y =β X openly. This does not require C,Y to be closed syntactically.

**Actual application.** Any value of the C021 classifier, for any of its data and any closed input, cannot give P. In particular this covers the tester values q(u,z) chosen as such lists as in Nested lists §1,2 and K itself when chosen from the same range. If c ≠β K, no X =β F_c(X) gives P. Therefore at these off-key rows **every spelling** of such an old command has protected head access. This answers the head question negatively for the previous charging obstruction (8116790629). It makes no claim of a protected comparison for every solution. A full input-arm path can compute strictly inside fields, including inside the exposed Y. It also leaves open how to recognize enough proofs effectively.

For comparison, a key Γ(B) with λr.p Γ(r) =β B as in that earlier result must give P. The argument p z with z fresh has to expose z on its head path to yield a fresh r as head after z := Γ(r). Therefore Γ(B) can be supplied the stack from that occurrence to obtain P. Here Γ need not be normal.

## 2. Two elementary head facts

Use Church-Rosser, and weak head factorization to exact endpoints (as in WeakHead.factor). In particular a variable-headed reduct forces weak head exposure of that variable with the same arity. Its arguments can still reduce. A reduction to an abstraction forces weak head exposure of an abstraction. These facts apply under all exterior names. If a simultaneous substitution exposes such an endpoint, follow its finite head path before substitution. Each initial step lifts until the open path reaches a substituted variable in head position. This is immediate from the spine definition of a step. An abstraction or a variable head left unchanged by the substitution cannot suddenly take a step when the corresponding supplied term is still open.

Call a term dark if no substitution into any open context of names and no finite stack there gives a free variable head by reduction. The stack may contain arbitrary terms, with shared free names allowed. Zeros that are closed are dark. Darkness is stable under β by confluence, since a variable head persists. It is also stable under arbitrary substitutions, opening leading lambdas, and adding arguments. Conversely a lambda with dark body is dark. For example, when a lambda is actually used, its argument is just another substitution into the body.

Two useful facts hold.

1. If a dark value is supplied in a template and the result reduces to a normal form, replacing that supply by anything, including a fresh variable, gives the same normal form. Indeed relate identical syntax recursively, allowing a dark left subtree opposite anything. This relation survives simultaneous substitution. Each parallel step on the left can be matched on the right, with idling at hidden subtrees. If a contracted operator is itself hidden, the whole application and its reduct are dark. Otherwise match the outer contraction and use substitution. No normal form has a dark subterm, as is seen by stripping the leading lambdas at such a subterm. The final right term is therefore identical. In particular a dark closing value of an exterior variable cannot make a redex with an open variable-headed reduct chargeable with respect to that variable, when that head variable is the only one varied. Normality lifts each half to B openly, while B B is a closed zero.
2. Suppose S, c and X are closed, S c X is dark and gives P, and neither c nor X gives P. Then S is dark. There is also the single-argument version. Here is a proof allowing a stack after S c X. In an open term use one filling s that gives P after i more arguments and a second filling z that makes the term dark. For each variable either its s-value cannot give P or its z-value is a variable. Then the open term itself is dark. Indeed any free head contradicts one of those two conditions. If there is no abstraction reduct either, the term stays without free heads and abstractions under every filling by head lifting. Adding arguments cannot change this, so it is dark. If an abstraction is reached, i cannot be zero since P is a zero. Open its body, use the next stack argument in s and leave the new name free in z. Apply induction with i−1 and put the abstraction back. For the single-argument version use the term S x, both fillings x := c, with x fresh. Darkness of S x implies darkness of S by filling x with the first argument of any nonempty test stack. A free head without arguments would also survive one further argument. For two inputs remove the final one first and then the first.

We will use the partial applications of B to the prefixes of

    M, B, D, I, P.

Every nonempty prefix gives a dark value. Indeed B M reaches D I (M M) and after its first two supplies this has the form λs t u.I δ δ Kᴵ Vᴵ(K,s s). Its body reduces to an Ω-headed application that stays so after every filling. Further arguments preserve darkness. The four-argument prefix H is a zero. The full prefix H P is β-equal to P. The empty prefix gives the normal B.

## 3. Selector, packet and trailing arguments

First consider h c X. Suppose a head step contracts L N with j trailing arguments, and the two halves specialize to B. Fix every exterior name by the charging witness except h. The head path for L N with the trailing arguments reaches h with two arguments up to further reductions. By the zero property L N cannot reach any abstraction, since it specializes to P. Hence trailing arguments cannot be consumed. In particular j ≤ 2 and L N reaches h with the corresponding prefix of the two arguments, up to β. Closing h := S gives S on that prefix β-equal to P. With zero, one or two included arguments, §2 gives that S is dark. The first fact of §2 on the two halves now contradicts the exposed h. The same reasoning excludes a trailing argument in the case v [c,X] since the prefix then has length zero. Any term having an abstraction reduct cannot have a chargeable weak head step at all. Its specialization would give a stack on P with an abstraction reduct.

It remains to consider a **root** step of a term with result v [c,X]. Write the redex (λr.U(r,v)) A(v), again fixing all other exterior names by a putative charging substitution. Write b for its value at v. Normality, confluence and the assumed open result give

    A(b) →* B,
    U(r,b) →* r M r D I (r r),
    U(A(v),v) =β v [c,X].                                         (1)

Follow the open head of U(r,v). It must reach r or v by head lifting from the second line. If it reaches r, it has exactly five arguments. After r := A(v), the first four applied to A(v) cannot reach an abstraction, because at v := b this prefix is β-equal to H. Thus the last argument survives. Equality to v [c,X] forces it to equal the pair in β. But at v := b it also equals P by the fifth argument in (1). This contradicts the binder of the pair. If U reaches v, it has one argument T(r,v) by the last line. Thus, writing T(r) for T(r,b), we have

    b T(r) =β r M r D I (r r),                  T(B) =β [c,X].     (2)

The crucial point is that T(r) need not be a pair. It may inspect r before or after producing a binder.

## 4. A packet interrupted by the free half

In (2), b w for a fresh w has to reach w with a finite stack: otherwise replacing w by T(r) could not expose r. Call the stack A₁(w),…,Aⱼ(w). These arguments are allowed to use w again. At T(r) write them as Aᵢ(r), abbreviating Aᵢ(T(r)), and likewise at B.

If T(r) reaches r before a binder, write m for its arity. Then m+j=5 and its arguments are β-equal to the first m arguments in (2), by comparison at r. Thus T(B) is β-equal to the corresponding partial application of B. For m positive that application is dark and a pair is not. For m=0 it is B, whose body has head arity five, different from the two of a pair. Neither works. These and the abstraction case exhaust the possibilities by lifting from T(B).

So T(r) reaches λh.U(r,h) and j≥1. Otherwise b T(r) would reach a lambda. We have U(B,h) =β h c X. It follows by lifting that U(r,h) reaches h or r.

* If the head is h, it has two arguments C(r,h),Y(r,h). They become β-equal to c,X at B with h still free. Consider b (λh.h (f h) (g h)), with f,g fresh. Replacing f,g by λh.C(r,h), λh.Y(r,h) gives the first equality of (2). Therefore its open head path must reach f or g. At r := B this supplies a stack to λh.c or λh.X with result β-equal to P. The stack is nonempty since P is a zero. Removing the first argument contradicts the hypothesis. This handles repeated uses with different selectors without choosing a common selector.
* If the head is r, write the term reached as r V₁(r,h) … Vₘ(r,h). Put S=A₁(B). Then m+j−1=5. At h := A₁(r) the first m arguments have to match the first m terms in (2), before setting r := B. In particular

      B V₁(B,S) … Vₘ(B,S) =β S c X

  and this gives P with the remaining j−1 arguments. The case m=0 is impossible since U(B,h) would be B. For 1≤m≤4, S c X is dark by the prefix calculation. Thus S is dark by §2. At B all m matching targets M,B,D,I are normal. Apply normal-form lifting separately to each Vᵢ(B,S), replacing S by the fresh h. This would give U(B,h) a dark result, impossible at h c X. This use of normality is **after** r := B and needs no claim that A₁(r) is dark.
* For m=5 the last target specializes to P and is not normal. Instead the prefix before that last operand specializes at h := S to H, a zero. Hence the prefix is a zero even with h free. Comparing U(B,h) with h c X forces V₅(B,h) =β X. At h := S the same operand is β-equal to P. This contradicts the empty-stack instance of the hypothesis on X.

These cases exclude (2), completing the proof about the command. Iterating the protected head exposure at v, at the pair binder, and at its fresh h gives the stated path. It can stop before either component is evaluated.

## 5. The actual range and a boundary at four supplies

The C021 tester uses Stages.classifier data applied to a closed input. It reaches λa.J with J the initial Stages.item under a. If there is no argument, the binder itself rules out P. With a first argument instantiating a, write J₀ for this filled stage. Use the actual Stages.reachRow and Stages.fill. The current stage is an operator applied to a tail. Its operator reaches the last lambda by weak head steps. Applying that lambda to the tail gives another such stage, without inspecting the filled name or the supplied tail. This repeats for all finite paths.

For precision, every intermediate weak head state is l R with l still on a weak head path to the specified last lambda, possibly already there. A left step shortens that path by determinism, and a root step begins the next one. Weak head factorization therefore makes every reduct of J₀ an application whose operator is β-equal to the last lambda at some stage of that level. In particular J₀ is a zero. It cannot equal a zero applied to an argument, since the operators would have to agree. It cannot equal Ω either: Ω has just its literal reduct δ δ. No last lambda equals δ, since applied to I it makes another stage, a zero, whereas δ I reduces to I.

Now P =β Ω K V(K,P) P. With further arguments after J₀ compare the two spines and strip matched arguments of zeros by confluence. A shortage of arguments leaves J₀ against a zero applied to an argument. An excess leaves a zero applied to an argument against Ω. At exactly **three** further arguments, thus **four** arguments to the original tester, it leaves J₀ against Ω. All cases were just excluded. The same cancellation between Ω spines shows equality of their arities. Since X =β Ω c V(c,X) P, a stack making X equal to P has to be empty, and then c =β K. This proves the claimed off-key consequence. The argument applies to keys equal in β to these literal classifiers and to any valid fixed solution, irrespective of how it was written.

## 6. Status and checks

Generic.lean proves the dark normal-form lifting on actual syntax, the two-fillings demand implication, the contradiction at a charged simple selector prefix with its supplied result, and the interrupted normal-arguments case. The latter takes as premises darkness of the specialized prefix, equality with S c X, the stack to P and the argument matches. Tester.lean proves the stack obstruction for the literal Stages.classifier on every Stages.Data and input (indeed for any target on an Ω spine), and the off-key obstruction from the displayed Ω equations. In applying Tested.classifier to P use the stack on Ω in §5 and transport through β. These are separate stdin inputs. Selection of the installed tester, all the open head cases, the fifth argument reasoning and the final assembly are ordinary arguments. The exact Lean commands use the private two-slot wrapper in formal, LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true -j1 --stdin, Lean 4.33.1. The checks report propext, Quot.sound and, for the demand proof, Classical.choice. No proof placeholders, build or changes in the source tree.

The finite Python 3.12.5 de Bruijn control uses finite replacements for the arithmetic programs and a small key. It checks the partial applications of the specified half, a positive instance where a selector consumes a result from the same packet, recovery through the second field alone, and late erasure of selector dependencies in two components. It also tests a selector discarding the fields for a constant P. That selector supplies P at B but fails the required open identity in r. The path bounds are in direct.py. No randomness. No bounded failure supplies a premise.

The open issue is how to compare an entire input to its image. May one pass first to a spelling whose comparison needs protection only for operators on the route to a continuing old field? This proof does not authorize ignoring any redex merely because it was in an argument of the initial expression.
