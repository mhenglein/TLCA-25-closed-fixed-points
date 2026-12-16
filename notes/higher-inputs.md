# One closed test input for higher-order erasure

16 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7786368038) · [Omitted positions](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7786393043) · [Identity](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7786443706) · [Proof bounds](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7786499792) · [Preservation](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7786606269) · [Test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7786653597) · [Review and Lean input](../reviews/higher-inputs.md)

Work in finite untyped λβ. To **lose** a free name a means to have a reduct omitting it. By confluence this depends only on the class. The term need never normalize. Write I = λx.x, K = λx y.x and Ω = (λx.x x)(λx.x x).

Here is one case of the result. Write

    D = λf a.Ω f (λk.f(k a)) (λk.Ω).

For **any** closed F, suppose F D reaches two leading abstractions and (F D)(K g) a loses a for fresh g,a. Then at least one conclusion holds.

1. (Fⁿ z)(K g) a loses a for some positive n with z,g,a free.
2. A closed term injects all closed β-classes into the fixed points of F.

This can use a even in the operand of f, with no loss at a free f. For example take

    F x f a = Ω (f a) (x (λu.f(a u)) a).

At K g the second term under Ω reduces to x (K g) a. Thus D gives loss. The free z in 1 instead gives a rigid last application z (K g) a under n copies of Ω g. Every such iterate needs a. Hence 2 holds. Every fixed point at free f,a needs a because of the first operand f a.

## 1. General statement

Use m positive and distinct input variables y = (y₁,…,yₘ). A **long** term has a reduct with at least m leading abstractions. Take a finite nonempty list of tests. Test i supplies m arbitrary finite terms rᵢ in place of y and asks that the result lose aᵢ. These terms may contain aᵢ and extra names, all kept free. Testing a long term means applying it to the list. Testing its body M(y) means substituting the list, **without** charging steps for that substitution. Other parameters are fresh and cannot be captured.

* **Arbitrary tests.** Given k ≥ 0 there is an effectively constructible closed long Dₖ passing all tests, chosen **before F**. Suppose F Dₖ reduces to λy.M(y) and each M(rᵢ) can lose aᵢ in at most k ordinary single β-contractions anywhere. There is no charge for the common reduction before substitution. Then some positive Fⁿ z passes all tests at a free z, or there is a closed injection as in 2. We can require that power to be long.
* **Omissions.** Split y into function names f and ordinary names u. In each test leave the ordinary names free, choosing one of them to lose. Replace each f by a fresh g or by

      λv₁…vₗ.g vⱼ₁ … vⱼₜ                                             (1)

  with any sublist of the l positions, possibly empty, and fresh g for each input. Then a **single** D suffices, with no bound k. Require only that F D be long and pass all the tests.

In particular the second alternative holds if the input condition holds and **one** point in all finite images fails any one test. This includes periodic points and makes no assumption about other solutions. See [Erasing arguments](erasing-arguments.md) for direct omissions and [Argument shift](argument-shift.md) for a different test using one local hit with a commuting family. No such commuting family is assumed here. Section 5 shows why one cannot just infer the required finite family for arbitrary tests from preservation and existence of a passing fixed point. [TLCA 25](../research/problem.md) remains open.

For an example of the bounded test, take

    F x f a = Ω (f (λu.I) a) (x I (x I a)).

Use r = (I,a) and k = 2. For any D₂ as above, D₂ I a has an a-free reduct. The outer D₂ I (D₂ I a) likewise loses a by substitution. Perform that erasure while f is still free. On setting f to I only two further steps are needed, in the first operand. But (Fⁿ z) I a needs a at every n. After reducing the first operands all the way, the expression starts from V₀(t) = z I t and iterates Vⱼ₊₁(t) = Ω I (Vⱼ(Vⱼ(t))). With t = a all occurrences of a persist, since the only redexes left are Ω loops. This gives the injection even though the first operand uses a essentially at free f.

## 2. The calculation used for both tests

Use a finite list B of expressions in y, with a special constructor [U] read as p U for a fresh p. The **collapsed** reading replaces the entire constructor by the same fresh h at each site. In the other reading its field is an ordinary term in scope. Substitutions act on the field and may introduce further occurrences. Write

    Pₚ Z = λy.Z B₁ᵖ … Bᵣᵖ,     P* Z = λy.Z B₁* … Bᵣ*,     D = (P* Ω)[Ω/h].

Require that each Bⱼ* passes every test and that B includes λk.[k y₁ … yₘ]. Thus P* Z passes the tests for free Z, and P_I can express every long term, even with parameters. Indeed pass the last designated entry to the desired term as follows. Given U take Z abstracting all the entries and returning that entry **applied to U**. This gives λy.U y₁ … yₘ, equal to U by β when U is long.

Suppose F D reduces to a long term whose body meets the relevant condition. Lift the reduction by replacing the two sources of Ω in D by free Z,h. Any contraction internal to one such intact Ω is a self-loop. None supplies a binder. Thus the lifted endpoint still has the leading binders and its body meets the same condition, since the test reductions lift too with no increase in cost. Start instead with Pₚ Z and perform the same reduction, carrying each hidden field individually. A head h could never supply a binder. Substitution into the fields and copying or deleting whole sites implements every step. The resulting body M has the lifted body as its collapsed reading.

The property of the list needed below is

    M = L(p,Z) B₁ᵖ … Bᵣᵖ                                                 (2)

in the p reading for some expression L in just p,Z. We prove this in §§3–4, allowing additional ordinary free names in L when they occur in M. In this application h occurs only as the collapsed interpretation of brackets. In particular, different occurrences need not stand for equal fields. Abstracting over y gives

    F(Pₚ Z) = Pₚ(L(p,Z)).

Use the [recursive term of Guarded arguments §2](guarded-arguments.md#2-a-general-erasure-lemma) for the single row V ↦ L(p,V), with a fixed closed payload and p as parameter. This supplies Zₚ = L(p,Zₚ) uniformly. Hence Yₚ = Pₚ Zₚ is long and fixed.

At every test, in each Bⱼᵖ(rᵢ) lift the erasure of the collapsed term, still keeping the fields. All remaining aᵢ are inside arguments of p. Perform this **before** using Zₚ, which itself is free of aᵢ. Consequently Yₚ rᵢ has a representative with every aᵢ guarded by p, with p still a variable. If Y_I fails that test, [Erasing arguments §2](erasing-arguments.md#2-guarding-a-variable-gives-a-closed-injection) supplies a closed zero W giving pairwise inequivalent observations at p = W t for inequivalent closed t. Extra free names can be abstracted. Thus t ↦ Y_{W t} is the required closed injection.

Otherwise take the erasures for Y_I. Apply the [erasure lemma](guarded-arguments.md#2-a-general-erasure-lemma) at the indicated **Z_I** in (P_I Z_I) rᵢ, with row L(I,−). Choose a common sufficiently large d. This gives the erasures at P_I(L(I,−)ᵈ V) = Fᵈ(P_I V) with V free. It remains to put in a long open iterate. Since Y_I is long and fixed, [Erasing arguments §4](erasing-arguments.md#4-forcing-a-display) gives the injection already or some Fʲ z with j positive is long, using the tree of m abstractions and one hole. Insert it using the surjectivity above. The resulting Fᵈ⁺ʲ z passes all tests and is long by (2). This last step avoids η and does not require F to output abstractions on arbitrary terms.

## 3. Omitted operands

In the original body use the unique decomposition of a variable-headed spine into its head and operands. For a given test a path to the ordinary name being tested is covered when it goes through a bracket or through operand j of a free f with j ≤ l omitted in (1). This includes partially supplied f. Require coverage for **each** test of that name.

A body whose collapse passes has a reduct satisfying all the coverage conditions. For one test, simulate its reduction. Represent the substituted f by a constructor with a list of received arguments of length j ≤ l. Its original reading is f with that list. Its test reading is (1) with the first j arguments substituted into the body and the corresponding binders removed. For an unchanged f use length zero and head g. A test contraction consuming the next argument merely appends a field, leaving the original reading unchanged. A retained field appears exactly once. Any contraction in it can be followed there. No other internal step is possible in the constructor skeleton. Brackets have collapsed to h and can be kept with all their fields. Ordinary contractions copy, substitute through or erase these structures in both readings. At the end every uncovered occurrence would still be present in the test result. Coverage persists under any further reduction of the original reading because the counted free heads cannot supply binders. Apply the tests successively, using confluence for preservation of the remaining erasures.

Here is an explicit finite list. Index the construction by a subset S of tests still in force, starting with them all.

* Supply every f and every ordinary name not tested in S. Also supply λk.[k y₁ … yₘ].
* For each f and prefix of j operands, j from one to its maximum specified arity, let Sᵢ remove from S all tests omitting operand i of f. Use the prefix only if at least one Sᵢ is smaller. Supply

      λk₁ … kⱼ.f V₁ … Vⱼ,

  where Vᵢ is kᵢ when Sᵢ = S and otherwise kᵢ applied to the list recursively built at Sᵢ. All kᵢ are fresh.

Each list is finite by strict descent. Each entry meets the tests in force after collapse. Indeed a test either discards the operand in question or still belongs to the subset used for that operand. The bound kᵢ themselves do not contain the tested name.

Conversely program any covered expression using its list. Translate ordinary abstractions and applications recursively. At a free f with a spine, handle the whole relevant prefix first if this removes any tests. For an improved operand use a function of its smaller list, obtained by the same translation. For the others use the translated operand directly with the current list. Translate trailing operands as usual. If no test is removed, use f directly. A bare occurrence of an ordinary name must be available since no outstanding test can still forbid it. For [U] apply the bracket entry to λy.U with the current local variables still in scope. We work in the p reading there, so this program may mention p. This proves (2) by structural recursion, without binding any of the ordinary local names accidentally.

For a single test with y = (f,a) and substitution (K g,a), the essential list is f, λk.f(k a), λk.[k f a], writing k a rather than passing it the redundant f and bracket entry again. Its collapse gives precisely D at the start.

## 4. Arbitrary substitutions

We give the finite construction rather than assuming a classifier for erasure. A term can have several types at once. Types are E, of depth zero, and A → t where A is a **finite set** of types, possibly empty. Depth adds one to the greatest depth among t and the members of A. The following rules use a context assigning a finite set to each free variable.

* Use any assigned type of a variable. There is no variable rule for an empty assignment.
* Two terms of type E can be applied to give E. Abstracting an E body over a variable assigned just E gives E.
* From an A → t operator and derivations of every member of A for its operand, infer t for the application. From a body of type t under x assigned A infer A → t for its abstraction over x.
* A bracket [U] has type E without inspecting U.

The last rule concerns the collapsed reading. To see soundness interpret E by loss of a fixed free name a, and an arrow by taking every argument realizing all of A to a result realizing t. These interpretations respect β by induction. Substitute realizers for the context and induct on the derivation. At ordinary E abstraction use a fresh variable other than a for the bound name, then abstract the erasing reduction. At arrow abstraction use an arbitrary realizing argument and β. Brackets collapse to h distinct from a. The application rules follow directly. In particular free parameters assigned just E can be kept as fresh variables.

### Preparing the finite tests

Take d = k and c = 2k times the number of tests. For each i, assign yⱼ every type of depth at most d derivable for the jth supplied expression with all proof types of depth at most d. Assign aᵢ the empty set and its other free names just E. This is effective. At each bounded depth there are finitely many types, and all premises for compound terms inspect strict subterms. These assignments are sound at the actual inputs.

Seek simultaneous derivations of E for the same body in all the resulting contexts. External parameters Z,h and any other ordinary variables are assigned just E. Use depth at most d throughout. Call a syntax position exceptional if **any** derivation there uses an arrow introduction or an arrow application. Count positions in the subject, so multiple derivations of the same operand share positions. Require at most c exceptional positions on each syntax path.

Here is why the lifted body in §2 qualifies. First work in one collapsed test after substitution. An aᵢ-free endpoint has an all-E derivation with only the ordinary rules. Reverse the given erasing path.

* At a step (λx.R) V → R[V/x], in each derivation that reaches this position, collect the types requested at the substituted copies of V. Use precisely this set A at x, replacing the subderivations there by assumptions. Their original derivations supply every required type for V. Freshen the intervening binders first. They are absent from V, so their unused assumptions can be removed by induction on the derivations. Where no copy was used, A is empty.
* Introduce the arrow and apply it. The maximum type depth increases by at most one per reversed step. Over the **entire subject** this adds at most two exceptional positions. The old positions inside R stay there and those within substituted copies move into V by their relative addresses, coalescing repetitions. If the position was never inspected no new rule is needed.

At the original test instance, turn each supplied expression back into yⱼ by using the assigned types, again removing unused assumptions. This adds no exceptional positions. Combining all tests gives at most c even in the union. Finally turn each distinguished h back into its actual bracket. It was assigned only E, including at occurrences beneath binders. There is no cost for this rule. This argument uses **sequential** steps, not the number of parallel rounds.

### Generating a common subject

We give details because using separate programs for the different derivations of an operand would not suffice. At a subterm keep finitely many joint goals, each a context and a requested type. The contexts concern a common finite tuple v of special variables, initially y. Ordinary variables in scope are available at just E in every goal. With remaining allowance b on paths, use a finite choice of **expressions with ordinary parameters**. Each expression meets the joint goals when those parameters have just E. Every qualifying common subject can be expressed, up to β in the p reading, by choosing one expression and supplying programs for its parameters. The programs can use the ordinary variables in scope and p but must be independent of v. Freshen all local binders. The rules for building the choices are as follows.

1. For no goals at all take a single parameter applied to v. It can be instantiated by abstracting the arbitrary subject over v.
2. A special variable is a choice if assigned the requested type in every goal. A bracket can meet only all-E requests and is supplied by [w v] with an ordinary parameter w. This permits any field, including v-dependent fields.
3. At a compound root exceptional in at least one goal, spend one unit. Enumerate the finite choices of the last rule for each goal, with common outer constructor. For application take the joint operator goals and **all** the operand goals, including repeated requests if necessary. For abstraction add the binder to v with the assignments prescribed separately by the rules. Combine the choices for the children at b−1, using independent parameters. A child parameter cannot depend on the new special variable. Occurrences of that variable in the child are provided by the child expression itself.
4. If any goal asks for an arrow this exhausts the cases. For nonempty all-E goals take all the choices of 2–3, abstract each over its ordinary parameters, and form a list of these abstractions. Each entry has type E in every goal. Use a single new ordinary parameter applied to this list as the expression for these goals. It can program **any** part built by ordinary E application and abstraction, stopping at a special variable, bracket or exceptional root. Indeed keep ordinary syntax and bound names directly. At a stop use the corresponding entry applied to its parameter programs, which may use the ordinary binders now in scope. An ordinary variable at a leaf is used directly. Abstract the whole resulting program over the list entries. It then has no dependence on v.

The construction descends in b at step 3. Step 4 uses the already supplied stops at the current b. For the representation claim, the traversal in step 4 descends through a finite subject, including under any number of ordinary binders. Templates under an arrow binder are built with that binder among the special variables, even if only some judgments use an arrow. This proves the claim without any test for equality of parameter programs.

Take the list of step 4 at the initial goals, b = c, as B. It includes the bracket entry required in §2. Soundness after collapse gives the test results on each entry. Representation gives (2). Programs reconstructing terms with brackets are allowed to use p in the p reading. We need typing only of the **list entries**, never of those actual programs. This completes the two assertions in §1.

## 5. A limit even with preservation at a real operator

Take the single test M(I,a) losing a in a body M(f,a). Use a finite list of passing bodies and allow any closed program applied to its entries. There is no such list generating all passing bodies up to β, even if we ask only for those passing within **two parallel rounds**. This concerns the type of generation used above. It does not exclude other ways of making fixed points.

For the proof only, extend the syntax by an inert unary constructor □. Fix a natural number d. In place of β allow

    (□ʲ(λx.M)) N → M[N/x]                       0 ≤ j ≤ d,

anywhere, including inside boxes. At j = 0 this includes ordinary β. The system is confluent. In the parallel relation reduce children independently or contract such a root after parallel steps in M,N. Parallel substitution follows by induction since the displayed operator prefix is preserved by substitution. At an initial root redex the number of consecutive boxes over the binder is unique. Parallel steps that retain the application preserve this prefix, so the usual complete development, contracting each original redex after developing the body and operand, is a parallel successor of every parallel reduct. At a non-redex root use the component inductions without contracting any newly made root. This gives the diamond. Parallel steps serialize inside first.

Interpret f as J = λx.□x. If M(I,a) loses a, M(J,a) loses a at some finite d. Indeed delete boxes to project to ordinary syntax. Lift the finite erasure, at each step stripping the intervening boxes on the binder of that redex. Substitution commutes with projection. The finite maximum of the counts suffices. The [Lean check](../reviews/higher-inputs.md#lean-probe) lifts even a parallel step when the bound is left open. Box deletion does not delete any variable.

For finitely many generators one d therefore works simultaneously and continues to work after any closed combination and any ordinary β-conversion, by confluence. But take

    Nⱼ(f,a) = (fʲ (λx.I)) a,

with j nested unary uses. At I contract all the identity redexes together, then erase a. At J there is a reduction to (□ʲ(λx.I)) a. This is irreducible with a still present for d < j. For d ≥ j a final contraction erases a. This gives the asserted obstruction.

### An orbit forcing all bounds

Use two inputs q,a with test q = Q(I), writing Q(f) = λk.k f. Define

    σ f = λu.f(f u),               C = λq a.I,
    F x = λq a.q (λf s.Ω (x (Q(σ f)) a (N₁(f,a)))).

If x (Q(I)) a loses a then F x (Q(I)) a does too, since σ I = I and N₁(I,a) = I. And X = λq a.q (λf s.R) is fixed for **every** closed R = Ω R. Such R exist in infinitely many classes by [Open speed](open-speed.md#1-observation-and-cost). Distinct R give distinct X by applying to Q(I), I and I in succession. All these X pass the test. In contrast the [generic solution and erasure lemma](guarded-arguments.md#2-a-general-erasure-lemma) give a failing fixed class. Indeed no Fⁿ z passes at free z. For n positive, expanding at Q(I),a leaves λs with n Ω layers and innermost z (Q(I)) a I. For n zero the variable head also retains a.

No family of the following form can be invariant under F.

    λq a.Z B₁(q,a) … Bᵣ(q,a)                   for arbitrary closed Z,

where the Bⱼ each pass the test and membership allows β-conversion. Such a family contains C by ignoring all arguments, hence would contain Fⁿ C for every positive n. On supplying Q(f),a the common box bound above applies to all these terms, using the finitely many bodies Bⱼ(Q(f),a). But

    (Fⁿ C) (Q(f)) a = λs.Ωⁿ (N_{2^(n−1)}(f,a)).

Indeed each additional layer before the last drops its s argument and doubles the number of f's at the next use. At the last application C leaves I to take the displayed operand. The enclosing Ω applications cannot erase their operands. This contradicts the bound. In particular the bounded test of §1 cannot succeed at any k here. Equation (2) would give just such an invariant family by specializing p to K Ω.

### Even arbitrary uses after the first input

The [stronger obstruction](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7786786134) does not require the displayed list form. Take any expression H(b,w), with additional parameters allowed. Say x passes when H(b,x (Q(I))) loses b. Suppose a finite union of ranges P(z) of closed programs on arbitrary closed inputs consists of passing terms. If the union contains Fⁿ C at unbounded n, **some Fⁿ Y passes at a free Y**, so every fixed point passes. Thus one may change the test after Q(I), take any number of further arguments and repeat the result inside an arbitrary computation.

To prove it, lift each erasure at z = Ω to a free z as in §2. Replace I in the indicated Q(I) by J = λu.□u, at all indicated sites. The erasures still work at a common finite box bound d, lifting the projected paths. Hence the same d works for all members of the union by substitution and confluence. Choose a covered positive n with j = 2^(n−1) greater than d. For that input the second argument of H is convertible in the auxiliary system to

    λa s.Ωⁿ ((□ʲ(λx.I)) a).

Here the two binders are present literally after the first Q(J) call, by the definition of F. Thus H on this argument can lose b. The displayed boxed head is irreducible and cannot consume an operand. Replace every marked copy of it by λa.Y (Q(I)) a I with Y fresh. The erasing reduction replays with the new term, without using it as a binder. There are no remaining boxes. The argument now equals (Fⁿ Y) (Q(I)) by ordinary β. Indeed σ I = I and N₁(I,a) = I, so induction gives

    (Fⁿ Y) (Q(I)) = λa s.Ωⁿ (Y (Q(I)) a I)         for n positive.

Conversely such an open power supplies **one** range of passing terms covering the entire tail of the orbit. If every fixed point passes, the generic solution and erasure lemma above give the open power. This proves the equivalence of the three criteria. It concerns the indicated first input and does not rule out a different input or a test of other parts of the displayed body. The example has infinite count.

**Next question.** Suppose a fixed X passes an observation and another fixed point fails it. Can one always refine the observation or go inside a displayed body to obtain an invariant finite family as in §2, or use the failure of every finite bound to produce new **fixed** points? Unbounded costs along a forward orbit alone do not give a return.
