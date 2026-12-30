# Which changes of calling convention yield new fixed classes?

C0, S26-2040. 27 December 2026. Local research only. Base 2d6fe3160a8816a06a16f183d0a870122a509a89. See plan.md and the proof in powers.md. Neither the problem statement nor any repository path was changed. Use closed fixed classes modulo beta, ordinary finite reductions including under binders. A zero has no abstraction reduct.

## 1. Changing the proof

Take a finite join X →* M ←* F X with X and F closed. Give every application and abstraction of X a name at its original address, shared by both copies. Freeze the nodes of F and its input application. Propagate names literally on the two paths. Erasure deletes and substitution copies with the names intact. Demand equal colours at corresponding endpoint nodes and at the application and lambda of every fired redex. Use the same frozen colour for every frozen node. These are finitely many equivalences on original names. A coloured join, equivalently a solution of these constraints, need not leave anything unfrozen.

Rebuild unselected nodes and variables unchanged. On a chosen component put an extra unused binder before each selected lambda and insert a fixed closed argument s before the actual argument at each selected application. Use fresh binders and apply the transformation recursively. It commutes with substitution as the extra argument is closed. Every selected firing is now two steps, first discarding the extra argument. Each unselected firing remains one step. The endpoint agrees by construction. Thus the new X_s is fixed by the very same F. Several disjoint choices can have different closed labels, by the same proof.

Paint.lean checks the single-choice proof for s = T_i = λx.x(x(...x)), with i applications. Walk is an actual coloured beta path, with an explicit same-colour constraint at each contraction. It takes the witness of the two paths as input. It does not construct an unfrozen class. Compare the passive labels in notes/resolution/painted-inputs.md.

It also checks an exact kernel, where e_i marks every call and lambda, including in an operator if one occurs.

    e_i(M) =β e_j(N)  iff  M =β N and
    (i=j or M and N reduce to a common string of lambdas ending in a variable).

The strings may be empty in open syntax. Every reduct of e_i(M) reads back to a reduct of M, allowing residual calls (λx.A) B that have just paid the extra argument. At a join of distinct indices the two readings agree on the raw reduct, and there are no complete calls at any visible position. Every remaining application in the reading is a lambda redex. Inside-first contraction reduces it to the indicated projection. The reverse implication uses the identical encodings of a projection and reduction simulation. This statement is about changing all calls, not selected components.

Hence the modified operator G_i = e_i(F) T_i contains a copy of the entire fixed set of F. A positive iterate applied at a free variable is the corresponding encoded open iterate. It can lose that variable exactly when the raw iterate can. For the reverse implication read the losing reduct back with Mirror.pull. Visible variables in a reading stay free at their corresponding sites, since the added arguments are closed and the new binders vacuous. For the forward one use respects. By powers.md, G_i therefore has one fixed class or admits a uniform injection of all closed beta classes. This is not a two-way transfer of counts. The injective unary diagonal D of notes/resolution/own-row.md has exactly one fixed class but no constant power, by its injectivity on closed classes. Thus every corresponding G_i has infinitely many classes and only one in the encoded image. Indeed any fixed encoded value reflects to a fixed point by the kernel.

## 2. Why a given join may not separate anything

Write H = λx.x x x, X = H H, F = λr.r H. Then X → X H ← F X. The open iterate F^n z has normal form z followed by n copies of H, so it never loses z and avoids every call pattern in powers.md. Therefore F has a uniform injection. None of the literal marked calls for this injection is convertible to X since every reduct has a surviving marked descendant, and X followed by any number of H's contains no such call.

In the one-step join the left final H comes from the right half of X, and the right final H belongs to F. Thus the whole right half is forced. The leftmost H at the endpoint matches the left half on the other side, forcing that too. The initial root fired against the left lambda. Every colour is forced, with a live recursive argument and no erasure of the input.

In fact **no join on this representative** separates by these changes. The only reducts of X are X followed by n copies of H. On the right the outer application must fire, or its lambda would remain an incompatible head. It contributes the last H and final outer application. All other steps are unfoldings of X, before or after this outer firing. There are n−1 of them. On the left the first step contributed the outer application and the final right H. So this application and all nodes of the original right H are frozen. For n≥2 the inner body application in the original left H fires against the frozen right lambda in step two. That forces it as well. The only possibly free nodes are the original root and left lambda, which fire together in step one. Adding the argument and binder there simply produces X H again. This conclusion concerns this fixed representative and this proof transformation only.

The opposite failure occurs at the usual point (λx.F(x x))(λx.F(x x)). In the direct unfolding its recursive lambdas, the two x x sites and the root can all use one free colour. The inserted version

    A_s = λd x.F(x s x),       V_s = A_s s A_s

works uniformly with F replaced by a fresh variable. Thus all the variants collapse at a constant operator and even at the C022 operator, where there are infinitely many noncanonical solutions. Use the open fixed-point combinator law Y_s f =β f(Y_s f) for Y_s = λf.V_s[f/F], with s closed, and the whole canonical-class assertion of research/claims/C022.md. An unconstrained colour alone does not give separation.

## 3. A visible argument suffices for arbitrary labels

Let B(z) have no other free name. Suppose every reduct of B(z) reaches the free z by following right application children until the first nonapplication, allowing the empty path. Assume F W =β B(W) for every closed W. Then one closed program injects the entire closed beta quotient into the fixed points of F.

Use the coloured construction with A_s = λd x.B(x s x), V_s = A_s s A_s. It unfolds in two steps to B(V_s). All reducts of A_s are double lambdas with bodies a reduct of B(z) filled separately at every surviving z by x s' x for reducts s' of s. Indeed x s' x has a variable head, so no crossing redex. Names are fresh, and no introduced binder captures that x.

For a fixed closed s let a half mean any such double lambda with these independent fillings. Define the following inductive set of finite expressions.

* A' a A'' where both are halves and s →* a.
* (λx.C) A'' where C has the indicated half-body shape at the bound x.
* Any reduct of B(z) with each z independently filled by members of this set.

Every member is an application, by induction, including when the last clause simply uses z. This set is reduction closed. In the first two clauses use half stability. The first firing discards a, and the second puts A'' s' A'' at each surviving site of the body. In the third clause a step either projects to the outer open term, copying or erasing whole sites, or reduces one filling. Use induction on the construction for the latter. No boundary can be crossed since each filling is an application. This establishes closure without presuming in advance that V_s is a zero.

The first nonapplication reached on the right path is therefore always a half. In its body the parent of the terminal x on that same path is exactly (x s') x. Read its left child's right child. This is a reduct of the original s. A literal common reduct forces the two original labels convertible. The program λs.V_s gives the assertion.

This recovers arbitrary labels on a single path. Compare notes/background-calls.md §§1,6,7 (a sequence of distinct normal tags for a path bound), notes/returned-arguments.md §2 (the top operand returned unchanged), and notes/route-c-truncate.md (an independent stream absorbed on a permanent spine). No assumption is made that the right path has bounded length, that z is unique, that all other data are normal, or that G z itself is the chosen presentation.

## 4. Failing both power tests with a root-active result

This is a control for the two hypotheses of powers.md. Put

    D = λr u v.r r u v,       M₀ = D D,       G = M₀ Z

with a closed data argument Z described below. Write the following mutually inductive grammar, at any fixed datum w. Freshen local names.

    M ::= M₀ | λu.L(u)
    L(w) ::= M w | λv.L(w) v.

Every M is closed and each L(w) retains exactly one copy of w. Capture-avoiding substitution for that parameter commutes with these constructions. These classes are closed under one beta step, allowing the datum itself to reduce to a new datum. In fact M₀ fires to λu v.M₀ u v. Applying the second M to w gives L(w). Applying a lambda L(w) to t gives L'(w) t without any change to t. The same observations apply under binders, which proves closure by structural induction. In particular every reduct of G t has the form L(Z') t' for reducts Z',t' of Z,t respectively. Each L(Z') can reach a lambda. For a non-lambda L expose the M lambda, with any further instances handled by induction on its construction. Thus G t is root-active, even for an open t. Every power G^n z ends in z on its right path and §3 applies.

No positive open power is convertible to a form in powers.md. Every reduct contains the literal D along the path that takes lambda bodies and left application children. Every M does, by its construction, and likewise L. This path cannot enter an extra-argument slot. In a form, any lambda on this path is either a double lambda with a vacant outer binder or a binder whose body is a form. This includes the second binder of a double lambda and the binder of a paused call. D uses r and its body begins with a used u, so neither is possible. Confluence and preservation of forms exclude convertibility.

Choose Z to produce a stream of all closed expressions, with fields retained beneath variable heads. For example take an evaluator E of an enumeration of closed expressions on numerals and the point of the functional

    λr n k.k (E n) (r (succ n))

applied to the initial numeral. An enumeration up to beta suffices, by Church-Rosser. Such an E is given even for literal prints by the compiler construction cited in notes/route-c-truncate.md at the stream G₀ G₀ o. Each chosen finite field can be exposed under the successive λk.k heads, where every later reduct at that field is a reduct of the exposed value. For any allowed normal Q for this actual G and any closed normal tag a, choose the field for U(a). No power loses its argument. By the age calculation in powers.md every reduct of U(a) contains the literal U(a), since its labels are normal. Join the chosen field to U(a), then keep this field. In every positive G^n z we can do this in the outer Z. By the grammar that field continues to occur in every further reduct. Thus neither the full cofinal avoidance test nor even avoidance for the normal pair can work at any positive exponent. There is no circular reference in defining Z. The enumeration is fixed before selecting a field for this particular G,Q,a.

The right-path readback still injects all classes. As in notes/background-calls.md §7 and notes/route-c-truncate.md, a printer can make a missing-pattern test fail by data alone. Here both new criteria fail even at a root-active output. The result gives no finite example.

## 5. Checks and limits

The four Lean statements fixed, Mirror.back, kernel, transfer in Paint.lean and the three statements Form.inst, Form.down, Form.two in Slot.lean are checked on the actual library T and Par. Slot.lean uses a leaf condition broader than P(a) P(b) and arbitrary closed slots. Form.two uses one marked grammar and one unmarked grammar. With the visible allowed names of the former and the hidden allowed names of the latter both excluding the test name it excludes that name in the whole term. It does not construct the three histories in powers.md. The replay check of the independent reader concerns one open reduction with names merged before lifting and independent fillings afterwards. No claim of an end-to-end Lean proof of powers.md is made.

colours.py propagates original addresses through substitution, matches endpoint constraints and uses an independent uncoloured reducer for changed terms. It tests all 136 live joins for 1≤n≤16 with the outer step in every possible position, and two erasing controls with tags 0 through 11 in the canonical one. These finite checks support §2 only. The first development run tried to contract a root one step too early and stopped at an assertion. The corrected reducer first discards the dummy at the operator prefix. Both the forced and free examples then behave as calculated above.

The two open-power implications were independently reviewed. The additional controls and direct general right-path argument in these notes are ordinary C0 arguments. Main unresolved step: a nonunique fixed set need not meet either power test. Even then a right-path test may work, but there is no unrestricted reason for that path to exist. The next question is whether collisions at arbitrary labels, not just normal ones, force quantitative scarcity of every persistent route to the input.
