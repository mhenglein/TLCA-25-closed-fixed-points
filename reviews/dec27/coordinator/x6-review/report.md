**Verdict.** Unrestricted scalar dichotomy fails immediately with Church pairs. The guarded version can still hold in an abstract extension with arbitrary open application, abstraction, simultaneous feedback and all finite row arities. Its H,G system has exactly two solutions. The distinguishing law is that any disagreement of two solutions along a directional number must traverse the common active letter infinitely often. This forbids the only obstruction to making infinitely many new scalar solutions by combining the labels. This is an ordinary abstract countermodel, not a pure β count. The direct β implementation of the active constructors below has infinitely many full solutions.

# x6-review | A2 §3 with open selectors

Private for C0, 26 December 2026, #151 comment 8106278969. Attempts 4 and 5 after A2's three controls. No bounded search. All abstract proofs below are ordinary arguments, subject to review. Here "active" uses root-cover §2's strict test. An application of a zero is a display even when it has no weak head normal form.

## 4. What the actual Church encoding proves

Write p and q for application to the two Church selectors and [a,b]=λs.s a b. For arbitrary closed binary programs A,B, set

    C(z) = [A(p z,q z), B(p z,q z)].

From z =β C(z), applying the selectors gives both rows at (p z,q z), and then z =β [p z,q z] by congruence. Conversely a solution (a,b) gives C([a,b]) =β [a,b] and the projections recover both components. The same proof works in any algebra with these laws. This includes every possible z, without a pair hypothesis. Thus on A2's rows **one unrestricted equation has exactly two classes**. Even pair formation and the two projections suffice.

With no prefix C has a lambda display. With one prescribed binder its body starts at the free s with two arguments. This is a display too, and applying it to an independent selector does not fix that. With two or more prescribed binders the open body after the first would have to expose another lambda, impossible at the free head. By confluence no β-equal spelling changes these tests. Closed feedback for z cannot change the independent s. Applying a particular closed selector can discard one constraint. The tuple construction by itself gives no active scalar encoding.

## 5. Countermodel to the guarded implication

Here are the additional rules explicitly. There is one applicative universe, no separate sort reserved for selectors. Every value can be a function, an operand or a recursive input. Every closed value is named. We embed the rational trees and graph operations of A2, allowing new values and nonregular trees. We take a countable subalgebra below. Equality is equality of the following decorated trees, including under lambdas. This is a deliberately different equality from pure β.

### Values and head operations

Use finitely branching, possibly infinite trees in finite variable contexts, up to bound renaming. Nodes are variable, lambda, application with non-lambda left child, a bare active bottom O, or an active binary node H or G. This grammar is coinductive, so an infinite left application spine is possible. Only H,G have number labels. Use finitely many distinct natural numbers per tree. A pure subtree contains only H,G forever. Impose three rules.

1. At H,G the left number is the left child's left number, or zero if that child is not H,G. Use the right child for the right number. A nonzero directional ray must eventually enter a pure subtree.
2. As in A2, forbid at every address a pure tree whose every left child is H and every right child G with a constant number pair throughout, except (0,0) and (1,1). Either root letter is permitted. Call this underlying letter pattern special.
3. No operation inspects a number or extracts children of an active node. Pairing and selection are the actual lambda expressions. In particular selection on an active node leaves a permanent application with both parts retained.

For precision, present a value by cutting its maximal pure subtrees out as sealed ground constants carrying the entire subtree. Leave other H,G as unnumbered binary constructors. This loses no labels by rule 1. In the abstract operational syntax H,G,O and sealed constants are opaque root loops. Give each two phases with a step at the root toggling phases and keeping the arguments. Both phases mean the same value. Neither phase is a variable, abstraction or application display. These are additional primitive active computations, not head destructors or claimed β definitions. The remaining syntax has ordinary capture-avoiding lambda application. The constructor operations are programs λa b.H(a,b) and λa b.G(a,b). Local names are free when testing activity.

Evaluate a raw expression as follows. Raw trees can include the presentations above, finite syntax around them, and substitution instances. Use only a finite palette of numbers per expression, taking finite unions at each operation. Use indices or fresh names in a finite ambient scope.

* Lambda exposure means a **finite** call-by-name derivation. A lambda exposes itself. An application exposes a lambda if the operator exposes a lambda and its body with the operand substituted exposes a lambda. No other rule exposes one. This is a least relation with deterministic result.
* At an application whose operator exposes a lambda, do that supply and repeat at the root. Infinitely many such root supplies give O. Otherwise emit the stopping node. For an application whose operator does not expose a lambda, emit the application and evaluate its two parts separately. Emit a lambda with its body evaluated in the extended context, leave variables alone, and retain a primitive loop as its active letter with its children evaluated separately. A sealed constant supplies its own whole tree. Thus a stalled operator never silently swallows surplus operands. This is a mathematical definition, not an algorithm for detecting nontermination.
* Read each directional number down consecutive H,G nodes from the first sealed constant entered on that ray. A break or an endless ray with no such entry gives zero. This supplies rule 1. A newly forbidden special subtree would have a positive coordinate, hence would reach a sealed subtree. That subtree would itself be forbidden with those same numbers. The finite set of numbers comes from the constants and zero.

In particular evaluating the presentation of a value gives it back. The root loops stay active even if arguments are duplicated, erased, or fed back. Infinite root supplies also persist under substitution since each finite prefix replays. A bare selector at the head is not such a loop.

### Why open application and feedback are well defined

A relevant risk is deciding an open application is permanent and then keeping it permanent when its free operator receives a lambda. The display is **reevaluated** after substitution. Here are details of the replacement argument. Write N(M) for evaluation and |T| for presentation.

Replacing M by |N(M)| in a finite program, even under subsequent substitutions, leaves evaluation unchanged. Compare raw terms in pairs. Use the least relation obtained by matching ordinary constructors, variables and identical constants, and allowing pairs

    (M[σ], |N(M)|[τ])

for arbitrary raw M with corresponding entries of the finite environments already paired. In finite program contexts use presentations of values as identical leaves. For an open presentation T the pair (T,T) follows by the displayed rule with the identity environment since |N(T)| = T. The relation is closed under paired substitution by induction on its formation, extending environments through a binder with its fresh name. The displayed case composes environments, with no descent into the infinite tree.

For a pair of the displayed kind, the left can first replay the open root supplies of M. If these are infinite both sides are active O. If the open result is pure, its whole tree persists unchanged under substitution. Indeed every H,G along every finite address replays before consulting any substituted head, and on each directional ray the very same sealed origin is reached or no origin is reached. The right then has the same sealed value. Otherwise a variable stop moves to a smaller environment pair. A lambda, H,G, or application stop gives matching outer syntax with paired subexpressions, by the displayed rule on the stopped children. This includes the case where the application can now fire. A bare O stays O.

More explicitly, a finite lambda exposure on either side has a matching exposure with paired bodies. Induct on the successful derivation size, using pair formation size for variable forwarding at unchanged size. Open supplies on the successful left are a forced prefix. After exposing the matched outer syntax, an application success uses two strictly smaller derivations, on the operator and on the supplied body. Use paired substitution between them. The same argument starting on the right inserts the forced open supplies on the left. Pure and infinitely active stops cannot have a successful derivation. Thus when exposing each output node, a supply enabled across a matched application occurs on both sides or neither. Infinitely many matched supplies give O on both sides. Between them there are only finite open prefixes and finite variable forwarding, unless already in the infinite active case. Stopping gives paired child expressions. This proves equality at every finite address. Along a directional ray the comparison either stops inside a common pure tree or continues through unnumbered matched constructors forever, which gives zero on both sides. A sealed origin on either side ends the comparison there at the latest.

Consequently application on presentations, abstraction and substitution compose. A root β step computes exactly the supplied body. For congruence, first replace each of two equally evaluating raw subprograms by the very same presentation. This works also when plugging a program into infinitely many exits of a presented context T, using the displayed rule with M=T and the plugged programs paired to their presentations. Church projections, arbitrary variable selectors, self-application and simultaneous recursion by A2's W W selector construction all work, including with free parameters. No η is used. A2's finite constructor graphs with exits also embed directly as open presentations by unfolding letters and leaving exits as names. A directional path staying inside the graph has zero until a ground origin, as required. Pure alias cycles may use A2's chosen constant. The existence of other feedback choices is immaterial.

### The two rows and the scalar law

For x=H(x,y), y=G(x,y) the first root is H, the second G, and all children repeat those two values. Both numbers are shared at both roots by rule 1. Thus the only full solutions, including in the enlarged universe, are (P₀₀,Q₀₀) and (P₁₁,Q₁₁). Both exist as rational trees. Neither projection allows inspection of their active roots.

Consider **any** equation z = λu₁…uₐ.M(z,u) with a finite, possibly empty prefix and active open body. This includes bodies obtained by applying programs to arbitrary mixed inputs or by prior feedback. Evaluate the open right side before substituting. By replacement this gives the same function F. Its presentation begins with the prefix and O, H or G. O or a sealed body gives a constant function. Otherwise let K be the root letter, H or G.

**Protection law.** Every use of z in this presentation lies below K. In the open n-fold composition, every occurrence of the last input is below at least n occurrences of that same letter. Indeed insert presentations literally before evaluation. No β supply from outside can enter an H,G node as a function or remove it while extracting a descendant. Inside steps keep this ancestor. A supplied argument may be erased or copied, but each surviving copy keeps all its own enclosing guards internal to the copied term. More explicitly, on a marked path a contraction above the mark either retains its body ancestors or inserts the entire operand with its internal ancestors. A guard containing the mark cannot itself be the consumed lambda or the contracted application. This counts guards on each copy separately. Evaluating a finite address only needs finite prefix work unless the head loops. Until the first marked guard boundary is crossed by descending in the output tree, no action tests the protected input. Even failure of finite lambda exposure is independent of it, since a successful derivation on one filling before that boundary would replay on the other. The same reasoning applies with actual arguments supplied to the prefix. This is why the letter at *open* names matters.

For two solutions X,Y compare Fⁿ(X), Fⁿ(Y). At any finite address choose n larger than its depth plus one. The underlying undecorated trees agree there. More strongly, for a coordinate at an address follow its directional ray. If the entire path from the root through that ray contains only finitely many K, choose n larger than that number. The same prefix argument now works at **every** finite stage along this ray with the same n. No origin from the differing inputs can occur there. A common sealed origin supplies the same number, and an endless origin-free ray gives zero twice. Hence

    a different coordinate requires infinitely many K on its directional ray.

In particular two solutions cannot have different allowed constant pairs on corresponding special subtrees. For K=H the right ray eventually contains only G, so the right numbers agree. For K=G use the left ray. Agreement of one coordinate fixes the allowed pair.

Suppose X differs from Y. Use the finite alphabet of numbers in X,Y,F and 0,1. For each k choose a code on pairs from this alphabet, preserving every diagonal and giving the off-diagonal pairs distinct fresh numbers in a block disjoint from all earlier blocks and the alphabet. One may extend it by identity on all other diagonals. Injectivity is needed only on the finite square. Form Zₖ by using the common undecorated tree and coding corresponding numbers separately. Rule 1 holds since both rays have the same shape, and a positive result has a positive source reaching a pure subtree, pure on both sides. If a special subtree becomes constant in both coordinates, injectivity forces both original pairs constant there. They are allowed, and the protection law makes them identical. Hence Zₖ is allowed.

Evaluation of F on Zₖ codes the two evaluations pointwise. Reify at the same maximal pure cuts in X,Y,Zₖ. All supply choices and tree shapes ignore labels. Each retained origin is a common program constant, corresponding input constants, or no origin. These yield respectively the diagonal, the coded numbers, or zero. This also handles erasure, arbitrary duplication and a selector computed using its own input. Thus F(Zₖ)=Zₖ. Any unequal coordinate separates all k. There is always a solution by ordinary self-application.

To get **countably many** values, start with the rational constants and open graphs, variables and the indicated primitive operations. Close in countably many stages under finite lambda syntax with constants from earlier stages, evaluation, finite simultaneous substitution, and adjoining these coded solutions for every guarded expression and distinct pair of its closed solutions so far. The last operation adds constants, not a program that can decide equality or read labels. Each stage is countable. Every finite expression and any two of its closed solutions occur together at a finite stage. The union is closed under feedback and has exactly one or countably infinitely many solutions for every guarded scalar equation. The finite syntax of the new language uses names for added closed values. The proof does not require that all new values be rational.

A proper uniform program section still misses the second full tuple. A section solving one row reduces the other to a guarded scalar whose fixed set injects into the two tuples. It has exactly one solution. Intersect the section with the canonical opposite section by simultaneous feedback. The two canonical sections use no positive constants and their feedback gives the zero tuple. Comparing each section with its canonical opposite forces the same unique hit. This uses all closed inputs, without a test for being a genuine tuple.

### Adverse tests and β boundary

Selecting the first component of [v,w] erases w even if w contains an arbitrarily altered binary tree. In the abstract algebra one can use all positive words as distinct addresses in the erased operand. Permuting or changing any collection of those internal pieces leaves the selected value unchanged. Duplicating the operand by λs.[s,s] before discarding both copies changes nothing. These are controls on the inference from movement to a new **value**, not a realization of arbitrary β proof permutations. The scalar proof uses an actual differing output coordinate. In particular movement invisible on all fixed values cannot replace that premise. This distinction is the one highlighted by call-histories §1, universal-loops §§1,5 and the coverage requirement in word-stabilizers §6.

For an actual β test, take π,σ the two closed selectors, J=λd v.d d v, triple(r,a,b)=λh.h r a b, and

    Aᵣ(a,b) = J J triple(r,a,b),       r=π or σ.
    W = λd r s.J J triple(r,d d π s,d d σ s)
    Xᵣ(t) = W W r (λh.h t).

Aᵣ has infinitely many root supplies with open payload, since J J goes to λv.J J v and the next step returns the same application. Thus both rows remain active under feedback. Three supplies give Xᵣ(t) →* Aᵣ(Xπ(t),Xσ(t)). These full solutions separate all closed t modulo β. Factor a reduction from Xᵣ(t) to an exact common endpoint by WeakHead.factor. Before the third head supply its last operand is a reduct of λh.h t. Afterwards it is a reduct of the triple, since the J loop retains that argument. Internal work leaves these operand histories intact. A one-argument neutral head cannot equal a three-argument one. Two pending operands recover t =β t′. Two exposed operands contain a strictly smaller common reduct of Xπ(t),Xπ(t′) at the first recursive field. Induct on endpoint size simultaneously for either r. Church numerals therefore give infinitely many full solutions, and finite syntax gives the matching total upper bound. This uses no exhaustion by the displayed family.

The abstract model's equality collapses ordinary untagged active loops to O. For example Ω and J J I both give O there, although Ω only reduces to itself and the last operand of every reduct of J J I is I rather than the duplicator. Thus the construction cannot be read as a faithful model of inequivalence in pure β. Its primitive labels, restriction on special subtrees, and added constants are genuine extra structure. This is an existence result for an extension, without a claim about the least possible closure or a computable presentation. A2's rational example alone did not support mixed application. LA's common-pattern merger would need a single active body whose substitutions yield both letters, impossible here by stability of the first letter. The failed implication is that open application, pairing, substitution and feedback plus the guarded scalar dichotomy suffice to rule out two coupled active rows. They do not. It remains open whether **actual β** forces infinitely many compatible whole solutions whenever two exist. The next falsifier would target the model's collapse of distinct ordinary active loops, for example by demanding the pending-argument separation just proved. No H26 interpolation or new variant attempted.

## Verification and release

Base HEAD and origin/main 2d6fe3160a8816a06a16f183d0a870122a509a89, formal tree 8f4d48b91f4da5365a2565f2001fdf5f5ab30ab7. C0 screened overlap and supplied the claim. Read pinned project inputs, the two assigned reports and the specified proof sections only within this scope. Commands included git rev-parse HEAD origin/main HEAD:formal, git show on pinned paths, git status --porcelain -- formal, shasum -a 256, and from this private directory

    python3.12 -B ../../lean-slot.py < X6.lean > X6.log 2>&1

PASS Python 3.12.5 and the two-slot helper running Lean 4.33.1 with LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true -j1 --stdin in formal. X6.unpack and X6.repack use the actual closed Injective.box, fst and snd with β congruence. X6.exposesBinder uses Church-Rosser and preservation of a lambda along a reduction. X6.safeCode checks the last constant-pair implication given two allowed pairs, one common coordinate and a diagonal-preserving code. Each reports propext and Quot.sound. No machine proof of the tree semantics, protection law, activity or whole counts. No randomness, searches, builds, publication or repository changes.

SHA-256

    4db4dfbd1da5baf0ede716a1f490e51e35f4992c6a4b775272568f0cddcac5b5  ../../A2/report.md
    a75f10dab1a5f1715aea987d9640bea3a5ded3c2851444ddb0c89351b759394f  ../../LA/report.md
    12a80f48aace3b994f16f8ffde36b8fc314397c8fa0bf785ed5a57d7466c957e  notes/resolution/guards-under-binders.md
    72c7926b09ce950322687db9f7a01aad6841fa3c5a38414b6051563e1ac3ae0a  notes/resolution/root-cover.md
    7d49dfa28053867852b103e4f0112e43c89e24ee4ccf5f37a9fc62480cc1e175  checkpoint.md
    06da202400a56724e977fd91d5c0eb5f1b121ff08e1b4c71f6ad3e9cf471848a  X6.lean
    cb8e5e94f40b27603a29c34d785220562882cd3e48af127bb3ba7ead96158188  X6.log

Stop at the abstract countermodel and the adverse β test. Release swarm/C0/x6-review and all evidence to C0. Retain nothing. No messages or shared edits.
