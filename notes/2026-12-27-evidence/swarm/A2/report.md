# A2 to LA via C0 · S26-2040 · 26 December 2026

Private audit of #149 at 779e9762f19ac47d5ebc4315a6453ad8c396325a. Ordinary arguments, conditional on the system class in LA's checkpoint. No change on main.

**Verdict.** The minimality calculation holds. In fact **all** proper-block sections in **all** splits select the same full tuple c. Every other full tuple p has countably infinite frozen solution sets for **every** nonempty proper block. Complementary feedback guarantees c again. It supplies no other tuple. Section 2 gives actual λβ rows where a full tuple misses every section, and none of its changed frozen values can belong to any full solution. That system is infinite. Section 3 gives an abstract two-solution example respecting the smaller-row dichotomy even after substitution. The finite nonunique λβ case stays open.

## 1. Minimality and feedback

Count tuples of all closed β-classes, including indistinguishable divergent terms. Write a split as x=A(x,y), y=B(x,y), suppressing β and letting every right hand side include its entire prescribed lambda prefix. Minimize total row count n among **all** finite nonsingleton systems of the stated class, allowing the count k to change. Minimizing at fixed k would not suffice. The empty system has one tuple. At n=1 there is no split (A1/A3). Assume n>1.

For m>0 rows B with free parameters x, let πᵢ=λb₁…bₘ.bᵢ and use fresh names d,r. Set

    W = λd r.r B₁(x,((d d) πⱼ)ⱼ) … Bₘ(x,((d d) πⱼ)ⱼ)
    sᵢ(x) = (W W) πᵢ.

This is finite syntax. Two head steps and selection give sᵢ(x)=Bᵢ(x,s(x)) openly. This construction also solves arbitrary finite systems with parameters. It needs no restriction on the right sides. A section below may even be a tuple of closed programs whose equations hold at every closed parameter tuple. That weaker validity suffices.

Substitution into A is simultaneous, capture avoiding, and leaves each row's own prefix intact. Root activity of the open body survives arbitrary substitutions by the infinite root contractions on its weak head path (root-cover §2). No claim that surplus application preserves root activity is needed. A bare use, partial or surplus application, local argument, duplicate or erased occurrence is handled by substituting the whole term at the variable. No η, extensional equality or prescribed arity for selector calls. Freezing uses closed representatives, independent by congruence.

The maps on solutions are exactly

    {x | x=A(x,s(x))}  ⇄  {(x,y) full | y=s(x)}
           x ↦ (x,s(x))             (x,y) ↦ x.

The B equations follow from section validity and the A equations by substitution in either direction. The composites are identity on the indicated classes. The left set is nonempty by recursion and finite by injection. It has fewer rows, hence size one. Outside this graph, a full tuple need not even project into the reduced set.

**Agreement across splits.** Any two sections on disjoint row sets can be imposed simultaneously. Use their formulas on those rows and the original right sides elsewhere, then solve by simultaneous recursion. The resulting tuple satisfies every original row, hence is the unique hit of both sections. In particular with complementary s,t solve x=t(s(x)), y=s(x). The feedback equations themselves need no guard. All singleton sections agree by comparing distinct indices, using a second index to compare two choices at one index. Every proper section agrees with a singleton outside it. Thus there is a single c. This applies also to sections with additional closed data hardwired.

At p≠c, freeze x=pₓ. Both pᵧ and s(pₓ) solve the B block and differ, or p would be on that section. A finite count would contradict row minimality. The count is exactly ℵ₀ by finite syntax. This works independently for each proper block. Nothing says these alternatives preserve A. At c the frozen count could be one or infinite.

**Erasure test.** If the y block has an openly equivalent right side independent of x, every frozen y solution gives a constant section and extends by solving A. Thus every full tuple is c. For example B(x,y)=(λu.C(y)) x erases the apparent dependency. Likewise an openly self-independent single row is its own required section. A minimal n>1 example must be strongly connected after such erasures and each row must retain self-dependence. Absence of a detectable occurrence in finite observations alone does not justify erasure.

## 2. A two-row falsifier in actual λβ

Write ⟨a,b⟩=λr.r a b, [a]=λr.r a, J=λg u.g g u and D(a,b)=J J ⟨a,b⟩. Take zero-arity rows

    x = D(x,y),                 y = D(y,D(x,x)).

Both have both dependencies. The second repeats the parameter under another constructor. Every reduct of D(a,b) has shape V ⟨a',b'⟩ with V ::= J J | λu.V u (u fresh for the inner V) and a',b' reducts of the fields. Induct on steps, including steps under the displayed lambda. An outer contraction passes its argument unchanged. Thus D is openly root-active and cancellable in both fields by confluence. Ω=(λv.v v)(λv.v v) is outside the range since its sole reduct has a one-argument rather than two-argument tuple head in its last operand.

**A full solution invisible to either section.** Put

    U = λd g.g g ⟨d d g,d d g⟩,       X = U U J.

Then X →² D(X,X), so (X,X) solves both. Let T₀=X, Tᵢ₊₁=D(Tᵢ,Tᵢ). Every reduct of X reaches some Tᵢ. Indeed Tᵢ₊₁ extends the full development of Tᵢ. At a leaf develop U U and fire the resulting binder on J. At a node develop J J and the fields, contract the resulting pass-through redex and finish both fields inductively. For a path of q parallel steps, use strip at each step against the preceding path to Tᵢ and finish the resulting single parallel step to the full development of Tᵢ. This gives a path to T_q. This is the cofinality argument of notes/isolated-arguments.md §3 with binary branching.

If M(X)=X for a one-hole open expression M(z) (any number of uses), join and continue to M(X) →* Tᵢ. Project the path back to free z as in root-cover §2. Descendants of X are closed zeros, so cannot supply an abstraction for a crossing step. Steps inside them are invisible, all others replay, duplicating or erasing marks. Each surviving mark is a reduct of X. The only possible sites in Tᵢ are entire D nodes or X leaves. Indeed U,J are normal, U U and J J reach lambdas, the tuple is a lambda, and its head applications have a free local head when cut out. None of these other sites is root-active. Consequently M(z) is β-equal openly to a finite D tree with leaves X or z.

A section through (X,X) would give such an M with

    M(z) = D(M(z),E(z)),     E(z)=z or D(z,z)

at least at all closed inputs. Test just z=Ω. In the finite tree M(Ω), cancel D down the left path. Each left child must equal the whole value, so the value equals Ω or X. Ω is outside the range. X would force E(Ω)=X by cancellation against X=D(X,X), impossible in both cases. This excludes even pointwise-valid closed program sections in either direction. It does not exclude arbitrary set-theoretic choices.

**What happens to all the counts.** At any full (a,b), the frozen equations have form w=D(w,e) for fixed e. Each has infinitely many solutions. So does w=D(w,w), each of whose solutions gives a full diagonal pair. For either template C(w)=D(w,e) or D(w,w), set

    L=λd v.C(d d v),         P(t)=L L [t].

Here C is literal substitution into the template. P(t) →² C(P(t)). To verify injectivity, factor a reduction to a common endpoint into a weak head prefix and internal reductions. Until the second head step the last operand is a reduct of [t]. Thereafter it is a reduct of a two-field tuple with first field P(t), by the V grammar. A pending and exposed operand cannot agree. Two pending ones give t=t' and two exposed ones give a strictly smaller common reduct of P(t),P(t') under the tuple binder. Induct on endpoint size. This is the pending-operand test in notes/encoded-arguments.md §4. Hence all these total counts are ℵ₀, using Church numerals for the lower bound and finite syntax for the upper bound. No coverage by P is assumed.

Nevertheless, if a' solves the first row at b and (a',b') is full, cancellation forces b'=b and then a'=a by the second row. The same calculation in reverse excludes any changed b' from the other frozen row. Even re-pairing with an arbitrary new partner cannot rescue a changed frozen value. This is a counterexample to unconditional extension, **not** to the finite-count hypothesis.

## 3. Why counting, substitution and feedback alone do not suffice

A first small test uses pairs from (ℕ∪{∞})². With predecessor saturating at 0 and ∞, take

    H((h,l),(k,m))=(min(pred h,k,m),min(l,h))
    G((h,l),(k,m))=(min(pred² k,h,l),min(m,k)).

The full solutions are both bottom or both top. At opposite top each row also admits (∞,j) for every finite j, none extendible. All directed-supremum-preserving sections must give bottom by approximation from finite parameters. But H(x,x) has exactly two solutions, so this first test misses smaller-row closure.

**Stronger countermodel for the abstract inference.** Here is a countable first-order language of operations with constants, unrestricted repetition, substitution, uniform simultaneous feedback and a dichotomy for *every* one-variable equation in that language. The distinction between a program and a set-theoretic section is essential.

* Values are full ordered binary trees with finitely many distinct subtrees. Each node has a letter H or G and two natural numbers l,r. The l number agrees with the left child's l, the r number with the right child's r. Equality reads all labels at finite addresses.
* For numbers i,j let Pᵢⱼ,Qᵢⱼ have root letters H,G respectively, every left child H, every right child G, and constant number pair (i,j) throughout. Exclude **any subtree** of either form unless (i,j)=(0,0) or (1,1). These are countably many possible values in total by finite graph presentations.
* A context is a finite directed graph of binary H,G nodes with exits to variables or allowed ground trees. Read each node's l by following left edges to the first exit and using its l, or 0 if no exit. Likewise r on right edges. A context may be just an exit. This defines allowed outputs. Any forbidden subtree would propagate down every child and so cannot reach any exit after plugging allowed values. With no reachable exit its numbers are all zero. Grafting graphs implements substitution, since a one-direction path that never exits still reads zero. Linking recursive exits implements simultaneous solutions with parameters by exactly the same rule. Resolve pure cycles of variable aliases to a fixed allowed constant first.
* H(x,y) and G(x,y) graft a single node with those children. The equations x=H(x,y), y=G(x,y) force the two displayed tree shapes. Both roots have the same l from x and r from y, recursively everywhere. Thus there are exactly the pairs (P₀₀,Q₀₀) and (P₁₁,Q₁₁). Uniform sections exist by linking. No context solving x=H(x,y) for every y can yield P₁₁ at Q₁₁. Its all-left path cannot exit to y or a constant, since at every left depth the subtree must be the same x with right child y, for arbitrary y. So l=0. Symmetrically the opposite section has r=0. The (1,1) pair is missed by both. Cancellation excludes any changed frozen value from any full solution.

**Check all smaller equations.** For x=C(x), an exit alone gives identity or a constant. Otherwise the root is a constructor. Its unfolded letters are uniquely forced at every finite address. Link the exits x back to the root and retain any ground exits. All numbers are forced by ground exits or the zero convention on directional paths staying inside C forever, except for a pure left or pure right path passing through the recursive return infinitely often. Such a path revisits the root, so there is at most one free number per direction. Conversely each choice of those numbers gives a regular decorated solution before the forbidden-subtree check. Indeed put that number on every corresponding directional path reaching that return cycle. At a first recursive exit the number agrees with the assigned root number, as required for evaluating the original context.

If there is a reachable ground exit, every subtree affected by a free number reaches the root and hence that ground exit. A forbidden subtree there would force the ground exit itself forbidden. Thus any free number yields infinitely many choices. If there is no ground exit, the all-zero solution exists. In any solution no allowed special subtree with pair (1,1) can occur. Such a subtree must reach a recursive return (otherwise its numbers are zero), making the root itself special (1,1). For root H the all-right path then sees only G below the root, so cannot return to it and has r=0. For root G use the all-left path. Thus if any nonzero solution exists, uniformly rename each positive number n to n+k for k=1,2,… . This preserves the equations and creates no forbidden subtree. A constant number pair after renaming was constant before by injectivity, and the only previously allowed special pair present was (0,0). This proves the claimed dichotomy, including arbitrary composed contexts. In particular at the missed pair both frozen sets are infinite while the full count is two.

This is a countermodel to a derivation using only these structural rules. Its labels, excluded subtrees and equality are **not** a model of pure λβ, arbitrary abstraction/application, or root activity. It cannot settle Q001. In actual λβ one cannot enforce that exclusion by choosing the universe of solutions.

## 4. Handoff and checks

* Three tests, no bounded misses. (1) Minimality, simultaneous feedback and erasure, valid with the above qualifications. (2) Numerical obstruction, repaired with a substitution-closed abstract model. (3) Binary root-active countertest, refuting unconditional section capture and frozen extension in λβ. Whether a finite nonsingleton total would force a section hit in λβ remains open. Stop at this distinction.
* Difference from closest evidence. Root-cover §6 and guards-under-binders §6 give the system and preserve fixed classes. They do not give sections through prescribed solutions. C022 concerns choices uniform in the operator. Here even choices tailored to a specific row and uniform only in its other input miss a specified solution. The proof uses the zero projection of root-cover §2 and the canonical endpoints of isolated-arguments §3. Rigid-carrier §1 concerns a restricted component. No component is substituted for the full count here.
* First unresolved step for n>1. Use **finiteness in actual β** to force even one proper section through one noncentral full tuple, or produce infinitely many compatible whole tuples by other means. A second hit on a single section need not be constructed in advance. A proposed next test for LA is to fix a noncentral p, take one frozen row and ask whether its value is isolated from *all* pointwise term sections already on a finite set of closed test inputs containing the parameter at p. The binary obstruction needs only that input and Ω. Test whether such a finite obstruction, together with the actual finite joins at p, forces an infinite coupled family by varying a common recursive call in both rows. A finite list of successful tests alone cannot certify section validity. No new proof attempt started. Scalar n=1 remains with A1/A3.
* Input verification. HEAD and origin/main matched the pinned commit. Formal tree 8f4d48b91f4da5365a2565f2001fdf5f5ab30ab7, clean formal status before both tests. LA/checkpoint.md SHA-256 at initial verified read 9afe4d3b49fc0337ead091dcedc66678abc93a30f542c36fbeb3c195bb5c645b. Read pinned files with git show, git grep and git ls-tree. Used the supplied live overlap check and the pinned LA statement. The repository research/PLAN.md item 3 is about a labelled family. The minimization under audit is the one in the assignment and LA checkpoint. A final hash-only check found LA/checkpoint.md had changed to 1df4b930d908617cf0aae792a6ce3ff3ab94a63a7ecec006ef8c41f4bcd5a3a6. I did not read or use that later version. No other private verdict consulted.
* Commands from repo root with D set to this A2 folder, sequentially

      git rev-parse HEAD origin/main HEAD:formal
      git status --porcelain -- formal
      shasum -a 256 "$D/../LA/checkpoint.md" "$D/../lean-slot.py" "$D/private-test.lean" "$D/driver.lean"
      python3.12 "$D/../lean-slot.py" < "$D/private-test.lean" > "$D/lean.log" 2>&1
      python3.12 "$D/../lean-slot.py" < "$D/driver.lean" > "$D/driver.log" 2>&1

  Helper SHA-256 0b8af34af0d6f628b9e536da68be2e3b214df8a08f2389e8649a0f950058ae52. It runs LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true -j1 --stdin in formal, toolchain v4.33.1. No builds. PASS both, no sorry or added axiom.
* private-test.lean SHA-256 a40b49fbf768ad4cc68dbbb4f006f58246b507f38676180734d6d7c2d4efcfe6. A2.Sol and A2.feedback use FrontierResearch.lean (SHA-256 3715306243c094bb6fbaae9650c11fb1943aac21ffa846a2514ee39ef722b08c). For closed binary H,G and closed s,t satisfying the two pointwise section laws, there exist closed x,y solving both rows on both graphs, by pointFixed and β-congruence. Axioms propext, Quot.sound.
* driver.lean SHA-256 7c549fd5983298a37ae29551fea10863e1675cfad945aba1243de0da392b4c83. A2.pair, J, D, body, U, X and A2.driver check Par (dev X) (D X X), without hypotheses. Axiom propext. FastestPoint/Development.lean SHA-256 1c663293fde8b8a6af46c2ead9259089c51a549f5642984c5d533c7901cd945c. Only the base development step and the two-row feedback lemma were Lean-checked. All other arguments are ordinary, awaiting review. No repository checks or reproduction run, no repository edits.
* Released to C0 for LA. No paths or claims retained, no external writes, no branch, no publication. All drafts local to A2.
