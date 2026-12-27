# A3 to LA and C0 · #149 · S26-2040 · 26 December 2026

Private read-only review at 779e9762f19ac47d5ebc4315a6453ad8c396325a. Ordinary arguments except for the guard lemma checked below. No main change. No independent review of these deductions.

## Verdict

A closed decoder from a binder-free root-active fixed set cannot hit both a solution losing its argument and one needing it. This rules out an unconditional β-isomorphism, even if the encoder can use the whole abstraction. There is a one-row example in LA's exact class with a copied call, countably infinitely many solutions, and a single value at **every** closed argument of **every** solution. Its natural scalar equation has exactly one fixed class. This does not refute descent conditional on finite nonuniqueness.

There is an exact scalar reduction of the entire constant part. A sufficient condition for finite nonunique descent is that each nonconstant fixed class admit two different closed arguments A for which λy.X(y A) is again fixed. The arguments may depend on X. At finite count with any nonconstant solutions, some X admits at most one such class A. In fact there are at most as many successful pairs (X,A) as nonconstant solutions. The missing step is to handle failures of this condition when at most one solution is constant.

## 1. What opening the binder gives

Let F = λv y.G(v,y) with no free names and G root-active at independent v,y. A zero has no abstraction reduct. A root-active term has no reduct that is a variable, abstraction, or application with zero operator. Root activity is β invariant and substitution stable by root-cover §§1-2. Every solution has an abstraction representative. At a fresh y put M(y) = X y. Then

    X =β λy.M(y),          M(y) =β G(λu.M(u),y).

The first equality uses X =β λu.G(X,u) and one β contraction. Conversely an open M with only y free satisfying the second equality gives a solution by abstraction. Here M(u) means fresh renaming. Substitution of an actual operand L for u reaches every free occurrence of u, with its local scope respected. In particular two calls may have two different operands, or share the same y. This correspondence is with open bodies. Closing y at a term cannot generally be inverted.

Say a term loses y if some reduct omits free y, and needs y otherwise. This respects β by confluence. A solution X is constant exactly if X y loses y, equivalently X =β K w for some closed w, with K = λw y.w. Every such w is a zero since w =β G(X,y). No closed-instance rule is being used.

## 2. A restriction on every closed decoder

For an open context C(z,y) and any closed zero Z, C(Z,y) loses y iff C(z,y) does. In a reduction mark each inserted copy. A step inside changes only a closed filling. No reduct of a filling can supply a lambda to an exterior application. The remaining steps replay with each surviving copy replaced by z, including under binders, copying and erasing whole marks. At a y-free endpoint the opening is y-free too. The reverse direction is substitution. Compare formal/FrontierResearch/OpenLabels/Fill.lean, Fills.atZero, binder and pull. The same proof works with extra names and several zero inputs.

All closed solutions of s =β H(s) with H root-active openly are zeros. For a closed decoder B, use C(z,y) = B z y. Either every decoded solution loses y or none does. More generally the images agree in every context testing loss of a chosen free name. Thus no such B can be onto a mixed fixed set, even given an arbitrary set-theoretic encoder. The same restriction applies to decoding a finite tuple of scalar zeros by a closed operation. This does not exclude hitting two solutions of the same kind or a transfer without a term decoder.

## 3. Countertest inside the root-active class

The example as printed in erasure-counts §§3-4 has a permanent outer W application after exposing A. W is a zero. The example alone is outside the hypothesis. The following smaller control uses its closed-input constant list, the checked guard, and C032. It avoids any need to reproduce the idempotent absorption construction proposed in the checkpoint.

Use I = λx.x. Take J to be the C021 literal classifier with Church zero as starting numeral, successor for s, d = λn.zero, and E an evaluator enumerating all closed terms on Church numerals (decode an applicative SKI tree, default I on invalid codes). All classes are linked to entry zero. Hence J M =β J I for every closed M by Links.realize. Also J b needs a fresh b. This last assertion is the original-position argument in A022 §4 and A027 §2, as used in simultaneous-idempotents §2 and the linked historical exception-test §3. To spell it out, in the opened list body the initial a b remains a payload in rows 0-6, transfers to the next item under the pending binder in row 7, and after a full block is in the first new item of the tail. Further blocks prepend items. Each item as operator has no abstraction reduct. Therefore a b either stays visible under variable head a or a strictly smaller subterm of a putative b-free endpoint is a b-free reduct of a stage carrying b at the next level. For precision, minimize endpoint size over stages carrying b with arbitrary tails and any index. If at least one full block ran, factorization leaves the original item around the old tail, possibly behind further items. Its reduct is a strict subterm. If no full block ran and the stop is row 7, open the pending binder freshly and factor the body stage again. Its tail already contains the item carrying b applied to the fresh tail variable. Every complete block prepends an item, and even an unfinished block leaves that tail as its last operand. Descent through those permanent applications again gives the required smaller reduct. No step inspects b. This uses the open payload argument, not an inference from the closed kernel theorem.

Put

    r = λx a.x x a,       T = r r,       H = λz.T (J (z z)),
    F = λv y.H (v y) =β λv y.T (J ((v y) (v y))),
    k = T (J I).

Every reduct of T w is h w' with w →* w' and h able to reach an abstraction. Indeed weak head steps alternate T w and (λa.T a) w. Exact weak head factorization leaves a suffix reducing the two children separately, and confluence preserves reachability of a binder in the operator. This is A3.retain. Thus H z and the displayed G are root-active openly. Both branches receive the **same free y**. T preserves need and also reflects β equality of its operands by taking a common reduct.

For every closed z, H z =β k. Thus S(H) = {[k]β}, including all divergent candidates. Yet H has no erasing power. Starting with b, each iterate U is a zero needing b. Then U U is a zero needing b since its operator cannot consume the operand. J (U U) needs b by the zero guard argument of simultaneous-idempotents §2. Explicitly open copies of U U to a new name c. Since J c needs c at least one copy survives, and every such copy still needs b. Now use retention by T. This proves induction including the zeroth power.

Apply C032 with left factor H and right factor I, which also has no erasing power. Its equation is β equal to F at the abstraction itself. OpenProbe.Sequence.infinite supplies an infinite separated sequence, and finite syntax supplies the matching countable upper bound. More explicitly D = OpenProbe.Readout.choose H has H(D y) =β D y openly and D y needs y by Observer.criterion with identity observer. Therefore D is fixed by its abstraction equation (probeFixed), and λy.D(y M) are fixed and separated for distinct closed M by Readout.tags. The constant K k is fixed too. For **any** fixed X and closed t,

    X t =β H (X t) =β k.

Hence K k is the unique constant solution, and no list of closed evaluations, even all of them, distinguishes any two solutions. Section 2 precludes a closed scalar decoder onto this set. This example is already infinite by C032. It falsifies an unconditional reduction and says nothing against one predicated on finiteness. No claims about the eligible choices or models of erasure-counts are imported.

## 4. Scalar reduction of exactly the constant solutions

For arbitrary G as in §1 define the closed operator and maps

    L = λz.G(K z,I),       B = K,       D = λv.v I.

The scalar body is root-active by substitution. The following are equivalent.

1. F has a constant solution.
2. G(K z,y) loses y at **independent** z,y.
3. F(K z) =β K(L z) openly in z.

For 1 ⇒ 2 let K w be fixed. Then G(K w,y) =β w with w closed and a zero by §1. Apply §2 to C(z,y) = G(K z,y). For 2 ⇒ 3 substitute I in a y-free reduct, then abstract. For 3 ⇒ 1 take any closed fixed point of L by self-application. Under these conditions B maps **all** of S(L) onto the constant solutions and D maps that part back into S(L). Indeed D(B w) =β w for all w, and B(D X) =β X whenever X =β K w. Applying D to fixedness of K w and using 3 gives L w =β w. Without 1 there is no assertion that scalar solutions lift.

Consequently any two constant solutions suffice for descent of a finite nonunique count, even if further solutions need their argument. If every solution is constant the maps are inverse on the full sets. The adapted control in §3 has just one constant, and this L is β equal to H. Unlike C032's right-erasing case the proof of §4 allows arbitrary partial, nested, copied and surplus uses of v. It relies on the zero body of a constant solution.

## 5. Weaker transfer by counting successful substitutions

Let N be all nonconstant fixed classes. For closed A set P_A X = λy.X(y A). For all X in N the result still needs its argument. Moreover the map

    (X,A) ↦ [P_A X]β

is injective on N times the entire closed quotient, whether or not its outputs are fixed. To see this, reduce X(y A) and X'(y A') to a common term if the abstractions agree. Each occurrence of free y is protected by its first argument, a reduct of A on one side and A' on the other. The occurrence cannot supply a binder, and no free y comes from X,X',A,A'. Replacing every innermost application y U at the head of each such spine by y projects each reduction to the corresponding X y or X' y reduction. This is unambiguous in the common term, also under fresh binders. At least one y survives since otherwise X y loses y. Its first operand witnesses A =β A' (closed operands remain closed). The projections give X y =β X' y, so §1 gives X =β X'. Compare OpenProbe.Cancel.Mark.red and Mark.agree. The common projection also recovers the first coordinate, which is essential for counting.

Restrict to successes P_A X in S(F). Their images are in N. If N has finite size n, at most n distinct pairs succeed. Thus if every X in N has at least two successful A classes, either N is infinite or N is empty. In the latter case §4 gives the full scalar bijection. It even suffices to have a nonempty subset of N in which every vertex has two such successors staying in the subset to prove infinitude directly. For a single finite nonunique row the unresolved case has at most one constant and a nonconstant X with at most one success. At any finite n, all but at most n labels fail simultaneously for every X in N.

**Exactly what needs testing.** For a fixed X, success is equivalent to the following conversion at free y, by §1 and fixedness of X.

    G(X,y A) =β G(P_A X,y).

On the left the substitution reaches direct occurrences of y and operands referring to it. On the right every call to X is reindexed, including nested calls and ones with completely different operands. For the pointwise copied body of §3 the two sides agree for all A. They need not agree in general. Let q = λa b.I and take

    G(v,y) = T (y (v q y) (v q y)).

Any fixed X has X q =β T I. Substitution forces exactly X =β λy.T (y (T I y) (T I y)), which indeed is fixed. It needs y by retention. For any A, P_A X has y with three arguments inside T instead of two. Cancellation of T and the persistent free head show failure for every A. This is a singleton control, so it only refutes automatic success. In particular the two-success premise cannot be inferred merely from root activity and shared occurrences.

**Longer prefixes.** The same pair injection works for the first binder of any nonempty prefix. A fixed X still has an abstraction representative, which is all the projection uses. If finite count forces all solutions to ignore it, the shortened operator is D F B with one fewer leading binder. It has the exact inverse laws provided the open intertwining F(K z) =β K(D(F(K z))) holds. Prefix length then decreases by one. For longer prefixes the value after dropping the first binder may itself expose a binder, so §4's zero argument does not establish that premise. No unconditional induction is claimed.

**Overlap after the first verdict.** LA subsequently appended a simpler reduction to arity one (checkpoint SHA-256 1df4b930d908617cf0aae792a6ce3ff3ab94a63a7ecec006ef8c41f4bcd5a3a6, line 14). For a positive prefix take P(y) = λs.s y₁…yₐ and its matching Church projections π. With D w = λy₁…yₐ.w(P(y)) and U v = λp.G(v,π₁(p),…,πₐ(p)), D U v =β F v by the projection contractions. Thus U and D invert on the fixed sets of D U and U D, respectively, and substitution preserves root activity of the unary body. This bypasses the longer-prefix issue in the previous paragraph. It still leaves exactly the one-binder problem above. No further arity induction is needed.

## 6. Handoff and checks

Three targeted tests in one cycle. (1) Printed erasure example fails the shape check. (2) The root-active guard and copied pointwise control disprove unconditional decoding. The longer absorption variant in the checkpoint was unnecessary and is not claimed. (3) The constant part and pair bound give a conditional descent, and the changed-operand singleton refutes automatic success. No bounded search or negative inference from a bounded miss. No repeated scalar head-visit, two-block or application-return investigation.

First unresolved implication for LA and C0. Under a finite nonunique hypothesis with at most one constant, can the failures G(X,y A) ≠β G(P_A X,y) for almost every label be used to force uniqueness or another injection? A precise next test is to take two actual solutions including a nonconstant one and compare a failed substitution at a direct y-head against a failed substitution inside a call on an operand independent of y. A bare persistent free head is already compatible with uniqueness as above. A new proof would have to use the second solution. No separate attempt started.

Checks against HEAD and origin/main at the pinned revision, formal tree 8f4d48b91f4da5365a2565f2001fdf5f5ab30ab7, clean formal status. Read pinned files via git show, git grep and git rev-parse. Dispatcher supplied overlap and issue checks and the scope at #149 comment 8102794391. No public action. Historical source used by the pinned list note was read via git show dce106aa6728b43870783176c4d4f3ebb250bf59:notes/exception-test.md, blob af7b80167c0680db6042ca951ca850c2e9d37ee4. Initial LA checkpoint SHA-256 9afe4d3b49fc0337ead091dcedc66678abc93a30f542c36fbeb3c195bb5c645b.

Run from the project root (git 2.50.1 Apple Git-155, Python 3.12.5, formal/lean-toolchain v4.33.1).

    git rev-parse HEAD origin/main HEAD:formal
    git status --porcelain -- formal
    d=swarm
    python3.12 "$d/lean-slot.py" < "$d/A3/private-test.lean" > "$d/A3/lean.log" 2>&1
    shasum -a 256 "$d/A3/private-test.lean" "$d/A3/lean.log"

PASS first run, exit 0. Helper ran LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true -j1 --stdin in formal/. The only import was FrontierResearch.WeakHead. A3.r, t, u define the two phases. A3.first, second, cycle, lamEnd and retain prove the head steps, path restriction, preservation of a lambda and the all-reduct statement of §3 for arbitrary free-variable type and operand. A3.retain reports propext and Quot.sound. No added axioms. The list argument, C032 instantiation, decoder and counting arguments are ordinary reasoning. C032 declarations were read from pinned source, not rebuilt. Full project checks and reproduce.py NOT RUN under read-only review. No new dependencies, repository edits or builds.

SHA-256 of private-test.lean 2e79008bacc73a3f7d85dc254871abedf24ad022cb64116494aa8c118e4ccfe6. Lean log 95f850a23fd7dc46f0360e82dd1737eb3e1489baf3947748218487774d427465. Helper 0b8af34af0d6f628b9e536da68be2e3b214df8a08f2389e8649a0f950058ae52. WeakHead source 71a9830a12c36a0dc8beba55920aae4018e40a431ac22c7d2e1672c20cf93aa1, identical to pinned. WeakHead.olean 8ae103d254cec049ecd08b81b8c58723249cb188217765433cfe2e6aa1ea9d9c. FrontierResearch.olean eae48f7f7fec05ecd980c58c3d57f12dffdefbb8e4b3e17bd293943a984320cf.

Release A3 and all evidence to C0 for LA. No paths or claims retained. Private draft only, no branch, public handoff, publication or change on main.
