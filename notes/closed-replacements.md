# A second fixed answer that absorbs every closed change

19 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7866173662) · [Histories](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7866209250) · [Two lists](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7866272184) · [Separation](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7866296148) · [Outsiders](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7866355949) · [Review and replay](../reviews/closed-replacements.md)

Can the disjoint changes of [the open iterate test](spare-argument.md#6-what-the-original-open-iterates-must-contain) always change a **different closed answer**? Even for a closed injection the answer is **no**.

We construct one closed injective F with two different closed fixed classes V,X and all the following properties.

* A whole program of fixed points U(t) gives V for **all** closed tags t.
* For **every** closed C, if C(V) = X then there is an m such that

      C(Fᵐ y) = X                 for every closed y.                     (1)

  The same holds with any of the calls in §5 in place of V, even with a divergent tag. Thus even inputs with unrelated predecessors at every finite depth cannot change the answer. Arbitrarily many different such inputs may replace different copies.
* Another single closed program injects the entire closed β-quotient into fixed classes outside V,X. In particular the full count is ℵ₀.
* There is a closed C as above for which C(Fᵐ z) still needs the variable z at **every** m. The witness is obtained from the collision at V.

The general argument in §1 explains another restriction on a putative second answer of this kind. Even absorption on just **computable histories** forces global finite-time convergence of certain other operators. Assuming absorption on just the fixed set would leave a gap.

All terms are finite untyped λ-terms up to ordinary β-conversion and renaming. Include divergent terms. Inputs, contexts written as programs, and solutions are closed unless a variable is kept free. No η-law or ω-rule is used. These are ordinary proofs with the [separate checks](../reviews/closed-replacements.md). The construction is a counterexample to a proposed obstruction. [Intrigila's problem](../research/problem.md) remains **open**.

## 1. A test using computable histories

For now let F be any closed term. A history is a sequence Yᵢ of closed terms with F Yᵢ₊₁ = Yᵢ, i ≥ 0. It is computable if the syntax can be given computably from i. Suppose V and X are fixed, and assume

    C(V) = X   implies   C(Y₀) = X    for every computable F-history       (2)

for every closed C. This includes Y₀ = X and all periodic inputs. If Y has period d there is no need to decide its least period to use the periodic sequence.

Suppose G₀,G₁,… are computably given binary programs with

    Gᵢ(V,z) = F^dᵢ z              on closed z, with dᵢ positive.          (3)

Take the dᵢ computably given. For fixed t write Gᵢ,t(z) = Gᵢ(t,z), and put the lower index outermost in all products.

**Test.** Given C with C(V) = X and *any* computable sequence yₙ of closed terms, for some n

    C(G₀,X G₁,X … Gₙ₋₁,X (yₙ)) = X.                                      (4)

One can impose any fixed lower bound on n, and run finitely many such requests, even with different C, G, y, at the **same** n.

Construct terms Zᵢ(t) by the [numerical self-reference method](closed-transport.md#1-a-literal-consequence-of-agreement-on-closed-arguments). At i, check for proofs of C(Z₀(X)) = X up to bound i, one proof per request, with the desired lower bound reached. If they are all found use Zᵢ(t) = yᵢ. Otherwise prescribe

    Zᵢ(t) = Gᵢ,t(Zᵢ₊₁(t)).

The test checks syntax and finite proof strings only. More explicitly one fixed program, given its own numerical index, a request index and i, returns code for the appropriate instruction. From the index one can write the literal terms for every Zᵢ by applying an interpreter to the instruction program with those parameters. A continuing instruction outputs syntax referring to that interpreter at the next index. The numerical recursion theorem fixes the index used for the test on these very texts. The instructions can return closed unary abstractions and do not run their successors.

With no joint hit, Z₀(V) for each request begins a computable F-history, by inserting the dᵢ−1 intermediate powers in (3). By (2), C(Z₀(V)) = X. Now apply (2) to the program t ↦ C(Z₀(t)) at the constant X history. This gives C(Z₀(X)) = X for every request. All these finitely many proofs would be found, a contradiction. At a first joint hit, finite unfolding gives exactly (4).

### Consequences

Suppose M has two axes for a d ≥ 1,

    M(V,z) = Fᵈ z = M(z,V).                                                (5)

For the next assertion closed z suffices. Each of L(z) = M(X,z) and R(z) = M(z,X) fixes X by (2), since each sends V to X. **Every closed input reaches X in finitely many iterations of either operator.** For L use C=L and Gᵢ(t,z)=M(t,z) with yₙ constant in (4). For R transpose the slots. Each has just X as a periodic class. Even a computable backward history of either operator must be constant, by using its successive entries as the yₙ and starting at any offset. The same argument allows any computable sequence of these two choices. Take its first operator for C and its remaining operators for (3). A computable sequence Yᵢ satisfying the corresponding varying equations must again be constantly X.

If (1) holds for all C returning X at V, there is a **uniform** version of (4). For a given C take m from (1). Every product in (4) with total exponent at least m works for **all** closed terminals, with no computability of the list required. At t=V its image under C is X by (3) and (1). Substitute X for V in the whole program by (1), since X is fixed. In particular some power of L, and some power of R, is constant on closed inputs. This uniform version holds in our example.

There is no step in (4) from a bound on the number of fixed points to (2). A no-hit history can escape all fixed classes. Even a family solving Z(t) = M(t,Z(t)) can give a point of proper period dividing d at t=V.

## 2. Literal lists

Here are the details of the [normal-generator list](finite-without-return.md#2-normal-generators) used twice below. They specify the extra parameters and the observations on arbitrary reductions needed for separation.

Use I = λv.v, Church numerals ē, and s(t) = λu v.u (t u v). Take templates E,D normal at the free variables p,q,d,t and with no other free variables. Use a fresh field letter a. In the following definitions w is an **entire wrapper**, of the form a y at installed stages. All displayed macros are expanded directly. Each occurrence of a binder is fresh.

    T(t)        = q p q d a t
    H(t,w,v)    = p p q d a t w v
    f = λp q d a t w v.H(t,a E, (H(s(t),w,T(s(t)))) v)
    g = λp q d a t.H(s(t),a D,T(s(t))) T(t).

Install p=f, q=g and any closed normal d. Write

    List_d[y] = λa.H(0̄,a y,T(0̄)).

The payload y is closed, or a formal input. The two head blocks at level e are

    H(ē,a y,v)  →* H(ē,a Eₑ, (H(ē₊₁,a y,T(ē₊₁))) v),
    T(ē)        →* H(ē₊₁,a Dₑ,T(ē₊₁)) T(ē),                             (6)

where the indices in the outputs are normalized and Eₑ,Dₑ are the raw templates at this index and the installed p,q,d. Old payloads need no reductions. A finished forest at e is H(ē,a y,v) with tail v either T(ē) or a forest at e+1 applied to a tail at e. A full field is the outer binder over such a forest at zero. In (6) a front inserts a first child and a back appends a last child.

We use the following three consequences.

1. **Kernel.** For closed y,z, List_d[y] = List_d[z] iff y and z agree in the equivalence on closed β-classes generated by Eₑ = Dₑ for all e. This is just equivalence, with no rule applying programs to the links. Opposite expansions in (6) give the links, and a common front transports any deeper link out. Conversely for each block of the equivalence, score a forest by the sum of the membership indicators of the payloads minus the indicator of Eₑ for each child attached at level e. The score is unchanged by (6) and by payload reductions. Read both paths to a common finished forest as below. At a single initial field the score is just the indicator of y.
2. **Waves.** At all old stages and terminals make one whole expansion (6) and inside all old payloads take a full parallel development, with optional further work. This extends one full development of the entire term. Indeed the only other redexes are f f and g f at the nodes, since generators, d and numerals are normal. Finish the old blocks inside out. New payloads may then be reduced arbitrarily or left raw. The same holds recursively if a specified old payload is itself a full field. The old wrappers persist exactly once.
3. **Reading.** In an arbitrary reduction to a finished forest at the same level, every target wrapper comes from an old one or a raw print, by reduction within its payload. In this statement the actual index in a print may be any of the unnormalized successors used along the path, convertible to the appropriate numeral.

For item 2, a parallel round contracts any subset of old redexes inside out. If A reaches B in a round, B reaches the full development A* in one round, by the [parallel triangle](../formal/FrontierResearch/FastestPoint/Development.lean). Project the remaining rounds across any continuation of A* by parallel diamond. Thus an endpoint reached in n rounds can be advanced to the result of n waves, even with the indicated extra reductions chosen in advance. An equivalent useful statement is that replacing the first term in a comparison by any continuation of A* **saves one round** of a positive budget on that side. The opposite arm is unrestricted.

For item 3, use [exact weak head factorization](../research/claims/C019.md) before reading. The spines at a stage have seven through one arguments. Any finished target stage requires seven, so the head prefix consists of complete blocks. The remaining reductions preserve the spine and reduce the wrapper and tail separately. A stage has no abstraction reduct. Thus a nonempty tail reduces only in its two children, and cannot reach a bare terminal, whose immediate operator can expose a binder. Conversely T at a nonempty destination first completes the five steps of its block, since every earlier stop has immediate operator able to reach a binder, which cannot reduce to a stage. This accounts for the children recursively, allowing unnormalized indices on the source side. The same argument proves score preservation under all reductions between finished forests. For item 1 one obtains the common finished forest by continuing a join using item 2 on one side.

## 3. A closed program that prints one of its own fields

Use two instances K_d,J_d of §2 with the same d. First describe the **inner** list K_d. Use the calls of [the multiplicity test](spare-argument.md#6-what-the-original-open-iterates-must-contain), now with an explicit d.

    J₀ = λl q a r s b.q I,                 Q(d) = λi.i (i d I) d,
    P(d,u) = λx.x J₀ Q(d) u (x x),         U_d(u) = P(d,u) P(d,u).

On a variable d the half is normal for normal u. K_d has front outputs U_d(u) for all closed terms u and back outputs U_d(I). For clarity, choose a computable enumeration of all closed syntax. Write L(t) for a normal template at free t reducing on numerals to the enumerated terms. Set

    E = t I I P(d,L(t)) P(d,L(t)),         D = t I I P(d,I) P(d,I).

These are normal at the generator variables. At a numeral t I I reduces to I. We may thus complete each newborn payload to a literal U_d with the exact enumerated term as tag. This can be done even for a tag with no normal form.

For the **outer** list J_d use marker B=I as the back D. Its front at index e will carry a particular occurrence of

    X(p,q,d) = λb.p p q d b 0̄ (b B) (q p q d b 0̄).

This is normal at the three variables. With the outer generators installed it is exactly X_d = J_d[B].

Enumerate all finished full K_d fields with one specified wrapper, **repeating every request arbitrarily late**. At every other wrapper allow any closed payload, independently. Write the forest body as Tₑ(d,a,w), using a free w **instead of the entire specified wrapper**. The generators of K_d are fixed and the parameter d remains a variable. The enumeration is of literal finite syntax, with no test of equality. Take a normal template N(t) at free t which on ē reduces to the literal λd a w.Tₑ(d,a,w). Use the front

    E = λa.N(t) d a (a X(p,q,d)).                                        (7)

Here a is local to the printed inner field and differs from the outer field letter. N(t) can be given a variable head at free t by prefixing it with t I I. No redex has been introduced in f or g.

**Directed decoding.** To obtain either L or N, compute on numerals the normal Church data of bracket abstraction of the desired closed syntax. Decode by applying the data to the fixed combinators, as in [the compiler](../formal/FrontierResearch/Generator.lean#L52), reducing to the literal term. One can alternatively compute the code of the abstraction guarding every application by an extra variable, decode the resulting normal form, and then supply I and contract only the added guards. To make the computation normal on a free t replace each application M N recursively by t I I M′ N′. At an actual numeral this erases the guards and permits the indicated forward path. In (7) we do not compute the text of J_d or X_d. The open K field builder is computed before inserting its arguments. In particular it does not evaluate w.

**One persistent wrapper.** Every reduct of a raw (7), even with an unnormalized index convertible to ē, still contains an application a X′ with X_d →* X′, using the binder of that field. First replace a X_d by a variable w. The resulting body is convertible to Tₑ(d,a,w). In a finished inner forest the marked entire wrapper w persists under all reductions, by (6) and the finished reading. To check intermediate reductions, continue any reduct to a finished one by waves. Erasure of the only w could not be undone. Equivalently one can read the marked old position using (6) with w in that slot. Hence by confluence no reduct of the raw body loses w. On restoring a X_d, this term cannot supply a binder. Exterior steps only copy or erase it. Interior steps only reduce X_d. This proves the assertion before as well as after decoding.

### Closing the parameter

For a fresh j let guardⱼ recursively replace every application M N by j M′ N′. Take the finite closed normal program

    d₀ = λj.guardⱼ(λd y.J_d[K_d[y]]),         F = d₀ I d₀.

There is no cycle of syntax definitions. The K generators are written before the outer enumerator, its only parameter for their installation being d. The J generators follow, and finally d₀. Supplying I restores the literal unguarded body before any of its original redexes need be contracted. From now on take d=d₀ and omit d on K,J,U,X. We have

    F y →* J[K[y]],            Q(d₀) I →* F,             X = J[B].       (8)

All installed generators, Q(d₀) and the indices used at finished stops are closed normal terms. The two sets of generators need not be the same.

## 4. Separation and injectivity

For arbitrary closed u, put P=P(d₀,u). Then

    U(u) = P P → P J₀ Q(d₀) u (P P) →* F(U(u)).

The last reduction discards the tags without evaluating them. Each U(u) is fixed. Also K[U(u)] = K[U(I)] by its link. Apply J and fixedness to conclude that all U(u) represent one class V. The initial K[X] is itself a requested field in (7). Thus J[K[X]]=J[B], giving fixedness of X.

**Separation.** Suppose some U(u) equals X. Let n be the least number of parallel rounds from any U(u) to a common reduct with X, counting nothing on the X side. It is positive, since X starts with a binder whereas U(u) is an application. In a full development of U(u) the root fires and each copy of the tag is developed. From there one can reduce to

    J[K[U(u*)]]

using (8), for the developed tag u*. By the triangle in §2 there is now a comparison with budget n−1.

Take n−1 waves from this left side, keeping track of the initial K field under its outer wrapper. In that field take the K waves of §2, completing **newborn** inner prints to U calls immediately, and spending only one ordinary full development per wave inside each old inner payload. The endpoint is reachable from X. In the retained field every payload is a reduct of some U tag within at most n−1 rounds, counting from the corresponding literal U. Arbitrary computation in preparing a new print took place before starting that count.

Read the endpoint from X = J[B] by §2. The retained K field cannot come from B, since the body of B is a variable and the inner forest is an application. So it comes from (7). The persistence in §3 gives a literal a X′ there. In the finished K field the only occurrences of its outer a **in operator position** are heads of wrappers. All payloads are closed, and the parameters and generators are closed. Hence one inner payload is X′. This contradicts minimality of n, including when n=1.

**Injection on all closed terms.** K is injective by its kernel and the equality of all the U calls. If F y=X, the outer kernel places K[y] in the block of B. It differs from B by confluence, since under the binder no inner forest has a variable reduct. So K[y] equals some print (7). At a common finished reduct the same persistent a X′ must belong to a payload descended from y or from an inner U print. The latter is impossible by separation. Thus y=X. Outside that block the outer kernel is equality. This proves injectivity of F without a fixedness assumption on either input.

## 5. Changes at X

Allow **any** closed normal Q with Q I = F by β and any closed t. Use

    P = λx.x J₀ Q t (x x),                     A = P P.

Thus A is fixed, whether or not Q I can reduce to the literal F. Take a closed program C with C(A)=X. The case A=U(I) proves (1).

### Cofinal presentations of X

Use the following finite presentations.

* An outer field is a finished J forest under its binder. A payload may be B or a finished full K field containing at least one **designated** outer field of this same kind as payload. All other inner payloads may be arbitrary closed terms. Use only finite nesting.
* The initial J[B] is allowed. Each presentation equals X. Indeed at each designated child use induction. Each outer payload then equals B or a field in (7), with the closed arbitrary slots as they stand. At **every level e** the initial stage on that payload with empty tail equals the corresponding stage on B, since it is linked to B arbitrarily late and the front calculation transports a link back to e. Collapse an outer forest by induction on its size. Its last child can be replaced by the initial stage on B at level e+1. Use the back expansion in reverse to delete it. Continue to an empty tail, then use the link at level e.

This is the reason for repeating the outer prints. One early link alone would give no right to use it at a deeper child. In fact **even with a nonempty tail** an ordinary outer payload can be exchanged for any other ordinary one. Expand its stage by one front, use the link at the new first child with empty tail, then reverse that front. The old tail is untouched. The argument also works after arbitrary independent closed changes in the nondesignated inner payloads. It does not require those slots to retain their previous classes.

These presentations are cofinal among reducts of X. In a wave expand the old stages and old terminals by (6) in each of the finitely many designated fields, including the inner fields containing those designations. Develop the remaining arbitrary old payloads internally. All old designated wrappers persist, since an old wrapper is passed whole exactly once. Finish newly born outer prints (7) to the specified inner forests, leaving the new occurrence of X literal. New inner prints other than designated positions count as arbitrary closed payloads. This is a continuation of a full development, by inside-out processing as in §2. There is no further expansion required at the new X during the same wave.

In these presentations every occurrence of the redex A lies inside an arbitrary inner payload. At structural nodes the only possible redexes outside payloads have literal operator f or g with seven or five initial binders. The half P has just one binder followed by its variable head. Generators, d₀, indices and B are normal.

### Cutting the calls

Take a join of C(A) and X, and advance it to such a presentation from X. On the other history mark the initial A in C(A). The two copies of t may reduce independently. Write Pᵤ for the half with tag u, and follow marks of the form Pₗ Pᵣ with both labels reducts of t. At a contraction of this marked root

    Pₗ Pᵣ → (Pᵣ J₀ Q l) (Pᵣ Pᵣ),         Pᵣ J₀ Q l = F,

mark just the new call and increase its generation by one, initially zero. Inside a half only its label can take steps, which leave the mark in place. All other steps transport, copy or erase whole marks. The exclusion from the structural nodes above works just as well for mixed halves. At the final presentation, for m at least every generation used, read each surviving mark of generation i as F^(m−i) y. The reading respects β along the path. At the marked step use the displayed identity of the coefficient, and elsewhere use ordinary substitution. At the start the reading gives C(Fᵐ y). At the end it still gives X for **every closed y**, since only arbitrary inner payloads have been changed. This proves (1), with m independent of y. Taking C to be the identity shows that A cannot be X, since V is fixed and different.

For independent simultaneous changes, take any program of finitely many arguments giving X on a tuple of these calls. Apply the proof in each position in succession. Each new value has a predecessor at every finite depth, so it works at the bound obtained with the earlier arguments already changed. One can also mark all initial positions together, obtaining a common bound. No assumption of computable predecessors is needed.

### A limit to opening the conclusion

The two different normal tags at V give a binary M satisfying (5) **openly** by [the finite cut](spare-argument.md#6-what-the-original-open-iterates-must-contain). At least one of M(X,−) and M(−,X) needs its input after every finite power of F. Otherwise at a common depth k both axes of M(Fᵏ x,Fᵏ y) obtained by setting just one variable to X admit closed reducts. By [perpendicularity](../formal/FrontierResearch/Recurrence.lean#L217) this term is constant on all closed pairs. But at V,V and V,X it gives V and X. Thus (1) cannot in general be made open. Compare [the two-class table argument](axes.md#constant-on-the-fixed-classes-essential-on-a-formal-input). Here the hypotheses at the two named classes are realized without exhausting the fixed set.

## 6. The other fixed classes

Take a second normal code Q′ = λi.i (i (i d₀ I) d₀), so Q′ I reduces to F and Q′ differs literally from Q(d₀). Let Wₛ be the call A of §5 at this Q′ and an **arbitrary** closed tag s. Each Wₛ is fixed and differs from X. We prove that all these points differ from V and are pairwise distinct.

Two small details about the cofinal presentations will be useful.

1. In a K forest all ordinary slots may have any payload equal to V. Allow one exceptional payload Y. The full field then equals K[Y], wherever this slot is. The analogous assertion holds in a J forest with ordinary slots as in §5 and any one exceptional payload Y, giving J[Y]. To see this, reduce child forests first up to equality. At level e any ordinary empty-tail stage equals one on the back print and also one on the front print. In K use equality at V, and in J use the arbitrarily late links. If the exceptional position is at the root, delete all children by inverse back expansions. If it is in a child, first delete all later children by inverse backs. While an earlier child remains, use the ordinary root and that first child to reverse a front, leaving an ordinary root. Reverse one last front to bring the exceptional payload to the root. This proves the assertions by induction. For a nonempty J stage the root exchange uses the extra front of §5. One cannot infer equality of its two payloads themselves.
2. A mixed ordinary call P(d₀,l) P(d₀,r) represents V for any closed l,r. One step leaves the coefficient P(d₀,r) J₀ Q(d₀) l, equal to F, applied to U(r). Both labels may change independently.

Use two types of additional presentations, always with finite nesting.

* A V presentation is U(u) (also allowing the mixed call just described), or a J field with one distinguished K field all of whose payloads are V presentations. Other J payloads are ordinary, as in §5.
* For a fixed closed r, a Wᵣ presentation is Wᵣ with the two labels allowed to reduce separately, or a J field with one distinguished K field containing exactly one designated Wᵣ presentation and otherwise V presentations. Other J payloads are again ordinary.

By item 1 and fixedness, each presentation has its stated value. They are cofinal from the corresponding starting calls. In the waves of §5 develop an old terminal call fully, then finish its forward step to (8) with its new call in the original K field. In a mixed call use the developed right tag for the new call. Item 2 works for Q′ as well, giving the W value at the right tag. Finish every newborn ordinary K print within a distinguished field to U with its literal tag. All untouched arbitrary slots in §5 remain arbitrary. These are still finite continuations of full developments.

Suppose Wₛ equals V or Wᵣ with r inequivalent to s. Advance a join to the corresponding presentation on that other side. Track Wₛ from its initial occurrence. No remaining mark can be a structural redex, the Wᵣ terminal or an ordinary terminal call. Use the arities, the different codes and the fact that matching the Wᵣ terminal would join the two tags. Inside either kind of terminal a mark can only occur in a label. Other marks can occur only in the arbitrary slots of §5.

Read every remaining mark as X. The Wₛ history now gives X by fixedness. On the presentation side all arbitrary slots are still allowed. Modified ordinary terminals still give V by item 2. In a Wᵣ presentation there is exactly **one designated** W terminal. Its two labels may both change. The changed terminal gives Wᵤ for some closed u, namely its new right label, so by item 1 the whole expression gives Wᵤ. We have proved Wᵤ ≠ X for **every** such u in §5, without assuming it still equals r. This contradicts separation from X in either case.

Thus s ↦ Wₛ is a closed injection. Countability gives exactly ℵ₀ for this F, even though the original call family collapsed and changes into **any** fixed class are invisible at X.

**Next question.** In place of the inner enumeration one can ask for the terms q with a certificate q* →* F q, using the full development of §2. Such a rule would include the new Wₛ calls as well. The strict budget saving suggests testing whether it can protect X while absorbing other solutions. A new proof must account for the self-reference of the enumeration, and a fixedness proof by a join need not give this forward certificate. We have no upper bound of two from that rule.
