# Two ways to vary a reversal

16 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7773557540) · [Driver](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7773666952) · [Labels](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7773791885) · [Repair](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7774007801) · [Checks](../reviews/reversal-powers.md)

Write S(F) for all closed fixed classes modulo pure β. A reversal satisfies R x = F (R (F x)). At the [previous program](shared-operator.md#1-one-shared-binder) the two applications of F could be varied independently. Can sharing **the application itself** preserve two distinct fixed inputs indefinitely?

For the driver below the answer is **no at finite count**. Its square is constant there. Yet no power admits the previous inner variation uniformly, even with the promise weakened to two parameter values and recovery at two closed points. This second conclusion uses an infinite fixed set as a test of uniformity. [Q001](../research/questions/Q001.md) is open.

## 1. Insert a parameter into the argument

Put I = λx.x, T = λx y.x and E = λx y.y. Take

    D = λd b y.F (b (d d T (d d E y)) y),       R x = D D T x.

The same literal application in D emits the outer F and supplies the inner F through D D E x = F x. The equations are open in F and x. All powers carry S(F) into itself. From F R F = R in pointwise composition one gets F R² = F R F R F = R² F, so the even powers commute with F and the odd powers reverse it. This uses no η.

**Square theorem.** If S(F) is finite, R² is constant on S(F). Its common value c satisfies R c = c by computing the cube both ways. This is the only periodic point of R in S(F). At count two, R itself must be constant since any nonconstant self-map on two elements is a permutation.

To prove it, keep F unchanged in the driver. Define

    G_s y = F (s y),
    D(s,t) = λd b y.F (b (s (d d T (d d E y))) (t y)),
    V(s,t,x) = D(s,t) D(s,t) T x.

Three head contractions, two Boolean contractions and the analogous E calculation give

    V(s,t,x) = F (s (V(s,t,F (t x)))).

Thus V(s,t,−) maps S(G_t) to S(G_s). At I,I the half reduces to D under the binders. For each X in S(F),

    p_X(s) = V(I,s,V(s,I,X))

is F-fixed for every closed s. Its value at I is R² X. At s = λv.I the inner answer equals F I for every X, giving a common p_X(s).

Any partial computable β-invariant integer classifier total on the promised F-solutions has constant value on each family by [waiting](marked-answers.md#2-what-a-classifier-can-see). The common answer makes these constants equal. A finite cover gives such a separating classifier by positive search against distinct representatives. This proves the theorem. In particular, distinguishing two inputs after two steps gives infinitely many solutions and a pair inseparable on the promise. The [Lean test](../reviews/reversal-powers.md) uses a cover directly.

### A test for other open proofs

Given a finite join of r(f,x) and f (r(f,f x)), try wrapping subterms of r in iterates of a fresh variable s. Seek two decorations separately. With a,b positive the desired decorated equations are

    U(f,s,x) = f (sᵃ (U(f,s,f x))),
    W(f,s,x) = f (W(f,s,f (sᵇ x))).

Here exponents denote repeated application. Give each node of r a nonnegative unknown number of wrappers, copied identically into the corresponding r on the right before substituting for x. Add the indicated extra wrappers on the right. Replay the original contractions. A contracted binder in operator position must have zero wrappers. Move wrappers of the redex to its result, and add each substituted occurrence's wrappers at the root of its inserted copy. Require matching weights at every node of the join. These are finite homogeneous linear conditions with positivity on a or b. Rational feasibility suffices by scaling. At each step the rules give exactly the indicated β contraction on translated syntax.

Use s = λz.uᵇ z in U and s = λz.uᵃ z in W. The intermediate operator is y ↦ F (u^(ab) y), with ab the product. At u = I both programs recover r, and at u = λv.I the intermediate operator is constant. This gives the same square conclusion. For D use weight one on the true operand d d T (d d E y) in both halves for U, and on the false operand y for W. The test is sufficient. Its necessity for arbitrary reversals is unknown.

## 2. Varying the operator directly can fail for every power

Consider instead the operator t F, as in the [earlier two-stage test](shared-operator.md#2-the-two-requirements-on-a-proof). Specialize F to Ω = δ δ with δ = λv.v v. Use R,D from §1 at Ω. Set

    J = Ω I,       P(t) = λd v.(t Ω) (d d v),       Y(t) = P(t) P(t) I,
    P = λd v.Ω (d d v),                             X_b = P P b.

Y(t) belongs to S(t Ω), Y(I) = X_I. Use closed β-normal tags b. A **standard term** is X_b preceded by any finite word of Ω and R, read as unary operations. All these terms belong to S(Ω).

**Obstruction.** Let B be closed, of any finite input arity m after its parameter. Suppose only

    B J Y(J) … Y(J) ∈ S(Ω).

If B I x₁ … xₘ is convertible to a standard term for some xᵢ in S(Ω), then B I z₁ … zₘ is convertible to a closed constant with the zᵢ fresh variables.

Consequently an inner witness B taking solutions of t Ω to solutions of Ω cannot recover Rⁿ even just on X_I and X_T at I, for any n ≥ 0. The two proposed outputs are inequivalent by §3. This rules out alternative β presentations too. For instance a uniform W(g,h,x) specializing on the diagonal to Rⁿ and carrying S(h) into S(g) would give B(t,x) = W(Ω,t Ω,x). Either the separated reversal W(g,h,x) = g (W(g,h,h x)) or the intertwining W(g,h,h x) = g (W(g,h,x)) suffices for this mapping property.

This obstruction is to the variation by **t F**. In §1 the variation is **λy.F (t y)**. They agree in action at I and have very different behaviour away from I.

## 3. Reductions of standard terms

Every reduct of a standard term can be advanced to a standard term. Indeed one parallel complete development followed by finishing the opened blocks suffices for a standard-to-standard round. Apart from the self-steps of Ω the only original redexes are the disjoint D D and P P. Finish each T block and its new E call, and each opened seed, using

    D D T q →* Ω (D D T (D D E q)),     D D E q →* Ω q,
    P P b →* Ω (P P b).

This also works with nested blocks by opening from inside out. To see cofinality, induct on the number of parallel steps to the given reduct. The first parallel reduct can reach this chosen standard completion by the complete-development triangle. Project the remaining steps across that path by parallel diamond, obtaining at most the remaining number of parallel steps from the completion. Apply induction.

Put a bit at every syntax node. In a β contraction OR the bits of the contracted application and binder onto the root of the result. OR each variable occurrence's bit onto the root of its substituted copy. All uncontracted nodes keep their bits. Erasure both preserves and lifts steps. Labelled confluence follows from the parallel proof. Adding a bit to the root commutes with a parallel step by OR associativity and commutativity. This gives substitution compatibility at a variable, and the nested substitution identity follows by induction with binders fresh. Thus the parallel substitution lemma and the complete-development triangle go through, including the case of contracting a redex left intact by the other step.

Write u for 1 if a literal Ω has no bit set anywhere and 0 otherwise. Its self-step preserves u since no bit is lost and no new source is introduced. Subscripts on D,P below name their internal Ω occurrences. Use only labelled standard terms in which the second P has u = 0. For the induction allow also the E calls in the source. Define an integer c by

    c(Ωᵢ q)       = uᵢ + c(q),
    c(Dᵢ Dⱼ T q) = uᵢ − uⱼ − c(q),
    c(Dᵢ Dⱼ E q) = uᵢ + c(q),
    c(Pᵢ Pⱼ b)   = uᵢ.                       (uⱼ = 0)

A reduction to a labelled standard term preserves the second P condition, the tag modulo α, the number of T blocks, and c. Bits elsewhere may be arbitrary.

Here are the details for arbitrary interleavings. Induct on the size of the standard target. Factor off weak head steps before internal reductions. For the labelled rule the usual postponement works with identical endpoints. Moving a pending head contraction before reductions of its body and argument leaves the body steps after substitution and copies the argument steps at surviving occurrences. Root bits commute with these moves as above. Steps in further operands commute directly. Equivalently, follow the finite standardization permutation with these residuals.

* An Ω prefix stays such a prefix. Strip it and apply induction to the child.
* Before exposing Ω a D block has three, two or one operands on the abstraction at the head. At three an uncontracted block can end standard only in mode T. Neither half can change shape internally, so use induction on the tail. At two the first operand is T or E, incompatible with δ or P required for a standard two-operand spine. One is impossible. After exposure of Ω the child must perform both Boolean steps to become standard. The initial Boolean is neither δ nor P, and the intermediate spine has only one operand. These head steps leave Dⱼ Dⱼ T (Dⱼ Dⱼ E q) or q. Apply induction to the smaller target under Ω. In mode T the calculation is uᵢ + (uⱼ − uⱼ) − (uⱼ + c(q)). In mode E it is uᵢ + c(q).
* A seed with two operands can stay a seed. One operand is impossible. On exposure the child is Pⱼ Pⱼ b, giving uᵢ + uⱼ = uᵢ by the second-half condition. The normal tag does not reduce.

In these calculations the marks transferred to substituted halves land on their outer binders. Marks on the finished result or child land on applications, including in the case Ω q where the application is distinct from its operator Ω. None changes the indicated internal Ω bits. The literal Ω at the front is retained even if its own redex fires repeatedly.

For unlabelled standard terms the tag and T count therefore distinguish classes. Join, advance to a standard reduct and lift the two paths separately starting with the second P coloured. For labelled standard terms as above there is a stronger conclusion. **No such term Z equals Ω Z in labelled conversion with an uncoloured prefix.** Join and continue to a standard term using cofinality after erasure. The two values of c must agree, but they differ by one.

## 4. From a closed test to a labelled equation

Write I* for I with just its variable bit set. Suppose M(t),N(t) have uncoloured syntax,

    M(J) = N(J),

and every reduct of M(I) and of N(I) can be advanced to a term with no literal J. Then M(I*) = N(I*) in labelled conversion.

Join at J, marking all surviving copies of the initial parameter on each side separately. J only reduces to itself, so a copy never supplies an external binder. Replay either path replacing its marked occurrences by I*, skipping steps inside a mark. This gives the corresponding labelled reading of the join, since the outside syntax starts uncoloured and no marked term is used as a binder. The two mark sets consist of identical or disjoint sites, as J has no proper J subterm. Form a third reading replacing the **union** of the two sets. From either one-sided reading the extra sites are still literal uncoloured J. Advance its erasure to a J-free reduct and lift this path. Every extra J disappears. Replay from the union reading with the extra copies replaced by I*, again skipping their internal steps. No colour from such a copy can escape before erasure. This gives the same labelled endpoint, proving the assertion by conversion. No equality at an indeterminate parameter is inferred.

For any term convertible to a standard term the required cofinal absence of J follows from confluence and §3. A standard term contains no Ω I. At a prefix the child is standard, inside D and P the operand is open, and a normal tag cannot contain Ω.

## 5. Proof of the obstruction

A closed zero is a term with no abstraction reduct. Each xᵢ fixed by Ω is a zero by confluence with Ω xᵢ. It cannot equal Ω since Ω and Ω Ω have no common reduct. Reduce B I x₁ … xₘ to a standard term using §3. Track copies of the arguments. Their only interaction with their surroundings is to be copied, moved or erased, so this reduction replays on fresh variables with internal steps of the tracked copies omitted.

At the standard endpoint every surviving copy must be a whole suffix along the chain of prefixes. Indeed the only closed zero inside D or P is Ω itself. Their larger subexpressions headed by Ω have locally free variables. D D, D D T and P P have abstraction reducts, and a closed subterm of a normal tag cannot be a zero. This exhausts the proper subterms off the suffix chain. At most one disjoint copy can survive.

If none survives the open replay proves constancy. Otherwise it gives a literal word of Ω and R ending in one zᵢ. Set C(t) = B t Y(t) … Y(t). At I the same path ends, after reducing both halves of Y(I), in a standard term with bottom X_I. At J the assumption gives C(J) = Ω C(J). Section 4 therefore gives

    C(I*) = Ω C(I*)                    in labelled conversion.

Lift the open replay with I* at B's parameter and fill all the zᵢ with Y(I*). The surviving seed reduces under both binders of each half, with I* Ω returning Ω coloured at its root. Thus C(I*) reaches a labelled standard term with coloured second P. The displayed equality contradicts §3. This proves the obstruction.

The normal-tag restriction matters for the suffix argument. A tag allowed to contain a supplied fixed point could carry a copy outside the suffix chain. Also Ω already has infinitely many fixed classes. This example cannot by itself exclude a witness tailored to an operator with finitely many solutions.

## 6. Remaining implication

The old inner variation fails at every power even though the new one succeeds at the first step. Freeze attempts to separate this driver by varying t F. A general negative answer would still need fixed actions distinguishing a pair at finite count. A specific question for the argument variation is whether **every** fixed class at a finite count can be obtained at I from a program solving y = F (s y) for all closed s. Even that would need an inner operation recovering enough distinctions on these classes.
