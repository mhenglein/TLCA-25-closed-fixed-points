# Even a bound for the second proof decides halting

28 December 2026 · [Question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8152225524) · [Plan](price-plan.md) · [Moving threshold](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8152543098) · [Lean](Moving.md) · [Replay](price-replay.md) · [Review](../../reviews/commands28/price.md)

**Ordinary theorem.** Given a closed F promised to be injective modulo β and to have infinitely many closed fixed classes, ask for a natural number k. It must suffice for two different fixed classes to admit respective spellings y with

    y ⇒ᵏ T ←* F y.

Here ⇒ is ordinary parallel β, allowing the identity. Neither the spelling nor T nor the second arm has a size or time restriction. No terms have to be returned. Any oracle which always supplies such a number on this promise computes the halting problem, with one query per instance. The halting problem suffices. One may supply a standard first fixed point and its proof as extra input.

The same assertions hold for a cheaper left metric. In a paid round any ordinary parallel step is allowed. In a free round only redexes whose **operand** has two leading lambdas may be selected. An arbitrary finite number of free rounds may be inserted anywhere. Test eligibility on the original operand of the redex selected in the round. The operator is irrelevant. No restriction is placed on the right arm. This version has no computable upper bound either. In particular two answers can require more than any proposed computable budget even when some answers are given very cheaply.

**Uniform construction.** From any total computable sequence s of natural numbers produce syntax of a closed injective C with these properties.

1. If s is unbounded, C has exactly one fixed class.
2. If s is bounded, C has infinitely many. Put m = max s. Exactly one class has some spelling of price at most m+1, in either metric. All other classes require more on every spelling.

The result counts the full fixed set, as well as a subset defined by a cost. In this construction the subset can be small while the full count is infinite. Neither result decides [Q001](../../research/questions/Q001.md).

## 1. Literal records

Use [C021](../../research/claims/C021.md), with arbitrary closed data c = (e,S,d,t). Write C = λx.L(x) for its literal classifier and A = Δ Δ where Δ = λx.C(x x). One ordinary parallel step sends A to C A. Put t₀ = t and tᵢ₊₁ = S tᵢ. The two **raw** endpoints at i are e tᵢ and e (d tᵢ).

A receipt at stage r is finite evidence that y has mixed price at most s(r)+1 on this spelling. Equivalently take a finite sequence of flagged parallel derivations from y to T and a finite β-reduction from C y to the same T. Count the paid flags. All are checked on finite syntax, including the cost and the literal y. Enumerate records i coding a proposed stage r, y and such evidence. Check each single record completely. On any failure use A with its direct proof at stage zero. The left print is the selected y and the right print is A. This gives a total numerical table even if the eligible class has infinitely many spellings. In particular no search tests inequivalence.

Suppose first the raw endpoints reach the indicated left and right terms by free steps. For a print y,

    y =β C y =β C(e tᵢ) =β C(e (d tᵢ)) =β C A =β A.

The middle equality is realization of a listed link. Hence all raw endpoints are β-equal to A. By the exact kernel of C021 the classifier is injective on the entire closed quotient. This proof uses neither separation nor injectivity to justify realization.

If a class has a receipt at any stage, that spelling occurs. This applies to every fixed class when s is unbounded by Church–Rosser and finite reduction. In the bounded case the attained maximum stage covers every mixed receipt of cost at most m+1 and therefore every ordinary receipt in that range. The reverse implication for both metrics follows from A's one step. This argument alone gives no second class.

## 2. Why infinitely many survive in the bounded case

Use the [C025](../../research/claims/C025.md) argument with the mixed price. Write Dᵢ(u,v) for a comparison with i paid rounds from u and arbitrary forward reduction from v. Identity paid rounds permit padding. Each selected free contraction remains permissible in the residual square. Renaming, substitution and internal reductions preserve two literal binders on the argument. A redex contracted on the other side leaves no root to charge. The simultaneous-substitution lemma covers the copies in the root case. Consequently one can advance u for free and compose Dᵢ(u,v) with Dⱼ(v,w) at cost i+j. This statement does not give free advancement of the other endpoint.

The proof also needs the **same bound** after reading a list. A comparison Dᵢ(L(X),L(Y)) gives Dᵢ(X,Z) with Z literally Y or one of the raw endpoints. The checked proof [Moving](Moving.md) factors the left path by extending the indexed weak head proof to the free flag. A restricted inner round postponed over a head step retains its flag, including in all substituted copies. The old payload is read under pending binders and through the stored list tails by descent on a common term. Every surviving piece gets the original round's flag. The right reduction is unrestricted throughout. This is stronger than projecting an unpriced equality of classes. See MeterProject.project.

Let B contain the literal ends and every literal y with a mixed receipt of cost at most m+1. For each member Z one has D₀(Z,y) for some such y, then D_{m+1}(y,C y) and D₁(C y,L(y)). Thus every fixed member compares to L of another member with cost b=m+2. There is no bound on the number, size or ordinary delivery time of these ends.

Take the C025 delayed fixed point X of height b+1. The pending supplies are normal identities I, each with a single binder. Every path to an abstraction must spend b+1 paid rounds, one for each of these applications. Neither the number of binders of the operator nor a free computation elsewhere can pay for such a step. After them the remaining source reduces to L(X). If X is equivalent to any member, minimize i with Dᵢ(X,Z) for some member Z. This Z is fixed. Compose with its comparison to L(y). Reaching a common reduct with that abstraction uses at least b+1 paid rounds. Remove those rounds and advance the remaining source to L(X). The reading just proved gives Dⱼ(X,W) at j < i with W in B, a contradiction. This is the checked Separation.cheaper step.

Adjoin X and enlarge the ceiling to include its fixedness proof against L(X), which has finite price. Repeat. All the delayed classes avoid the original short spellings and each other. This gives infinitude without assuming that finitely many represented classes give any bound on delivery. The latter inference fails even for a single class.

## 3. Generating actual syntax

This spells out why a numerical receipt table suffices for the formal Worker hypothesis. It also removes a possible circularity about reading the final classifier before it has been built.

Use π = λu v.u, box(u) = λa b.u with fresh variables, and

    tr(x)     = x π π
    tr(λx.M)  = λx.tr(M)
    tr(M N)   = tr(M) box(tr(N)).

Each ordinary step is simulated by a free path. Substitute a box at the root and project it by π,π at each use. The induction under binders leaves the fresh variable translated. For a closed term v use the **normal** code

    encode(v) = λa b.Q(v)
    Q(x) = x,   Q(M N) = a Q(M) Q(N),   Q(λx.M) = b (λx.Q(M)).

With ar = λf g.(f π π) (g π π) and br = λf x.(f π π) box(x), the term tr(encode(v)) box(ar) box(br) reaches the literal v for free. Each bound variable in the environment receives box(x), then projects it away. In the abstraction case tr has already boxed the argument of b. After projection the one-binder abstraction is in **operator** position and is applied to box(x). The application case may restore both children before applying ar. Do not execute a redex of the restored term. No normal form of v is needed. See Deliver.sTr, run, brUse, restore and read, adapting [Heights §3](../resolution/heights.md#3-printing-without-opening-the-bottom).

Write n̄ for the Scott numeral, 0̄ = π and (n+1)̄ = λe c.c n̄, and inc = λn e c.c n. Given a closed J use exactly

    t = tr(0̄)                 d = λu.tr(inc) box(u)
    S = λu.d (d u)            e = λu.tr(J) box(u) box(ar) box(br).

Let actual(J) denote this tuple in the order (e,S,d,t). The raw tᵢ first reduces for free to tr of the numeral 2i. Each numeral starts with two lambdas. Reduce the inner computation before supplying its output to d or e. Then d tᵢ delivers tr of the numeral 2i+1. If J on either corresponding ordinary numeral reduces to encode(v), the actual endpoint delivers v for free. This verifies the premise of §1 at all addresses, including the right side. Numerals for different positions are distinct and in normal form before translation. No distinctness assumption on the printed values is made.

Fix an effective numbering of closed texts up to names, for instance de Bruijn trees serialized using tagged pairs. Let num(x) be the number of the literal text x. Construct **one** ordinary worker K. Its inputs are a number n coding a closed text x and a record address j. On invalid n choose any closed x. Using finite syntax operations only, form

    Jₓ = x (numeral for num(x)),    cₓ = actual(Jₓ),    Cₓ = classifier(cₓ).

The parentheses describe printed syntax, with no execution of x or Jₓ. At j=2i compute the left result of record i from §1 using cₓ. At j=2i+1 use the literal A for Cₓ. Return its normal code. The receipt test does not run any terms copied from a proposed proof. A bounded verification of each finite inference suffices. All computations terminate for each address since s is total. No bound uniform in j is needed.

For clarity, these numerical instructions can be implemented with ordinary forward β-reduction. Simulate a register program with a finite selector for its instruction, Scott naturals for its registers and a recursive call on a tuple of the next state and registers. Increment constructs a successor. Testing a register on a zero branch and a successor continuation gives either the zero branch or its predecessor to that continuation, so one instruction is simulated in finitely many contractions. Use direct self-application to supply the recursive call. In a halting branch traverse the finite syntax tree under fresh a,b, carrying a list of the current bound variables. A variable case returns the indexed entry. An application folds both children under a. A binder returns b applied to an abstraction and folds its child with the new variable prepended. These recursive calls on strict subtrees and the valid variable lookups terminate, also under λ. This gives the literal normal code on the prescribed inputs. The construction is effective from the program for s. The output code never requires a test on v modulo β.

Finally put J = K (numeral for num(K)). The worker's specification applied at x=K is precisely the required program for actual(J). The worker was constructed for arbitrary text x. The mathematical argument uses ordinary computability of the table and this compilation. The Lean input assumes Table and Worker, and checks the diagonal substitution, actual index reductions, literal delivery, injection, bounds and switch from there. It does not formalize register compilation.

## 4. Consequences and comparison

**One query.** For machine e on fixed input let s(r)=0 when it has not halted by step r, otherwise its first halting time t. This stream is always bounded including on nontermination. The resulting C is always injective with infinitely many fixed classes. If k suffices for two classes in either metric, a halt at t forces k > t+1. Run e for k steps to decide the question. Conversely enumerate finite left and right proofs for two spellings, using the halting oracle to decide whether a search for a β-join of the spellings would halt. On the promise some pair passes. Output the larger left price. This also handles an oracle specified only on the promise and an extra input consisting of A and its direct proof. See Threshold.greater, oneQuery, standardAsk and canAsk.

**An index test.** On the injective promise, having at least two fixed classes is Σ₂-complete, and having one is Π₂-complete. The lower bound even gives only counts one and infinity. Given any condition ∃n ∀m R(e,n,m) with decidable R, at stage r take the least n ≤ r passing all m ≤ r, or r+1 if none. This is bounded by any true witness, including at the earlier stages. In the absence of one, every finite initial segment is eventually excluded. The switch proves the lower bounds uniformly. For the upper bound guess two closed terms and finite fixedness proofs, then exclude every finite proof of equality of those terms. Complement on the promise, using nonemptiness. For the unrestricted index problems the same bounds hold. No upper bound on the complexity of the set of injective indices is being inferred from the promise version. The reduction also gives the lower bound for any fixed threshold of at least two classes, with the analogous upper test using that many witnesses.

**Prior scope.** [A048](../../research/approaches/A048.md) rules out a finite list algorithm and includes the unbounded enumeration with one class. [Open clocks §6](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2bc131d9373a716dadbb27160c5318b5f3fa0674/notes/open-clocks.md#6-the-exact-cost-of-choosing-two) already computes the degree of choosing terms. Here even a budget for a single side of an unbounded-size proof suffices. A bound on rounds alone supplies no finite list of candidate spellings. [Stopping printers §3](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2bc131d9373a716dadbb27160c5318b5f3fa0674/notes/stopping-printers.md#3-a-prescribed-set-of-parameters-with-one-solution) and [the stopping argument](../resolution/stopping-collision.md#how-sharp-is-the-search-obstruction) give related switches with extra conclusions about periods. Here injectivity holds throughout and the bounded branch controls every short receipt.

The [diagonal installation](dual.md) still lacks separation of its two proposed answers. Restricting its proofs to a bounded price would discard actual solutions in the example here. An input already containing two inequivalent fixed classes changes the task. This argument supplies no lower bound for producing a third from those two.

**Next test.** Can one attain exactly the first price above the ceiling, with no missing intermediate prices? The charge for opening C y in §2 currently loses one round there.
