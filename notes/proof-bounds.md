# What kind of proof lets a classifier finish?

15 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7736704682) · [First test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7736824457) · [Arithmetic test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7736947478) · [Review and checks](../reviews/proof-bounds.md)

Use closed terms and pure β, including terms with no normal form. Write P(X) for F X = X. A **classifier** is a partial recursive integer function on syntax, total and invariant on P. A finite exhaustive list of distinct fixed classes supplies one by parallel search for conversion to the list. Can a term wait for a proof of its own promise, then use the classifier to return a fixed answer of the wrong label?

* One can compile a wait so that **every** β proof of P pays for the entire wait. This works at any F with F z neither z nor constant at a fresh variable. The bound counts parallel rounds, even for conversions in both directions.
* Allow an arithmetic proof of P instead. If the classifier distinguishes two actual answers, its termination on every such proof is equivalent to the arithmetic theory being right about every program it proves halts. This still holds if the classifier **receives the proof**. Even for sound arithmetic, no time bound on these inputs can be a function provably total in that theory. The hard examples can all give one particular answer.
* The same obstruction applies to a [pair of equations with exactly two solutions](closed-arguments.md). It does not exclude finite counts for one equation. [TLCA 25](../research/problem.md) remains open.

## 1. Reading the wait directly from a proof

Suppose X has phases X₀ = X, X₁, … up to release at step h, with h possibly infinite. At every i < h the entire term Xᵢ has exactly one β-redex. It is on the outer application spine and contracts to Xᵢ₊₁. The last argument is a fixed closed normal σ and **no earlier argument** on that spine is σ. Syntax is taken up to renaming. At release there are no conditions.

For fresh z, suppose F z has no reduct z and no reduct omitting z. This holds automatically under a finite fixed count above one. If

    F X ⇒ᵃ R ⇐ᵇ X,

where ⇒ is one parallel β round, then h ≤ max(a,b).

Indeed suppose the budget is smaller. On the right a parallel round can only idle or advance by one, so R is a phase. On the left mark the argument X. A surviving mark is still a whole closed phase after each round. Inside a mark at most one step occurs, and a mark cannot supply a binder for an outside contraction. Exterior contractions can copy or erase it. Formally use the application, binder and root clauses of parallel reduction, keeping a step inside a whole mark internal. Thus replacing all marks by z gives an open reduction from F z. At least one mark survives. It has a redex, so must contain the unique redex of R, hence is a prefix of its application spine. Its final σ rules out a proper prefix. It occupies all of R, giving F z →* z, impossible.

This bound also holds for a zigzag with a forward and b backward parallel links. The parallel diamond gives a join with those respective budgets. For a first backward link, commute it past the entire forward side of the join for the remaining walk and append one round to the other side. See the [Lean test](../reviews/proof-bounds.md#lean). Ordinary single contractions count as rounds too.

For two arbitrary contexts G,H and a short join of G X and H X, mark both sides. At the join opposite marks cannot properly nest, by the same spine argument applied inside the larger mark. If they coincide as sets of positions, G z = H z. Otherwise one open side itself reaches a term containing a literal closed phase within its budget. The latter alternative is real. Take G z = ⟨z,X⟩ and H z = ⟨X,z⟩ with Church pairs. This is why the argument at a single equation uses the bare X side.

**Failure with extra redexes.** Take σ = λh q v.v h, D = λd s.s (d d s) s, X = D D σ. Then

    X → (λs.s (D D s) s) σ → σ X σ.

Every displayed term has the indicated last operand and a spine redex. For F = λz.σ z σ the join costs 1 and 2, yet F z = λv.v z. The extra redex in the argument at the join is essential.

## 2. A machine that keeps the invariant

Here is a literal compiler for programs on two binary stacks. They suffice for partial recursive computation. Use the stacks for the tape on either side of the head, storing the scanned symbol in the state. Use fixed length blocks for the tape alphabet, supplying blanks at an empty stack, as in [Cornell's notes, p. 12](https://www.cs.cornell.edu/courses/cs4820/2024sp/notes/turingm.pdf#page=12). Instructions push and jump, pop with separate destinations for empty, 0 and 1, or release a specified closed answer. Popping empty leaves it empty.

Take I = λx.x, σ = K = λx y.x and J = λx y.x y. Use at least three states, adding unused ones as needed, and write qᵢ for the corresponding n-argument projection. Here s,t are stacks, with the constructors **inlined**.

    E      = λe a b j.j e
    0(s)   = λe a b j.j a s
    1(s)   = λe a b j.j b s
    D      = λd s t i.i C₁ … Cₙ s t d I
    X(i,s,t) = D D s t qᵢ K

Use these instruction terms, exchanging stack roles where required while preserving their order in calls.

    push    Cᵢ = λs t d j.j d d s′ t qₖ
    pop     Cᵢ = λs t d j.j s Hₑ H₀ H₁ I s t d I
            Hₑ = λs t d j.j d d s t qₑ
            Hᵦ = λu s t d j.j d d u t qᵦ
    release Cᵢ = λs t d j.j (λu.u Q I J)

In push, s′ is the new stack. In pop the q's give the three destinations. For answer A use Q = λi.Aⁱ, replacing every application M N by i Mⁱ Nⁱ with i fresh. Hence Q is normal and Q J →* A even if A diverges. Release is the step from (λu.u Q I J) K to K Q I J. The remaining reductions give Q J and then A.

All arguments supplied in these instructions are normal. Until the last parameter of each partially applied D, instruction, stack case or handler is supplied, the head is a bound variable. Each qᵢ selects an instruction without applying it under a binder. The final I in each dispatch enables exactly one application. Thus each pre-release phase has just its next spine redex. None of the earlier operands is K. The selectors, handlers, stacks, instructions and D have at least three leading binders, while I and the release argument λu.u Q I J have just one. The arguments Q,I,J in that last body have yet to reach the spine.

A push takes n+9 contractions, an empty pop n+19 and a nonempty pop n+20. These counts include the four parameters of D, n of the selector, four of Cᵢ, one I and, for pop, four of the stack, one I, four or five of the handler and one I. Release takes n+10 through the step exposing K Q I J. The [finite check](../experiments/proof-bounds/trace.py) tests all positions at every such step.

For a program with outputs among given fixed A,B and F as in §1 we have

    P(X)  iff  release occurs.

Every β proof costs at least h links. Conversely use h steps on each copy of X, the decoding contractions and a fixed proof for the selected answer. Thus 2h plus a fixed constant suffices. No decision about normalizability is required.

## 3. A classifier can receive the arithmetic proof

Let T be any computably axiomatized extension of Peano arithmetic. Use ordinary coding with primitive recursive syntax operations. A proof includes enumeration witnesses for any enumerated axioms. P is the arithmetic statement that a finite β proof exists. T proves the elementary facts used below by manipulating finite traces, including closure of P under β. We make **no** assumption that T proves the finite cover, classifier correctness, or even its own consistency.

Let A,B be actual fixed terms with different labels. More generally allow c(X,p) to use an integer p. On actual fixed inputs with p a T proof of P(X), require c to halt with an integer depending only on the class of X. Ordinary classifiers ignore p. Denote the two labels by a,b.

These three statements are equivalent, externally.

1. Every program on a specified input that T proves halts actually halts.
2. For every T proof p of P(X), an actual β proof of fixedness exists.
3. For every T proof p of P(X), the computation c(X,p) terminates.

The first implies the second by the program enumerating proofs of the equation, and the second implies the third by the classifier hypothesis. For this first implication the program halts precisely when it finds a proof. The elementary implication from an exhibited certificate to termination of the search is provable in PA.

**The race.** Write e for a program with its input and q for a putative T proof of Halt(e). We will obtain by primitive recursion from (e,q) a closed term X and an integer p. Whenever q is valid,

    p proves P(X) in T,                                                   (1)
    e halts  iff  X = A  iff  P(X)  iff  c(X,p) halts.                     (2)

Run e and c(X,p) one simulated step each at a time, giving c precedence on ties. Include time zero. If e wins, release A. If c wins, release B when its result is a, and A otherwise. Both outcomes are fixed. Thus termination of e suffices for a proof of P(X), without any claim about what c will do.

Here are the details making (1) noncircular. Use the compiler of §2. Let L(d,i,e,q) be the syntax of machine d on initial data (d,i,e,q), with A,B as its two release options. Take total primitive recursive conventions for malformed data. Let R be the following fixed machine reading the four inputs.

* Compute X = L(d,i,e,q) and form p by attempting to instantiate proof i at i,e,q and apply the result to proof q. Include the elementary arithmetic proof evaluating the ground L to its numeral, so p has the required literal conclusion. A proof of any ground computation of this fixed primitive recursive syntax constructor is generated by primitive recursion along its definition. Use any default on malformed proof operations. Only the indicated syntax operations are needed.
* Run the race above at X,p. Simulations count steps of the two original programs. Spend at least one actual machine instruction per simulated time unit.

With r the ordinary table of R, PA proves

    ∀ i,e,q. Halt(e) → P(L(r,i,e,q)).                                     (3)

Indeed the preparatory computations are primitive recursive. Given a halting trace of e of length s, at most s simulated time units are needed. All simulator states through that bound are constructed by primitive recursion, with early exit on either result. The translation to stacks follows the finite control and tape blocks of §2. Induction on the trace, using each instruction's displayed β path, supplies a reduction to A or B. Append the given fixedness proofs. This argument for (3) uses neither validity of i,q nor a termination assumption for c.

Take i to be a fixed proof of (3) in T. Use d = r and this i in the initial data. Then the p computed inside is the very proof obtained by externally instantiating (3) and applying q, when q is valid. The machine table need not contain its own syntax or the proof. Both arrive as data. Without the proof argument to c we can omit i and the internal computation of p altogether.

Now suppose q is valid. If c wins the term is actually fixed, so c must be correct on this very input, even if T has false theorems. Each branch contradicts its label. Hence c never wins. Termination of c implies e won earlier. If e halts, X = A, whence P(X), which in turn implies c halts. This proves (2) and the last implication of the equivalence. When e halts in s steps, c takes **more than s** steps. Under §1 every β proof of P(X) also takes more than s links, since release takes longer than s.

If c ignores p, the same race without arithmetic gives (2) for *all* e, dropping the validity test. The same map thus reduces halting simultaneously to the class of A, the fixed set and the domain of c. In particular this does not force two labels to agree. All positive instances have the same label.

## 4. How large is the gap?

Assume T is right about halting. On inputs X with a T proof p of P(X), even restricting to X = A modulo β, **no function g(X,p) provably total in T** bounds the steps of c. Under §1 the same holds for the minimum β proof length. The proof concerns elapsed time, not the size of the returned integer.

In fact either bound composed with the primitive recursive transformation (1) would give a T-provably total upper bound b(e,q) on the running time of every program e with its T proof q of termination. For clarity, provable totality of a computable function here means a proof of termination of the specified algorithm on *all* numerical inputs.

Given program j and a proof u of its totality, instantiate at n and have the resulting program wait an additional number of steps equal to its output. Call this delayed program e(j,n) and its halting proof q(j,u,n). These syntax operations are primitive recursive, with defaults on invalid codes. Then

    D(n) = 1 + max { b(e(j,n), q(j,u,n)) | j,u ≤ n }

is T-provably total. For every such j,u and n large enough, D(n) exceeds the value of j on n. This applies to a program computing D and its own totality proof. Contradiction.

There is a converse in terms of a change of inputs. If T proves c terminates on genuine fixed inputs with valid proof p, one can turn a T proof p of P(X) into a T halting proof for c(X,p) by instantiation and proof verification. The same is automatic for the search for a β proof. A halting time bound on the latter search gives a bound on the certificate by inspecting its finite output. One may include a true classifier totality statement as an axiom of a sound theory. The lower bound still applies to the resulting theory.

## 5. What this rules out

A genuine finite cover makes a conversion search terminate on the promise. It even permits a sound arithmetic theory proving that fact, by taking the cover as an axiom. It does not make a total bound provable there for classification on arithmetic proofs. Nor can one assume the classifier must finish before a term that waits for its own concrete β proof. In §2 such a wait, checking each proof of length k only after at least k steps, can never find the proof that would release it.

The arithmetic argument also works for a finite conjunction of fixed equations, using the conjunction as P throughout. The concrete length bound requires only one component satisfying §1. In the [two-answer example](closed-arguments.md#6-exactly-the-requested-common-solutions) each component is injective and has a proper range, so it meets that requirement. Here properness follows also from the fact that every output has an abstraction reduct, unlike Ω = (λx.x x)(λx.x x). One can even use the promise X = A or X = B, for which a concrete disjunction witness already **includes** the class label. Statements 1–3 and the classifier lower bound still hold. Thus replacing the concrete witness by an arithmetic proof revives the obstruction even for an explicitly labelled promise.

The remaining question is about the special form of a **single** fixed equation. Can its self-application supply a finite conversion before the choice is made, on a term that can still implement the opposite answer? The unique-redex waiting method excludes precisely that possibility for its own runs. A solution by this route needs an argument for computations with other active sites, including ones that never reach an abstraction.
