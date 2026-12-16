# Fixed guesses at different closed operators

16 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7789027465) · [First comparison](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7789081068) · [Checks](../reviews/fixed-portfolios.md)

Can we defeat finite menus **effectively**, while keeping distinct actual fixed points at every attempted operator? [Uniform tuples §3](uniform-tuples.md#3-a-sharp-number-of-proposals) required prescribed answers even for incorrect guesses and had to allow mergers. Here only correct guesses matter.

**Theorem.** There is a computable sequence of closed triples Fⱼ,Aⱼ,Bⱼ in pure λβ. Each Fⱼ is injective and has an explicit infinite sequence of pairwise inequivalent closed fixed points starting with Aⱼ,Bⱼ. For **every** expression p(f,a,b) put pⱼ = p(Fⱼ,Aⱼ,Bⱼ).

* If pⱼ and pₗ are periodic for j ≠ l then each gives a named fixed point. They give the corresponding B's if p = fᵏ b openly for some k, and the corresponding A's otherwise.
* Hence an extra fixed answer at one index precludes **any** periodic answer elsewhere. An arbitrary menu of r expressions misses all extra fixed points at all but at most r indices. In particular the first r+1 triples always suffice. They are chosen **before** seeing the menu. The bound is sharp for this family by taking a constant escape at each of the first r.
* Finding a single losing index for a given finite menu, allowing any index, has exactly the oracle requirement of computing a diagonally noncomputable function. Recognizing a winning guess costs the halting set even at one fixed index.

The two tests now use the very operators on which the guesses must fail. Each has a binder and each can accept different answers using a whole infinite list of equations. No external inert tests are required. No assumption of normalization, uniform correctness or a promise about the other guesses is needed. The proof is ordinary mathematics. Every Fⱼ here has countably infinitely many fixed classes. [TLCA 25](../research/problem.md) remains open.

## 1. The printers and their certificates

Use the [A110 list and pending terms](finite-templates.md#3-a-single-recursive-list) with a different menu and default. Set τᵢ = λx.x^(i+1) x, with i+1 applications, Ω = (λx.x x)(λx.x x), Zⱼ = Ω τⱼ. Each Zⱼ is rigid under reduction and has no abstraction reduct. Use [u] = λh.h u with fresh h. At index j write Z = Zⱼ, L = the literal [C021](../research/claims/C021.md) list abstraction with its argument installed, and

    F = λu.Z (L([u])),              W = λd t.[Z (L(d d t))],
    Yᵢ = W W τᵢ,                    Xᵢ = Z (L(Yᵢ)),
    A = X₀,                        B = X₁.

Thus Yᵢ →* [Xᵢ] and F Xᵢ = Xᵢ independently of the prints. Xᵢ here uses the list at the current j. In the following all sizes count one per application, binder and variable, including the whole syntax inside the programs.

At level q of the list print [pⱼ] against [A] on a valid trial. Use [A] on both sides otherwise. Require

1. a second index l ≠ j and proofs of periodicity of pⱼ at j and pₗ at l,
2. on the j side a literal join R of pⱼ and Fⱼᵈ pⱼ, d > 0, with |R| < q,
3. an open reduction of p to more than d |R| successive unary f heads.

Include all proofs as finite data. Enumerate every trial at arbitrarily large indices, reserving level zero for the fallback. A second trial in the opposite order can have a different bound. The acceptance program is total on syntax. It checks reductions and does not test any inequivalence of λ-terms.


Use the exact keyed implementation of [A110](finite-templates.md#3-a-single-recursive-list). In more detail take Church indices under key(t) = λu v.t with strip(t) = t I I. The successor decodes, increments and reinstalls a key. The partner is constant key(0). The endpoint program is Turing self-application

    E = Θ (λe r.[ (decoder (strip r)) F(e) A(e) B(e) ]).

Here F(e),A(e),B(e) are the literal formulas with program variable e. The decoder returns a representative of λf a b.p on success, or λf a b.a. Use the ordinary representability and term interpreter of A110. In particular apply the decoded operation to the **literal** triple, with the pack already present. The simultaneous effective choice uses one fixed index for a program on j and a number. From a proposed program index one can compile all the foregoing syntax at any j, with a universal interpreter for that proposed index in the decoder. The trial checker only builds this syntax at j and l and verifies finite witnesses. Apply the recursion theorem on indices to that program transformation. This requires no quotation of λ-values. Inserting e = E reproduces literal syntax since Θ unfolds to its body on that very argument.

For either literal endpoint at level q the head computation retains a last operand convertible to a key up to the contraction exposing the pack. At that exposure the content is t(F,A,B) where t is the **open**, possibly still undecoded, operation applied to f,a,b, convertible to the specified open expression. This holds also on the partner side. By exact weak head factorization it applies to any abstraction reduct, allowing subsequent reductions of that content.

**Injectivity comes first.** Realization gives F pⱼ = F A = A on every accepted trial. The positive period of pⱼ makes pⱼ = A. Consequently every endpoint pair agrees in β already. Exactness of C021 proves injectivity of L on closed inputs, hence injectivity of F by cancellation at Z and the pack. None of this uses distinctness of any Xᵢ. In particular eventual repetitions would cancel to periods.

## 2. Open heads and the raw list

Call an expression with letters f and bᵢ (a = b₀, b = b₁) **high of index i** if it reduces to fᵏ bᵢ for some k with i > 0. Call it **low** if it reduces to fᵏ a or is productive, meaning it exposes arbitrarily many unary f heads. Call i or 0 respectively its colour. The terminology imposes no condition on expressions in neither set. Confluence at the displayed heads makes colour invariant under β. Tails after a unary f have the same colour.

Whenever the two periodicity proofs in §1 hold, p has a colour. Here is the argument without using the acceptance test. At each index pⱼ reaches Zⱼ V by confluence with an iterate. In this reduction mark instances of the substituted F and the two named points. A surviving F abstraction reads f. If it applies to u, keep a mark on the whole contractum, reading f applied to the restored argument. Completed applications and named points have shape Zⱼ D, unable to supply a binder. Internal reductions in a mark can be ignored for this head argument. Exterior steps can be made on the open reading, carrying the arguments by capture-avoiding substitution. Thus at Zⱼ V the open expression reduces to a, b, f v or an expression with literal operator Zⱼ. Indeed no mark fits in Zⱼ. Its normal constituents cannot contain marks and Ω has the wrong shape. The literal case would force the other specialization to have a reduct with that same operator, impossible by cancellation and the different normal tag. In the f v case cancel Fⱼ and Fₗ in their period equations by injectivity. The same hypothesis holds on v. Iteration proves the assertion. This proof does not presume that the two outputs are marked alike.

The harder question is how many unary outputs can precede b in an accepted trial. We will need precise positions at the **given endpoint** of each reduction.


### Positions in an unfinished list

Use the [stage and tail calculation of A047 §2](../research/approaches/A047.md#2-follow-one-input-of-a-list-classifier). Here are the details relevant to histories. Under the binder with fresh variable c, write Hₖ(M,T) for the stage with last two operands c M and T. Write Gₖ for a terminal. The argument M is called the payload. Its wrapper c M neither consumes M nor supplies a binder. Let Dₖ(M) = Hₖ(M,Gₖ). For the **literal** generators there, with the actual successive index terms and literal prints Pₖ,Qₖ,

    Hₖ(M,T) →* Hₖ(Pₖ,Dₖ₊₁(M) T),
    Gₖ      →* Dₖ₊₁(Qₖ) Gₖ.

Each reduction between a source list and an arbitrary reduct singles out a position for the original payload **in that reduct**. In comparing two histories at the same syntax, the position from the first meets either the original position from the second or a payload reduced from some literal print in that history. The same holds in reverse. In the latter case the print level is at most the size of the common list reduct. Arguments may be open, keeping the local names fresh.

To verify this, replace the original payload by a fresh variable v. Its wrapper is under the permanent c binder. A reduction outside that wrapper can be replayed, treating the whole wrapper as a unit. If copied, work in its copies separately. Inside it only the payload can change. The head and the application cannot participate in any boundary redex. To locate occurrences, use the following recursion on the syntax reached, with a stage or tail as source and allowing tail ends at fresh variables.

* Weak head factorization of a stage gives some whole eight-step blocks, followed by a stop with the last two operands still separate or the single pending final binder applied to T. The restricted suffix acts separately on the two operands in the former case, with c still the head on the payload. In the latter case open the head abstraction at a fresh name z. Its body descends from the expanded stage with tail Dₖ₊₁(M) z in place of Dₖ₊₁(M) T, for the then-current M. Recurse into this smaller body and separately into T. The two cases are distinguished by the immediate operator being an application or a binder.
* In a nonempty tail the operator is a stage with no abstraction reduct. Hence the two children reduce separately. For a terminal to meet such a tail it must take the six head steps giving the stated split, since before that its immediate operator can still reach a binder. A tail variable can meet only itself. Recurse on the item at level k+1 and the rest at k.

The original wrapper is carried once by each complete block and once in the pending description. No literal print or generator contains v. This proves that a **single** v remains, as that payload. The recursion is valid on the version with the fresh variable even if work under pending binders was done first. Substituting the selected actual payload back leaves the displayed stops and paths intact. Equivalently the given history can be followed with the wrapper marked, omitting internal work. Its one surviving copy has a path of internal reductions from the initial payload. In comparing two such histories the common exterior cases just described locate the same exterior slots, without needing equal numbers of whole blocks. Following a selected position down either description uses only strict subterms at recursive calls. Whole front blocks keep the level unchanged at the front. A level increase requires entry into a child stage at a tail split, including one in a pending body. This proves the level bound. In particular the argument uses the level at which a print was **introduced**, which need not be its final depth.

For clarity, in this argument any marker occurrence below a packed old wrapper is inside a payload. A generator containing a literal copy of the implementation does not supply another source of v. The check on the last two operands uses a free c, not the behaviour after applying the finished list to an arbitrary observer.


## 3. Reading an application that already fired

Here and below size bounds refer to the **raw** λ-term, ignoring any marks. Keep the following extra information on a reduct of an installed expression. A reading can have any ordinary syntax outside its marks.

* An active mark is a reduct of F, thus λu.Z D with D a reduct of L([u]). It reads f.
* An anchor mark of index i is a reduct of Xᵢ, with its path. It reads bᵢ. The raw shape is Z D where D descends from L(Yᵢ).
* A completed application is Z D with a history from the list on a pack. More precisely use a fresh placeholder v at the hole of the pack, so that D is a reduct of L([v]) with the **unique** v replaced by some actual U with its own reading. Use a name fresh even for binders. Read the whole as f applied to that reading of U. This marker erases no free ordinary names of U. Outside U the template contributes no free names. No other mark is needed within this template.

Thus f and the bᵢ are fresh *letters of a reading*, different from the ordinary bound or free names of the raw syntax. In particular restoring a reading adds no free ordinary names. For the completed application the retained U has none of the intervening list or pack variables free. It can have free names from outside the marked region.

**Lifting.** In any reduction from an installation we can carry such a reading giving an actual open reduct of the original expression. Use literal marks on the installed arguments. Reductions internal to active marks or anchors preserve them. Inside a completed mark an internal step either works on U, recursively, or is a step on the template with a hole. There is no boundary redex at U because its pack is carried by c and the bound head of the pack is never supplied. The argument with v in §2 applies throughout. A step outside all marks replays on the reading with ordinary substitution, including in retained U's. The exception is an active mark consuming an argument. The application becomes a completed mark whose old U is exactly that argument, even after preceding internal steps on the abstraction. Its reading is unchanged. No other whole mark can supply a binder. This proves the lifting by induction, including reductions under outer binders.

### The local comparison

Fix an integer s. Suppose that every print of level at most s in this list uses an open low expression, including the defaults. Then **no raw closed term of size at most s has two readings of different colours**. This includes arbitrary readings as above, without a specified common starting expression.

Prove this by a smallest conflicting term. Compare the closure runs of its two open readings, stopping at the terminal bᵢ for a finite exit. A productive reading can always be run up to any requested output. Use the machine of [Exit diamond §2](exit-diamond.md#2-recording-one-lexical-path). In the common exterior syntax all pushes, pops and lookups proceed together, with operand closures paired at the same raw sites. At each output the physical paths can differ inside a marked region. We spell out the possibilities.

1. **Active abstraction.** With one side reading f at the head, there is just one saved argument. The other can also read f. Otherwise it sees an ordinary abstraction λu.Z D and pops the same argument. At the body there must be a mark on the entire Z D. An unmarked guard with no possible inner marks in Z would run forever with no output or terminal. An anchor is impossible, since the body contains u free at the old [u]. Hence the body is a completed application. Its own old position must contain u, as all prints are closed and u occurs exactly once. In fact its argument is literally u by comparing the positions in §2. Thus the second reading has λu.f u. Both readings emit one f and enter the **same saved operand**. The internal push on the second run leads to a lookup of u. The parent of entry to the external operand is still its original saving push. No η-equation has been used.
2. **Completed application or anchor.** The stack at entry is empty, since a completed application supplies the one argument itself and a terminal takes none. Again both sides must have a mark on the whole Z D. Compare the original positions in the two histories at D. A completed mark offers [U] with the child reading of U. An anchor offers a reduct of Yᵢ, which when exposed is [U] for U a reduct of Xᵢ, read as that anchor. A pending Yᵢ retains last operand τᵢ. This follows by factoring its two head steps. A print when exposed offers a pack with **low** content by §1 and lifting, since its level is at most s. A pending print retains an operand convertible to a key.


If the original positions differ, consider a side of positive colour. This colour is still the colour of its remaining run, since only outputs have been passed. Its position meets a print. A pending anchor cannot do this, by the last operand or the distinction between application and binder. Otherwise both are packs. Stripping them gives a strictly smaller raw **closed** term with a positive reading and a low reading. Indeed the print content is closed. For a completed mark this means that no exterior environment is needed to run its retained child. Its own remaining run consequently gives a positive colour to the child in isolation. For an anchor simply use the anchor mark on the content. This contradicts minimality.

If the original positions agree, two pending anchors there must have the same tag, and a pending and exposed position cannot agree. If an anchor meets an exposed pack, the child is closed because the anchor's payload is closed. With different colours the same smaller-term contradiction applies. If both marks are completed applications, they emit one output and continue in their identical raw child with the paired exterior environments. No captured name from the list or pack can be needed. In this case the child might be open. We **continue the machines**, without applying minimality to a term closed by a large substitution.

These cases exhaust the first encounter with a mark on either reading. The two runs cannot diverge before the next mark on a coloured term, since some output or exit is required and can only come from a mark. With different colours at least one run has a finite positive exit. After finitely many common outputs an anchor comparison is inevitable. This proves the local comparison.

### Two positive readings of the same colour

Under the same level hypothesis and size bound suppose a raw term has two readings exposing different finite numbers k and k+d of outputs before b, d > 0. Up to the first terminal the same run comparison works. A disagreement of original positions remains impossible, using the positive side against a low print and the local comparison. When the shorter run terminates the longer one is entering that same **closed** marked region with empty stack and must continue inside it.

In particular, suppose the two readings are P and fᵈ Q with P,Q reducts of the same open expression p = fᵏ b. Then

    k ≤ d |R|,                                                            (3)

where R is the common raw syntax. Here is the lexical detail of the estimate.

Follow the parent paths back from the two terminals. Until entry at the shorter terminal they have the same lists of right-edge intervals. Ordinary right edges refer to the same pushes with the same counts. In case 1 the lookup restores the parking push for the external operand, so the extra path through the binder and temporary operand is absent from the parent path. In case 2 for two completed applications count the virtual edge of f U as one right edge on both readings, with a unit interval. Its actual descent is into the same proper subtree U. Ordinary steps below it still use the same paired environments, so a later jump to an exterior operand can drop this edge from **both** parent paths. The same induction on paired visits proves the agreement even with repeated dynamic uses of a closure. At the shorter terminal the longer lexical path extends the common path because entry is into a closed term with empty stack. The shorter parent path has at most |R| right edges, since each ordinary edge or retained virtual edge descends to a strict subterm of R.

The longer reading has d initial unit edges. Every shared interval [i,j] longer than d lies beyond those edges, so [i−d,j−d] occurs in Q. These intervals cross in reducts of p, contradicting [Exit diamond §3](exit-diamond.md#3-all-reducts-at-once). Thus each shared length is at most d. They partition [0,k], proving (3).


## 4. No first wrong approval

Suppose this printer accepts a high expression. Take a least level q at which this happens. Its expression reduces openly to fᵏ b. The exposure test entails k > d |R| by confluence. Every level ≤ |R| is earlier, and by §2 each such print is low. This statement uses only injectivity, the pair of positive tests and leastness. It does not assume the anchors distinct.

Lift the two paths to the very join R by §3. On the iterated side the open reduct still has the form fᵈ Q for an open reduct Q of p, since the outer f's cannot contract. The other reading is some P reached from p. Their respective lengths are k+d and k before b. Equation (3) is a contradiction.

All prints are therefore low. Apply the local comparison at arbitrary finite sizes to any proposed join of distinct Xᵢ,Xₘ, using anchor marks on the two histories. The colours differ, so there is no such join. Finally any expression periodic at two indices has the colour of §2. Finite exits give the indicated answer by substitution. In the productive case take the two proofs, observe sufficiently many outputs for the desired side and use a large address. Its print gives the default there. This works on each side. In particular a periodic answer unequal to both names at one index rules out periodicity on **every** other index.

The result extends to any finite number of names by taking more of the Xᵢ in §1 and admitting all their corresponding free letters. The proofs exclude any first accepted exit to one of the positive indices. Use the two-name case below.

## 5. What can be chosen effectively

Say a guess wins at j if pⱼ is fixed and differs from both Aⱼ and Bⱼ. A losing index for a finite menu is one where no guess wins. The theorem gives all but finitely many. We now characterize the oracle needed to choose one on every input. Use an ordinary effective enumeration φₑ of partial computable functions. A diagonally noncomputable function g is total with g(e) ≠ φₑ(e) whenever that value is defined.

**Choosing a losing index** is possible with an oracle exactly when the oracle computes such a g, taking arbitrary natural values.

* Given a chooser, make one expression ignoring all three arguments, waiting for φₑ(e) to give an index j and then returning X₂ at that j. The family is computable on syntax. At convergence the expression wins at j, so the chooser's answer differs. No requirement on the waiting value in the divergent case is needed.
* Given g and a nonempty menu of size r, take a computable bijection between indices and r-tuples of naturals. For each position i write a program ignoring its argument and searching across all indices for the first certified fixed hit of that guess. Have it return coordinate i of that index, with program number eᵢ. If the guess wins anywhere, every such hit is at its unique winning index by §4. The index coding the vector of g(eᵢ) therefore loses simultaneously. For an empty menu use zero. The argument would fail if the same guess could have named hits at different indices in addition to its win.

**Testing whether a guess wins** at even one specified j has exactly the Turing degree of the halting set. The upper bound uses three positive searches. For the converse take a known extra fixed answer C there and a nonfixed term N such as I. On input e, construct a self-referential closed term t, used as a constant guess. Wait for computation e to halt. At a halt at stage s, return N if a proof of Fⱼ t = t has been found by stage s, and C otherwise. Use a fixed proof enumeration on the known text of t, with finite simulation and the same code construction as in [Uniform tuples §3](uniform-tuples.md#fewer-proposals-cannot-suffice). Returning N would contradict that proof. Thus every halt gives a win. If the win oracle answers no, e never halts. If yes, search until finding a fixedness proof at stage u. A halt later than u is impossible, so finite simulation through u decides the question.

**Syntax and proof bounds.** A procedure inspecting the actual operator can escape these tests. The Fⱼ are pairwise inequivalent by the literal guards, or by applying the theorem to a constant outside two finite sets of names at equal operators. Search for conversion to a member of the sequence and use its explicit X₂. This even extends to a total computable operation on all operator spellings respecting β, by the [pointer construction of A006](../research/approaches/A006.md#extending-a-partial-assignment). Consequently one cannot refute such a general procedure simply by producing this sequence. Conversely any fixed collection of r expressions selected ahead of the input fails at all but at most r indices. After any finite list of successes as exceptional guesses, finding further successes needs new expressions.

## 6. Exact counts in a computable sequence

This gives an unconditional **computable** sequence for the eventual fixed count with an injective operator. For fixed n ≥ 2 use the n named letters just described, with all the corresponding names fixed and distinct at **every** coordinate. Form the algebra generated by these sequences, the sequence F of operators and the constant sequences of ordinary closed terms under application. Two sequences give the same element if their terms are β-equal at all sufficiently late coordinates. Each element is given by an ordinary finite expression on the indicated letters.

The element F is injective by coordinatewise injectivity. If an expression represents a periodic element with period d, at every sufficiently late index there is an actual d-step return. Thus comparing any two of these indices gives a named fixed answer. The name is fixed by the **open** expression independently of the indices, so the expression equals that name in the algebra. Conversely the n names are fixed and distinct. This proves exact count n for both the fixed and periodic parts. It holds after **any** infinite thinning. In contrast to [Uniform tuples §4](uniform-tuples.md#4-all-finite-counts-with-a-varying-operator), F has infinite image in this algebra and there is no one-step prescription for incorrect guesses.

In fact there is a partial computable classifier on expressions that separates all eventual fixed classes. Search for positive returns at any two distinct coordinates. When both have been found, at the first search for equality to one of the n names. The search terminates by the theorem whenever the two hits occur. On an eventually fixed input an arbitrarily early pair of hits gives the right name by comparison to a late hit. No decision on the whole equality relation of this algebra is asserted.

This still does not count arbitrary computable sequences modulo eventual β. For example the next unused tag at each coordinate gives a computable sequence of extra fixed points. The theorem proves that this sequence cannot agree with any one expression on the named generators at even two different indices.

### Two coordinates give an enumerable theory

There is a more direct consequence for [the tree of fixedness proofs](inert-extensions.md#5-the-smaller-tree-for-actual-fixedness-proofs). **The fresh-symbol tree has a computable path**, even with proper periods forbidden, for every n ≥ 2.

Fix just two different indices j,l in the n-name construction. Interpret the fresh h by Fⱼ and Fₗ respectively and the fresh names by the corresponding n terms. Equate expressions when their interpretations agree by β at **both** coordinates. Use open β in each coordinate for expressions with free variables, distinguishing the rigid new symbols. This is a computably enumerable λ-theory by dovetailing both positive searches. It restricts to pure β in the old language. Substitution, application and abstraction preserve the equations by interpretation. The names are distinct fixed points and h cancels on closed inputs coordinate by coordinate. For any closed expression with a period in the theory, the two interpretations have positive periods. The proof in §§1–4 makes them the same numbered name at the two coordinates. Hence there are exactly n closed periodic classes and they are fixed. At each branching proof in the tree search for that name in this theory. Every previously chosen equation is valid there, so induction on the proof, including cancellation and the period rule, guarantees success and prevents rejection.

Equivalently this counts the points for componentwise application in the subalgebra of the square of the ordinary closed term algebra generated by its diagonal, the pair of operators and the n pairs of names. It does not count the whole square. Each generated pair is the pair of specializations of one expression. An extra fixed point at j paired with any fixed point at l would contradict §4 if it belonged to the subalgebra. In particular the projections from the subalgebra onto the two ordinary algebras need not lift their fixed points. No single interpretation here gives the count in β. This also leaves the tree using **literal** Ω expressions separate. Replacing occurrences of such expressions by constants is not a λ-interpretation.

### Two obstacles to transferring the count

Represent pairs by ordinary Church pairs with the two projections. First, no closed map on pairs can retract the whole square onto this subalgebra. More strongly, every closed map fixing the entire subalgebra fixes the whole square of pairs. Test each output component separately, writing it as P(x,y). Since P(Ω,Ω) = Ω, lift the reduction to literal Ω at the two marked inputs. Both are inert, and no proper subterm of Ω can contain a whole mark. Thus P(x,y) openly reduces to x, y or Ω. The test at I,I excludes the constant. The pair Fⱼ,Fₗ forces the corresponding projection for each component. For the result about whole pairs, also lift the reduction of the output at Ω,Ω to the literal pair ⟨Ω,Ω⟩. The binder and variable head survive the lift, giving a pair openly. No pair η-law is needed.

Even a **uniform choice of a representing expression on just the named fixed pairs** is impossible. For two names suppose a single λ-expression w(x,y,f,a,b) on supplying the entries x,y of a named pair gives a representative of that pair, evaluated at each of the two triples. With x = Bⱼ and y = Bₗ the theorem requires

    w(Bⱼ,Bₗ,f,a,b) = fᵏ b

openly, since the answers are the second names in both coordinates. But Bⱼ,Bₗ are zeros. Lift the reduction to this normal form through those two marked arguments. No whole mark fits in the target, so the same open exit holds independently of x,y. This precludes the A pair. The same obstruction allows extra inputs computed by any fixed closed functions of the two entries, by inlining them in w. This does not exclude a map that always lands in the subalgebra without giving such a uniform witness.

**Remaining question.** Could a single operator enforce the second test on every fixed term? For Fⱼ a constant expression returning X₂ there cannot pass the other test. The second index excludes an unmarked literal guard at the head. A fixed point supplied on just one side may use exactly that guard. The finite menu result does not remove this dependence on the implementation. It neither proves the one-or-infinite conjecture nor realizes a new count.
