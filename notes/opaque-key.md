# An escaping sequence inside the known fixed class S

16 December 2026 · [Question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7767182060) · [Control](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7767420435) · [Review](../reviews/opaque-key.md)

**Result.** The infinite sequence in [the occurrence test](masked-returns.md#6-a-single-infinite-route-of-label-occurrences) can occur in the known class S. This works for every choice of successive finished splits. It also defeats a proposal to block such sequences by extending a key on the left. A field already carrying the old key can be blocked, but a field stored under a binder need never receive that key.

References to numbered sections are to [the earlier construction](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/17d16f16c92004b8d452559516f180c16d493237/notes/overnight-coupled-r2.md#94-forcing-the-entire-program-and-a-copy-of-the-fixed-point). We use ordinary β, including under binders. There is no normalization restriction. We assume the literal operator syntax and the earlier open choice rule (§36). Section 3 also uses the slot classification of §16, S ≠ P and the finite height and split rules of §94. No new upper bound on the full fixed set follows.

## 1. A list that hides the same two labels at every position

For the unkeyed construction write B[x] for the literal pair ⟨L₀(x),L₁(x)⟩ and B for λx.B[x]. Keep the wrapper a x and the actual initial gates. The operator F reduces to the pair on application to a free argument. Use ordinary Church triples N(x,y,z) = λk.k x y z, all constructors inlined. Define

    C = B[P],                  D = B[S],
    push(w) = N(C,D,w),        G = λg b.N(b P,b S,g g b),
    J = G G B,                 W = push(J).

Keep P and S as literal closed terms. Then J →* push(J), by taking two head contractions and the two B applications. In particular W →* push(W).

    A_f = λr w.f (r r push(w)),       R = λr w.B[r r push(w)],
    Y f = A_f A_f W,                  Vⱼ = R R pushʲ(W).

Here push⁰ is identity. The closed constants inside G and push are held fixed when f is free. Thus Y f = f(Y f) openly. In fact Y f reduces to f (A_f A_f push(W)) and Y f itself reduces to A_f A_f push(W) by reduction of the register alone. The syntax of F can occur inside the constants in a supplied proof of this open equation. The term Y does not need to occur in the finite syntax of F.

On installation, reduce F on the argument inside A_F, under the two binders, obtaining R. The open choice rule of §36 therefore gives

    V₀ = V₁ = … = S,                Vⱼ →* B[Vⱼ₊₁].

In Vⱼ mark the first field of the C at position j of its register, starting at zero. One can instead mark both fields there. Marks travel by the OR rule of [the earlier test](masked-returns.md#2-a-certificate-permitting-independent-fillings). No other C is initially marked. The displayed split carries the same mark into each child one position deeper. The class of the input is unchanged.

## 2. Why no earlier entry can cover this one

**Claim.** For i < j in **any** common reduct of Vᵢ and Vⱼ, the earlier masks cannot cover even one of the indicated later field roots. Those roots always have surviving copies. Marking both fields at the earlier position does not help.

The old wrapper a U in a field reducing from Lᵢ(U) stays intact with internal reduction in U. The local a stays free in the body, and U is closed. No outside operation can inspect U as the operator of a contraction. There is one surviving wrapper, even if we stop partway through a generator block. Use the weak head stops of §§3 and 30. Before the front is consumed it is still an operand. On consumption its single occurrence goes to the front of the child stage, including while the final tail binder is pending. The old tail is passed once as the final operand, possibly under further applications with binderless stage operators. These statements follow directly from the two generator bodies, where the wrapper and tail variables each occur once. In the suffix at a stop the still pending arguments reduce internally. For the moved wrapper repeat in the strict child containing it. This proves the assertion by induction on the size of the endpoint, with the initial identity gates also using their arguments once. One can equivalently track a fresh inert placeholder inside the wrapper. No surviving copy can reach the code or a new print.

Now argue by induction on the size of a proposed common endpoint, allowing arbitrary internal reductions under unapplied abstractions.

* At an application endpoint the register is still the last operand, up to reduction. Indeed the first two head contractions of R R v expose a literal pair. If the last application contracts there is no subsequent contraction at the pair root. All register marks before this are in its operand. In the first j+1 cells on the later arm, each triple binder and its rigid body survive. At position i the earlier bit is in the first entry, while the later bit is strictly inside the tail. Further reductions preserve the outer C binder and its field binders. Thus they cannot overlap.
* At a pair endpoint factor the two head steps first on both sides. They give B[Vᵢ₊₁] and B[Vⱼ₊₁], with precisely the indicated register marks inside each new call. This factorization keeps the marks by substitution. In particular reductions taken under the pending register binder can be replayed after supplying its operand. An overlap in one field requires overlapping old wrappers. They must be the **same** wrapper. Neither payload can contain another occurrence of that field's free a. Restrict to the payload and obtain a strictly smaller common endpoint for the indices i+1 and j+1, contrary to induction.

The same size induction with one arm gives survival of a marked occurrence at every endpoint. The argument applies also to a single copy in a partly reduced call. Once the register has been substituted, the two recursive operands are protected separately. Before substitution the marked argument is used. Its occurrences under push remain in data behind permanently bound variable heads.

Consequently from V₀ one can choose **any** successive finished splits as in the occurrence test. A marked child at depth j is a reduct of Vⱼ with a subset of its designated marks, by the head factorization and wrapper property at each level. A finite union from earlier levels cannot cover a surviving root since none of its members can even overlap it. Alternatively, if all the roots in a particular old payload were individually erasable, marked confluence would erase them together, contradicting survival. Thus the infinite path condition holds. All unmarked states carrying that occurrence along the path represent S.

Nevertheless replacing the **entire register** by any fresh parameter gives a one-template certificate. On splitting R R w each old slot is exactly R R push(w), with all the other contents of the initial label code independent of w. Use the literal initial stages, before further prints. Thus every alteration in that register has all the finite trees. In particular this example passes a test that permits general parameter changes even though the inherited label occurrences themselves never return.

## 3. One more spelling covers the entire sequence

The [stronger conjecture](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7767554859) allowing arbitrary finitely many earlier hosts is false. Even the two entries generated by sharing B between P and S in the tail of §1 do not save it. Here is a single host with a mark on precisely the same label, sufficient for **all** Vₙ.

Use the lists of §3 of the source in each field, suppressing the side. Write H₀(y,t) for the level-zero stage with front payload y and tail t, B₁(z) for a level-one stage with its terminal tail and G₀ for the level-zero terminal. Put

    Eᵢ(y,z) = λa.H₀(y,B₁(z) G₀)        using list i,
    J₂ = λq w.⟨E₀(R R push(w), q q push²(w)),
                 E₁(R R push(w), q q push²(w))⟩,
    Q(w) = J₂ J₂ w.

Use literal insertion with fresh binders. Mark just the original label in W at Q(W), or both such labels. The two head steps give an exit in the front of each field and another call in its child. For every integer i ≥ 0, Q(pushⁱ(W)) is β-equal to Q(W) by §1. Every exit there is Vᵢ₊₁ and hence equals S.

Recall the two distinct ways to expand an initial field Lᵢ(z). Advancing the front once gives Eᵢ(p,z), whereas expanding only the terminal gives Eᵢ(z,q). Here p and q are the respective prints, both β-equal to S, with local names free. In particular comparison in the first orientation shows Q(W) is fixed.

**Why Q(W) = S.** Use the free-step and split requirements of §94 for the actual program. The first head step has another operand and the second has at least two leading binders on its operator, since the pair is literal. Both are free. If Q(W) were a third class, its relative heights along the chosen periodic route would give, with p⁺ the next phase,

    h(Q(W),p) = 1 + h(Q(push²(W)),p⁺) ≥ 1 + h(Q(W),p⁺).

The split selects the child, with the exit's conversion to S as auxiliary proof. The inequality uses the **forward** path W →* push²(W). Sum over all phases for a contradiction. If Q(W) were P instead, use the actual minimum display depths. These exist by confluence and transfer from P. An auxiliary slot or later print cannot supply a display ending at P. Its class is S, all the successive payloads would remain S by §16, and P ≠ S. The two free steps and the preserved old child therefore give the same contradiction with the minima. This proves the claim. Equivalently the finite inconsistent height requirements give the printer's collapse instruction.

**Matching the register.** Start with Vₙ against Q(W). At each of the first n layers, advance the target front in both fields. Its new print can join the exit using S. Continue through the old payload in the child against the recursive call on the other side. After k such layers the comparison is

    Vₙ₊ₖ       against       Q(push²ᵏ(W)).

At k = n expose one more layer, now expanding **only the terminal** in each target field. Join the new printed child to Q(push²ⁿ⁺²(W)) using S. At the front the two payloads are literally V₂ₙ₊₁ with their original marks at exactly the same register position. This includes n = 0. Every target bit is covered. The proof uses finitely many ordinary reductions for each n, joining off-route payloads independently with the local names free.

This gives coverage of a family of targets by a single additional source. It does not make the marked Q(W) self-certifying. In particular, reducing its register from W to push²(W) keeps the old mark at position zero, whereas recursively calling Q on push²(W) carries the register mark to position two. The all-n comparisons to Vₙ do not settle that further return. The one-parameter certificate of §2 suffices for the example. The difference matters when seeking a certificate restricted to hideable sites.

## 4. Putting a fresh name in front of the input

Here is the test that led to the register. Use the keyed syntax of §51, writing e for a current word and d for the next fresh variable. Compare e d there with d e here. For the latter use right-nested words, starting from a variable c, and at each descent bind a fresh d. In the pair

    λd s.s e (L₀,d e(x (d e))) (L₁,d e(x (d e)))

the subscript of each label is the entire new word (d e). It appears in the normal successor code, including the last argument of λx p y q.y n I Kᵢ (d e). As in §51, the print receives the same parameter. All statements here concern these transitions. We do not assume a classification of solutions for a new keyed program.

**Rigid test.** Substituting a word for a single free variable c creates no redex, and every step on the instance lifts to the variable spelling. In the case d e, the old variable c is the last leaf of the word, as opposed to its head. Each surviving occurrence of c in a reduct of a closed Z applied to d e is inside an intact copy of the whole block d e. The same holds through any number of further extensions. Thus the height comparison for displays in §51 is preserved under this change of word order. With deeper binders fresh, collapse the originally supplied word in the display syntax to recover a display at the variable. Conversely substitute the word in that display. This uses the same templates and protected calls with the word argument uniformly changed. It is not an equality contracting a neutral word.

A literal label at the old rigid word e cannot persist in that new input. Even after supplying operands and taking reductions, its generator can be completed with the old word e present in a normal successor argument, without d immediately enclosing it. For this use the forwarded generator at a head block boundary, as in §§4 and 51. The receiver may have changed, but the successor still has the same bound variable head and ignores the last argument during decoding. A bare label can simply be exposed under its binder. Thus if a term represents Z (d e) and contains such a marked old label, join to a reduct of Z (d e). A surviving mark would permit completing that old generator inside the reduct, yielding an occurrence of c outside the required block, impossible. A reduction erasing the mark exists. This reasoning requires the entire old e to be fixed under subsequent substitutions.

It also explains a limitation of reading the key at a gate. In a reduction exposing a specified outer binder with c free, changing c to the neutral word merely copies inert blocks. None of the interior numbers of the blocks can reach that binder's history. Any other exposure of the same outer binder gives the same word there by labelled confluence, since the binder now persists. Increasing the number of neutral letters alone does not increase that reading. This does not address different internal redexes which need not survive to a join.

**Suspension.** In contrast a parameter t under a movable λt is not the old e. For either order of extension, take a closed operator C whose body at t is the literal protected pair with the two fields on the recursive input P at the next key. Keep the local binder d of that pair. Concretely for left extension take

    C = λt d s.s t (L₀,d t(P (d t))) (L₁,d t(P (d t))).

Choose D similarly at S, or any closed second entry. Use these C,D in push, G and W. A designated field of C still has a permanent binder inside an entry that is never applied. It has no free occurrence of the key of the enclosing host. In particular the rigid test gives no erasure. Whenever the open choice rule is included for this syntax, section 1 again gives S, now considered on an external argument. It suffices for the following calculation that the operator reduces openly on x to the indicated abstraction on e.

For detail let R be obtained by reducing F inside A_F as before. Its two argument body is now an abstraction on e, with the displayed fields and recursive operands

    r r push(w) (d e)

in the left-extension version. Consider Vⱼ e on an unmarked argument e. The comparison of marks in §2 goes through. If the last application to e is pending on both arms, compare its operators. They are either both applications still ending in their registers, or both abstractions with the pair exposed under the binder on e. If that last application has fired on both arms, compare the exposed pairs. Different choices of firing cannot give the same outer shape. Under a pending binder keep the variable free. At a common pair the old payloads contain no free occurrence of the fresh field binder a. The larger context may contain local names including d. Restricting to an overlapping old wrapper again decreases the endpoint size and increments both indices. Substitution of the next word only affects the argument after the register, never the stored field. The same proof applies to e d. In particular the unbounded increase in the number of local names is compatible with the escaping path.

## 5. Outcome and next test

The earlier necessary path is realized in S by storing the label as data. The two-slot comparison also refutes the proposed uniform bound on what any finite family of additional spellings could cover. These are negative tests of a strategy for the original [problem](../research/problem.md), which remains **open**. There is no third fixed class here.

For a third class the missing implication is that occurrences behaving this way can be placed inside independently replaceable parameters in a finite full-tree proof. This example has that property because the recursive call takes an arbitrary register. A decisive test for a general fixedness proof would need to allow such a parameter without absorbing a site actually needed to supply a pair or a field. In particular a proof confined to positions already below literal labels has to deal with the difference between target coverage and certifying the additional host itself.
