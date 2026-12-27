# X1 to C0 • v2 controller audit • S26-2040 • 26 December 2026

**PASS by an ordinary structural argument for the output law.** I found no discrepancy between the literal v2 compiler and the two scheduled outputs. One independent review attempt. The first verdict was saved before the executable probes. No external verdicts were used.

## Exact statement

Use candidate-v2.md lines 7-43 and the Python block at 58-312, with the displayed schedule based on **shape**. Write code(v) = λa b.Q(v) as at line 23. For every natural i, including zero and every gap, the actual U₀ and W₀ of controls() applied to the literal Scott numeral for i have finite forward β reductions to the following closed normal syntax.

* On rejection both reduce to code(I).
* On approval of c,x,p,q,T and the two written paths, the respective answers are code([c,F_c^(i+1)(x)]) and code([c,b(c)]), with precisely the K, P, F and default of install(). The syntax need not normalize after decoding.

Equivalently the two Raw programs at the corresponding tᵢ can print the literal unquoted answers via the delivery argument of heights §3. Also the two key controls give the specified sextuple or identity and identity, respectively. All claims concern existence of finite paths in full pure β, with literal syntax read modulo bound names. No claim about every strategy terminating. This test never identifies operationally indistinguishable terms or assumes a classifier for fixed classes.

## 1. Reading the actual programs

In lines 62-104 seq builds left spines, square brackets introduce the listed binders in order, and db uses the nearest name. The reverse fold wraps the rest of the text in (λname.rest) value. Thus each definition sees earlier values, and the extra frame constant is outermost. An exclamation mark uses fix (λname.value). The displayed fix applied to f contracts to a self-application D D with D = λx.f (x x), and D D contracts to f (D D). Use that residual as the recursive closure. In particular no equality of a program and its own quotation is required. The actual closed H and K have zero external slots, verified also by structural traversal.

Read each Scott datum through its constructor equations. T and F select first and second. P and l,r give pairs and projections. Z,nil take the first branch, S supplies the predecessor, cons supplies head and tail. V,L,A select variable, abstraction and application in that order. By induction on the inspected argument, plus and mul recurse on their first natural, sub truncates by iterating pred on the second, le tests zero difference, eq tests both directions, and loop applies its function n times. nth visits a finite list from its head. All intended lookups are in bounds. Recursion below a constructor can be finished under lambdas. Choose a reduction that selects a branch before evaluating unused expressions. These facts give finite forward computations, even with inactive recursive branches in the source.

## 2. Words, grammar and addresses

* inc stores least significant bit first. It changes a leading F to T, or T to F and carries. Carrying off the end supplies a new F, so a word of all ones becomes the next longer all-zero word. Starting at nil and reversing by bits yields exactly shortlex including the empty word.
* un consumes ones to the first zero. Its nested continuation increments the result and leaves the suffix argument in place. On exhaustion it selects bad. tree needs two bits, then 00 reads a unary index, 01 one subtree, and 10 or 11 two subtrees in order. Only the latter two store their second bit as an application mark. Each node is a pair of its mark and a constructor whose children are themselves marked nodes. The continuation receives precisely the unconsumed suffix. Induction on remaining length works because each recursive tree call follows consumption of at least two bits. many consumes exactly the supplied count and preserves order, also for zero. unpack successively reads p,q,c,x,p sources,q sources,T and requires done. No scope or validity check occurs there.
* plain rejects a mark and tests i < d at a variable, increasing depth under L. strip recursively drops the flags. The key controller kmain uses exactly six whole trees, all plain at depth zero with no suffix. erase then gives plain syntax. same compares constructors, indices and both application children recursively. triple starts at zero-based positions 0,2,4. pack adds one binder and a spine headed by its variable with all six **closed** children in order, so no raising is necessary. Bad shape, open or marked trees, or no matched pair give id. The other program is λi.out id after the let prefix.
* In lines 234-244 three squares give (4n+1)^8. divtwo consumes two successors per output successor with bases 0 and 1. The predecessor of that odd power is even. For each complete shape with p ≤ 8 the price is therefore exactly R(n)(2p+q), even before scope and path checks. All other shapes cost zero. A complete parse has positive n. Empty input fails.
* At step m of seek, w stores shortlex word m reversed, lo is the previous assigned index plus one (initially 0), fuel is i−m and lo ≥ m. The let-bound j is max(lo,price). Equality dispatches that very word or rejects malformed input. If i < j the lookup is in a gap. If j < i then m < i, so fuel is positive, and the recursive call establishes all invariants with lo = j+1. Thus the last possible lookup m=i tests equality **before** checking fuel. This proves correctness and termination for every i with at most i+1 word visits. There is no practical bound on unary arithmetic.

## 3. Paths and the price comparison

For encoded syntax, lift t d increments free indices ≥ d, passing d+1 below a binder. In put x d y the variable case replaces d by y, leaves indices below d unchanged and decrements larger ones. Under a binder it increments d and raises y by lift y Z. Application distributes both operations. These are precisely the capture-avoiding clauses for removing one binder. For example reducing (λx.λb.x) a inside λa gives λa.λb.a, with inner index 1.

valid checks closure and, on a marked application, tests abs on the **original** operator stripped of its top flag. Its outer constructor suffices. act first computes the child results, using fire only at a mark. An abstraction remains an abstraction after any such child work. Thus fire's fallback cannot be reached at a valid mark. In λa.(((λx.x) (λy.y)) a) a simultaneous outer and inner mark fails. The inner mark alone leaves λa.((λy.y) a) that round. A genuine nested redex such as I (I I) allows both. path compares the current literal syntax to each stripped source before moving to act and ultimately compares to T. Empty paths require equality. check applies plain to c,x,T. send starts the two paths at x and the rebuilt F_c(x), in the order sent by unpack.

Inductively par on variables gives a singleton and on abstractions wraps every body result. At an application, nested flat and append range over the Cartesian product of both child lists. They always include the uncontracted application, and include the substituted result for each pair exactly when the original operator was an abstraction. These are all and only the allowed parallel rounds, including idling. Multiple derivations of the same term do not matter. The lists are finite by structural induction. meet n x y first accepts exact equality. With positive budget it tries a single round on either side and recurses on the predecessor. Each success gives a common reduct with total cost at most n. Conversely any nonempty pair of paths of that cost has a first round on some side, available in the corresponding list. Removing it gives the induction hypothesis. For zero budget equality is necessary and sufficient. Hence meet (S (plus i (bill p q))) c k F T returns true exactly for j(c,K) > i+2p+q+1. This includes the case of no join. In particular the price is a sum, with equality at the threshold rejected.

## 4. Literal reconstruction, including binding

Write ⌜t⌝ for host data(t) and use “represents t” for a Scott tree reducing to ⌜t⌝. This separates executing the syntax manipulators from executing t.

1. The outer application in controls is literally H ⌜H⌝ ⌜K⌝ side, with side π or σ. Thus h,k supplied to main represent the unreduced H,K, including dead definitions. qn n represents the two-binder syntax of num(n), with body index 1 at zero and application of index 0 to the closed smaller numeral at successor. quote t represents ⌜t⌝ itself. Its three-binder bodies are 2 applied to qn n, 1 applied to the quoted body, or 0 applied to the quoted children. These are exactly lines 152-161 by induction. Hence ctrl reconstructs the literal application H ⌜H⌝ ⌜K⌝ side, with proj = λλ.1 and dbl var = λλ.0. No call to either reconstructed control occurs here.
2. bx adds two fresh binders, shifting all free variables twice. Thus trans gives the host tr by structural induction, including variable applications to two copies of π. In shell d the intended level-name t is at index d. The application clause builds ((d π) (bx left)) (bx right), where d here denotes a variable index, and the lambda clause increments d. Both children are formed at the old d **before** bx shifts external references. The extra head is not recursively translated. This agrees with guard on tr at the actual site.
3. In raw the left child of the outer application contributes two boxing binders, λj one, and the three left descents to tr(C) a further six. Hence the marker depth is 9. Inside f₀ there are also y,z after t, giving index 11. Inside g₀ there are none after t, giving 9. The host names closed controls with names of the form _number, distinct from t,j, the anonymous box name and outerJ. Its restoration of bound names before tr prevents capture. The actual frame uses the same constructors outside these two sites, in every duplicated f₀ and g₀.
4. mark encodes the four holes at binder depth d by d through d+3. Ordinary bound indices are strictly smaller than d. There are no other free leaves. fill leaves the bound indices alone, splices the two above fragments directly at their already computed depths, inserts closed c unchanged and lifts the old child exactly d times at cutoff zero. In particular the open input 0 becomes d, and 0 0 becomes d d at that site. This gives the host V(c,x) with capture avoided. The placeholders do not remain as enclosing binders.
5. For protect applied to K there are no free leaves. In V(K,0) precisely the old hole is free, at index d under d local binders. In λouterJ r s t u the enclosing s and outerJ are indices 2 and 4. Thus protect correctly replaces index d by the **untranslated** self-application at d+2 and translates each old application with head d+4. It does not revisit the inserted self-application. Other indices are local. In particular Raw's λj is distinct from outerJ. decoder adds exactly five binders around the spine headed by 4 and supplied with two unguarded δ terms and those two protected trees. This is D.
6. In half0, tpl var gives M and the last operand is 0 0. bottom duplicates that closed half to obtain the literal P. field builds (((δ δ) c) V(c,x)) P. The terminal copy of P is independent of x. default places the field with open child 0 0 under one binder, then duplicates this abstraction, giving precisely b(c). The only open references in that field are the intended ones, by step 4, since c and P are closed. For the host open λc x template, substituting closed c,x for the named parameters gives this same syntax. No β-normalization of any reconstructed object term is used.

## 5. From validation to the two outputs

The curried parameter order is important. check receives p q c x a b t and rearranges these as p q a b (strip t) (strip c) (strip x) for send. Rejection or a gap selects the syntax id. At success the side is the actual projection. loop (S i) (f c) x constructs the (i+1)-fold iterate. The second branch constructs the default just checked. packet forms λh.h c child with closed fields. Because both outputs are closed, fold on a variable selects the correct binder from its nearest-first environment, on an application it uses a, and on an abstraction it uses b and extends the environment under a fresh lambda. Induction under those binders proves out gives code(v) literally without reducing v. This also applies to the key output. The code is normal since only variables head its applications.

For the stated delivery consequence, use heights §3 with these closed codes. At the literal tᵢ the two projections give E₀ and tr(ī). Restore the outer guard by E₀, simulate the finite controller path under tr by substituting boxed arguments and removing their boxes at uses, then use Aⱼ and D₀ to produce Gⱼ(v) under λj. Supplying E₀ restores each application after its children, stopping at literal v. This uses the given free delivery lemma, without assuming free steps for the validation joins.

## Evidence, adverse check and limits

A012 implements related checks with different tree syntax and a different invalid-mark policy. Heights §2 and padded-minimum §1 specify what producers must do. They do not prove that these exact Scott terms construct their own syntax. The argument above supplies this translation for v2 only.

The independent small evaluator in probe.py extracts the immutable block, inspects the actual compiled let spines, and uses delayed β evaluation with neutral variables for small normal forms. It never calls controls() or install(). The 39 passing check groups include shortlex indices 0-8, malformed words, absent paths, both marked examples, a join needing one round on each arm, a threshold hit, quotation, tiny front/back compared to named construction, a four-hole sample, protection, mock fields and zero indices. These are bounded diagnostics. They do not establish the universal result. The host's frame, H and K digests match lines 47-49, with respectively 4,0,0 external slots and 2057,21596,104944 nodes. Computing the two controller digests compositionally without expansion gives 4789512 nodes each and matches lines 50-51.

One earlier local seek probe at the artificial state for 00 followed by three encodings of I, p=q=0 and n=17, exceeded Python recursion limit 5500. **UNKNOWN for that execution.** The source mul recurses on its first argument. Computing mul (charge 17) Z by these clauses still traverses R(17) = 4,110,386,995,429,120 unary units. I preserved probe-limit.py and probe-limit.log and did not increase the limit. The final script skips that call, checks the same word's parsing, and tests local equality and gap handling on a p=9 word without padding. Neither local state is claimed to occur at its supplied artificial index. Mathematical termination uses induction, not that run.

No open implication remains in the specified controller comparison under the given finite syntax conventions. The first downstream implication outside this audit is that the realized outputs imply separation for this very installation. It is not established here. No charge claim or conclusion on Q001, including about divergent closed classes. No Lean test or build, no formal declarations, no assumption of a new axiom. If a separate stronger check is requested, the first falsifier would be a symbolic comparison at an actual priced word using exact compressed naturals and proving those shortcuts equivalent to the unary source. No such shortcut was used.

## Recheck and release

Base 2d6fe3160a8816a06a16f183d0a870122a509a89, formal tree 8f4d48b91f4da5365a2565f2001fdf5f5ab30ab7. Git 2.50.1, Python 3.12.5. Deterministic, no seeds. Run at $REPO.

    S=swarm
    D=$S/C0/controller
    V=$S/LB/candidate-v2.md
    git rev-parse HEAD origin/main HEAD:formal
    git status --porcelain -- formal
    shasum -a 256 "$V" notes/resolution/{heights,padded-minimum}.md
    sed -n '58,312p' "$V" | shasum -a 256
    python3.12 -B "$D/probe.py" "$V" | diff -u "$D/probe.log" -
    shasum -a 256 "$D"/{checkpoint.md,first-verdict.md,probe*.py,probe*.log,report.md}

SHA-256

    candidate-v2.md  7c1fb9bb27714d08e006796d345c8acbd4b51fa22e254ca4fd729401ad86043c
    constructor      ad1ed73b313234736c96b2500027f011c7485f5bf19717c73a5a87572a045736
    heights.md       5dd6f4bbe4ba102aae63e49152a19d4776608077fe38c7b25740e4dc4d9bf886
    padded-minimum.md cbd6388fc1398c3cf3ba5d1ee2867dc064ff227270d8e57bb450217d084f9e33
    checkpoint.md    212a6dda6085503a87b30a76171c8893391cc87ac8885abe72221ccfac5a00ef
    first-verdict.md 11085a0fd030be8201ef05b50529b3140d047d608828215aeea6bf21a044497e
    probe.py         cc2160ff8d979845449f92dbd867b55e2dc810bf9419a0b0c5dda7efa9f89337
    probe.log        81d6a034f059d2c59a4e8436e871ca6771569bea0c2b1f725e3a491098726a50
    probe-first.log  9f817e8095ab229b55faaee5ff35fa80e505e1b731cbfa3af56175282d4dd412
    probe-limit.py   628298a8beaa1ebe9ba6f062d2a0d6b4b25de2e4bf5c2a88b51a30d7fc6f455c
    probe-limit.log  88d22cc3c59883ff6676cfc4282fb24d46ee688d82c72f7d141e85b0110640d9

Release the controller review and every assigned path to C0. Retain nothing. All evidence is private under C0/controller. No edits to v2, the repository or external services.
