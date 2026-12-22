# Realizers versus searches, a finite-menu strengthening

Companion to onto.md §1. Same conventions. This note uses only the clean-wait construction [W] there and, where specified, the conclusions of §1.

For a fixed F let V_G be the beta-saturated c.e. predicate on a closed input x

    there exists k>=0 with F^k x = F^(k+1) (G x).

On *any* closed F a finite menu of closed G covering the clean zeros implies that **one member alone works at all closed inputs**. Otherwise choose a failure v_j for each G_j, nonuniformly. A single clean wait searches all these predicates on its text, replying v_j on a first success for j. Such a success contradicts saturation, while no success makes the input clean. The same proof works for arbitrary c.e. beta-saturated predicates. It extends to any effective menu with a computable choice of one failure per member. No recognition of clean inputs is used.

Consequently, for the width-one F of onto.md §1, even a finite disjunction of arbitrary maps at unbounded delays on clean inputs would give a single uniform open identity with zero-valued witness. Under (735) every such menu fails. In fact there are *two fixed tests* (one anchor a and one clean T_i) such that every single map fails at one or the other. If V_G(a) then G(a) ~ a by cancellation on the quotient. A hit at T_i is excluded by (B) with H=F G. No zero hypothesis on G is needed. The two-test statement does not by itself imply the finite-menu statement. The preceding first-event argument gives the latter.

If the shift is onto as well, the predicates for all closed G certainly cover, already using constants. Thus there is no algorithm that, given an arbitrary closed G, picks one failing closed argument for it, even with no beta-invariance imposed on that algorithm. There is a computable pair of candidates containing a failure (with F, anchor and wait texts fixed), but selecting a failure is impossible. More precisely, for any effective covering menu no total algorithm on its indices can return one failing input per member. A covering enumeration alone is possible, as the constant maps show. Witnesses in the forward search can even be chosen in the image of F^m for any prescribed m: ask for excess m+1 on the quotient and absorb m into the witness. This shows why restricting the original onto hypothesis to unspecified zero witnesses does not help.

An algorithm finding a working predecessor on *input texts* always exists under onto. Dovetail all finite beta certificates with w,k. This does not yield a closed operation. For the sparse example of onto.md there is a stronger failure. No such algorithm can return a beta-invariant upper bound on k, even just on the clean promise, by (F) and the self-reference argument in §4.

## Stronger for the control. Every single clean class requires unbounded variation

Consider any partial computable procedure on texts, guaranteed on every clean input z to return a spelling w with F w ~ z. It need not give a k. For *each fixed clean class* x it must output infinitely many pairwise beta-inequivalent w as z ranges just over the spellings of x.

Indeed every such w belongs to the disjoint effective family R_(i,p) of §§3-4. Dovetail beta proofs to recover its unique pair (i,p). This numerical computation terminates on every clean input. No output pair can serve two clean classes. If it did, shift injectivity or simply transitivity would make the two classes common-time equivalent, impossible by injectivity on D0. If only finitely many output pairs occurred for a given x, hardwire that finite set. Acceptance of the computed pair in this set then decides membership in the class x on all clean inputs. That is impossible. A clean wait computes the decision on itself and responds with some other clean y on acceptance and x on rejection. Nontermination leaves it clean and contradicts totality, while both possible replies make it clean as well and contradict correctness.

This argument applies separately to the h_i=2 version and to the sparse version. Thus neither admits even a beta-invariant effective choice of a predecessor beta class, despite admitting an effective inverse on the *common-time quotient*. This also excludes an effective procedure with finitely many possible beta answers on the spellings of even one clean class, regardless of the answers elsewhere.

For h_i=2i+2 every successful effective procedure outputting a time as well must therefore have unbounded times on the spellings of *each* clean x. A uniform ceiling K on that one class would put every answer w in the finite past of F^K x by advancing to K, contrary to the preceding paragraph. In fact **any** partial computable upper bound on the least delay, valid on all clean texts, is unbounded on each individual clean class. Otherwise search for a witness up to that reported bound, returning the proved time with it. This is stronger than nonexistence of a beta-invariant numerical bound. It concerns procedures, not the least delay itself, which is finite and invariant by (F).

The decision argument also works with a procedure promised on all roots for any particular root x, including actual mixed changes: the two replies can be that root and another root, and failure to halt leaves a clean root. In this variant no cleanliness of the two success replies is needed.

## A general timing dichotomy (no width condition and no particular F)

In fact the preceding *timing* conclusion has a proof independent of the protected chains. Assume only onto. For each k put

    D_k(x) iff there is a closed w with F^k x = F^(k+1) w.

This is c.e., beta-saturated and increasing in k. The following are equivalent.

1. Some K works for all closed inputs.
2. im(F^K)=im(F^(K+1)) for some K.
3. Some partial computable numerical upper bound B for the least successful k, defined and valid on all clean inputs, is bounded over the spellings of **one** clean beta class c.

The first two are the same assertion, and a constant K gives 3. Suppose 3 holds with ceiling M on the spellings of c and D_M fails somewhere. Then D_M fails at a clean y. Otherwise a clean wait searching for D_M at its own text and replying with any counterexample on success is impossible. Now let a fresh clean wait compute B on its own text. If B<=M reply y. If B>M reply c. Divergence leaves a clean input, contrary to totality on the promise. Both replies also leave a clean input. The first violates correctness at y since D_k is increasing, and the second violates the ceiling on spellings of c. Thus D_M holds everywhere, even at nonzero inputs.

In the uniform case, every F^K x has a full computable backward history, on texts. Repeatedly search for w with F^K x = F^(K+1) w, take F^K w as the preceding point and continue from w. For the h_i=2 control in onto.md this applies to every F² x, despite the lack of a closed realizer. In the nonuniform onto case *every* effective choice of witness times, or of upper bounds valid on the clean promise, is unbounded on every individual clean class. Onto guarantees that searches for such times exist. The sparse operator of onto.md and the single operator of branching.md realize this second case.

This dichotomy concerns the effectiveness of *times*. The stronger beta-class ambiguity of the actual returned w in the examples uses the additional disjoint effective family R. It holds in both the uniform and nonuniform examples.
