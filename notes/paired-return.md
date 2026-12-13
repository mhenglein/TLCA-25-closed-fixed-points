# No paired return onto the controlled data

13 December 2026 · [Issue 81](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/81) · base `d726166ec9ef48ca8252fef555a16a527b99747e`, including `356d64f` · [Lean proof](../formal/FrontierResearch/PairedReturn/)

**Result.** No closed M,N satisfy [§8 of the recursive return](two-classes.md#8-scope-and-next-test). The two requirements on M alone are inconsistent. If M takes one specified input into the required range, it can pass at most one of infinitely many required tests. The same argument excludes **every** closed retraction onto this D. It also excludes satisfying the [C016](../research/claims/C016.md) laws together for its exact labels.

The proof uses the implementation of the first classifier and its list. The second classifier can be any closed term. The general existence question in C016 and [Q001](../research/questions/Q001.md) remain open.

## 1. Three inputs suffice

Use [pure untyped β](../research/problem.md). Equality below means β-conversion. Every argument ranges over all closed terms unless explicitly opened under a binder. All templates use capture-avoiding substitution. Write ⟨x,y⟩ for λs.s x y, eᵢ for λx.x(x(…x)) with i+1 occurrences, and I for e₀. Use the [exact terms of §§1–5](two-classes.md#2-returning-a-pair-of-states). In particular

    L x       = λz.z x
    T(a,b)    = W W a b                  W = λu a b z.z (u u b a)
    A₀(X)     = ⟨⟨X,I⟩,e₂⟩
    H X       = ⟨J₀ A₀(X), J₁ A(H,X)⟩   A(h,X) = ⟨⟨h,X⟩,e₂⟩
    k(u,v)    = ⟨J₀ ⟨u,v⟩, J₁ ⟨u,v⟩⟩
    m(u,v)    = ⟨k(u,v),k(v,u)⟩
    Y(a,b)    = T(d ⟨a,b⟩, d ⟨b,a⟩)
    Z(u,v)    = Y(k(u,v),k(v,u))         D = {Z(u,v) | u,v closed}.

Z names the controlled encoding, equal to the earlier raw encoding at κ(u,v). Here H is the literal self-application S S of [the selective return](two-classes.md#5-a-selective-return) and d is Dₕ Dₕ at h = H. For t† = ⟨π₂ t,π₁ t⟩, let

    q(t) = ⟨H T(d t,d t†), H T(d t†,d t)⟩.

Two head steps take d t to d(q(t)). The first component of q(t) contains the literal call d t. We use t†† = t only on pairs. In the Lean terms the second slot of Y starts with d applied to the projected reversal. [Range.showEq](../formal/FrontierResearch/TwoClasses/Range.lean) gives the displayed form.

The proposed laws require

1. For every X, some u,v satisfy M X = H Z(u,v) and N X = H Z(v,u) together.
2. For every u,v, M Z(u,v) = H Z(u,v).

Put B = T(I,I), Pᵢ = Z(e₀,eᵢ). B lies outside D. Its first slot I is an abstraction, whereas no d applied to a pair can reach an abstraction. Use [slot recovery](../formal/FrontierResearch/Slots.lean) and confluence.

**Test.** Choose any one witness M B = H Z(u,v). For i > 1 the equation M Pᵢ = H Pᵢ forces u = e₀ and v = eᵢ. Thus P₂ and P₃ force different normal forms for **the same v**. We choose the witness once, without a computable inverse or a uniqueness assumption. No property of N is needed. In particular M may be noninjective.

The analogous tests work for R B = Z(u,v) with R Pᵢ = Pᵢ and for the first slot alone. The proof follows in §§2–4.

## 2. Following a hidden input

We use the four [slot shapes](../formal/FrontierResearch/Slots.lean) of a reduct of T. They record the two current arguments in their original order, allowing a raw application, two pending binders, one pending binder, or a wrapper λz.z t around the shape with exchanged positions. The positions are strict subterms up to shifts under binders.

Call two terms **matched** if they are built from identical variables by corresponding applications and abstractions, with this additional rule. A whole shape may match another whole shape if at least one of them has I in both positions. The two shapes can be at different stages. The other positions may even be open. Write X ≈ Y if X and Y have matched reducts. We use symmetry and stability under separate β-conversions. We do **not** assume transitivity.

* [Replay](../formal/FrontierResearch/PairedReturn/Marks.lean). Matched substitutions preserve matching. At a whole mark, reducing inside either shape preserves the rule since I is rigid. An external application can consume a marked operator only when that operator is a wrapper. Expose a wrapper on the other side by finishing pending binders and unrolling if needed. Consuming both wrappers applies the respective arguments to the two remaining shapes. Their exchanged positions still satisfy the rule. At all other root contractions use matched substitution, including duplication and erasure. Induction on parallel steps and then on sequences gives replay in either direction. Joining by confluence and replaying the extension proves stability of ≈ under β on either side.
* [Reading](../formal/FrontierResearch/PairedReturn/Read.lean). No shape is normal. A normal term can only match itself, so eᵢ ≈ X implies X = eᵢ. A Church pair cannot be a whole mark. The variable under its binder heads two arguments. A wrapper has one. Thus matched pair reducts give matched component reducts. For two slot shapes, either their corresponding positions match or one side has both positions I. To see this, strip a whole mark using literal uniqueness of the positions. Otherwise the application spines distinguish the raw and pending cases. Their proper operator prefixes cannot be shapes. In the one-binder case the inner shape has a bare variable as one position on each side, excluding a whole mark there. Recurse and undo the shift. For a wrapper recurse with positions exchanged. This is `Read.aligned`.
* Consequently F T(a,b) ≈ F B for every closed F,a,b. Start with one mark on the argument. In particular we can compare the responses at Pᵢ and B even when the two β-proofs use different reductions.

## 3. What the explicit classifier reveals

Take J₀ to be [Stages.classifier](../formal/FrontierResearch/Stages.lean) as in [§4](two-classes.md#4-two-classifiers-with-different-jobs). Its list consists of the two entries at each index, including their β-classes. Assume every entry is either a diagonal pair or ⟨eᵢ,eⱼ⟩ with i,j ≤ n for a common n. This condition concerns the **whole infinite list**. It bounds only the indices of the non-diagonal witnesses. In the A045 list the only non-diagonal entries are the selected transposition, so n = 1. The argument also works for n = 0 with only diagonal entries.

For the published enumeration the two entries are at positive k and 2k. [Statman and Barendregt, Lemma 2.1 and Definition 2.3](https://www.cs.ru.nl/~henk/1999StatmanBar.pdf#page=6) supply the construction. Use only the two blocks of A045 §4, repeating a diagonal enumeration on spare chains. The [source digest](../sources/README.md#recursive-return) matches the author's PDF. To see the precise link to Lean, take the four fields of `Stages.Data` in order.

* Use the closed enumerator of A045 §4 in `e`, Church successor in `s`, the doubling term λx y z.x y (x y z) in `d`, and Church one in `t`. This doubling term is distinct from the return function denoted d above.
* At zero-based index r the starting numeral is r+1 by induction. The two payloads are the enumerator at r+1 and at 2(r+1) up to β. Both positive indices belong to their common odd-part chain. Each payload therefore converts to a diagonal pair or to a witness pair with indices 0 and 1 in some order. Conversion to a listed payload preserves this disjunction. This proves `Obstruction.Bounded s 1` for this choice of parameters.
* The terms `auxA`, `auxB`, `fixG`, `fixF` and `classifier` in [Stages](../formal/FrontierResearch/Stages.lean) use the two recursions and final abstraction of Definition 2.3 with these parameters. This fixes the syntax needed by the head argument.

The choice of enumerator and this application to it are ordinary mathematics. The Lean impossibility proof assumes the list condition explicitly and never needs coverage of the blocks.

Say X avoids the list if X ≈ E fails for every listed E. Two instances suffice.

* A₀(X) avoids the list. Against a diagonal ⟨z,z⟩, the second position forces z = e₂. The first would then make a Church pair equal to e₂, impossible. Against a pair of witnesses the first position already fails.
* The normal pair ⟨e₀,eᵢ⟩ avoids the list for i > n. On the diagonal the two normal forms would coincide. Off the diagonal the last index is too small.

**Classifier lemma.** If X avoids the list, any specified matched reducts of J₀ X and J₀ Y yield matched reducts of X and Y. The left reduct has strictly fewer nodes than the given left endpoint.

Here is the adaptation of [C020](../research/claims/C020.md). [Trace.lean](../formal/FrontierResearch/PairedReturn/Trace.lean) reuses the head calculations and the bookkeeping of the selected argument. The induction is simultaneous for stages and tails, on the number of nodes in the left endpoint. Keep the occurrence of X on the left, initially in the stage. Each completed block moves the current payload into a new tail item. On the right every possible payload is Y or a list entry.

1. A stage never reaches an abstraction, so its endpoint cannot be a whole mark. Split the last application. If X is in the tail, descend there. Otherwise compare the two operators. A pending operator is an abstraction whose opened body is a stage reduct. A wrapper would instead expose a variable head, impossible by the stage cases. Thus pending operators can match only each other. Open both, rename the pending variable as in C020, and recurse on the smaller left body with X in the first tail item.
2. Visible operators end in an argument of the form a M with a a variable. A whole mark would need I as the last argument on at least one side, impossible on both. Splitting these applications and undoing the shift gives matched payload reducts. Avoidance excludes every listed alternative to Y.
3. A nonempty selected tail has a stage as operator. Neither the application nor that operator can reach an abstraction. A variable cannot match it. An early stop on the right at the final generator has an operator that can reach an abstraction. Replay would force the left operator to do so as well. Thus compare two nonempty tails, descending into the item or the rest according to the selected occurrence.
4. Before the outer classifier contraction, a pending application retains its last argument. After that contraction it is an abstraction with a stage body. No classifier endpoint can be a whole mark, by confluence with this latter form. Thus the two sides are both pending or both exposed. This finishes the comparison.

The same reasoning gives a smaller comparison of X,Y from matched reducts of H X,H Y. Before exposing the pair, retain the last argument. After exposure, project the first component, use the classifier lemma at A₀(X), then project twice. No comparison inside J₁ is needed. In particular H X ≈ H Y implies X ≈ Y. Ordinary injectivity of H for β-equality follows separately from C020 on a common reduct.

## 4. Descent through the return

**Row lemma.** If d m(u,v) ≈ d m(x,y), then m(u,v) ≈ m(x,y).

Take the specified matched endpoints. A call d on a pair cannot reach an abstraction, so neither endpoint is a whole mark. Split the last application. By [Return.last](../formal/FrontierResearch/TwoClasses/Return.lean), the last argument on either side is a reduct of the original row, or of q(t) where the original call reduces to d t. This also covers a stop between the two head contractions. Proceed by induction on the size of the left endpoint.

* Two original rows give the conclusion immediately.
* A returned state cannot match an original row even after reduction. Suppose q(t) ≈ m(u,v). Its two components have the form H X and H Y. Comparing H X with k(u,v), expose both pairs, apply the classifier lemma to A₀(X), then project. This gives ⟨X,I⟩ ≈ u and v = e₂. The reversed comparison gives u = e₂. A Church pair cannot match this normal witness. Symmetry excludes the other mixed case.
* For two returned states, project their first components and apply the smaller comparison for H. This gives matched reducts of T(d t,d t†) and its counterpart. Neither first slot can reduce to I since it is reachable from the original call, which never reaches an abstraction. Hence the whole-mark alternative in §2 is impossible. Read the first slots to obtain matched reducts of the two **original** calls with a smaller left endpoint. This is the induction step. It does not charge the size of a new join obtained by confluence.

[Descent.lean](../formal/FrontierResearch/PairedReturn/Descent.lean) also applies the same first-slot argument to Z(u,v) ≈ Z(x,y) to get the hypothesis of the row lemma. Now Pᵢ ≈ Z(u,v) for i > n gives matched rows. Project the first key, then its first label. Apply the classifier lemma at ⟨e₀,eᵢ⟩. This forces u = e₀ and v = eᵢ.

For M, use M Pᵢ ≈ M B from §2. Substituting the two equations in the test gives H Pᵢ ≈ H Z(u,v). Read through H and apply the preceding paragraph. For R the H step is unnecessary. Taking i = n+1 and i = n+2 proves both contradictions. See [atMostOne, noFirst, noPaired and noRetraction](../formal/FrontierResearch/PairedReturn/Obstruction.lean).

## 5. Reversal, C016 and the count

Let R X = Y(M X,N X). For any X satisfying the first paired law with witness u,v, the return equation [§2, equation (2)](two-classes.md#2-returning-a-pair-of-states) gives

    R X = Z(u,v)      M X = H(R X)      N X = H(L(R X)).

This implication works at **every** closed X, including unsolvable inputs. It does not require R to commute with L. At Z(a,b), the prescribed first value and injectivity of H imply Z(u,v) = Z(a,b). Applying L forces N Z(a,b) = H Z(b,a). Thus R fixes the datum. [Laws.lean](../formal/FrontierResearch/PairedReturn/Laws.lean) proves these pointwise implications separately, without assuming a global solution.

Use the specific C016 label c(u,v) = d m(u,v). [Labels.code](../formal/FrontierResearch/PairedReturn/Labels.lean) implements it as a single closed term on Church pairs. Its encoding T(c(u,v),c(v,u)) is Z(u,v), so the range on arbitrary closed inputs is exactly D. If U B = c(u,v) and U Pᵢ = c(e₀,eᵢ), the two calls on the right have matched reducts. Apply the row lemma directly. Again v = eᵢ. Thus the first slot alone is impossible with both requirements, even before asking for V. This uses the **controlled** labels. The raw labels d t(p) of [§6](two-classes.md#6-one-combinator-on-raw-pairs) have a larger range.

For the restricted count [exactlyTwo](../formal/FrontierResearch/PairedReturn/Labels.lean) requires three premises. The list condition gives ordinary exclusion of the tags (`Off`) by §3. For the intended enumerations J₀ realizes the exact pair relation E of C016 at n = 1 (`Realizes`), and J₁ preserves E (`Respects`). Then c also realizes E. Indeed equality of the first slots gives equality of the Y-values by the [return kernel](../formal/FrontierResearch/TwoClasses/Range.lean), and the [data kernel](../formal/FrontierResearch/TwoClasses/Data.lean) is E. The converse follows by projecting equal Y-values. Hence D has exactly **two** L-fixed classes, represented by Z(e₀,e₀) and Z(e₀,e₁). The impossibility argument is independent of both kernel premises. Their realizations are the ordinary arguments in [A045](../research/approaches/A045.md).

For any retraction R onto D a fixed point of F X = L(R X) would belong to D by invariance under L. There it would be precisely an L-fixed point. This conditional count cannot yield an example because no such R exists. More generally for any R, every closed fixed X of L after R reduces to λz.z t for some t. Join X with λz.z (R X) and use preservation of the variable head. This excludes every unsolvable, including ones with leading binders. `Laws.notOmega` checks Ω directly as a negative control. No restrictions are placed on subterms of t.

## 6. Controls

[Controls.lean](../formal/FrontierResearch/PairedReturn/Controls.lean) checks two opposite failures.

**Both coordinates changed.** Put

    Q X = Y(H X,H(L X))        M₀ X = H(Q X)        N₀ X = H(L(Q X)).

Q fixes every Y-value by equation (2). M₀ identifies B and Q B, which are distinct by slot recovery. At B both M₀ and N₀ differ from their respective original maps H and G. For M₀ use injectivity of H. For N₀ the first components would give equality of the J₀ labels of A₀(L(Q B)) and A₀(L B). Recover the tags and apply both L-values to I to get Q B = B.

For all closed X, Y(M₀ X,N₀ X) = Q X. Both reversal identities hold, and both prescribed data equations hold. Yet M₀ B is outside H(D) by the test. Likewise U₀ X = d ⟨H X,H(L X)⟩ satisfies U₀ Z(u,v) = c(u,v) on every datum but U₀ B is no c-value. Thus the data equation alone is possible here.

For **all** closed X, the changed return and the original selective return give the same fixed-point test

    L(Q X) = X    iff    X = Y(a,a) for some closed a.

For the original use [gateFixed](../formal/FrontierResearch/TwoClasses/Gate.lean) with the links of A045 §4. For Q use `runFixed`. Both returns fix all Y-values, and any solution is in their L-invariant range. Symmetry there means equality of the two initial coordinates. By [outsideIff](../formal/FrontierResearch/TwoClasses/Range.lean) the family

    A ↦ Y(λu v.A, λu v.A)

preserves and reflects β-equality of **all** closed A. By [outsideMissing](../formal/FrontierResearch/TwoClasses/Data.lean) it misses D for the intended classifier. Both full counts are **ℵ₀**, using [countability of syntax](../research/claims/C001.md). The concrete control with every list entry ⟨I,I⟩ and J₁ constantly I proves the impossibility and infinitude together without partition premises. This list does not realize E.

**Exactly one test can succeed.** Fix i > n. Return the constant pair of values H Pᵢ and H Z(eᵢ,e₀). It satisfies the paired range condition everywhere. It passes exactly test i among the tests j > n. After reversal the function is constantly Z(eᵢ,e₀), with exactly one closed fixed class. Thus the at-most-one bound is sharp.

## 7. Verification and remaining question

The [proof commit](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/f075dbaf253e79f0de43de9d7012c73624f2b603) contains eight modules. A clean build with Lean 4.33.1, statement readback, individual axiom checks and kernel replay passed. Of 104 new theorems, 13 use no axioms, five use only `propext`, 64 use `propext` and `Quot.sound`, and 22 also use `Classical.choice`. The scoped modules are outside the base revision's shared audit. No bounded computation is used for the mathematical result.

The clean run at [ca862d1](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/ca862d127d7f61cfc4fa2510ad3843744c4a66ce) used Python 3.12.5 and `LEAN_NUM_THREADS=1 python3.12 scripts/reproduce.py --formal --output ../paired-return-check-ca862d1` with a fresh output directory. All 35 tests, diagnostic E001, 1,196 shared axiom checks and the shared kernel replay passed. E001 retains UNKNOWN beyond its bounds. The separate scoped checks below covered the eight new modules at the same Lean source hashes.

Run the scoped checks from the repository root.

```sh
set -e
cd formal
export LEAN_NUM_THREADS=1
lake build +FrontierResearch.PairedReturn.Controls
for unit in Marks Read Trace Descent Obstruction Labels Laws Controls
do
  mod="FrontierResearch.PairedReturn.$unit"
  lake env leanchecker "$mod"
  {
    printf 'import %s\n' "$mod"
    awk -v m="$mod" '/^theorem / {print "#check " m "." $2; print "#print axioms " m "." $2}' \
      "FrontierResearch/PairedReturn/$unit.lean"
  } | lake env lean --stdin
done
```

The [issue handoff](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/81) records the final revision and repository checks. This proof leaves open whether a different C realizing E can satisfy C016. The specific next question is whether an alternative label implementation can avoid the matched-reduct test while still admitting a return on its entire range.
