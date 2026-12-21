# Consumed arguments under binders

21 December 2026 · [Question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7927849761) · [Lean input and result](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7929386697) · [Ordinary argument under review](../universal-dec20.md#2722-what-an-arbitrary-program-can-change)

Use finite untyped λβ, with capture-avoiding substitution throughout. A zero
is a term with no abstraction reduct. Write K u for the literal λw.u with
w fresh, and →* for forward β-reduction. The question is whether erasing
a possibly open argument in the second input invalidates the replay in
§§272.2 and 275.2 of the draft at 9080c109.

## The transport statement

For any closed zeros T,U, arbitrary closed Y,G and any reduction

    G T (K U) T →* W

there is a reduction G (K Y) T (K U) →* V. The terms W,V agree except
for disjoint pairs of subterms from this list, including under binders.

| In W | In V |
| --- | --- |
| T′ with T →* T′ | K Y or K U |
| λw.U′ with U →* U′ | T |
| U′ with U →* U′ | T d for some d in scope |

No particular choice of the pairs is promised. In particular this gives
no converse realization result. It allows arbitrary copies or erasures
and does not require the operand d to be closed. For instance, take G to
return λx.k x for its middle input k. Reducing the application on the
left gives λx.U, and the matching result on the right is λx.T x.

The relation of this table is closed under simultaneous substitution by
related terms. In the first two rows the displayed reduct is closed, up
to weakening. In the third row one substitutes into d on the right.
Ordinary structural induction deals with application and abstraction,
renaming the substituends when entering a binder.

Each parallel step on the left admits one parallel step, possibly
reflexive, on the right. A step internal to a table entry just updates
its left reduction certificate. An exterior contraction with the same
operator binder on both sides uses the substitution property. A reduct
of either zero cannot be the binder. This leaves only the second row in
operator position. The left contraction can develop the closed body
before discarding its argument. On the right keep the entire application
as it stands. This is the third row with that operand, even when it
contains other marks or variables bound outside the redex. Induction on
the path proves the assertion. This argument also covers an exterior
step which later substitutes into the saved operand.

## What this licenses at the endpoint

Here is the separate ordinary check, relative to the finished forms in
[§272.1](../universal-dec20.md#2721-finished-presentations) and
[§275.2](../universal-dec20.md#2752-protecting-all-the-finite-paths).
Advance the left computation all the way to such a stage **before**
applying transport. Use the specified spellings at that stage.

* For T = A A I with A = λx y.x x y, every reduct contains A A.
  Wrappers introduced at that seed are of the form λy.N y. In a
  §272.1 stage the only such seed is in the displayed R = T I in a
  front. The restored spelling there has no wrapper, and the marked
  T has its original operand I outside it. Thus each marked R becomes
  Y or U by one more contraction. At §275.2 the extra T sites have
  operands tᵢ but are in fronts, on which that comparison imposes no
  restriction. This reasoning does not locate a mark by β-equality to T.
* An unconsumed entry requires a binder with a closed zero body
  independent of its own variable. The list binder uses its variable.
  Check the partial generators before the local letter by their
  remaining binders. Inside normal pieces no closed zero occurs.
  At the terminal halves the outer bodies are abstractions and the
  last body uses its bound variable. The two-cell state (478) has
  the same checks at the cell binders. These checks also allow
  arbitrary internal advances of its stutters and its recursive pair.
* In the protected fields the last row requires a whole ordinary
  value. Outside payloads the nonnormal list applications with their
  letter supplied use the local letter. Earlier prefixes have a
  binder reduct. Proper terminal prefixes have binder reducts too.
  Inside the tags the remaining closed zeros Ω and Ω I differ from U
  by the permanent Ω prefix and the different final argument of U.
  Neither T nor R can give U. The further candidates on a finite
  protected path are Ω applied to a numeral and the positive path
  levels. The former has the wrong operand, and the positive levels
  differ from U by [§274.2](../universal-dec20.md#2742-proving-injectivity-in-the-finite-case).
  Occurrences **inside** a layer must still be checked recursively.
  One may not replace an entire protected positive level by T d.

For the comparison in §272.3 or §275.1 keep enclosing letters free.
If a changed payload must equal a particular closed class, that
equality persists on closing these letters by I in the payload. This
does not authorize substituting into the head of the original forest.
The argument only needs that T d cannot equal an Ω-headed target,
which follows by comparing their zero operators even for open d.

## Evidence and limits

The transport statement, including simultaneous substitution, was
checked from `formal/` at b93cc680c04d4a13bb734b0ee6239fb62a97c00c with
Lean 4.33.1, `lake env lean -j1 --stdin`. The linked input has SHA-256
`92dc409c1cb679ecbf01cc3b512609728a797cef0de5a264c4a4545bf0f65b60`.
Both single and replay use propext and Quot.sound. An independent
ordinary review found the same transport rule. The endpoint inspection
above is informal. This test assumes neither cofinality nor a particular
grammar. It does not certify their proofs, the cancellation and order
arguments, or the computable-history construction. That control has
infinitely many solutions. It cannot itself settle exact finite exhaustion.
