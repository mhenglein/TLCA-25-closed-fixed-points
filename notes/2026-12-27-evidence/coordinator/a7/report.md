# a7 · One field can print every challenge · private verdict to C0

**The proposed local inference is false.** There is one closed F, a fixed normal Q, D′, X = V_Q(I), and an explicit a ≠β X with a finite forward proof a →* F a, such that for every closed term t, including every literal encoding of that proof at any scopes,

    d_F(X,V_Q(t)) = 0 if t is literally I up to α, and 1 otherwise.

The bound of one alone defeats the proposed mechanism. The full fixed count in this control is countably infinite. This rules out using just the second certificate and separation, even supplemented by collapse of all the observed calls. It does **not** refute a theorem using exhaustiveness of a finite list or resolve Q001.

## Target and quantifiers

Base 2d6fe3160a8816a06a16f183d0a870122a509a89. #149 comment 8106267882. In pure λβ, assume a finite list of closed solutions covers S(F), with at least two β-classes. Choose D′ = λd q b v w c.q I and closed normal Q with Q I →* F. Put B_Q(t) = λx.x D′ Q t (x x), V_Q(t) = B_Q(t) B_Q(t), X = V_Q(I). Fix a second solution a inequivalent to X and a fixed finite certificate p. For those data seek a c.e. R such that

    ∀(h,t) ∈ R, t closed and d_F(X,V_Q(t)) > h,
    ∀N ∃(h,t) ∈ R, h ≥ N.

Here d_F is the least n with X →* C[V_Q(t)] and C[z] =β Fⁿ(z) at fresh z, or infinity if absent. Multiplicity and internal work in C are unrestricted. One fixed enumeration suffices, even nonuniform in the finite data. With finite count all V_Q(t) agree by labels §9. Its waiting argument would contradict such an R. The tested proposal is that a surviving mark from p in t, among h+1 differently scoped copies, makes a cheap reading replayable with the **entire bottom** replaced by a. That implication does not use a finite cover as stated. The control attacks precisely this step.

## 1. One fixed installation

Use distance §§2-3 and labels §10 with a single change. Keep the table and delete the extra iteration around its answer. Write H for the resulting inlined field. With list binder b fresh, use

    f = λr g s y z.r r g s (b U(s)) ((r r g S(s) y (g r g S(s))) z)
    g = λr c s.(r r c S(s) (b W) (c r c S(s))) (c r c s)
    s₀ = λf z.z π π,    S(s) = λf z.f (s f z),    sᵢ = Sⁱ(s₀)
    U(s) = Head(s Tail box(T*)),                 W = Head(T*)
    H(y) = Ω (λb.f f g s₀ (b y) (g f g s₀)),    F = λy.H(y).

Use the literal distance §2 definitions of π, σ, box, Head, Tail, Raw, G, Tᵢ, T* and Cell. No iteration maker L is needed. Ω = (λx.x x)(λx.x x). Enumerate all finite closed syntax modulo bound names, with t₀ = I. At index i the table supplies xᵢ = V_Q(tᵢ), where Q = λj y.Gⱼ(H(y)) and Gⱼ prefixes each application by j recursively. This Gⱼ is the ordinary normal guard of labels §10, distinct from the printer's boxed translation. Thus Q I →* F literally by guard removal alone.

This is a finite program. As in distance §3 take a universal interpreter P and form Cₑ = P ē ē. From e construct the finite text of the above Fₑ with Cₑ inside the table, and its guarded Qₑ. The two-input program on e,i outputs code(V_{Qₑ}(tᵢ)) syntactically. Use its own index for e. It does not evaluate Fₑ, execute its printer, or decide fixedness. Arbitrary syntax, even containing this actual F or the second certificate, is enumerated without recognizing that fact. This specifies F before any challenge is chosen.

By distance §2 the stream reduces to any prescribed finite prefix of cells, with the original tail Tₘ after m cells. The iteration sᵢ Tail box(T*) supplies Tailⁱ(T*). Consequently

    U(sᵢ) →* xᵢ,                 W →* x₀ = X.

These are literal deliveries, with no contraction in an answer. They are free in the modified projection convention of labels §§3,7. They are exactly the original table-selection subpaths, with the outer iteration on L omitted. In particular sᵢ first consumes Tail while sᵢ is a safe two-binder operator, then takes a boxed argument. Every Tail call receives a box. The remaining selector supplies use π, σ or a boxed tail. The stream and syntax fold are unchanged. The exterior only requires that U be an atom depending on the index, and W closed. The new U has exactly that property.

## 2. Literal one-field reading, including prior expansions

Let Rᵢ(w) be the stage f f g sᵢ (b w) (g f g sᵢ), and write

    Lᵢ(u,v) = f f g sᵢ (b u) (Rᵢ₊₁(v) (g f g sᵢ)).

Five front supplies give Rᵢ(w) →* Lᵢ(U(sᵢ),w). Three back supplies in the terminal give Rᵢ(w) →* Lᵢ(w,W). Choose j with tⱼ literally t. Unfold X →* F X → H(X). On H(X) and the open H(z) take j identical fronts, each time entering the new first child which carries the old payload. At level j the source takes a front, the open side a back. The two local results then reduce to

    source     Lⱼ(xⱼ,X)                 open     Lⱼ(z,X).

The first uses U(sⱼ) →* xⱼ, the second W →* X. All surrounding syntax is identical. Closing the list binder and retaining Ω gives X →* Cⱼ[V_Q(t)] and F z →* Cⱼ[z]. This is the actual old z site on the open arm. The original source X has moved to the child opposite W. The source of the term at the open arm's z is the **print**. The j levels are inside one list, hence one field regardless of j. No width or reduction-length estimate enters d_F.

The same construction works with T* expanded through cell j inside the templates before the first list supply. Expand corresponding occurrences identically on the two arms. They still deliver the identical xⱼ and X along the selected paths. One can pre-expand just the selected lookup after the common fronts as well. If a desired proof fragment already contains expanded internal fields, enumerate that spelling directly. Alternatively do any specified finite reductions inside the freshly printed label in both halves, without firing the bottom call. This covers pre-expanded data without assuming that arbitrary advances preserve a literal spelling. There is no need to postpone an uncontrolled early opening and then recover its old text.

For exactness, X has normal halves. Any nonempty reduction must start at its root. The remaining free continuation reaches H(X), as in labels §7. Project it across a putative path after the first step to a bare V_Q(t). A free path out of that pair only reduces its labels, since the halves have risky bound heads. A reduct of H(X) cannot be such a pair since its operator Ω cannot reach a lambda. This proves the zero-depth assertion even for divergent t.

## 3. A second proof and the total count

As witness data only, use Q′ = λj y.j I (Gⱼ(H(y))) and a = V_{Q′}(I). Q′ is normal, differs from Q at the first argument of j, and Q′ I →* F by the extra I contraction and guard removal. Write B′ = B_{Q′}(I). Take the fixed script

    a → B′ D′ Q′ I a → D′ D′ Q′ I (D′ D′) Q′ I a
      →⁶ Q′ I a →* F a.

The last step sequence acts only on the decoder. Q′ never occurs as a choice of observer or recovery target in §2. There is one observed family V_Q(t) and one source X.

Here is why removing the delay preserves the separation used in labels §10. Fix a closed **normal** n and target A = V_{Q′}(n). Call every V_Q(s) with arbitrary closed s bad, and also V_{Q′}(m) for closed normal m different from n. No bad call can reach a reading of A at any depth.

* The reading at zero is literal A. At positive depth use the nested open fields of distance §4. The open exterior keeps its old argument once, behind b, even in unfinished reductions. These are precisely the old-site readings, using the equivalence in distance §1. A free reduction preserves a reading at the same depth. Exterior contractions lift to the open term, and at A the normal risky halves prohibit a free root step.
* On a bad source, stopping before the first root step cannot give a reading. The outer application still has a lambda operator and cannot be a field. In the zero case its immutable decoder or normal label differs. When the root fires on B(u) B(v), where u and v may have reduced separately, the free continuation gives H(V(v)) with that same decoder. The operand-side label is used twice. This call is still bad. Project the free continuation over the path to the reading as in labels §§7-8. We obtain a reading at the same depth from H(Y) with Y bad. Safety of the decoder, D′ and guard-removal steps is unchanged. The final supply uses the permanent Ω in the body of F.
* H(Y) cannot reach depth zero by the Ω operator. At depth r+1 examine the wrapper at the **target** old site. Its closed payload is a depth r reading. By the unfinished bracket argument of distance §5 and heights §4 it reduces forward from Y or a raw print at some index, after filling any pending indices. The corrected exterior admits application of two tails. Its linearity and the index-substitution argument are unchanged. For a print, project the free delivery over this forward path. The resulting free advance of the payload is still a depth r reading, now reached from xᵢ (or x₀ for W). Every xᵢ is bad, even if its label contains A. In all cases a bad source reaches a reading at strictly smaller depth.

Induction on depth is a contradiction. This replaces i+d < n of labels §8 by d < n. The dropped index bound is unnecessary for separation. In particular one must **not** import finiteness of cheap labels from the delayed table.

If a bad source were β equal to A, confluence and completion on the A arm (shift §2, labels §9) would give a finite literal reading. Here the label is normal, so full development never changes it. This proves separation. In particular a ≠β X. Taking distinct Church numerals n yields infinitely many pairwise inequivalent closed fixed points of the same F, by the same unfolding script. All closed syntax is countable. Thus |S(F)| = ℵ₀ over **all** closed β-classes, irrespective of how many other solutions exist.

## 4. Where the proposed use of p fails

For an explicit challenge let Aᵣ = Fʳ a, with right nesting. Each Aᵣ →* Aᵣ₊₁ by running p on the inner a. In the r-th component place the pair of endpoints of this path under r fresh binders, for instance λu₁…uᵣ.uᵣ(…(u₁ ⟨Aᵣ,Aᵣ₊₁⟩)…), using the ordinary Church pair. Put components 1 through h+1 in a closed Church tuple. Mark the occurrences of the proof externally as histories, or include their finite codes. All of these choices are covered by §2. Arbitrary pre-expanded H copies can be substituted by taking the corresponding literal syntax.

A single common reduct is Cⱼ[V_Q(t)] above. From V_Q(t) take its ordinary unfold to F(V_Q(t)) and the open arm with that operand. Its operand-side label survives, copied into the two halves, with no internal step in any chosen component. From X the same bottom was delivered from the table. All the scopes can travel in a single payload through the same supplies. Counting fields counts neither distinct bindings nor distinct payload occurrences. If a crossing includes carrying a whole argument, one supply can carry every mark. If only a contraction inside a component counts, all may be untouched. Neither convention gives an independent source occurrence that can be changed to a.

In particular, replacing marked proof fragments **inside t** merely produces another closed label and still gives the value X. Replacing the whole bottom by a instead would give Cⱼ[a] =β F a =β a. A path from X to that term is impossible by §3. Hence the claimed lift from an untouched mark to this latter replay is false. C012's two-axis replay concerns coherent marked recursive calls in their own histories. A literal printed subterm is not such a history. Binding-order §1 also tracks actual supplies and uses, not the number of enclosing scopes of payloads.

## 5. Scope and next falsifier

One targeted falsifier, decisive. No search cutoff or random seed. The indexed waiting alternative in the checkpoint was unnecessary. The original distance singleton uses an exhaustive table with the i extra fields. There, at each h almost all normal labels are expensive, yet selecting a label outside the reachable set at unbounded h by a c.e. stream is excluded by labels §9. In particular, waiting until a finite enumeration of cheap classes has finished would require an unavailable stopping test. The present table prints only one decoder's calls, and deletes the delay. Even a noneffective choice cannot give a strict bound at height one here. Reverse changes the selector and does not apply. This strengthens the local countertest beyond mere failure of computable selection.

**First unproved implication.** Does exhaustive finite coverage with ≥2 classes force failure of the print alternative for an effectively chosen unbounded sequence, or otherwise rule out such uniformly cheap readings? The second script alone cannot do it. A next test for C0 is to require a proposed proof to identify the exact step where the *upper bound on the entire fixed set* forbids a print at the old site. This control must break at that step. No such step, witness stream under the finite promise, or finite counterexample is claimed.

## Evidence and release

Only private files in swarm/C0/a7. Initial overlap and issue checks supplied by C0. HEAD and origin/main matched the stated base, HEAD:formal was 8f4d48b91f4da5365a2565f2001fdf5f5ab30ab7 and formal status was clean. Checked .exploration-mode. Read pinned inputs with git show and git grep. Commands from the repository root, git 2.50.1 Apple Git-155, Python 3.12.5, Lean toolchain v4.33.1.

    git rev-parse HEAD origin/main HEAD:formal
    git status --porcelain -- formal
    b=2d6fe3160a8816a06a16f183d0a870122a509a89
    for f in notes/resolution/{labels,distance,binding-order,reverse,shift,heights}.md research/claims/C012.md reviews/recovery.md
    do git show "$b":"$f" | shasum -a 256
    done
    d=swarm
    a=$d/C0/a7
    python3.12 -B "$d/lean-slot.py" < "$a/one-field.lean" > "$a/lean.log" 2>&1
    shasum -a 256 "$a/"{checkpoint.md,one-field.lean,lean.log,report.md}

PASS first invocation. The helper used LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true -j1 --stdin in formal/. The only import was FrontierResearch. A7.Field.oneField constructs a one-hole application context on actual Red terms under the opened binder, assuming the front, back and two delivery laws. The instantiation uses head i = f f g sᵢ, term i = g f g sᵢ, wrap = b and pay i = xᵢ. The open reduction works for every payload and the other arm ends at that same context filled with the exact indexed answer. Axioms propext and Quot.sound. A7.exclude checks depth induction from the fire, zero and strip premises with no axioms. The concrete program, free projection, bracket preservation, instantiation of those premises, closing the binder and conclusions about all solutions are ordinary arguments, pending review. No build, formal edits, repository checks or reproduction suite.

SHA-256

    48321898ba3f4dd863684b288f5e5fc174146bd113783b02e5152d658c4e7e58  checkpoint.md
    501e414743355a3fa71188045b35d75792f4d1a97bc8502b8fc7cd0651c84dde  one-field.lean
    63db25e4ac874fe079e81d0147f11e119c1eb79f1bf824d69cf5eeedd421b4be  lean.log
    0b8af34af0d6f628b9e536da68be2e3b214df8a08f2389e8649a0f950058ae52  lean-slot.py
    eae48f7f7fec05ecd980c58c3d57f12dffdefbb8e4b3e17bd293943a984320cf  FrontierResearch.olean
    6d2227a97ab1ecf58dda2d93769e5d234dfdb651c2ee6ccaed9f7234bfc69d1a  labels.md
    5a9bfd6d245d1152788f359ea553b02cffd7ef8cd6a77f4facdd37304a61f79a  distance.md
    1d2fc5908808104ba3aaca92aee073992f1eb5f122aa38e17e58535932d96875  binding-order.md
    ba679302f877f4e4e3c6373118ed76803ddb2b19da5fbdd5c71a3c21b6ca307b  C012.md
    17044b6a2fcc59f4a37271e08e5e6a52fd83a1da358e291cc33a85c682cb11d6  reverse.md
    0f39ace9bc8e07089ccc70bb9e70d353e0dbd69b4ed2d285750f3e5bf557be39  recovery.md

Released to C0 alone. No ownership retained. No public action, branch, shared edit, main change or publication.
