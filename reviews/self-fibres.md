# Checks on surjections of fixed classes

19 December 2026 · [Argument](../notes/self-fibres.md) · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7861861292) · Base `c5226a71504e549ef0273b0a61d378edc07e7571`

## Readback and negative tests

* The first idea was to get a general contradiction by producing a surjection of the fixed set with a collision, by solving a recursive row over every fixed point. The row calculation in §1 works, including when the operator changes, whereas commutation without a lift fails for a constant map to a fixed class. At the stream operator the tail really is onto with the stated fibres. The test operators of §2 give counterexamples to necessity of this route, already for individually chosen programs.
* The preliminary variable-tag setup (λd t.p(d d t)) applied to itself and a tag permits further redexes under the pending binder. The written proof uses the new setup with a **literal tag in a neutral application** u t u. In the second setup step the recursive half is substituted into the two u sites. Until that step the recursive application cannot unfold. The left child of the initial setup reaches a binder and the intermediate left child is already a binder. Neither can coincide with an exposed zero prefix. These details apply also at period one. No claim about the absence of inner steps in the preliminary presentation enters the proof.
* The first independent reading checked the unbounded zero test, suggested the version with different periods, and narrowed the computability premise to invariance of programs at fresh arguments. A separate investigation supplied the split projection and variable head arguments. Independent review of the combined note confirmed the transfer for arbitrary names in the split case and the normal input proof in §6. The final statement distinguishes S(P)ᵐ from products at higher periods.
* In §3 selection of a coordinate is proved by a join with the **whole output**, before splitting that output up into any observation. Different coordinate programs are tested separately on the same source tuple. Injectivity of the resulting index list uses disjoint orbits. The two bounds are checked by separate examples there. In §4 the rows are indexed by **all** classes in A. The infinite example A = S(Ω) shows why the power conclusion alone is insufficient to prove finiteness. For a nonuniform closed surjection at self-application, §6 gives the identity on every solution, though terms solving that equation need not normalize.
* In §5 calling the assignment at a waiting term does not assume it halts there. Failure forever implies membership in the domain and hence eventual success. The arbitrary named case needs the extra transfer using E and D. There is no assertion of an extension theorem to arbitrary pointed inputs.

## Focused formal checks

Use Lean 4.33.1 with the existing compiled [Spectrum](../formal/FrontierResearch/Spectrum.lean) dependencies. Extract the block below on stdin from the repository root. No full build or kernel replay of the imported library was run for this note.

```sh
cd formal
awk '/^```lean$/ {yes=1; next} /^```$/ {yes=0} yes' ../reviews/self-fibres.md | LEAN_NUM_THREADS=1 lake env lean --stdin
```

```text
'FrontierResearch.SelfFibres.over' does not depend on any axioms
'FrontierResearch.SelfFibres.all' depends on axioms: [propext, Quot.sound]
'FrontierResearch.SelfFibres.forceRows' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The first two proofs use actual syntax, substitution and β. The first checks the unrestricted fibre formula with the two hypotheses and arbitrary base G. The second constructs the self-referential stream operator and proves both directions of its fixed class description. The final proof checks the finite argument in §4. Here Z is the set of second inputs on the promise, indexed first values are the finite factor, U is hitting a specified test and V is the first output. The predicate power is the open equation at that operator. Two hits force it by §2, and each test has at most one preimage per such row because the input is fixed. These are assumptions in that lemma. The syntactic projection argument, diagonal waits and normal head classification are ordinary proofs.

```lean
import FrontierResearch.Spectrum
namespace FrontierResearch.SelfFibres
open T Injective
local infixl:70 " •ₜ " => T.app
theorem over (F G R B v x : Closed)
    (a : ∀ t, Beta (F •ₜ t) (B •ₜ (R •ₜ t) •ₜ t))
    (b : ∀ u t, Beta (R •ₜ (B •ₜ u •ₜ t)) (G •ₜ u)) :
    (Fixed F x ∧ Beta (R •ₜ x) v) ↔ (Fixed G v ∧ Fixed (B •ₜ v) x) := by
  constructor
  · rintro ⟨h,r⟩
    have w : Fixed (B •ₜ v) x :=
      (Beta.app (.app .refl r.symm) .refl).trans ((a x).symm.trans h)
    exact ⟨(b v x).symm.trans ((Beta.app .refl w).trans r),w⟩
  · rintro ⟨h,w⟩
    have r := (Beta.app (Beta.refl (m := R)) (Beta.symm w)).trans ((b v x).trans h)
    exact ⟨(a x).trans ((Beta.app (.app .refl r) .refl).trans w),r⟩

def body (A : Closed) : Closed := lam (lam
  (box (ren some (ren some A) •ₜ fst (var none))
       (var (some none) •ₜ snd (var none))))
def H (A : Closed) := point (body A)

theorem step (A x : Closed) : Beta (H A •ₜ x)
    (box (A •ₜ fst x) (H A •ₜ snd x)) := by
  apply Beta.trans (Beta.app (Beta.symm (pointFixed (body A))) .refl)
  unfold body
  apply Beta.trans (Beta.app Beta.root .refl)
  simp only [sub, subBox, up, plug, BohmSeed.shift, cancel]
  apply Beta.trans Beta.root
  simp only [subBox, sub, fst, snd, up, plug, cancel]
  exact .refl

theorem all (A x : Closed) : Fixed (H A) x ↔
    ∃ a v, Beta x (box a v) ∧ Fixed A a ∧ Fixed (H A) v := by
  constructor
  · intro h
    have p := (Beta.symm h).trans (step A x)
    have l : Beta (fst x) (A •ₜ fst x) := (Beta.app p .refl).trans (fstBox _ _)
    have r : Beta (snd x) (H A •ₜ snd x) := (Beta.app p .refl).trans (sndBox _ _)
    exact ⟨_,_,p.trans (boxCongr l.symm r.symm),l.symm,r.symm⟩
  · rintro ⟨a,v,p,l,r⟩
    apply (Spectrum.fixedCongr .refl p).mpr
    exact (step _ _).trans (boxCongr ((Beta.app .refl (fstBox _ _)).trans l)
      ((Beta.app .refl (sndBox _ _)).trans r))

#print axioms over
#print axioms all
end FrontierResearch.SelfFibres
namespace FrontierResearch.SelfFibres
private theorem room {n m : Nat} (f : Fin m → Fin n)
    (inj : ∀ i j, f i = f j → i = j) : m ≤ n := by
  have h : ((List.finRange m).map f).Nodup :=
    List.Pairwise.map f (fun a b d e => d (inj a b e)) (List.nodup_finRange m)
  have k := h.length_le_of_subset (l₂ := List.finRange n)
    (fun {x} _ => List.mem_finRange x)
  simpa using k

theorem forceRows {n : Nat} {Z : Type} (U : Fin n → Z → Fin (n+1) → Prop)
    (V : Fin n → Z → Fin n) (power : Fin n → Prop)
    (hit : ∀ t b, ∃ a z, U a z t ∧ V a z = b)
    (two : ∀ a z w t s, U a z t → U a w s → t ≠ s → power a)
    (one : ∀ a z w t, power a → U a z t → U a w t → z = w) :
    ∀ a, power a := by
  classical
  have good : ∃ t, ∀ a z, U a z t → power a := by
    apply Classical.byContradiction
    intro neg
    have bad (t : Fin (n+1)) : ∃ a, ∃ z, U a z t ∧ ¬power a := by
      apply Classical.byContradiction
      intro no
      exact neg ⟨t,fun a z e => Classical.byContradiction (fun d => no ⟨a,z,e,d⟩)⟩
    let f t := Classical.choose (bad t)
    have spec (t) : ∃ z, U (f t) z t ∧ ¬power (f t) := Classical.choose_spec (bad t)
    apply Nat.not_succ_le_self n
    apply room f
    intro t s e
    obtain ⟨z,u,h⟩ := spec t
    obtain ⟨w,v,_⟩ := spec s
    rw [← e] at v
    exact Classical.byContradiction (fun d => h (two _ _ _ _ _ u v d))
  obtain ⟨t,yes⟩ := good
  let f b := Classical.choose (hit t b)
  have spec (b) : ∃ z, U (f b) z t ∧ V (f b) z = b := Classical.choose_spec (hit t b)
  have inj (b c) (e : f b = f c) : b = c := by
    obtain ⟨z,u,h⟩ := spec b
    obtain ⟨w,v,g⟩ := spec c
    rw [← e] at v g
    rw [one _ _ _ _ (yes _ _ u) u v] at h
    exact h.symm.trans g
  intro a
  apply Classical.byContradiction
  intro no
  have miss (b) : a ≠ f b := by
    obtain ⟨z,u,_⟩ := spec b
    intro e
    rw [e] at no
    exact no (yes _ _ u)
  let g : Fin (n+1) → Fin n := Fin.cases a f
  apply Nat.not_succ_le_self n
  apply room g
  intro i j
  induction i using Fin.cases <;> induction j using Fin.cases <;> simp [g]
  · exact fun e => False.elim (miss _ e)
  · exact fun e => False.elim (miss _ e.symm)
  · exact inj _ _
#print axioms forceRows
end FrontierResearch.SelfFibres
```
