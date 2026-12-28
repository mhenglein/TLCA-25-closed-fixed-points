# Reader update · Lean input

28 December 2026 · [argument](wait.md) · [axioms](../../results/codes28/Shape.txt)

Uses the same literal operation and display as [Probe](Probe.md). The last three theorems check injectivity of T on its image and both exclusions for a zero, with no list assumptions. For the second exclusion, remove the outer head under the binder, then specialize f at the constant function returning I. The side with a zero still has no abstraction reduct. The other side becomes I. These are the semantic conditions used in [Depth](Depth.md) after passing to β classes.

SHA-256 `af7a454111b2e265806d96d319b7e960d7f63f99f6dd32dec0ba57fea86d898c`

```lean
import FrontierResearch.OpenLabels.Wait
import FrontierResearch.Relevant
import FrontierResearch.Injective

/- Can rebuilding at a single rigid input recover any iterate of T? -/
namespace FrontierResearch.CodeProbe
open T Relevant Injective Factor
local infixl:70 " ·ₗ " => T.app
variable {A B : Type} {C R H U V : Closed}

def Z : Closed := mark 0
def f : T (Option Empty) := var none
def e : T (Option Empty) := lam (var (some none) ·ₗ var none)
def Tstep : Closed := lam (lam (var none ·ₗ (var (some none) ·ₗ
    lam (var (some none) ·ₗ var none))))

def row (x : Closed) (n : Nat) := it f n (ren some x ·ₗ e)
def display (x : Closed) : Nat → Closed
  | 0 => x
  | n+1 => lam (row x (n+1))

theorem openAt (x : Closed) :
    Beta (Tstep ·ₗ x) (lam (f ·ₗ (ren some x ·ₗ e))) :=
  Beta.root

theorem alias (x : Closed) (n : Nat) :
    Beta (sub (plug e) (ren (Option.map some) (row x n))) (row x n) := by
  rw [subRen]
  unfold row
  rw [itSub,sub,subRen]
  have eq : (fun a : Empty => plug e (Option.map some (some a))) = (fun a => var (some a)) :=
    funext fun a => nomatch a
  rw [eq]
  have aux : sub (fun a => var (some a)) x = ren some x := by
    simpa only [subId] using (subRen x some var).symm
  rw [aux]
  change Beta (it e n (ren some x ·ₗ lam (ren some e ·ₗ var none)))
    (it f n (ren some x ·ₗ e))
  induction n with
  | zero => exact .app .refl (.lam Beta.root)
  | succ k ih =>
    rw [it,it]
    apply Beta.trans Beta.root
    exact .app .refl ih

theorem shown (x : Closed) (n : Nat) :
    Beta (it Tstep n x) (display x n) := by
  induction n with
  | zero => exact .refl
  | succ n ih =>
    apply Beta.trans (Beta.app .refl ih)
    apply Beta.trans (openAt _)
    cases n with
    | zero => exact .refl
    | succ k =>
      apply Beta.lam
      apply Beta.app .refl
      rw [display,ren]
      exact Beta.root.trans (alias _ _)

theorem specialize {m n : T A} (red : Red m n) (s : A → T B) :
    Beta (sub s m) (sub s n) := by
  induction red with
  | refl => exact .refl
  | step p _ ih => exact (p.subst (fun x => Par.refl (s x))).sound.trans ih

theorem neutral {x y : T (Option Empty)} (h : Red (f ·ₗ x) y) :
    ∃ r, y = f ·ₗ r ∧ Red x r := by
  generalize eq : f ·ₗ x = t at h
  induction h generalizing x with
  | refl => exact ⟨_,eq.symm,.refl⟩
  | step a _ ih =>
    cases eq
    cases a with
    | app l r =>
      cases l
      obtain ⟨b,e',red⟩ := ih rfl
      exact ⟨b,e',.step r red⟩

theorem strip {x y : T (Option Empty)} (h : Beta (f ·ₗ x) (f ·ₗ y)) : Beta x y := by
  obtain ⟨_,l,r⟩ := churchRosser.mp h
  obtain ⟨_,eq,a⟩ := neutral l
  obtain ⟨_,eq',b⟩ := neutral r
  cases (app.inj (eq.symm.trans eq')).2
  exact a.sound.trans b.sound.symm

theorem unbind {x y : T (Option Empty)} (h : Beta (lam x) (lam y)) : Beta x y :=
  (openBinder (Beta.refl (m := lam x))).symm.trans (openBinder h)

-- T is injective on its own image.
theorem cancelSecond (x y : Closed)
    (h : Beta (Tstep ·ₗ (Tstep ·ₗ x)) (Tstep ·ₗ (Tstep ·ₗ y))) :
    Beta (Tstep ·ₗ x) (Tstep ·ₗ y) := by
  have b := unbind (((shown x 2).symm.trans h).trans (shown y 2))
  exact (shown x 1).trans ((Beta.lam (strip b)).trans (shown y 1).symm)

theorem noAbs {x : Closed} (z : OpenLabels.Wait.Zero x) (b : T (Option Empty)) :
    ¬ Beta x (lam b) := by
  intro eq
  obtain ⟨_,l,r⟩ := churchRosser.mp eq
  obtain ⟨_,e',_⟩ := Shorten.binder r
  rw [e'] at l
  exact z _ l

theorem missFirst {x : Closed} (z : OpenLabels.Wait.Zero x) (y : Closed) :
    ¬ Beta x (Tstep ·ₗ y) :=
  fun h => noAbs z _ (h.trans (openAt y))

-- A second layer could return I after one cancellation. A zero cannot.
theorem missSecond {x : Closed} (z : OpenLabels.Wait.Zero x) (y : Closed) :
    ¬ Beta (Tstep ·ₗ x) (Tstep ·ₗ (Tstep ·ₗ y)) := by
  intro h
  have b := strip (unbind (((shown x 1).symm.trans h).trans (shown y 2)))
  change Beta (ren some x ·ₗ e) (f ·ₗ (ren some y ·ₗ e)) at b
  obtain ⟨_,l,r⟩ := churchRosser.mp b
  let s := plug (const ident)
  have a := (specialize l s).trans (specialize r s).symm
  unfold s at a
  rw [sub,cancel,sub] at a
  have j := a.trans (constApply ident _)
  exact noAbs (OpenLabels.Wait.slotZero z _) _ j

#print axioms cancelSecond
#print axioms missFirst
#print axioms missSecond
end FrontierResearch.CodeProbe
```
