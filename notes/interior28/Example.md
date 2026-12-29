# An actual fixed image on an internal level · Lean input

28 December 2026 · [Reproduction](replay.md)

After [ExactFamily](../commands28/ExactFamily.md) and [Together](../commands28/Together.md). The last implication takes the readback law as a hypothesis. See the [argument](retract.md).

SHA-256 `574c2cb9fa7a7e59450e7e2b6f8dd5ca49aa56e9f9da11035a1b4ebd889f5970`

```lean
namespace FrontierResearch.PhaseExample
open T Factor J28Wrapped
open Injective (box fst snd fstBox sndBox boxCongr project it)
open JointImages.Test (classifier)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {J F z x y g p k : Closed}

def Exact (J : Closed) := ∀ h x g y,
  Beta (J ·ₗ h ·ₗ x) (J ·ₗ g ·ₗ y) ↔ Beta (box h x) (box g y) ∨ (Fixed h x ∧ Fixed g y)

def M (J : Closed) := J ·ₗ ident ·ₗ ident
def effect (J : Closed) := install J (const ident)
def keep (k : Closed) := lam (box (fst (var none)) (ren some k))
def compose (g p : Closed) := lam (ren some g ·ₗ (ren some p ·ₗ var none))

theorem composeAt (g p x : Closed) :
    Beta (compose g p ·ₗ x) (g ·ₗ (p ·ₗ x)) := by
  apply Beta.trans .root
  simp only [sub,plug,cancel]
  exact .refl

theorem keepAt (k x : Closed) : Beta (keep k ·ₗ x) (box (fst x) k) := by
  apply Beta.trans .root
  rw [Injective.subBox,cancel]
  exact .refl

theorem step (J x : Closed) :
    Beta (effect J ·ₗ x) (box (fst x) (J ·ₗ effect J ·ₗ x)) :=
  (installLaw _ _ _).trans
    (boxCongr ((Beta.app (constApply _ _) .refl).trans .root) .refl)

theorem shape (j : Exact J) (p : Fixed (effect J) x) :
    Beta x (box (fst x) (M J)) :=
  p.symm.trans ((step J x).trans
    (boxCongr .refl ((j _ _ _ _).mpr (.inr ⟨p,identFixed _⟩))))

theorem lifted (j : Exact J) (z : Closed) :
    Fixed (effect J) (box z (M J)) := by
  let a := rowMap J (effect J) z
  let t := point a
  have r : Beta (J ·ₗ effect J ·ₗ box z t) t :=
    (rowMap_apply _ _ _ _).symm.trans (pointFixed a)
  have f : Fixed (effect J) (box z t) :=
    (step _ _).trans (boxCongr (fstBox _ _) r)
  have e := (shape j f).trans (boxCongr (fstBox z t) .refl)
  exact (Spectrum.fixedCongr .refl e).mp f

theorem full (j : Exact J) (x : Closed) :
    Fixed (effect J) x ↔ ∃ z, Beta x (box z (M J)) := by
  refine ⟨fun p => ⟨_,shape j p⟩,?_⟩
  rintro ⟨z,e⟩
  exact (Spectrum.fixedCongr .refl e).mpr (lifted j z)

theorem inj (j : Exact J)
    (e : Beta (effect J ·ₗ x) (effect J ·ₗ y)) : Beta x y := by
  obtain ⟨a,b⟩ := project ((step _ _).symm.trans (e.trans (step _ _)))
  rcases (j _ _ _ _).mp b with h | ⟨p,q⟩
  · exact (project h).2
  exact (shape j p).trans ((boxCongr a .refl).trans (shape j q).symm)

theorem outside (J x : Closed) : ¬ Beta (effect J ·ₗ x) omegaTerm := by
  intro p
  have e := p.symm.trans (step _ _)
  obtain ⟨_,l,r⟩ := churchRosser.mp e
  obtain ⟨_,rfl,_⟩ := Shorten.binder r
  exact ClosedChoices.Peel.inert _ l

theorem nonrepeating (j : Exact J) (n m : Nat)
    (h : Beta (it (effect J) n omegaTerm) (it (effect J) m omegaTerm)) : n = m := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => rfl
    | succ m => exact (outside J _ h.symm).elim
  | succ n ih =>
    cases m with
    | zero => exact (outside J _ h).elim
    | succ m => exact congrArg Nat.succ (ih m (inj j h))

theorem allTogether :
    ∃ F T k : Closed,
      (∀ x y, Beta (F ·ₗ x) (F ·ₗ y) → Beta x y) ∧
      (∀ i j, Beta (it F i omegaTerm) (it F j omegaTerm) → i = j) ∧
      (∀ x, Fixed F x ↔ ∃ z, Beta x (box z k)) ∧
      (∀ x, Fixed F (T ·ₗ x)) ∧ (∀ x, Fixed F x → Fixed T x) := by
  obtain ⟨c,h⟩ := classifier
  let J := frameClass c
  have j : Exact J := frameClass_kernel c h
  refine ⟨effect J, keep (M J), M J, fun _ _ => inj j,nonrepeating j,full j,
    fun x => (full j _).mpr ⟨_,keepAt _ x⟩,fun x p => ?_⟩
  exact (keepAt _ _).trans (shape j p).symm

theorem onRow (cover : ∀ x, Fixed F (g ·ₗ x))
    (back : ∀ x, Beta (p ·ₗ (g ·ₗ (p ·ₗ x))) (p ·ₗ x)) :
    let r := compose g p
    (∀ x, Beta (r ·ₗ x) (g ·ₗ (p ·ₗ x))) ∧
    (∀ x, Fixed F (r ·ₗ x)) ∧ (∀ x, Fixed r (r ·ₗ x)) ∧
    (∀ x y, Beta (r ·ₗ x) (r ·ₗ y) → Beta (p ·ₗ x) (p ·ₗ y)) := by
  let r := compose g p
  have read (x : Closed) : Beta (p ·ₗ (r ·ₗ x)) (p ·ₗ x) :=
    (Beta.app .refl (composeAt _ _ _)).trans (back x)
  exact ⟨composeAt _ _,
    fun x => (Spectrum.fixedCongr .refl (composeAt _ _ _)).mpr (cover _),
    fun x => (composeAt _ _ _).trans ((Beta.app .refl (read x)).trans (composeAt _ _ _).symm),
    fun x y h => (read x).symm.trans ((Beta.app .refl h).trans (read y))⟩

#print axioms full
#print axioms allTogether
#print axioms onRow
end FrontierResearch.PhaseExample
```
