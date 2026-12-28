# The two normal halves · Lean input

28 December 2026 · [Reproduction](inert-replay.md)

[Argument](zeros.md). The shape proof uses the arbitrary-reduction result for a head step. The operator k must be a zero for separation.

SHA-256 `e53879c31ca81dc1118470c2f4971b6c226dc9d7254b3eadb1164abe4428f397`

```lean
import FrontierResearch.Generator
import FrontierResearch.Stages
import FrontierResearch.Shorten
import FrontierResearch.ZeroReturn.Sequence
namespace FrontierResearch.CrossSeed
open T Factor Bohm BohmSeed Recurrence Generator
open OpenLabels.Wait (Zero finalArg)
open ZeroReturn.Sequence (cancelBoth)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {A : Type} {a b k s v t r : Closed} {i j : Nat}

def pad6 (k : Closed) : Closed := const (const (const (const (const (const (dataTerm (compile k)))))))
def pre (k : Closed) (i : Nat) (x : Closed) :=
  x ·ₗ pad6 k ·ₗ tag i ·ₗ J ·ₗ S ·ₗ K ·ₗ I
def arg (k : Closed) (i : Nat) : Closed :=
  lam (const (var none ·ₗ ren some (pad6 k) ·ₗ tag i ·ₗ J ·ₗ S ·ₗ K ·ₗ I))
def arm (k : Closed) (i : Nat) : Closed :=
  lam (var none ·ₗ ren some (arg k i) ·ₗ (var none ·ₗ var none))
def value (k : Closed) (i : Nat) := arm k i ·ₗ arm k i
def op (k : Closed) (i : Nat) := arm k i ·ₗ arg k i

theorem normPad (k : Closed) : normal (pad6 k) = true := by
  simp only [pad6, const, normal, normalRen, dataTerm, foldNormal]

theorem normArg (k : Closed) (i : Nat) : normal (arg k i) = true := by
  simp only [arg, const, normal, normalRen, normPad, tagNormal, absHead]
  rfl

theorem normArm (k : Closed) (i : Nat) : normal (arm k i) = true := by
  simp only [arm, normal, normalRen, normArg, absHead]
  rfl

theorem argApply (k : Closed) (i : Nat) (x y : Closed) :
    Beta (arg k i ·ₗ x ·ₗ y) (pre k i x) := by
  unfold arg
  apply Beta.trans (Beta.app .root .refl)
  change Beta (lam (sub (up (plug x)) (ren some _)) ·ₗ y) _
  rw [shift, show sub (plug x) (var none ·ₗ ren some (pad6 k) ·ₗ tag i ·ₗ J ·ₗ S ·ₗ K ·ₗ I) =
    pre k i x from by rw [sub,sub,sub,sub,sub,sub,cancel,tagSub]; rfl]
  exact constApply _ _

theorem decode6 (k : Closed) (i : Nat) :
    Beta (pre k i (pad6 k)) (dataTerm (compile k)) := by
  unfold pre
  apply Beta.trans (Beta.app (.app (.app (.app (.app (constApply _ _) .refl) .refl) .refl) .refl) .refl)
  apply Beta.trans (Beta.app (.app (.app (.app (constApply _ _) .refl) .refl) .refl) .refl)
  apply Beta.trans (Beta.app (.app (.app (constApply _ _) .refl) .refl) .refl)
  apply Beta.trans (Beta.app (.app (constApply _ _) .refl) .refl)
  exact (Beta.app (constApply _ _) .refl).trans (constApply _ _)

theorem opEq (k : Closed) (i : Nat) : Beta (op k i) k := by
  let u := arg k i
  have root : Beta (op k i) (u ·ₗ u ·ₗ (u ·ₗ u)) := by
    unfold op arm
    apply Beta.trans .root
    simp only [sub, plug, cancel]
    exact .refl
  apply Beta.trans (root.trans (argApply k i u (u ·ₗ u)))
  unfold pre
  apply Beta.trans (Beta.app (.app (.app (.app (argApply k i (pad6 k) (tag i)) .refl) .refl) .refl) .refl)
  apply Beta.trans (Beta.app (.app (.app (.app (decode6 k i) .refl) .refl) .refl) .refl)
  exact (decode _).trans (compileSound k)

theorem opening (k : Closed) (i : Nat) : Red (value k i) (op k i ·ₗ value k i) := by
  unfold value op arm
  apply Red.trans fire
  simp only [sub, plug, cancel]
  exact .refl

theorem solves (k : Closed) (i : Nat) : Fixed k (value k i) :=
  (Beta.app (opEq k i).symm .refl).trans (opening k i).sound.symm

#print axioms solves

theorem armInj (k : Closed) (i j : Nat) (e : arm k i = arm k j) : i = j := by
  have g := (T.app.inj (T.lam.inj e)).1
  have h := (T.app.inj g).2
  have b := renInj some (fun _ _ l => Option.some.inj l) h
  have c := renInj some (fun _ _ l => Option.some.inj l) (T.lam.inj (T.lam.inj b))
  exact tagInj i j (T.app.inj (T.app.inj (T.app.inj (T.app.inj (T.app.inj c).1).1).1).1).2

theorem stays {x y : Closed} (z : Zero x) (e : Beta x y) : Zero y := by
  intro b r
  obtain ⟨_,u,f⟩ := churchRosser.mp (e.trans r.sound)
  obtain ⟨_,rfl,_⟩ := Shorten.binder f
  exact z _ u

theorem shape (z : Zero k) (p : Red (value k i) r) :
    r = value k i ∨ ∃ h w, r = h ·ₗ w ∧ Zero h ∧ Beta h k ∧ Red (value k i) w := by
  have step : WeakHead.Head (value k i) (op k i ·ₗ value k i) := by
    unfold op value arm
    apply Stages.fire
    simp only [sub, plug, cancel]
  rcases Shorten.expose step p with l | q
  · cases l with
    | app a b =>
      have rigid : Rigid (arm k i) := normalRigid (normArm k i)
      rw [rigid.eq a.red,rigid.eq b]
      exact .inl rfl
  have a := opEq k i
  obtain ⟨h,w,rfl,d,b⟩ := finalArg (stays z a.symm) q
  have e := d.sound.symm.trans a
  exact .inr ⟨_,_,rfl,stays z e.symm,e,b⟩

theorem joinTags (z : Zero k) (l : Red (value k i) r) (g : Red (value k j) r) : i = j := by
  generalize he : sizeOf r = n
  induction n using Nat.strongRecOn generalizing r with
  | ind n ih =>
    rcases shape z l with rfl|⟨h,w,rfl,d,_,e⟩
    · rcases shape z g with b|⟨_,_,b,t,_⟩
      · exact armInj _ _ _ (T.app.inj b).1
      · cases (T.app.inj b).1
        exact (t _ .refl).elim
    · rcases shape z g with b|⟨_,_,b,_,_,f⟩
      · cases (T.app.inj b).1
        exact (d _ .refl).elim
      · cases (T.app.inj b).2
        exact ih (sizeOf w) (by simp at he; omega) e f rfl

theorem inject (z : Zero k) (h : Beta (value k i) (value k j)) : i = j := by
  obtain ⟨_,l,r⟩ := churchRosser.mp h
  exact joinTags z l r

#print axioms inject
end FrontierResearch.CrossSeed
```
