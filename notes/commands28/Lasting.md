# Changing two inputs · Lean input

28 December 2026 · [Reproduction](feedback-replay.md) · [Scope](feedback.md)

Extract Lasting with the replay script to include the imports and shared definitions from Shape. [Proof and scope](permanent.md) · [axioms](../../results/commands28/feedback/Lasting.txt).

SHA-256 `509daf460c7adbbaa886cf96445e6ef2480fdb1836b1d793374e83ee8cb193f4`

```lean
/- If a reading varies on an image but is constant at every fixed
   frame, which subterms are permanently present in that value? -/
namespace Permanent
open FrontierResearch T Factor Bohm BohmSeed Recurrence Generator
open Injective (box)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {A B : Type} {p q l r : T A} {D W C k R X Y : Closed}

def Passive (D : Closed) := ∀ b, ¬ Red D (lam b)
def Carries (D : Closed) (p : T A) := ∃ x, Red D x ∧ Part x p
def Lasts (W D : Closed) := ∃ z, Red W z ∧ ∀ w, Red z w → Carries D w
def Rich (W : Closed) := ∀ d : Closed, Passive d → Lasts W d

inductive Stem (D : Closed) : {A : Type} → T A → Prop where
  | start {A : Type} {u : Closed} : Red D u → Stem D (closedIn u : T A)
  | left {A : Type} {p q : T A} : Stem D p → Stem D (p ·ₗ q)

theorem Stem.begin (D : Closed) : Stem D D := by
  have a : Stem D (closedIn D : Closed) := .start .refl
  rwa [closedSelf] at a

theorem Stem.dark (d : Passive D) (s : Stem D p) : absHead p = false := by
  cases s with
  | @start u h =>
    cases u with
    | var => rfl
    | lam => exact (d _ h).elim
    | app => rfl
  | left => rfl

theorem Stem.moves (d : Passive D) (s : Stem D p) (e : Par p q) : Stem D q := by
  induction s generalizing q with
  | @start u h =>
    obtain ⟨_,f,rfl⟩ := unrenameStep u e
    exact .start (h.trans (.step f .refl))
  | left a ih =>
    cases e with
    | root => cases Stem.dark d a
    | app g _ => exact .left (ih g)

theorem Stem.rename (s : Stem D p) (f : A → B) : Stem D (ren f p) := by
  induction s generalizing B with
  | start h =>
    rw [closedIn,renRen]
    have w : (fun x : Empty => f (Empty.elim x)) = Empty.elim := by
      funext x; nomatch x
    rw [w]
    exact .start h
  | left _ ih => exact .left (ih f)

theorem Stem.subst (s : Stem D p) (f : A → T B) : Stem D (sub f p) := by
  induction s generalizing B with
  | start h => rw [closedSub]; exact .start h
  | left _ ih => exact .left (ih f)

theorem Stem.marked (s : Stem D p) : Carries D p := by
  induction s with
  | start h => exact ⟨_,h,.here⟩
  | left _ ih =>
    obtain ⟨_,h,g⟩ := ih
    exact ⟨_,h,.left g⟩

inductive Edit (D : Closed) : {A : Type} → T A → T A → Prop where
  | cut {A : Type} {p q : T A} : Stem D p → Edit D p q
  | var {A : Type} (x : A) : Edit D (var x) (var x)
  | app {A : Type} {m n x y : T A} : Edit D m x → Edit D n y → Edit D (app m n) (app x y)
  | lam {A : Type} {m n : T (Option A)} : Edit D m n → Edit D (lam m) (lam n)

theorem Edit.refl (p : T A) : Edit D p p := by
  induction p with
  | var => exact .var _
  | app _ _ a b => exact .app a b
  | lam _ a => exact .lam a

theorem Edit.rename (s : Edit D p q) (f : A → B) : Edit D (ren f p) (ren f q) := by
  induction s generalizing B with
  | cut h => exact .cut (h.rename f)
  | var => exact .var _
  | app _ _ a b => exact .app (a f) (b f)
  | lam _ a => exact .lam (a _)

theorem Edit.subst (s : Edit D p q) {f g : A → T B} (h : ∀ i, Edit D (f i) (g i)) :
    Edit D (sub f p) (sub g q) := by
  induction s generalizing B with
  | cut u => exact .cut (u.subst f)
  | var => exact h _
  | app _ _ a b => exact .app (a h) (b h)
  | lam _ a =>
    apply Edit.lam
    apply a
    rintro (_|i)
    · exact .var _
    · exact (h i).rename some

theorem Edit.push (d : Passive D) (e : Edit D p q) (s : Par p r) :
    ∃ t, Par q t ∧ Edit D r t := by
  induction s with
  | var =>
    cases e with
    | cut h => exact ⟨_,.refl _,.cut h⟩
    | var => exact ⟨_,.refl _,.var _⟩
  | lam v ih =>
    cases e with
    | cut h => cases Stem.dark d h
    | lam a =>
      obtain ⟨_,k,f⟩ := ih a
      exact ⟨_,.lam k,.lam f⟩
  | app g h l r =>
    cases e with
    | cut a => exact ⟨_,.refl _,.cut (a.moves d (.app g h))⟩
    | app a b =>
      obtain ⟨_,k,f⟩ := l a
      obtain ⟨_,i,j⟩ := r b
      exact ⟨_,.app k i,.app f j⟩
  | root g h l r =>
    cases e with
    | cut a => exact ⟨_,.refl _,.cut (a.moves d (.root g h))⟩
    | app a b =>
      cases a with
      | cut k => cases Stem.dark d k
      | lam a =>
        obtain ⟨_,k,f⟩ := l a
        obtain ⟨_,i,j⟩ := r b
        refine ⟨_,.root k i,f.subst ?_⟩
        rintro (_|_)
        · exact j
        exact .var _

theorem Edit.pushRed (d : Passive D) (e : Edit D p q) (s : Red p r) :
    ∃ t, Red q t ∧ Edit D r t := by
  induction s generalizing q with
  | refl => exact ⟨_,.refl,e⟩
  | step a _ ih =>
    obtain ⟨_,h,b⟩ := e.push d a
    obtain ⟨_,m,n⟩ := ih b
    exact ⟨_,.step h m,n⟩

theorem Edit.change (e : Edit D p q) : p = q ∨ Carries D p := by
  induction e with
  | cut a => exact .inr a.marked
  | var => exact .inl rfl
  | app _ _ l r =>
    rcases l with rfl|⟨_,u,f⟩
    · rcases r with rfl|⟨_,v,g⟩
      · exact .inl rfl
      exact .inr ⟨_,v,.right g⟩
    exact .inr ⟨_,u,.left f⟩
  | lam _ b =>
    rcases b with rfl|⟨_,u,f⟩
    · exact .inl rfl
    exact .inr ⟨_,u,.under f⟩

theorem lasts (d : Passive D) (e : Edit D X Y) (a : Beta X W) (b : ¬ Beta Y W) :
    Lasts W D := by
  obtain ⟨_,l,r⟩ := churchRosser.mp a
  refine ⟨_,r,fun w u => ?_⟩
  obtain ⟨_,v,s⟩ := e.pushRed d (l.trans u)
  rcases s.change with eq|m
  · cases eq
    exact (b (v.sound.trans (r.trans u).sound.symm)).elim
  exact m
end Permanent
#print axioms Permanent.lasts
namespace Permanent
open FrontierResearch T Factor Bohm BohmSeed Recurrence Generator
open Injective (box)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {A : Type} {D W C k R X Y H V z : Closed}

theorem Edit.pair {x y a b : T A} (l : Edit D x y) (r : Edit D a b) :
    Edit D (box x a) (box y b) := .lam (.app (.app (.var _) (l.rename some)) (r.rename some))

def ConstantOnFrames (B W : Closed) :=
  ∀ h x, Fixed h x → Beta (B ·ₗ box h x) W

theorem permanent (p : ConstantOnFrames R W)
    (e : ¬ Beta (R ·ₗ box X Y) W) : Rich W := by
  intro d a
  let q := d ·ₗ point d
  have g : Fixed d q := .app .refl (pointFixed d)
  have cut : Edit d (box d q) (box X Y) :=
    .pair (.cut (.begin d)) (.cut (.left (.begin d)))
  exact lasts a (.app (.refl R) cut) (p d q g) e

theorem forReader (m : ConstantOnFrames C k) (p : Beta (R ·ₗ k) W)
    (e : ¬ Beta (R ·ₗ (C ·ₗ box X Y)) W) : Rich W := by
  intro d a
  let q := d ·ₗ point d
  have g : Fixed d q := .app .refl (pointFixed d)
  have cut : Edit d (box d q) (box X Y) :=
    .pair (.cut (.begin d)) (.cut (.left (.begin d)))
  exact lasts a (.app (.refl R) (.app (.refl C) cut))
    ((Beta.app .refl (m d q g)).trans p) e

theorem atPoint (m : ConstantOnFrames C k) (p : Fixed (V ·ₗ k) z)
    (n : ¬ Rich z) (h x : Closed) : Fixed (V ·ₗ (C ·ₗ box h x)) z := by
  apply Classical.byContradiction
  intro e
  apply n
  intro d a
  let q := d ·ₗ point d
  have g : Fixed d q := .app .refl (pointFixed d)
  have cut : Edit d (box d q) (box h x) :=
    .pair (.cut (.begin d)) (.cut (.left (.begin d)))
  exact lasts a (.app (.app (.refl V) (.app (.refl C) cut)) (.refl z))
    ((Beta.app (.app .refl (m d q g)) .refl).trans p) e
end Permanent
#print axioms Permanent.permanent
#print axioms Permanent.forReader
#print axioms Permanent.atPoint
namespace Permanent
open FrontierResearch T Factor Bohm BohmSeed Recurrence Generator
open Injective (box fst snd boxCongr subBox project fstBox sndBox)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {A : Type} {D W C k R X Y H V z : Closed}

theorem atom (a : Closed) {u : Closed} (e : Red (omegaTerm ·ₗ a) u) :
    ∃ b, u = omegaTerm ·ₗ b ∧ Red a b := by
  generalize r : omegaTerm ·ₗ a = t at e
  induction e generalizing a with
  | refl => exact ⟨_,r.symm,.refl⟩
  | step g _ ih =>
    cases r
    cases g with
    | app j l =>
      cases omegaControl.2.1 _ (.step j .refl)
      obtain ⟨_,w,h⟩ := ih _ rfl
      exact ⟨_,w,.step l h⟩

theorem darkAtom (a : Closed) : Passive (omegaTerm ·ₗ a) := by
  intro b g
  obtain ⟨_,u,_⟩ := atom a g
  cases u

theorem size {m : T A} (h : Part D m) : nodes D ≤ nodes m := by
  induction h with
  | here => rw [closedIn,nodesRen]; exact Nat.le_refl _
  | left _ ih | right _ ih | under _ ih => rw [nodes]; omega

theorem noReturn (a : Rich X) : ¬ Recurrent X := by
  intro r
  let t := witness (nodes X)
  obtain ⟨_,p,g⟩ := a _ (darkAtom t)
  obtain ⟨_,e,w⟩ := g X (r _ p)
  obtain ⟨_,rfl,u⟩ := atom _ e
  have i : Rigid t := rigidLam (rigidSpine _ _)
  rw [Rigid.eq i u] at w
  have c := size w
  rw [nodes] at c
  have h : nodes X < nodes t := tagLarge _
  omega

theorem every (a : Rich X) : Universal X := by
  intro D
  obtain ⟨_,p,g⟩ := a _ (darkAtom AllPoints.U)
  obtain ⟨_,e,w⟩ := g _ .refl
  obtain ⟨_,rfl,u⟩ := atom _ e
  exact generatesBack p (AllPoints.throughPart w
    (generatesRight ((AllPoints.allReducts u).1 D)))

theorem transport (a : Rich X) (p : Beta X Y) : Rich Y := by
  intro d i
  obtain ⟨_,r,g⟩ := a d i
  obtain ⟨_,l,t⟩ := churchRosser.mp (r.sound.symm.trans p)
  exact ⟨_,t,fun _ e => g _ (l.trans e)⟩

theorem limits (a : Rich X) (p : Beta X Y) : Universal Y ∧ ¬ Recurrent Y :=
  ⟨every (transport a p),noReturn (transport a p)⟩

theorem solve (C H z : Closed) : ∃ w, Beta (C ·ₗ box H (box z w)) w := by
  let g : Closed := lam (ren some C ·ₗ box (ren some H) (box (ren some z) (var none)))
  refine ⟨point g,?_⟩
  have l : Beta (g ·ₗ point g) (C ·ₗ box H (box z (point g))) := by
    apply Beta.trans Beta.root
    simp only [sub,subBox,cancel]
    exact .refl
  exact l.symm.trans (pointFixed g)

theorem feedback (law : Feedback.Law V C H) (m : Feedback.Collapse C k)
    (p : Fixed (V ·ₗ k) z) (n : ¬ Rich z) : Fixed H (box z k) := by
  obtain ⟨w,e⟩ := solve C H z
  have g : Fixed (V ·ₗ (C ·ₗ box H (box z w))) z := atPoint m p n _ _
  have s : Fixed (V ·ₗ w) z := (Beta.app (Beta.app .refl e.symm) .refl).trans g
  have f : Fixed H (box z w) :=
    (law _).trans (boxCongr ((Beta.app (Beta.app .refl (sndBox _ _)) (fstBox _ _)).trans s) e)
  have b : Beta (box z w) (box z k) := boxCongr .refl (e.symm.trans (m _ _ f))
  exact (Beta.app .refl b.symm).trans (f.trans b)

theorem missed (law : Feedback.Law V C H) (m : Feedback.Collapse C k)
    (p : Fixed (V ·ₗ k) z) (n : ¬ Fixed H (box z k)) :
    Rich z ∧ ∀ y, Beta z y → Universal y ∧ ¬ Recurrent y := by
  have g : Rich z := Classical.byContradiction fun d => n (feedback law m p d)
  exact ⟨g,fun _ a => limits g a⟩

end Permanent
#print axioms Permanent.limits
#print axioms Permanent.feedback
#print axioms Permanent.missed
```
