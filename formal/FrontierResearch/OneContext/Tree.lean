import FrontierResearch.OneContext.Reversible
import FrontierResearch.OneContext.Families

namespace FrontierResearch.OneContext.Tree
open T Projection SwapLabels RawChange.Ground
open Injective (box fst snd boxCongr subBox fstBox sndBox)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false

open Families (Maps)
open Paths (glue glued Units)
open Reversible (Eqn two)

abbrev Table := List (Closed × Closed)

structure Edge where
  s : Closed
  t : Closed
  parent : Closed
  child : Closed

def lift (s t : Closed) (row : Closed × Closed) := (box (box s t) row.1,row.2)

inductive Chart (C : Closed) : Table → List Edge → Prop where
  | root {a : Closed} : InRange C a → Chart C [(ident,a)] []
  | leaf {a b x s t : Closed} {l : Table} {es : List Edge} :
      Chart C l es → (x,a) ∈ l → InRange C b →
      Chart C ((box (box t s) x,b) :: l.map (lift s t)) (⟨s,t,a,b⟩ :: es)

def Fits (C : Closed) (l : Table) :=
  ∃ h, Maps C h ∧ ∀ x y, (x,y) ∈ l → Beta (h ·ₗ x) y

def Valid (es : List Edge) :=
  ∀ e ∈ es, Eqn e.s e.t e.parent e.child

variable {s t a b x C R : Closed} {l : Table} {es : List Edge}

theorem old (p : (x,a) ∈ l) (s t : Closed) : (box (box s t) x,a) ∈ l.map (lift s t) :=
  List.mem_map.mpr ⟨_,p,rfl⟩

def extend (h s t : Closed) := lam (ren some h ·ₗ box (ren some (box s t)) (var none))

theorem extendAt (h s t w : Closed) :
    Beta (extend h s t ·ₗ w) (h ·ₗ box (box s t) w) := by
  apply Beta.trans Beta.root
  rw [sub,cancel,subBox,cancel]
  exact .refl

theorem necessary (j : Chart C l es) (u : Fits C l) : Valid es := by
  induction j with
  | root => exact fun _ h => nomatch h
  | @leaf a b x s t l es _ p _ ih =>
    obtain ⟨h,r,v⟩ := u
    have z : Fits C l :=
      ⟨extend h s t,fun _ => (r _).transport (extendAt _ _ _ _),fun w y i =>
        (extendAt _ _ _ _).trans (v _ _ (List.mem_cons_of_mem _ (old i _ _)))⟩
    intro e m
    rcases List.mem_cons.mp m with rfl|m
    · have d : Eqn s t s t := .add ⟨rfl,rfl⟩
      have w := boxEq (generated _) (boxEq (generated _) d (.flip d))
        (hold (generated _) x)
      exact along (generated _) (context (generated _) h w)
        (v _ _ (List.mem_cons_of_mem _ (old p _ _))) (v _ _ List.mem_cons_self)
    exact ih z e m

def combine (R m f g : Closed) : Closed :=
  plugArg R (glue m (plugArg f (lam (snd (var none)))) (plugArg g (lam (fst (var none)))))

theorem atPair (R m f g w z : Closed) :
    Beta (combine R m f g ·ₗ box w z) (R ·ₗ (m ·ₗ (f ·ₗ z) ·ₗ (g ·ₗ w))) := by
  apply (argEq _ _ _).trans
  apply Beta.app .refl
  apply (glued _ _ _ _).trans
  exact .app (.app .refl ((argEq _ _ _).trans (.app .refl (Beta.root.trans (sndBox w z)))))
    ((argEq _ _ _).trans (.app .refl (Beta.root.trans (fstBox w z))))

theorem sufficient (d : Retracts C R) (k : Units C) (j : Chart C l es)
    (u : Valid es) : Fits C l := by
  induction j with
  | @root a i =>
    refine ⟨const a,fun w => i.transport (constApply _ _),?_⟩
    intro w z r
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp r)
    exact constApply _ _
  | @leaf a b x s t l es _ p h ih =>
    obtain ⟨f,r,v⟩ := ih (fun e j => u e (List.mem_cons_of_mem _ j))
    have pa := v _ _ p
    have i := (r x).transport pa.symm
    obtain ⟨m,w⟩ := k a i
    obtain ⟨g,_,q,y⟩ := (two d k i h (s := s) (t := t)).mp (u _ List.mem_cons_self)
    refine ⟨combine R m f g,fun z => (d.1 _).transport (argEq _ _ _),?_⟩
    intro z c e
    rcases List.mem_cons.mp e with e|e
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      exact (atPair _ _ _ _ _ _).trans ((Beta.app .refl
        ((Beta.app (.app .refl pa) y).trans (w _ h).2)).trans (d.2 _ h))
    obtain ⟨⟨j,l'⟩,p',e'⟩ := List.mem_map.mp e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e'.symm
    exact (atPair _ _ _ _ _ _).trans ((Beta.app .refl
      ((Beta.app .refl q).trans (w _ (r j)).1)).trans ((d.2 _ (r j)).trans (v _ _ p')))

theorem criterion (d : Retracts C R) (k : Units C) (j : Chart C l es) :
    Fits C l ↔ Valid es := ⟨necessary j,sufficient d k j⟩

end FrontierResearch.OneContext.Tree
