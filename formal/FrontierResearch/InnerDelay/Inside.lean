import FrontierResearch.InnerDelay.Match
import FrontierResearch.Directed.Delay

/-! Supply the recursive call as a function of the stage variable. -/
namespace FrontierResearch.InnerDelay.Inside
open Carry Match
open T Stages Directed Directed.Budget Directed.Project
set_option autoImplicit false
local infixl:70 " ·ₗ " => T.app
variable {c : Data} {h i : Nat} {P X Y : Closed} {R : Body}

def template (c : Data) : Shorten.Template :=
  ren (Option.map some) (fAt c 0) ·ₗ (var (some none) ·ₗ var none) ·ₗ
    ren (Option.map some) (gAt c 0)

def inside (c : Data) (P : Closed) : Closed := lam (cell c 0 (w P ·ₗ a))

def emit (X : Closed) := lam (a ·ₗ w X)

def turn (c : Data) : Closed := lam (lam (var none ·ₗ w (lam (template c))))

theorem placed (c : Data) (P : Closed) :
    sub (plug P) (lam (template c)) = inside c P := by
  simp only [template,sub,dropOuter]
  rfl

theorem turns (c : Data) (P : Closed) : Red (turn c ·ₗ P) (emit (inside c P)) := by
  refine Generator.fire.trans ?_
  simp only [sub,w,BohmSeed.shift]
  rw [←sub,placed]
  exact .refl

theorem supply (X : Closed) : Red (w (emit X) ·ₗ a) (a ·ₗ w X) := by
  refine Generator.fire.trans ?_
  have e : ren (Option.map some) (ren some X) = ren some (ren some X) := by
    rw [renRen,renRen]
    rfl
  simp only [a,w,sub,ren,plug,e,cancel]
  exact .refl

def probe (c : Data) (h : Nat) := Delay.point h (turn c)
def point (c : Data) (h : Nat) := inside c (probe c h)

def start (c : Data) (h : Nat) :=
  Delay.half h ·ₗ Delay.seed h ·ₗ Delay.code (turn c)

theorem run (d : Red P (turn c ·ₗ probe c h)) :
    Red (w P ·ₗ a) (a ·ₗ w (point c h)) := by
  exact (Red.app (Generator.renameRed (d.trans (turns _ _)) some) .refl).trans (supply _)

theorem restart (c : Data) (h : Nat) :
    Red (w (start c h) ·ₗ a) (a ·ₗ w (point c h)) :=
  run (Delay.restart _ _)

theorem unfoldPoint (c : Data) (h : Nat) :
    Red (point c h) (Shorten.out (body c) (point c h)) := by
  rw [outBody]
  exact Red.lam (.app (.app .refl (run (Delay.unfoldPoint h (turn c)))) .refl)

theorem fixed (c : Data) (h : Nat) : Fixed (classifier c) (point c h) :=
  Beta.trans Beta.root (unfoldPoint c h).sound.symm

theorem strip (d : Compare i (a ·ₗ w X) (a ·ₗ w Y)) : Compare i X Y := by
  have inert : ∀ {b}, Red a (lam b) → False := by
    intro b r
    have e : Rigid a := by intro _ j; cases j; rfl
    cases e.eq r
  obtain ⟨_,l,r⟩ := d
  obtain ⟨_,_,rfl,_,u⟩ := inertApp l inert
  obtain ⟨_,h1⟩ := Budget.count r
  obtain ⟨_,_,e,_,v⟩ := inertApp h1 inert
  obtain ⟨rfl,rfl⟩ := app.inj e
  have l1 := Budget.map (sub (plug ident)) (fun j => j.subst (fun _ => .refl _)) u
  have r1 := Budget.map (sub (plug ident)) (fun j => j.subst (fun _ => .refl _)) v
  rw [w,cancel] at l1 r1
  exact ⟨_,l1,erase r1⟩

end FrontierResearch.InnerDelay.Inside
