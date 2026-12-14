import FrontierResearch.InnerDelay.Drop
import FrontierResearch.DiagonalTest.Steps

/-! A fixed pair at one delay. The slow term already is an abstraction,
so the other side may finish its first head computation for free. -/
namespace FrontierResearch.LateSources.Duo
open T Stages Directed Directed.Budget InnerDelay Inside Paths DiagonalTest.Steps
open Injective (box)
set_option autoImplicit false
local infixl:70 " ·ₗ " => T.app
variable {c : Data} {h i j : Nat} {x y z u v P Q : Closed} {S : Closed → Prop}

def Slow (c : Data) (h : Nat) (x y : Closed) : Prop :=
  ∃ f, x = inside c (Delay.point h f) ∧
    Red (f ·ₗ Delay.point h f) (emit (box x y))

theorem deliver (p : Red P (emit Q)) : Red (w P ·ₗ a) (a ·ₗ w Q) :=
  (Red.app (Generator.renameRed p some) .refl).trans (Inside.supply Q)

theorem unfoldSlow (p : Slow c h x y) : Red x (cell c x y) := by
  obtain ⟨f,rfl,t⟩ := p
  unfold cell LiteralReturn.J
  rw [outBody]
  exact Red.lam (.app (.app .refl (deliver ((Delay.unfoldPoint h f).trans t))) .refl)

theorem pay (p : Slow c h x y) (d : Compare i x z)
    (s : Price c j z Q) : Compare (i+j) x (Paths.output c Q) := by
  obtain ⟨_,rfl,_⟩ := p
  obtain ⟨_,r,t⟩ := d
  obtain ⟨_,rfl,_⟩ := binder r
  obtain ⟨_,g,k⟩ := s
  exact Compare.right ⟨_,r,first g t⟩ k

theorem charge (p : Slow c h x y) (d : Compare i x (Paths.output c Q)) :
    ∃ r M, i = r+h ∧ Directed.Project.Source c Q M ∧ Compare r (box x y) M := by
  obtain ⟨f,rfl,t⟩ := p
  obtain ⟨M,s,T,q,a1⟩ := Match.matchOpen (P := w (Delay.point h f) ·ₗ a) d
  obtain ⟨r,e,v⟩ := Spend.spent q
  have m : Compare r (w (Delay.half h ·ₗ Delay.seed h ·ₗ Delay.code f) ·ₗ a)
      (a ·ₗ w M) := ⟨_,v,Red.app .refl (Generator.renameRed a1 some)⟩
  exact ⟨r,M,e,s,strip (m.left (deliver ((Delay.restart h f).trans t)))⟩

theorem step (e : Prints c S) (p : Slow c h x y) (d : Compare i x z)
    (s : Price c j z (box u v)) (l : j < h) :
    ∃ r, r < i ∧ ((Compare r x u ∧ Compare r y v) ∨
      ∃ t, S t ∧ Compare r x t ∧ Compare r y t) := by
  obtain ⟨r,M,n,w,a⟩ := charge p (Duo.pay p d s)
  refine ⟨r,by omega,?_⟩
  rcases w with rfl | b
  · obtain ⟨_,g,t⟩ := a
    obtain ⟨_,_,rfl,a1,b1⟩ := FiniteReturn.Budget.boxes g
    obtain ⟨_,_,k,f,m⟩ := PairedReturn.Read.boxRed t
    obtain ⟨rfl,rfl⟩ := LiteralReturn.separateBox k
    exact .inl ⟨⟨_,a1,f⟩,⟨_,b1,m⟩⟩
  · exact .inr (endPair e b a)

end FrontierResearch.LateSources.Duo
