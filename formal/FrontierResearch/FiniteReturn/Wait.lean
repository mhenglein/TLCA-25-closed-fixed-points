import FrontierResearch.FiniteReturn.Spare
import FrontierResearch.LiteralReturn.Dispatch

/-! One extra input can be attached before a computation terminates.
The two resulting behaviors, a fixed loop and a zero, have the same
initial marker and the same stop invariant. -/
namespace FrontierResearch.FiniteReturn.Wait
open T Slots Stages LiteralReturn WeakHead
open Table (Call)
local infixl:70 " ·ₗ " => T.app
variable {c : Data} {i : Nat} {G X Y t P : Closed}

def Zero (X : Closed) := ∀ b, ¬ Red X (lam b)

def engine (c : Data) (G : Closed) : Closed :=
  lam (ren some G ·ₗ lam (sub Head.insert (payload c)))

def input (c : Data) (G t : Closed) :=
  engine c G ·ₗ engine c G ·ₗ t

def bodyAt (c : Data) (G : Closed) :=
  sub (up (plug (engine c G))) (sub Head.insert (payload c))

theorem unfoldEngine (c : Data) (G : Closed) :
    WeakHead.Head (engine c G ·ₗ engine c G) (G ·ₗ lam (bodyAt c G)) := by
  apply Stages.fire
  rw [sub,cancel,sub]
  rfl

theorem applyBody (c : Data) (G t : Closed) :
    sub (plug t) (bodyAt c G) = LiteralReturn.next c (input c G t) := by
  rw [bodyAt,Head.compose,plugPayload]
  rfl

theorem identity (e : Beta G ident) (X : Closed) :
    Path (G ·ₗ X) X := by
  obtain ⟨_,l,r⟩ := churchRosser.mp e
  have z : Rigid ident := Factor.normalRigid (by rfl)
  cases z.eq r
  have p : Beta (ren some G ·ₗ var none) (var none : Body) :=
    (Beta.app (Generator.renameRed l some).sound .refl).trans .root
  have q := Dispatch.select p (plug X)
  rw [sub,cancel] at q
  exact q

theorem ready (c : Data) (e : Beta G ident) :
    Path (engine c G ·ₗ engine c G) (lam (bodyAt c G)) :=
  .step (unfoldEngine c G) (identity e _)

theorem fixed (c : Data) (t : Closed) (e : Beta G ident) :
    Fixed (candidate c) (input c G t) := by
  apply (candidateApply _ _).trans
  exact ((Red.app (ready c e).red .refl).trans
    (.step (Stages.fire (applyBody c G t)).par .refl)).sound.symm

theorem zeroApp (e : Zero X) (Y : Closed) : Zero (X ·ₗ Y) := by
  intro b l
  obtain ⟨_,p⟩ := Directed.Budget.count l
  obtain ⟨_,_,g,_⟩ := Directed.Budget.inertApp p (fun d => e _ d)
  cases g

theorem stopped (c : Data) (e : Zero G) : Zero (engine c G ·ₗ engine c G) := by
  intro b l
  rcases Shorten.expose (unfoldEngine c G) l with p|p
  · cases p
  · exact zeroApp e _ _ p

theorem zero (c : Data) (t : Closed) (e : Zero G) : Zero (input c G t) :=
  zeroApp (stopped c e) t

theorem absent (c : Data) (t : Closed) (e : Zero G) :
    ¬ Projection.InRange (LiteralReturn.op c 0) (input c G t) := by
  intro d
  obtain ⟨u,v,p⟩ := Projection.rangeIff.mp d
  obtain ⟨_,l,r⟩ := churchRosser.mp (p.trans (unroll _ _).sound)
  obtain ⟨_,rfl,_⟩ := Shorten.binder r
  exact zero c t e _ l

theorem call (c : Data) (k : Beta t (witness i)) (e : Beta G ident ∨ Zero G) :
    Call c i (input c G t) := by
  refine ⟨⟨_,_,rfl,k⟩,?_⟩
  intro P h
  rcases e with g | g
  · rcases Dispatch.consume (ready c g) h with ⟨_,_,w,u⟩ | d
    · exact .inl ⟨_,_,w,u.sound.symm.trans k⟩
    · rw [applyBody] at d
      exact .inr d
  · obtain ⟨_,p⟩ := Directed.Budget.count h
    obtain ⟨_,_,f,_,r⟩ := Directed.Budget.inertApp p (fun d => stopped c g _ d)
    exact .inl ⟨_,_,f,(Directed.Budget.erase r).sound.symm.trans k⟩

end FrontierResearch.FiniteReturn.Wait
