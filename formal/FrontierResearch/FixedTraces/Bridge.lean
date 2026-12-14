import FrontierResearch.FixedTraces.Family
import FrontierResearch.FixedTraces.Tag
import FrontierResearch.FixedTraces.Positions

/-! The extra position detects closed arguments. The ordinary position
    then permits descent at an unlisted fixed point. -/
namespace FrontierResearch.FixedTraces.Bridge
open T Stages Bohm Demand Descent Shell Select Positions
set_option autoImplicit false
local infixl:70 " ·ₗ " => T.app
variable {A : Type} {c : Data} {X : Closed} {a b r : T A} {k : Nat} {flip : Bool}

theorem align (c : Data) :
    Beta (Tag.r (A := Empty) c) (Head.loop (lam (body c))) := by
  unfold Tag.r Head.loop w
  rw [Put.closedRen,Put.closedRen]
  exact .lam (.lam (Put.supply (lam (body c)) (Head.core Empty)).sound)

theorem seeded (c : Data) (t : Closed) : Beta (Tag.z c t) (Listed.seed c t) :=
  .app (.app (align c) (align c)) .refl

def Common (c : Data) (k : Nat) (flip : Bool) :=
  ∀ t : Closed, Beta (Tag.z c t) (if flip then twice c k else entry c k)

theorem pick (fin : ¬ Infinite (classifier c)) : ∃ k flip, Common c k flip := by
  obtain ⟨k,e|e⟩ := Listed.occurs fin ident
  · exact ⟨k,false,fun t => (seeded c t).trans ((Listed.constant fin t ident).trans e)⟩
  · exact ⟨k,true,fun t => (seeded c t).trans ((Listed.constant fin t ident).trans e)⟩

theorem marked (h : Common c k flip) (s : A → Closed) :
    Stages.Listed c (sub s (Tag.z c b)) := by
  rw [Tag.zSub]
  cases flip
  · exact ⟨k,.inl (h _)⟩
  · exact ⟨k,.inr (h _)⟩

def alt (c : Data) (k : Nat) (flip : Bool) : Shorten.Template :=
  shell c k flip (var none) (Tag.z c (var none)) k

theorem reading (c : Data) (k : Nat) (flip : Bool) (b : T A) :
    Put.out (lam (alt c k flip)) b = K c k flip b (Tag.z c b) := by
  change sub (Put.arg b) (K c k flip (var none) (Tag.z c (var none))) = _
  rw [subK, Tag.zSub]
  rfl

theorem found (h : Common c k flip) (off : ¬ Stages.Listed c X) (g : Ground X a)
    (l : Red (L c a) r) (p : Red (K c k flip b (Tag.z c b)) r) :
    ∃ w : Closed, Beta b (closedIn w) := by
  obtain ⟨w,q,e,d,u,_⟩ := toL (.inr rfl) p l
  rcases e with rfl|e
  · exact (Listed.groundOff off g (u.sound.trans d.sound.symm) (marked h)).elim
  obtain ⟨v,_,rfl⟩ := liftEnd e
  exact Tag.zClosed (fun k => keep k) (d.sound.trans u.sound.symm)

theorem split (h : Common c k flip) (f : Fixed (classifier c) X) (off : ¬ Stages.Listed c X) :
    Split (lam (body c)) (lam (alt c k flip)) X := by
  intro A a b r ga gb l p
  rw [outL] at l
  rw [reading] at p
  obtain ⟨w,q,e,d,u,lt⟩ := toL (.inl rfl) p l
  rcases e with rfl|e
  · obtain ⟨v,t⟩ := found h off ga l p
    exact ⟨Listed.restore f ga ⟨v,u.sound.trans (d.sound.symm.trans t)⟩,
      Listed.restore f gb ⟨v,t⟩,q,u,d,lt⟩
  · exact (Listed.literalOff off gb (d.sound.trans u.sound.symm) e).elim

end FrontierResearch.FixedTraces.Bridge
