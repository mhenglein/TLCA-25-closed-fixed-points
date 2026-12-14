import FrontierResearch.FixedTraces.Select
import FrontierResearch.DeedBox.Missed

/-! At finite count all ordinary tagged solutions lie in one listed
    class. Unlisted fixed terms have a unique preimage. -/
namespace FrontierResearch.FixedTraces.Listed
open T Stages Demand Descent
set_option autoImplicit false
local infixl:70 " ·ₗ " => T.app
variable {c : Data} {X U W : Closed} {A : Type} {m p : T A}

theorem transfer {F : Closed} (h : Fixed F U) (e : Beta U W) : Fixed F W :=
  (Beta.app .refl e.symm).trans (h.trans e)

theorem same {F : Closed} (fin : ¬ Infinite F) {M : Closed → Closed} {t : Body}
    (repr : ∀ x, Beta (sub (plug x) t) (M x)) (fixed : ∀ x, Fixed F (M x)) (a b : Closed) :
    Beta (M a) (M b) := by
  have h (x) : Beta (lam t ·ₗ x) (M x) := Beta.root.trans (repr x)
  exact (h a).symm.trans ((DeedBox.Missed.constantFamily fin
    (fun x => transfer (fixed x) (h x).symm) a b).trans (h b))

def seed (c : Data) (y : Closed) := Head.tagged (lam (body c)) y

theorem constant (fin : ¬ Infinite (classifier c)) (a b : Closed) :
    Beta (seed c a) (seed c b) :=
  DeedBox.Missed.constantFamily fin (H := Head.loop (lam (body c)) ·ₗ Head.loop (lam (body c)))
    (fun y => Head.taggedFixed (lam (body c)) y) a b

theorem occurs (fin : ¬ Infinite (classifier c)) (a : Closed) :
    Stages.Listed c (seed c a) := by
  apply Classical.byContradiction
  intro h
  have not0 : ¬ Stages.Listed c (Shorten.state (body c) 0) := by
    rintro ⟨k,l⟩
    exact h ⟨k,l.imp (fun e => (constant fin a _).trans e) (fun e => (constant fin a _).trans e)⟩
  obtain ⟨_,l,r⟩ := churchRosser.mp (constant fin (witness 0) (witness 1))
  exact Shorten.separate (b := body c) Nat.zero_ne_one (fun _ => Payload.shorten not0) l r

theorem unique (h : Fixed (classifier c) X) (off : ¬ Stages.Listed c X) :
    Back (lam (body c)) X := by
  intro y e
  have b : Beta (Shorten.out (body c) X) (Shorten.out (body c) y) :=
    Beta.root.symm.trans (h.trans (e.symm.trans Beta.root))
  obtain ⟨_,u,v⟩ := churchRosser.mp b
  obtain ⟨_,l,r,_⟩ := Payload.shorten off u v
  exact r.sound.trans l.sound.symm

theorem binder (h : Fixed (classifier c) X) : ∃ b, Red X (lam b) := by
  have e : Beta X (Shorten.out (body c) X) := h.symm.trans Beta.root
  rw [outBody] at e
  obtain ⟨_,l,r⟩ := churchRosser.mp e
  obtain ⟨_,rfl,_⟩ := Shorten.binder r
  exact ⟨_,l⟩

theorem groundOff (off : ¬ Stages.Listed c X) (g : Ground X m) (e : Beta m p)
    (listed : ∀ s : A → Closed, Stages.Listed c (sub s p)) : False := by
  obtain ⟨s,a⟩ := g
  have k := a.symm.trans (inst s e)
  obtain ⟨i,q⟩ := listed s
  exact off ⟨i,q.imp (fun u => k.trans u) (fun u => k.trans u)⟩

theorem literalOff (off : ¬ Stages.Listed c X) (g : Ground X m)
    (e : Beta m p) (t : Select.Literal c p) : False := by
  apply groundOff off g e
  obtain ⟨w,h,rfl⟩ := Select.liftEnd t
  intro s
  rwa [Bohm.closedSub,Bohm.closedSelf]

theorem restore (h : Fixed (classifier c) X) (g : Ground X m)
    (closed : ∃ w : Closed, Beta m (Bohm.closedIn w)) : ∃ b, Red m (lam b) := by
  obtain ⟨w,k⟩ := closed
  obtain ⟨s,t⟩ := g
  have u := inst s k
  rw [Bohm.closedSub,Bohm.closedSelf] at u
  obtain ⟨_,d⟩ := binder (transfer h (t.symm.trans u))
  obtain ⟨_,l,r⟩ := churchRosser.mp (k.trans (d.map (f := ren Empty.elim)
    (fun e => e.rename _)).sound)
  rw [ren] at r
  obtain ⟨_,rfl,_⟩ := Shorten.binder r
  exact ⟨_,l⟩

end FrontierResearch.FixedTraces.Listed
