import FrontierResearch.Directed.Separate

/-! One classifier has no fixed end. Another has all ends fixed and a
    nonzero bound. A bound for every representative would be impossible. -/
namespace FrontierResearch.Directed.Control
open T Stages Budget Project Separate
local infixl:70 " ·ₗ " => T.app
variable {X Y : Closed} {c : Data}

theorem vacant (h : Payload.Excludes c) : Covers c (End c) 0 := by
  refine ⟨fun _ t => t,?_⟩
  rintro _ ⟨k,rfl|rfl⟩ f
  · exact ((h k).1 f).elim
  · exact ((h k).2 f).elim

theorem noFixedEnd (s d t : Closed) :
    Infinite (classifier ⟨const ident,s,d,t⟩) :=
  infinite (vacant (Payload.constantList s d t))

/-- With e,s,d identities, the two auxiliary terms are independent of t.
    Tie t to the literal output with payload t by ordinary self-application. -/
def setup (t : Closed) : Data := ⟨ident,ident,ident,t⟩
def program : Closed :=
  let arg : Shorten.Template := var (some none)
  let f := ren (Option.map some) (F (setup ident))
  let g := ren (Option.map some) (G (setup ident))
  lam (lam (f ·ₗ arg ·ₗ (var none ·ₗ arg) ·ₗ (g ·ₗ arg)))

theorem run (t : Closed) : Red (program ·ₗ t) (Shorten.out (body (setup t)) t) := by
  rw [outBody]
  apply Red.trans Generator.fire
  simp only [sub,dropOuter,up,plug]
  exact .refl

def anchor := FrontierResearch.point program
def live := setup anchor
def pool (Z : Closed) := End live Z ∨ Z = anchor

theorem atAnchor : Beta anchor (Shorten.out (body live) anchor) :=
  (pointFixed program).symm.trans (run anchor).sound

theorem fixedAnchor : Fixed (classifier live) anchor := Beta.root.trans atAnchor.symm

theorem idStep (h : Par X Y) : Par (ident ·ₗ X) Y :=
  Par.root (Par.var none) h

theorem tower (k : Nat) : Par (index live k) anchor := by
  induction k with
  | zero => exact .refl _
  | succ _ ih => exact idStep ih

theorem compress (h : pool X) : Par X anchor := by
  rcases h with ⟨k,rfl|rfl⟩ | rfl
  · exact idStep (tower k)
  · exact idStep (idStep (tower k))
  · exact .refl _

theorem everyEnd (h : End live X) : Fixed (classifier live) X :=
  Payload.fixedOfBeta fixedAnchor (compress (.inl h)).sound.symm

theorem bounded : ∃ b, Covers live pool (b+1) := by
  obtain ⟨i,t,l,r⟩ := compareIff.mp atAnchor
  exact ⟨i,fun Z z => .inl z,fun Z z _ => ⟨anchor,.inr rfl,t,.more (compress z) l,r⟩⟩

theorem nonzero : ¬ Covers live pool 0 := by
  intro h
  have e : End live (entry live 0) := ⟨0,.inl rfl⟩
  obtain ⟨U,_,t,l,r⟩ := h.step _ (.inl e) (everyEnd e)
  cases l
  rw [outBody] at r
  obtain ⟨_,a,_⟩ := Shorten.binder r
  cases a

theorem fixedListInfinite : Infinite (classifier live) := by
  obtain ⟨_,h⟩ := bounded
  exact infinite h

theorem impossible {b : Nat} {B : Closed → Prop}
    (h : Covers c B b) (all : ∀ X, Fixed (classifier c) X → B X) : False :=
  outside h (all (fresh c b) (Delay.fixed _ _)) .refl

end FrontierResearch.Directed.Control
