import FrontierResearch.ZeroReturn.Returns

/-! Even the map can be chosen after seeing the test input.
    Here the target is one label and there are only two data equations. -/
namespace FrontierResearch.ZeroReturn.Interpolation
open T Data D Histories Factor SwapLabels Projection
open _root_.FrontierResearch.ZeroReturn.Probes
open DeedBox.Missed (ClosedUnder)
open Injective (box fst snd subBox boxCongr fstBox sndBox)
local infixl:70 " ·ₗ " => T.app
variable {A B : Closed → Prop} {X Y C M : Closed}

theorem bothTest (a : Histories.Search A) (b : Histories.Search B) :
    Histories.Search (fun x => A x ∧ B x) := by
  obtain ⟨f,h,u⟩ := a
  obtain ⟨g,k,v⟩ := b
  let check := fun x d => pick (f x (l d)) (g x (r d)) (p z z)
  refine ⟨check,.casesD (h.two (.left .input) (.left (.right .input)))
    (k.two (.left .input) (.right (.right .input))) (.fixed _),?_⟩
  intro x
  dsimp only
  rw [u,v]
  constructor
  · rintro ⟨⟨i,e⟩,⟨j,t⟩⟩
    exact ⟨p i j,by simp only [check,l,r,e,t]; rfl⟩
  · rintro ⟨d,e⟩
    cases t : f (syntaxOf x) (l d) with
    | z => unfold check at e; rw [t] at e; exact ⟨⟨_,t⟩,⟨_,e⟩⟩
    | p _ _ => unfold check at e; rw [t] at e; cases e

theorem pin (x y : Closed) : Histories.Search (fun h => Beta (h ·ₗ x) y) :=
  ⟨fun h d => comparison.verify (p (p (p h (syntaxOf x)) (syntaxOf y)) d),
    comparison.build.after (.pair (.pair (.pair (.left .input) (.fixed _))
      (.fixed _)) (.right .input)),fun _ => comparison.correct _ _⟩

theorem someMap (s : Histories.Search A) (c : ClosedUnder A) (F G : Closed) :
    Histories.Search (fun x => ∃ h, A h ∧ ∃ y : Closed, Beta (h ·ₗ (F ·ₗ x)) (G ·ₗ y)) := by
  obtain ⟨f,k,u⟩ := s
  let code := fun d => syntaxOf (Interpret.term d)
  let check := fun x d => pick (f (code (l d)) (l (r d)))
    (comparison.verify (p (p (p (code (l d)) (p (syntaxOf F) x))
      (p (syntaxOf G) (code (l (r (r d)))))) (r (r (r d))))) (p z z)
  have b : Build (fun t => code (l (r t))) := Interpret.codeBuild.after (.left (.right .input))
  have v : Build (fun t => code (l (r (r (r t))))) :=
    Interpret.codeBuild.after (.left (.right (.right (.right .input))))
  refine ⟨check,.casesD (k.two b (.left (.right (.right .input))))
    (comparison.build.after (.pair (.pair (.pair b (.pair (.fixed _) (.left .input)))
      (.pair (.fixed _) v)) (.right (.right (.right (.right .input))))))
    (.fixed _),?_⟩
  intro x
  constructor
  · rintro ⟨h,m,y,e⟩
    obtain ⟨i,a⟩ := Interpret.covers h
    obtain ⟨j,w⟩ := Interpret.covers y
    obtain ⟨d,t⟩ := (u _).mp (c a.symm m)
    obtain ⟨d',t'⟩ := (comparison.correct _ _).mp
      ((Beta.app a .refl).trans (e.trans (Beta.app .refl w.symm)))
    exact ⟨p i (p d (p j d')),by simp only [check,l,r,code,t]; exact t'⟩
  · rintro ⟨d,t⟩
    cases a : f (code (l d)) (l (r d)) with
    | z =>
      unfold check at t
      rw [a] at t
      exact ⟨Interpret.term (l d),(u _).mpr ⟨_,a⟩,Interpret.term (l (r (r d))),
        (comparison.correct _ _).mpr ⟨r (r (r d)),t⟩⟩
    | p _ _ => unfold check at t; rw [a] at t; cases t

abbrev Pair := Closed × Closed
structure Request where
  C : Closed
  first : Pair
  second : Pair

def atPair (C : Closed) (p : Pair) (h : Closed) :=
  Beta (h ·ₗ out C p.1 p.2) (label C p.1 p.2)
def pins (r : Request) (h : Closed) :=
  atPair r.C r.first h ∧ atPair r.C r.second h
def anyLabel (C X : Closed) := ∃ u v, Beta X (label C u v)
def localAt (r : Request) (X : Closed) := ∃ h, pins r h ∧ anyLabel r.C (h ·ₗ X)
def either (r : Request) (x : Closed) :=
  localAt r (probe x) ∨ localAt r (Slots.L ·ₗ probe x)

def labels (C : Closed) := lam (ren some C ·ₗ box (fst (var none)) (snd (var none)))

theorem read (C Y : Closed) : Beta (labels C ·ₗ Y) (label C (fst Y) (snd Y)) := by
  apply Beta.trans Beta.root
  rw [sub,cancel,subBox]; exact .refl

theorem labelIff (C X : Closed) :
    anyLabel C X ↔ ∃ y : Closed, Beta X (labels C ·ₗ y) := by
  constructor
  · rintro ⟨a,b,e⟩
    exact ⟨box a b,e.trans ((read _ _).trans
      (Beta.app .refl (boxCongr (fstBox _ _) (sndBox _ _)))).symm⟩
  · rintro ⟨y,e⟩
    exact ⟨_,_,e.trans (read C y)⟩

variable {r : Request} {x : Closed}

theorem stable (e : Beta X Y) (m : localAt r X) : localAt r Y := by
  obtain ⟨h,k,a,b,f⟩ := m
  exact ⟨h,k,a,b,(Beta.app .refl e.symm).trans f⟩

theorem localTest (r : Request) (F : Closed) :
    Histories.Search (fun x => localAt r (F ·ₗ x)) := by
  have s : Histories.Search (pins r) := bothTest (pin _ _) (pin _ _)
  have k : ClosedUnder (pins r) := fun {_ _} e h =>
    ⟨(Beta.app e.symm .refl).trans h.1,(Beta.app e.symm .refl).trans h.2⟩
  simp only [localAt,labelIff]
  exact someMap s k _ _

theorem bothMiss (m : ∃ a b, ¬ localAt r (Slots.enc a b)) :
    Search.Avoid (either r) := by
  obtain ⟨a,b,d⟩ := m
  have s : Histories.Search (fun x => localAt r (probe x)) := by
    have e : (fun x => localAt r (probe x)) = fun x => localAt r (form ·ₗ x) := by
      funext x
      exact propext ⟨stable (formApply _).symm,stable (formApply _)⟩
    rw [e]
    exact localTest _ _
  have t : Histories.Search (fun x => localAt r (Slots.L ·ₗ probe x)) := by
    have e : (fun x => localAt r (Slots.L ·ₗ probe x)) =
        fun x => localAt r (compose Slots.L form ·ₗ x) := by
      funext x
      have z := (comp Slots.L form x).trans (Beta.app .refl (formApply _))
      exact propext ⟨stable z.symm,stable z⟩
    rw [e]
    exact localTest _ _
  exact Search.union
    (Search.avoidable s (box a b) (fun _ e h => d (stable ((cong e).trans (cover _ _)) h)))
    (Search.avoidable t (box b a) (fun _ e h => d (stable
      ((Beta.app .refl ((cong e).trans (cover _ _))).trans (Slots.swap _ _)) h)))

theorem allLocal (a : Search.Avoid B) :
    (∀ x, OpenLabels.Wait.Zero x → ¬ B x → either r x) ↔
      ∀ u v, localAt r (Slots.enc u v) := by
  constructor
  · intro f u v
    apply Classical.byContradiction
    intro n
    obtain ⟨x,z,m⟩ := Search.zeroMiss (Search.union a (bothMiss (r := r) ⟨u,v,n⟩))
    exact m (.inr (f x z (fun p => m (.inl p))))
  · exact fun h _ _ _ => .inl (h _ _)

end FrontierResearch.ZeroReturn.Interpolation
