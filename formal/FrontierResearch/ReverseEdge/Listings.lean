import FrontierResearch.ReverseEdge.Programs

/-! Enumerate generator pairs up to conversion. Invalid certificates give the identity equation. -/
namespace FrontierResearch.ReverseEdge.Listings
open T Factor Data D Histories FiniteSections RawChange.Ground Powers
set_option autoImplicit false
variable {A : Type} {i j k n : Nat} {C E F G H Q R U V W X Y Z u v x y : Closed} {q : Nat → Closed}
local infixl:70 " ·ₗ " => T.app

open _root_.FrontierResearch.ReverseEdge.Links (Written Common Edge Gamma)
variable {g h : Rel} {f : D → D}

def Sound (g : Rel) (f : D → D) :=
  ∀ d, ∃ a b, f d = syntaxOf (a ·ₗ b) ∧ Gen g a b
def Produces (f : D → D) (x y : Closed) :=
  ∃ d a b, f d = syntaxOf (a ·ₗ b) ∧ Beta a x ∧ Beta b y

def Lists (g : Rel) :=
  ∃ f, Build f ∧ Sound g f ∧ ∀ {x y}, g x y → Produces f x y

theorem mapSound (s : Sound g f) (e : ∀ {x y}, g x y → h x y) : Sound h f := by
  intro d
  obtain ⟨a,b,w,t⟩ := s d
  exact ⟨a,b,w,least (generated h) (fun x => .add (e x)) t⟩

theorem split (u : Lists g) (v : Lists h) : Lists (fun a b => g a b ∨ h a b) := by
  obtain ⟨f,j,s,c⟩ := u
  obtain ⟨k,m,t,e⟩ := v
  refine ⟨fun d => pick (l d) (f (r d)) (k (r d)),
    .casesD (.left .input) (j.after (.right .input)) (m.after (.right .input)),?_,?_⟩
  · intro d
    dsimp only
    cases l d with
    | z => exact mapSound (h := fun a b => g a b ∨ h a b) s (fun h => .inl h) (r d)
    | p _ _ => exact mapSound (h := fun a b => g a b ∨ h a b) t (fun h => .inr h) (r d)
  · rintro x y (w|w)
    · obtain ⟨d,a,b,r,q⟩ := c w
      exact ⟨p z d,a,b,r,q⟩
    · obtain ⟨d,a,b,r,q⟩ := e w
      exact ⟨p (p z z) d,a,b,r,q⟩

open Programs (op a b Correct)

def Mode (J : Closed) (ts : List Closed) (x y : Closed) :=
  ∃ i, let F := J ·ₗ Interpret.term i
       Menu.SameOn (Generator.pad F AllPoints.U) (BohmSeed.tag 1 :: ts) ∧
       Injective.Periodic F x ∧ Injective.Periodic F y

theorem mode (J : Closed) (ts : List Closed) : Lists (Mode J ts) := by
  obtain ⟨test,h,u⟩ := Programs.check J ts
  let ok := fun d => test (p (l d) (syntaxOf ident)) (r d)
  let out := fun d => pick (ok d) (syntaxOf (a (l d) ·ₗ b (l d))) (syntaxOf (ident ·ₗ ident))
  have c : Build ok := h.two (.pair (.left .input) (.fixed _)) (.right .input)
  refine ⟨out,.casesD c ((Build.pair Programs.leftCode Programs.rightCode).after (.left .input))
    (.fixed _),?_,?_⟩
  · intro d
    unfold out
    cases j : ok d with
    | z => exact ⟨a (l d),b (l d),rfl,.add ⟨l (l d),(u (l d) ident).mpr ⟨r d,j⟩⟩⟩
    | p _ _ => exact ⟨ident,ident,rfl,.base .refl⟩
  · rintro x y ⟨i,m,w,t⟩
    obtain ⟨j,v⟩ := Interpret.covers x
    obtain ⟨k,r⟩ := Interpret.covers y
    let d := p i (p j k)
    have pass : Correct J ts d :=
      ⟨m,Injective.periodicCongr .refl v.symm w,Injective.periodicCongr .refl r.symm t⟩
    obtain ⟨s,e⟩ := (u d ident).mp pass
    refine ⟨p d s,_,_,?_,v,r⟩
    simp only [out,ok,l,Data.r,e,pick]; rfl

theorem edges (ts : List Closed) : Lists (Edge ts) := by
  have h : Edge ts = fun a b => Mode Codes.driver ts a b ∨ Mode ident ts a b := by
    funext x y
    apply propext
    constructor
    · rintro ⟨F,⟨i,rfl|rfl⟩,e⟩
      · exact .inl ⟨i,e⟩
      · exact .inr ⟨i,e⟩
    · rintro (⟨i,e⟩|⟨i,e⟩)
      · exact ⟨_,⟨i,.inl rfl⟩,e⟩
      · exact ⟨_,⟨i,.inr rfl⟩,e⟩
  rw [h]
  exact split (mode _ _) (mode _ _)

end FrontierResearch.ReverseEdge.Listings
