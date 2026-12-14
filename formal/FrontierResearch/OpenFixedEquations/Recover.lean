import FrontierResearch.OpenFixedEquations.Generic
import FrontierResearch.ClosedChoices.Orbit

/-! A rigid Ω may be replaced by a closed term after reading the
tagged expression. Edits inside either half can change its two closed fields. -/
namespace FrontierResearch.OpenFixedEquations.Recover
open T Factor BohmSeed Bohm Recurrence Probes Engine Parse OpenFixedEquations.Choices
set_option autoImplicit false
variable {A : Type} {i j k n : Nat} {C E F G H Q R U V W X Y Z u v x y : Closed} {q : Nat → Closed}
local infixl:70 " ·ₗ " => T.app

open ClosedChoices.Orbit (separate)
open Address (inertRen omegaInert)
variable {B : Type} {m : T A} {a : T B} {z : B} {s t : A → T B} {e : Reading} {b : T B}

def Good (e : Reading) (z : B) (a : T B) := ∃ v w, Beta a v ∧ Read e z v w

def Edit (s t : A → T B) := ∀ i, ((∃ y, s i = var y) ∧ t i = s i) ∨
  (s i = loopZero ∧ ∃ v : Closed, t i = closedIn v)

theorem plain (h : Edit s t) : Probes.inert s :=
  fun i => (h i).imp And.left And.left

theorem higher (h : Edit s t) : Edit (up s) (up t) := by
  rintro (_|i)
  · exact .inl ⟨⟨none,rfl⟩,rfl⟩
  rcases h i with ⟨⟨y,d⟩,k⟩|⟨v,w,g⟩
  · left; rw [up,up,k,d]; exact ⟨⟨some y,rfl⟩,rfl⟩
  right
  rw [up,up,v,g,renAsSub some (closedIn w),closedSub]
  exact ⟨rfl,w,rfl⟩

theorem normalSame (h : Edit s t) (p : sub s m = a) (n : normal a = true) :
    sub t m = a :=
  (normalUnchanged (s := s) (m := m) (t := t) (by rw [p]; exact n) (by
    intro i k
    rcases h i with d|d
    · exact d.2
    rw [d.1] at k; cases k)).trans p

theorem agree {u v : A → T B} (h : sub s m = sub t m)
    (k : ∀ i, s i = t i → u i = v i) : sub u m = sub v m := by
  induction m generalizing B with
  | var i => exact k i h
  | app _ _ l r =>
    obtain ⟨a,b⟩ := T.app.inj h
    rw [sub,sub,l a k,r b k]
  | lam _ ih =>
    apply congrArg T.lam
    apply ih (T.lam.inj h)
    rintro (_|i) f
    · rfl
    exact congrArg (ren some) (k i (Generator.renInj _ (fun _ _ => Option.some.inj) f))

theorem closedEdit (h : Edit s t) (d : sub s m = closedIn V) :
    ∃ w : Closed, sub t m = closedIn w := by
  let f : B → T B := fun _ => loopZero
  let g : B → Closed := fun _ => loopZero
  have v : sub s m = sub f (sub s m) := by rw [d,closedSub]
  rw [subSub] at v
  refine ⟨sub g (sub t m),?_⟩
  rw [closedIn,subSub,renSub]
  apply agree v
  intro i w
  rcases h i with ⟨⟨y,q⟩,_⟩|⟨_,x,c⟩
  · rw [q] at w; cases w
  rw [c,closedSub,closedSelf]; rfl

theorem split (h : Edit s t) (d : sub s m = a ·ₗ b) (n : a ·ₗ b ≠ loopZero) :
    ∃ u v, m = u ·ₗ v ∧ sub s u = a ∧ sub s v = b := by
  cases m with
  | var i =>
    rcases plain h i with ⟨_,v⟩|v
    · rw [sub,v] at d; cases d
    exact False.elim (n (d.symm.trans v))
  | lam => cases d
  | app l r => exact ⟨l,r,rfl,T.app.inj d⟩

theorem halfEdit {p : Key} (h : Edit s t) (d : sub s m = halfOf p (var z)) :
    ∃ q, sub t m = halfOf q (var z) := by
  rw [spread] at d
  obtain ⟨_,rfl⟩ := inertOp (plain h) d
  have d₁ := T.lam.inj d
  have h₁ := higher h
  obtain ⟨_,rfl⟩ := inertOp (plain h₁) d₁
  have d₂ := T.lam.inj d₁
  have h₂ := higher h₁
  obtain ⟨_,rfl⟩ := inertOp (plain h₂) d₂
  have h₃ := higher h₂
  obtain ⟨_,_,rfl,y,x⟩ := split h₃ (T.lam.inj d₂) (by intro k; cases k)
  obtain ⟨_,_,rfl,u,b⟩ := split h₃ x (by intro k; cases k)
  obtain ⟨_,_,rfl,v,a⟩ := split h₃ u (by intro k; cases k)
  obtain ⟨i,f⟩ := closedEdit h₃ a
  obtain ⟨j,g⟩ := closedEdit h₃ b
  refine ⟨(i,j),?_⟩
  rw [spread,sub,sub,sub,sub,normalSame h₃ y rfl,sub,sub,normalSame h₃ v rfl,f,g]

theorem packetEdit {p q : Key} (h : Edit s t) (d : sub s m = packet p q (var z)) :
    ∃ i j, sub t m = packet i j (var z) := by
  obtain ⟨_,_,rfl,u,v⟩ := split h d (by intro k; cases k)
  obtain ⟨_,_,rfl,a,b⟩ := split h u (by intro k; cases k)
  obtain ⟨i,f⟩ := halfEdit h a
  obtain ⟨j,g⟩ := halfEdit h b
  refine ⟨i,j,?_⟩
  rw [sub,sub,f,g,normalSame h v rfl]; rfl

theorem safeEdit (g : Read e z a b) (h : Edit s t) (p : sub s m = a) :
    Good e z (sub t m) := by
  induction g generalizing A with
  | @raw B z i ne =>
    rw [normalSame h p rfl]
    exact ⟨_,_,.refl,.raw ne⟩
  | token =>
    obtain ⟨_,_,w⟩ := packetEdit h p
    rw [w]; exact ⟨_,_,.refl,.token⟩
  | @discard B z a _ _ ih =>
    have r : Par (sub s m) a := by
      rw [p]
      have f : Par (const a ·ₗ var z) (sub (plug (var z)) (ren some a)) :=
        .root (.refl _) (.refl _)
      rw [cancel] at f; exact f
    obtain ⟨_,v,w⟩ := pullPar (plain h) r
    obtain ⟨b,c,u,j⟩ := ih h w
    exact ⟨b,c,(v.subst (fun _ => Par.refl _)).sound.trans u,j⟩
  | ap _ _ l r =>
    cases m with
    | var i =>
      rcases h i with ⟨⟨_,q⟩,_⟩|⟨_,v,w⟩
      · rw [sub,q] at p; cases p
      rw [sub,w]
      exact ⟨_,_,.refl,Parse.closed _⟩
    | lam => cases p
    | app a b =>
      obtain ⟨w,v⟩ := T.app.inj p
      obtain ⟨_,_,x,j⟩ := l h w
      obtain ⟨_,_,y,k⟩ := r h v
      exact ⟨_,_,.app x y,.ap j k⟩
  | bind _ ih =>
    obtain ⟨b,rfl⟩ := inertOp (plain h) p
    obtain ⟨_,_,v,w⟩ := ih (higher h) (T.lam.inj p)
    exact ⟨_,_,.lam v,.bind w⟩

theorem omegaArg (g : Read e z (loopZero ·ₗ a) b) : ∃ c, Read e z a c := by
  cases g with
  | ap _ p => exact ⟨_,p⟩

theorem recover (h : Edit s t) (p : Beta (loopZero ·ₗ sub s m) a)
    (g : Read e z a b) : Good e z (sub t m) := by
  obtain ⟨_,l,r⟩ := churchRosser.mp p
  obtain ⟨b,c,rfl,_,f,v⟩ := separate (inertRen omegaInert Empty.elim) l
  have q : Rigid (loopZero : T B) := inertRigid (s := fun _ : Unit => loopZero)
    (fun _ => .inr rfl) ()
  cases q.eq f
  obtain ⟨w,j,x⟩ := pullRed (plain h) v
  obtain ⟨_,c,_⟩ := Replay.along g r
  obtain ⟨_,d⟩ := omegaArg c
  obtain ⟨_,_,i,k⟩ := safeEdit d h x
  exact ⟨_,_,(subRed _ j).sound.trans i,k⟩

end FrontierResearch.OpenFixedEquations.Recover
