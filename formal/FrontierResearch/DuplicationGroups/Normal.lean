import FrontierResearch.DuplicationGroups.Unary

/-! Even an open argument cannot make a C022 call have a full normal
    form. To reduce to closed arguments, specialize each remaining free
    name by a constant function with enough binders for the finite form. -/
namespace FrontierResearch.DuplicationGroups.Normal
open T Factor Bohm BohmSeed Recurrence Stages
open FrontierResearch.Canonical (outer inner box)
local infixl:70 " ·ₗ " => T.app
variable {A B : Type} {m n : T A} {c : Stages.Data}

def tower {A : Type} : Nat → T A
  | 0 => I
  | i+1 => const (tower i)

theorem tall (n : Nat) : normal (tower n : T A) = true := by
  induction n with
  | zero => rfl
  | succ n ih => rw [tower,const,normal,normalRen]; exact ih

theorem lift (n : Nat) (f : A → B) : ren f (tower n) = tower n := by
  induction n generalizing A B with
  | zero => rfl
  | succ n ih =>
    rw [tower,tower,const,ren,renRen,const,ih,ih]

def Safe (limit : Nat) (t : T A) :=
  (∃ x, t = var x) ∨ ∃ k, limit ≤ k ∧ t = tower k

def Head (budget : Nat) (t : T A) :=
  absHead t = false ∨ ∃ k, budget ≤ k ∧ t = tower k

theorem enough {s : A → T B} {limit : Nat} (h : normal m = true)
    (big : nodes m ≤ limit) (a : ∀ x, Safe limit (s x)) :
    ∃ t, Beta (sub s m) t ∧ normal t = true ∧
      (absHead m = false → Head (limit - nodes m) t) := by
  induction m generalizing B with
  | var x =>
    rcases a x with ⟨_,e⟩ | ⟨k,l,e⟩
    · rw [sub,e]; exact ⟨_,.refl,rfl,fun _ => .inl rfl⟩
    · rw [sub,e]; exact ⟨_,.refl,tall _,fun _ => .inr ⟨k,by omega,rfl⟩⟩
  | lam b ih =>
    have ok : ∀ x, Safe limit (up s x) := by
      rintro (_|x)
      · exact .inl ⟨_,rfl⟩
      rcases a x with ⟨_,e⟩ | ⟨k,l,e⟩
      · rw [up,e]; exact .inl ⟨_,rfl⟩
      · rw [up,e,lift]; exact .inr ⟨_,l,rfl⟩
    obtain ⟨_,g,k,_⟩ := ih h (by rw [nodes] at big; omega) ok
    exact ⟨_,.lam g,k,by intro u; cases u⟩
  | app m n il ir =>
    rw [nodes] at big ⊢
    obtain ⟨g,h'⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨f,h⟩ := Bool.and_eq_true_iff.mp g
    obtain ⟨t,l,d,v⟩ := il h (by omega) a
    obtain ⟨u,r,b,_⟩ := ir h' (by omega) a
    rcases v (by simpa using f) with k | ⟨j,p,rfl⟩
    · exact ⟨_,.app l r,by rw [normal,k,d,b]; rfl,fun _ => .inl rfl⟩
    · cases j with
      | zero => omega
      | succ j =>
        exact ⟨_,(Beta.app l r).trans (constApply _ _),tall _,fun _ => .inr ⟨_,by omega,rfl⟩⟩

theorem close (h : normal n = true) (d : Beta m n) :
    ∃ (s : A → Closed) (t : Closed), normal t = true ∧ Beta (sub s m) t := by
  let s : A → Closed := fun _ => tower (nodes n)
  obtain ⟨t,b,k,_⟩ := enough h (Nat.le_refl _) (s := s)
    (fun _ => .inr ⟨_,Nat.le_refl _,rfl⟩)
  exact ⟨s,t,k,(Context.applySub d _).trans b⟩

theorem hiddenNF (d : Views.Dark m) (l : Red m n) (h : normal n = true) : False := by
  have p := Views.current (Views.darker d l)
  have f : absHead n = false := by
    cases n with
    | lam => exact (p.1 _ rfl).elim
    | _ => rfl
  obtain ⟨_,a⟩ := (BohmView.fullSee h).headed (BohmView.fullHead h f)
  exact p.2 _ a

theorem applied {X N : Closed} (h : normal N = true) (b : Beta (outer c ·ₗ X) N) : False := by
  have k := (FrontierResearch.Canonical.expose c X).par.sound.symm.trans b
  obtain ⟨_,l,r⟩ := churchRosser.mp k
  cases Rigid.eq (normalRigid h) r
  obtain ⟨_,a,rfl⟩ := Shorten.readBox (X := inner c X) l
  rw [inner,outBody] at a
  obtain ⟨_,rfl,v⟩ := Shorten.binder a
  rw [normal,normal,normalRen,normal] at h
  exact hiddenNF (Exclusion.hidden _ _ _ _) v (Bool.and_eq_true_iff.mp h).2

theorem bare {N : Closed} (h : normal N = true) (b : Beta (outer c) N) : False := by
  obtain ⟨_,l,r⟩ := churchRosser.mp b
  cases Rigid.eq (normalRigid h) r
  obtain ⟨a,rfl,_⟩ := Shorten.binder l
  have s : ∀ x, Safe (nodes a) (plug (tower (nodes a) : Closed) x) := by
    rintro (_|x)
    · exact .inr ⟨_,Nat.le_refl _,rfl⟩
    · cases x
  obtain ⟨_,d,h',_⟩ := enough (m := a) h (Nat.le_refl _) s
  exact applied h' ((Beta.app b .refl).trans (Beta.root.trans d))

theorem noNormal (c : Stages.Data) : Unary.NoNormal (outer c) := by
  constructor
  · intro A t h d
    obtain ⟨s,u,k,v⟩ := close h d
    rw [closedSub,closedSelf] at v
    exact bare k v
  · intro A z t h d
    obtain ⟨s,u,k,v⟩ := close h d
    rw [sub,closedSub,closedSelf] at v
    exact applied k v

end FrontierResearch.DuplicationGroups.Normal
