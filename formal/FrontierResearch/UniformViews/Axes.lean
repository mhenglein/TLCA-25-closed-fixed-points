import FrontierResearch.UniformViews.Expose

/-! If a change is visible on both axes, one axis reads its input through the fixed entry on the other axis. -/
namespace FrontierResearch.UniformViews.Axes
open T Factor BohmView BohmSeed Bohm Probes VisibleRecursion Dilation Spine Expose
open Injective (it itSub itAdd itCongr)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {A B : Type} {m p q : T A} {x y : A} {k j n : Nat}
variable {F S H X Y Z : Closed}

def UniversalAt (S : Closed) (k : Nat) :=
  ∀ y : Closed, ∃ p, Stack S k p ∧ Beta p y

def Switches (G : Closed → Closed) (k : Nat) :=
  ¬ Shows (G (pad omegaTerm k)) ∧ Shows (G (pad omegaTerm (k+1)))

variable {G : Closed → Closed}

theorem index (t : Switches G k) {m : T A} (a : Exposes m x j)
    (s : Closed → A → Closed) (d : ∀ z, s z x = z)
    (c : ∀ z, Beta (sub (s z) m) (G z)) : j = k := by
  have e (l : Nat) : Shows (G (pad omegaTerm l)) ↔ j < l :=
    (Spine.beta (c _).symm).trans (count a _ (d _))
  have l : ¬ j < k := fun h => t.1 ((e k).mpr h)
  have r := (e _).mp t.2
  omega

theorem sectionAt (t : Switches G k) {m : T A} (a : Exposes m x j)
    (s : Closed → A → Closed) (d : ∀ z, s z x = z)
    (c : ∀ z, Beta (sub (s z) m) (G z)) (z : Closed) :
    Beta (G (pad z k)) z := by
  obtain rfl := index t a s d c
  exact (c _).symm.trans (call a _ (d _))

theorem useOther {m : T A} (a : Exposes m x k)
    (s : Closed → A → Closed) (d : ∀ z, s z x = X)
    (c : ∀ z, Beta (sub (s z) m) (G z))
    (b : ∀ z, Beta (G (pad z k)) z) : UniversalAt X k := by
  obtain ⟨_,r,g⟩ := a
  intro y
  have h := g.instantiate (s (pad y k))
  rw [sub,d] at h
  exact ⟨_,h,(subRed _ r).sound.symm.trans ((c _).trans (b _))⟩

def Written (G : Closed → Closed) :=
  ∃ m : T Unit, ∀ x, Beta (sub (fun _ => x) m) (G x)

theorem transition (a : Written G) (b : Shows (G X)) (d : ¬ Shows (G Y)) :
    ∃ k, Switches G k := by
  obtain ⟨m,e⟩ := a
  obtain ⟨_,k,r⟩ := varied ((Spine.beta (e X)).mpr b) (fun h => d ((Spine.beta (e Y)).mp h))
  have u (j : Nat) : Shows (G (pad omegaTerm j)) ↔ k < j :=
    (Spine.beta (e _).symm).trans (count r _ rfl)
  exact ⟨k,fun h => Nat.lt_irrefl k ((u _).mp h),(u _).mpr (by omega)⟩

theorem sectionOf (a : Written G) (t : Switches G k) (z : Closed) :
    Beta (G (pad z k)) z := by
  obtain ⟨m,e⟩ := a
  obtain ⟨_,_,r⟩ := varied ((Spine.beta (e _)).mpr t.2)
    (fun h => t.1 ((Spine.beta (e _)).mp h))
  exact sectionAt t r (fun u _ => u) (fun _ => rfl) e z

theorem switch {m : T Bool} (l : Switches (fun u => sub (fill u Y) m) k)
    (r : Switches (fun u => sub (fill X u) m) k) :
    UniversalAt X k ∨ UniversalAt Y k := by
  have p : Written (fun u => sub (fill u Y) m) := by
    refine ⟨sub (fill (var ()) (closedIn Y)) m,fun _ => ?_⟩
    rw [subFill,sub,closedSub,closedSelf]
    exact .refl
  have q : Written (fun u => sub (fill X u) m) := by
    refine ⟨sub (fill (closedIn X) (var ())) m,fun _ => ?_⟩
    rw [subFill,sub,closedSub,closedSelf]
    exact .refl
  obtain ⟨x,j,a⟩ := varied l.2 l.1
  cases x with
  | false =>
    obtain rfl := index l a (fun u => fill u Y) (fun _ => rfl) (fun _ => .refl)
    exact .inl (useOther a (fun u => fill X u) (fun _ => rfl) (fun _ => .refl) (sectionOf q r))
  | true =>
    obtain rfl := index r a (fun u => fill X u) (fun _ => rfl) (fun _ => .refl)
    exact .inr (useOther a (fun u => fill u Y) (fun _ => rfl) (fun _ => .refl) (sectionOf p l))

theorem noBare (S : Closed) : ¬ UniversalAt S 0 := by
  intro h
  obtain ⟨_,b,g⟩ := h omegaTerm
  obtain ⟨_,c,d⟩ := h ident
  cases b
  cases c
  exact omegaNotI (g.symm.trans d)

end FrontierResearch.UniformViews.Axes
