import FrontierResearch.GuardedOccurrences.Basic

/-! A literal test outside guarded arguments. It concerns one index only.
    It is enough to be able to reach a clear term again after any reduction. -/
namespace FrontierResearch.GuardedOccurrences.Cut
open T Factor BohmView BohmSeed Bohm Tail Recurrence Probes FiniteIterates Basic FiniteSections.Live
open Injective (it itSub itAdd itCongr)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {A B : Type} {i j k : Nat} {C F X Y : Closed} {e : Program}
variable {m n p : T A} {x y : A} {P : A → Prop}

open FiniteSections.Tag (changed cong)
variable {f : A → B} {g : Nat → B} {l : T B} {c : T Unit}

def Clear (C : Closed) (e : Program) (i : Nat) {A : Type} : T A → Prop
  | var _ => True
  | lam u => Clear C e i u
  | app l r => app l r ≠ seed e i ∧ Clear C e i l ∧ (l = closedIn C ∨ Clear C e i r)

def Avoid (C : Closed) (e : Program) (i : Nat) (X : Closed) : Prop :=
  ∀ Y, Red X Y → ∃ Z, Red Y Z ∧ Clear C e i Z

theorem Avoid.move (h : Avoid C e i X) (d : Beta Y X) : Avoid C e i Y := by
  intro V a
  obtain ⟨_,p,q⟩ := churchRosser.mp (a.sound.symm.trans d)
  obtain ⟨_,t,b⟩ := h _ q
  exact ⟨_,p.trans t,b⟩

theorem lacks (h : Rigid m) : Lacks e i m := by
  induction m with
  | var => trivial
  | lam _ ih => exact ih (fun p => lam.inj (h (.lam p)))
  | app _ _ l r =>
    refine ⟨?_,l (fun p => (app.inj (h (.app p (.refl _)))).1),
      r (fun p => (app.inj (h (.app (.refl _) p))).2)⟩
    intro q
    rw [q] at h
    have d := h (.root (.refl _) (.refl _))
    cases d

theorem carry (u : Guard C) (h : Track e i f g m l) (w : Clear C e i m)
    {Q : B → Prop} (d : ∀ x, Q (f x)) : Safe C Q l := by
  induction h with
  | token => exact (w.1 rfl).elim
  | sym x => exact d x
  | abs _ ih =>
    apply ih w (Q := allow Q)
    intro x
    cases x with
    | none => trivial
    | some x => exact d x
  | ap p _ s t =>
    refine ⟨s w.2.1 d,?_⟩
    rcases w.2.2 with a | b
    · rw [a] at p
      exact .inl ((noMarks p (lacks u.lift)).trans (closedRen _ _))
    · exact .inr (t b d)

def At (C F : Closed) (c : T Unit) (k : Nat) :=
  Hidden C (useAt c (it (closedIn F) k (var ())))

theorem cut (g : Guard C) (h : Avoid C (compile F) i (useAt c (sol F i))) :
    ∃ k, At C F c (k+1) := by
  obtain ⟨_,p,r⟩ := h _ .refl
  have m : Track (compile F) i Empty.elim id (useAt c (sol F i))
      (useAt c (readSeed F i (var 0))) :=
    trackSub (fun _ => tracked _ _) _
  obtain ⟨_,d,k,q⟩ := m.red p
  have t := q _ (nestChain _ _ (openPack (var ())) (Nat.le_refl k))
  rw [changed,readSeedSub,sub,Nat.sub_zero] at t
  have y := (cong c (OpenProbe.Cut.power F i k (var ()))).symm.trans t
  have a : Safe C (fun _ => False) _ := carry g d r (fun x => nomatch x)
  exact ⟨k,Hidden.move ((Hidden.subst ⟨_,.refl,a⟩ _)) g y⟩

theorem usePower (h : At C F c k) (z : T A) :
    Hidden C (useAt c (it (closedIn F) k z)) := by
  have t := Hidden.subst h (fun _ => z)
  rw [changed,itSub,closedSub,sub] at t
  exact t

theorem higher (h : At C F c k) (d : k ≤ i) (z : T A) :
    Hidden C (useAt c (it (closedIn F) i z)) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le d
  rw [Nat.add_comm,splitIt]
  exact usePower h _

end FrontierResearch.GuardedOccurrences.Cut
