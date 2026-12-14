import FrontierResearch.TwoZeros

/-! Conditional A101 extraction for pairs. Both cutoffs concern the same w. -/
namespace FrontierResearch.CloudPilot25
open T Projection Data D Histories
open OneContext.Local (Hit stable positive full)
set_option autoImplicit false

def UnaryCutoff (w : Nat → Closed) :=
  ∀ P : Closed → Prop, Search P →
    (∀ {x y}, Beta x y → P x → P y) →
    (∃ x, ¬ P x) → ∃ N, ∀ i ≥ N, ¬ P (w i)

/-- A fragment of positive binary tests. The shared existential ranges over
    literal closed trees. Only the arguments need conversion invariance. -/
def Outside (H : Closed → Closed → Prop) (S : Closed → Prop)
    (l : List Closed) (x y : Closed) :=
  ∃ h, S h ∧ h ∉ l ∧ H h x ∧ H h y

def PairCutoff (w : Nat → Closed) :=
  ∀ (H : Closed → Closed → Prop) (S : Closed → Prop) (l : List Closed),
    Search S →
    (∃ f : D → D → D, Build (pack2 f) ∧
      ∀ h x : Closed, H h x ↔ ∃ d, f (syntaxOf (app h x)) d = z) →
    (∀ {h x y}, Beta x y → H h x → H h y) →
    (∃ x y, ¬ Outside H S l x y) →
    ∃ N, ∀ i ≥ N, ∀ j ≥ N, i ≠ j → ¬ Outside H S l (w i) (w j)

variable {w : Nat → Closed} {C : Closed} {S : Closed → Prop} {l : List Closed}

/-- Repetition is allowed at x,y. A finite superset suffices. -/
def Exception (C : Closed) (S : Closed → Prop) (l : List Closed) :=
  ∃ x y, ∀ h, S h → Hit C h x → Hit C h y → h ∈ l

def LatePairs (C : Closed) (S : Closed → Prop) (w : Nat → Closed) :=
  ∀ N, ∃ i ≥ N, ∃ j ≥ N, i ≠ j ∧ ∃ h, S h ∧ Hit C h (w i) ∧ Hit C h (w j)

theorem listed (one : UnaryCutoff w) (C : Closed) (l : List Closed) :
    ∃ N, ∀ i ≥ N, ∀ h ∈ l, Hit C h (w i) → Retracts C h := by
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons g l ih =>
    obtain ⟨n,tail⟩ := ih
    have head : ∃ m, ∀ i ≥ m, Hit C g (w i) → Retracts C g := by
      by_cases a : ∀ x, Hit C g x
      · exact ⟨0,fun _ _ _ => full.mp a⟩
      obtain ⟨m,b⟩ := one _ (positive C g) stable (Classical.not_forall.mp a)
      exact ⟨m,fun i hi t => (b i hi t).elim⟩
    obtain ⟨m,b⟩ := head
    refine ⟨max m n,?_⟩
    intro i hi h mem
    rcases List.mem_cons.mp mem with rfl | t
    · exact b i (by omega)
    · exact tail i (by omega) h t

/-- One bound works simultaneously for all programs, before using coverage. -/
theorem tail (one : UnaryCutoff w) (two : PairCutoff w)
    (s : Search S) (e : Exception C S l) :
    ∃ N, ∀ i ≥ N, ∀ j ≥ N, i ≠ j → ∀ h, S h →
      Hit C h (w i) → Hit C h (w j) → h ∈ l ∧ Retracts C h := by
  obtain ⟨x,y,a⟩ := e
  have miss : ¬ Outside (Hit C) S l x y := by
    rintro ⟨h,u,v,p,q⟩
    exact v (a h u p q)
  obtain ⟨m,b⟩ := two (Hit C) S l s (TwoZeros.test C) stable ⟨x,y,miss⟩
  obtain ⟨n,c⟩ := listed one C l
  refine ⟨max m n,?_⟩
  intro i hi j hj ne h u p q
  have mem : h ∈ l := Classical.byContradiction fun v =>
    b i (by omega) j (by omega) ne ⟨h,u,v,p,q⟩
  exact ⟨mem,c i (by omega) h mem p⟩

theorem extract (one : UnaryCutoff w) (two : PairCutoff w)
    (s : Search S) (e : Exception C S l) (cover : LatePairs C S w) :
    ∃ h ∈ l, S h ∧ Retracts C h := by
  obtain ⟨N,b⟩ := tail one two s e
  obtain ⟨i,hi,j,hj,ne,h,u,p,q⟩ := cover N
  obtain ⟨v,r⟩ := b i hi j hj ne h u p q
  exact ⟨h,v,u,r⟩

/-- If the range has two different data, allowing i = j defeats extraction
    for every sequence. The family identifies the two data and contains
    all constants. No exactness or cutoff is needed for this control. -/
theorem diagonal (C : Closed) (w : Nat → Closed) {a b : Closed}
    (ra : InRange C a) (rb : InRange C b) (ne : ¬ Beta a b) :
    ∃ S, Search S ∧ Exception C S [] ∧
      (∀ N, ∃ i ≥ N, ∃ j ≥ N, ∃ h, S h ∧ Hit C h (w i) ∧ Hit C h (w j)) ∧
      (∀ h, S h → ¬ Retracts C h) := by
  let S := fun h : Closed => Beta (app h a) (app h b)
  have search : Search S :=
    ⟨fun h d => comparison.verify (p (p (p h (syntaxOf a)) (p h (syntaxOf b))) d),
      comparison.build.after (.pair (.pair (.pair (.left .input) (.fixed _))
        (.pair (.left .input) (.fixed _))) (.right .input)),fun _ => comparison.correct _ _⟩
  have conflict (h : Closed) (s : S h) (u : Fixed h a) (v : Fixed h b) : False :=
    ne (u.symm.trans (s.trans v))
  refine ⟨S,search,?_,?_,fun h s r => conflict h s (r.2 a ra) (r.2 b rb)⟩
  · obtain ⟨x,e⟩ := ra
    obtain ⟨y,f⟩ := rb
    refine ⟨x,y,?_⟩
    intro h s u v
    exact (conflict h s ((Beta.app .refl e).trans (u.2.trans e.symm))
      ((Beta.app .refl f).trans (v.2.trans f.symm))).elim
  · intro N
    let d := app (P C) (w N)
    have t : Hit C (const d) (w N) := ⟨⟨w N,constApply _ _⟩,constApply _ _⟩
    exact ⟨N,Nat.le_refl _,N,Nat.le_refl _,const d,(constApply d a).trans (constApply d b).symm,t,t⟩

/-- A concrete instance for diagonal, without any classifier assumption. -/
theorem identityData :
    ∃ a b, InRange ident a ∧ InRange ident b ∧ ¬ Beta a b := by
  refine ⟨_,_,onRange ident (witness 0) ident,onRange ident (witness 1) ident,?_⟩
  intro e
  have t := (identFixed (Injective.box (witness 0) ident)).symm.trans
    ((Slots.recover e).1.trans (identFixed (Injective.box (witness 1) ident)))
  exact Nat.zero_ne_one (witnessDistinct _ _ (Injective.project t).1)

/-- The same control applies conditionally in the exact case. -/
theorem exactData (r : SwapLabels.Realizes 1 C) :
    ∃ a b, InRange C a ∧ InRange C b ∧ ¬ Beta a b := by
  have d (i : Fin 2) : InRange C (pointAt C i) :=
    ((restrictedIff r _).mpr ⟨i,.refl⟩).1
  exact ⟨_,_,d 0,d 1,fun e => (by decide : (0 : Fin 2) ≠ 1) (pointAtDistinct r 0 1 e)⟩

end FrontierResearch.CloudPilot25
