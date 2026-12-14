import FrontierResearch.JointImages.Lift

/-! With one side and the coding of answers fixed, varying the other
    parameter realizes every searchable union of closed beta-classes. -/
namespace FrontierResearch.JointImages.Main
open T Histories Block Test Lift
open Injective (box boxCongr project OneToOne)
open DeedBox.Missed (ClosedUnder Listed listClosed listSearch)
open Projection (Exactly)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {P S : Closed → Prop} {x y C f g F G k : Closed} {n : Nat}

def either (P : Closed → Prop) (x : Closed) :=
  Beta (Injective.fst x) (witness 0) ∨ P (Injective.snd x)

theorem taggedSearch (s : Search P) : Search (either P) := by
  obtain ⟨f,b,h⟩ := s
  apply Search.union
  · exact compare (fstBuild .input) (.fixed (Data.syntaxOf (witness 0)))
      (fun _ => rfl) (fun _ => rfl)
  exact ⟨fun t d => f (secondD t) d,b.two (sndBuild (.left .input)) (.right .input),
    fun x => h (Injective.snd x)⟩

theorem taggedStable (u : ClosedUnder P) : ClosedUnder (either P) :=
  fun e v => Or.imp (fun h => (Beta.app e.symm .refl).trans h) (u (.app e .refl)) v

/-- A dummy member avoids having to decide emptiness. -/
theorem equation (s : Search P) (u : ClosedUnder P) :
    ∃ a b : Closed, ∀ x, P x ↔ Beta (a ·ₗ x) (b ·ₗ x) := by
  let d := box (witness 0) ident
  have g : either P d := .inl (Injective.fstBox _ _)
  obtain ⟨C,h⟩ := partition (taggedSearch s) (taggedStable u) g
  refine ⟨tagged C (witness 1),const (C ·ₗ d),fun x => ?_⟩
  rw [iffOf (taggedApp _ _ _) (constApply _ _),h]
  have ne : ¬ Beta (witness 1) (witness 0) :=
    fun e => Nat.zero_ne_one (witnessDistinct _ _ e.symm)
  constructor
  · intro p
    exact .inr ⟨.inr (u (Injective.sndBox _ _).symm p),g⟩
  rintro (e|⟨e,_⟩)
  · exact (ne (project e).1).elim
  rcases e with l|r
  · exact (ne ((Injective.fstBox _ _).symm.trans l)).elim
  exact u (Injective.sndBox _ _) r

def Code (k : Closed) (P : Closed → Prop) (x : Closed) :=
  ∃ v, P v ∧ Beta x (box v k)

theorem select (h : Exact accept C) (s : Search P) (u : ClosedUnder P) :
    ∃ t, ∀ x, (Shared (op C base) (family C ·ₗ t) x ↔ Code (mark C) P x) ∧
      (Fixed (op C base) x ∧ Fixed (family C ·ₗ t) x ↔ Code (mark C) P x) := by
  obtain ⟨a,b,e⟩ := equation s u
  let t := tag 1 a b
  refine ⟨t,fun x => ?_⟩
  have d : Selected C a b x ↔ Code (mark C) P x := by
    unfold Selected Code showAt
    simp only [e]
  have r : Shared (op C base) (family C ·ₗ t) x ↔ Shared (op C base) (op C t) x := by
    constructor
    · rintro ⟨i,j,p,q⟩
      exact ⟨i,j,p,q.trans (.app (familyApp _ _) .refl)⟩
    rintro ⟨i,j,p,q⟩
    exact ⟨i,j,p,q.trans (.app (familyApp _ _).symm .refl)⟩
  exact ⟨r.trans ((shared h a b x).trans d),
    (and_congr Iff.rfl (Spectrum.fixedCongr (familyApp _ _) .refl)).trans
      ((common h a b x).trans d)⟩

theorem equivalent (e : Beta f g) (i : OneToOne g) (m : Infinite g) :
    OneToOne f ∧ Infinite f := by
  obtain ⟨s,r,d⟩ := m
  exact ⟨fun x y w => i x y ((Beta.app e.symm .refl).trans (w.trans (.app e .refl))),
    s,fun j => (Spectrum.fixedCongr e .refl).mpr (r j),d⟩

theorem universal :
    ∃ f U k : Closed, OneToOne f ∧ Infinite f ∧
      (∀ t : Closed, OneToOne (U ·ₗ t) ∧ Infinite (U ·ₗ t)) ∧
      ∀ P : Closed → Prop, Search P → ClosedUnder P →
        ∃ t, ∀ x, (Shared f (U ·ₗ t) x ↔ Code k P x) ∧
          (Fixed f x ∧ Fixed (U ·ₗ t) x ↔ Code k P x) := by
  obtain ⟨C,h⟩ := classifier
  exact ⟨op C base,family C,mark C,inj h _,many _ _,
    fun t => equivalent (familyApp _ _) (inj h t) (many C t),fun _ => select h⟩

def sample (n : Nat) := List.ofFn (fun i : Fin n => witness i.val)

theorem counted (h : ∀ x, S x ↔ Code k (Listed (sample n)) x) : Exactly S n := by
  refine ⟨fun i => box (witness i.val) k,fun i j e =>
    Fin.ext (witnessDistinct _ _ (project e).1),fun x => ?_⟩
  rw [h]
  constructor
  · rintro ⟨v,⟨y,w,e⟩,d⟩
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp w
    exact ⟨i,d.trans (boxCongr e .refl)⟩
  rintro ⟨i,e⟩
  exact ⟨_,⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,.refl⟩,e⟩

/-- The same f,U work at every size, including zero. -/
theorem every :
    ∃ f U : Closed, OneToOne f ∧ Infinite f ∧
      (∀ t : Closed, OneToOne (U ·ₗ t) ∧ Infinite (U ·ₗ t)) ∧
      ∀ n : Nat, ∃ t, Exactly (Shared f (U ·ₗ t)) n ∧
        Exactly (fun x => Fixed f x ∧ Fixed (U ·ₗ t) x) n := by
  obtain ⟨f,U,k,i,m,j,d⟩ := universal
  refine ⟨f,U,i,m,j,fun n => ?_⟩
  obtain ⟨t,h⟩ := d _ (listSearch (sample n)) (listClosed _)
  exact ⟨t,counted (fun x => (h x).1),counted (fun x => (h x).2)⟩

end FrontierResearch.JointImages.Main
