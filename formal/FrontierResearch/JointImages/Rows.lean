import FrontierResearch.JointImages.Main

/-! The two simultaneous tests also realize the two rows used by
    Spectrum. The input letter is an arbitrary closed term. -/
namespace FrontierResearch.JointImages.Rows
open T Histories Block Test Lift Main
open Injective (box boxCongr subBox fst fstBox project OneToOne)
open DeedBox.Missed (ClosedUnder Listed listClosed listSearch)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {α β : Type} {P : Closed → Prop} {C a b x y v k f g : Closed}

def row (C a b : Closed) :=
  lam (ren some (family C) ·ₗ box (ren some (witness 1))
    (box (tagged (ren some a) (fst (var none))) (tagged (ren some b) (fst (var none)))))

def atRow (a b y : Closed) := tag 1 (tagged a (fst y)) (tagged b (fst y))

theorem subTagged (ρ : α → T β) (a b : T α) :
    sub ρ (tagged a b) = tagged (sub ρ a) (sub ρ b) := by
  simp only [tagged,sub,subBox,BohmSeed.shift,up]

theorem applyRow (C a b y : Closed) :
    Beta (row C a b ·ₗ y) (op C (atRow a b y)) := by
  apply Beta.trans Beta.root
  rw [sub,cancel,subBox,cancel,subBox,subTagged,subTagged,cancel,cancel]
  exact familyApp _ _

theorem sectionIff (h : Exact accept C) (e : ∀ x, P x ↔ Beta (a ·ₗ x) (b ·ₗ x))
    (y x : Closed) :
    Fixed (op C base) x ∧ Fixed (row C a b ·ₗ y) x ↔
    Code (mark C) (fun v => P (box (fst y) v)) x := by
  refine (and_congr Iff.rfl (Spectrum.fixedCongr (applyRow _ _ _ _) .refl)).trans ?_
  refine (common h _ _ _).trans ?_
  apply exists_congr
  intro v
  exact and_congr ((iffOf (taggedApp _ _ _) (taggedApp _ _ _)).trans (e _).symm) Iff.rfl

theorem uniformRows :
    ∃ f k : Closed, OneToOne f ∧ Infinite f ∧
      ∀ P : Closed → Prop, Search P → ClosedUnder P →
        ∃ Q : Closed, ∀ y : Closed, OneToOne (Q ·ₗ y) ∧ Infinite (Q ·ₗ y) ∧
          ∀ x, Fixed f x ∧ Fixed (Q ·ₗ y) x ↔ Code k (fun v => P (box (fst y) v)) x := by
  obtain ⟨C,h⟩ := classifier
  refine ⟨op C base,mark C,inj h _,many _ _,?_⟩
  intro P s u
  obtain ⟨a,b,e⟩ := equation s u
  refine ⟨row C a b,fun y => ?_⟩
  obtain ⟨i,m⟩ := equivalent (applyRow C a b y) (inj h _) (many _ _)
  exact ⟨i,m,sectionIff h e y⟩

def three (a b : Closed) := [box a a,box a b,box b b]

theorem firstRow (a b k x : Closed) :
    Code k (fun v => Listed (three a b) (box (fst (box a k)) v)) x ↔
    Beta x (box a k) ∨ Beta x (box b k) := by
  constructor
  · rintro ⟨v,⟨w,s,e⟩,u⟩
    simp only [three,List.mem_cons,List.not_mem_nil,or_false] at s
    rcases s with rfl|rfl|rfl
    · exact .inl (u.trans (boxCongr (project e).2 .refl))
    · exact .inr (u.trans (boxCongr (project e).2 .refl))
    exact .inr (u.trans (boxCongr (project e).2 .refl))
  rintro (e|e)
  · exact ⟨a,⟨box a a,by simp [three],boxCongr (fstBox _ _) .refl⟩,e⟩
  exact ⟨b,⟨box a b,by simp [three],boxCongr (fstBox _ _) .refl⟩,e⟩

theorem secondRow (d : ¬ Beta a b) (k x : Closed) :
    Code k (fun v => Listed (three a b) (box (fst (box b k)) v)) x ↔
    Beta x (box b k) := by
  constructor
  · rintro ⟨v,⟨w,s,e⟩,u⟩
    simp only [three,List.mem_cons,List.not_mem_nil,or_false] at s
    rcases s with rfl|rfl|rfl
    · exact (d ((project e).1.symm.trans (fstBox _ _))).elim
    · exact (d ((project e).1.symm.trans (fstBox _ _))).elim
    exact u.trans (boxCongr (project e).2 .refl)
  intro e
  exact ⟨b,⟨box b b,by simp [three],boxCongr (fstBox _ _) .refl⟩,e⟩

theorem simultaneous (d : ¬ Beta a b) :
    ∃ f Q k : Closed, let A := box a k
                      let B := box b k
                      ¬ Beta A B ∧ OneToOne f ∧ Infinite f ∧
                      (∀ y : Closed, OneToOne (Q ·ₗ y) ∧ Infinite (Q ·ₗ y)) ∧
                      (∀ x, Fixed f x ∧ Fixed (Q ·ₗ A) x ↔ Beta x A ∨ Beta x B) ∧
                      (∀ x, Fixed f x ∧ Fixed (Q ·ₗ B) x ↔ Beta x B) := by
  obtain ⟨f,k,i,m,h⟩ := uniformRows
  obtain ⟨Q,r⟩ := h _ (listSearch (three a b)) (listClosed _)
  exact ⟨f,Q,k,fun e => d (project e).1,i,m,fun y => ⟨(r y).1,(r y).2.1⟩,
    fun x => ((r _).2.2 x).trans (firstRow _ _ _ _),
    fun x => ((r _).2.2 x).trans (secondRow d _ _)⟩

end FrontierResearch.JointImages.Rows
