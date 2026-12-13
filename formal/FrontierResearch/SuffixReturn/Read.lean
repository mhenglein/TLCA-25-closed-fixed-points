import FrontierResearch.SuffixReturn.Mark

/-! Read the marks through boxes and pending slot binders.
    The descent follows PairedReturn.Read. Here every marked cell
    is an abstraction, so an open head variable cannot be marked. -/
namespace FrontierResearch.SuffixReturn.Read
open T Factor Slots Stages Rules Mark
open Injective (box)
open PairedReturn.Read (Clear clearHead boxClear boxRed noNormal)
local infixl:70 " ·ₗ " => T.app
variable {probe : Probe} {A : Type} {m n p q a b c d : T A} {X Y U V : Closed}

theorem parts (h : Match probe (m ·ₗ n) (p ·ₗ q)) (e : Clear (m ·ₗ n)) :
    Match probe m p ∧ Match probe n q := by
  cases h with
  | ap i j => exact ⟨i,j⟩
  | mark i => exact (e i).elim

theorem bodies {s t : T (Option A)} (h : Match probe (lam s) (lam t)) (e : Clear (lam s)) :
    Match probe s t := by
  cases h with
  | abs i => exact i
  | mark i => exact (e i).elim

theorem same (h : Match probe m n) (r : normal m = true) : m = n := by
  induction h with
  | v => rfl
  | ap _ _ i j =>
    simp only [normal,Bool.and_eq_true] at r
    rw [i r.1.2,j r.2]
  | abs _ i => exact congrArg lam (i r)
  | mark l => cases (noNormal l).symm.trans r

theorem witnessMeet {i : Nat} (h : Meet probe (witness i) X) : Beta X (witness i) := by
  obtain ⟨_,_,l,r,g⟩ := h
  have n : normal (witness i) = true := BohmSeed.tagNormal i
  have t : Rigid (witness i) := normalRigid n
  cases t.eq l
  cases same g n
  exact r.sound

theorem boxParts (h : Match probe (box a b) (box c d)) : Match probe a c ∧ Match probe b d := by
  have s := bodies h (boxClear _ _)
  obtain ⟨k,t⟩ := parts s (by intro x y l; cases l)
  exact ⟨(parts k (clearHead _ _)).2.cancelShift,t.cancelShift⟩

theorem boxMeet (h : Meet probe (box X Y) (box U V)) : Meet probe X U ∧ Meet probe Y V := by
  obtain ⟨_,_,l,r,g⟩ := h
  obtain ⟨_,_,rfl,i,j⟩ := boxRed l
  obtain ⟨_,_,rfl,s,t⟩ := boxRed r
  exact ⟨⟨_,_,i,s,(boxParts g).1⟩,⟨_,_,j,t,(boxParts g).2⟩⟩

inductive Direct (probe : Probe) : {A : Type} → T A → T A → Prop where
  | ap {A : Type} {f g m n : T A} : Match probe f g → Match probe m n → Direct probe (app f m) (app g n)
  | abs {A : Type} {m n : T (Option A)} : Match probe m n → Direct probe (lam m) (lam n)

theorem strip (l : Shape a b m) (r : Shape c d n) (h : Match probe m n) :
    Direct probe m n ∨ Anchor probe a b c d := by
  cases h with
  | v => cases l
  | ap i j => exact .inl (.ap i j)
  | abs i => exact .inl (.abs i)
  | mark i j k =>
    obtain ⟨rfl,rfl⟩ := l.det i rfl
    obtain ⟨rfl,rfl⟩ := r.det j rfl
    exact .inr k

theorem directWrap (h : Direct probe (wrap m) (wrap n)) : Match probe m n := by
  generalize eq : wrap m = x at h
  generalize eq' : wrap n = y at h
  cases h with
  | ap => cases eq
  | abs g =>
    cases eq
    cases eq'
    exact (parts g (clearHead _ _)).2.cancelShift

theorem aligned (l : Shape a b m) (r : Shape c d n) (h : Match probe m n) :
    (Match probe a c ∧ Match probe b d) ∨ Anchor probe a b c d := by
  induction l with
  | raw =>
    rcases strip (.raw _ _) r h with s | u
    · left
      cases r <;> cases s <;> rename_i g t
      all_goals cases g
      all_goals
        first | exact ⟨by assumption,t⟩ | (rename_i i j k; cases j)
    · exact .inr u
  | both _ _ v =>
    rcases strip (.both _ _ v) r h with s | u
    · left
      cases r <;> cases s <;> rename_i g t
      all_goals cases g
      all_goals
        first | exact ⟨by assumption,t⟩ | (rename_i i j k; cases j)
    · exact .inr u
  | one _ v ih =>
    rcases strip (.one _ v) r h with s | u
    · left
      cases r <;> cases s <;> rename_i g t
      · cases g with | mark f => cases f
      · cases g with | mark f => cases f
      · rename_i _ _ d
        have e := bodies g (by intro x y k; cases k)
        rcases strip (.layer v) (.layer d) e with y | h'
        · rcases ih d (directWrap y) with j | f
          · exact ⟨j.2.cancelShift,t⟩
          · obtain ⟨_,no⟩ := f.abs.1
            cases no
        · obtain ⟨_,no⟩ := h'.abs.2.1
          cases no
    · exact .inr u
  | layer v ih =>
    rcases strip (.layer v) r h with s | u
    · cases r
      · cases s
      · cases s
      · cases s
      · rename_i _ _ _ j
        rcases ih j (directWrap s) with i | i
        · exact .inl i.symm
        · exact .inr i.reverse
    · exact .inr u

theorem visible {f g m n : Body} (h : Match probe (f ·ₗ (Stages.a ·ₗ m)) (g ·ₗ (Stages.a ·ₗ n))) :
    Match probe m n := by
  cases h with
  | ap _ j => exact (parts j (clearHead _ _)).2
  | mark i _ d =>
    obtain ⟨_,e⟩ := d.abs.2.1
    cases i <;> cases e

end FrontierResearch.SuffixReturn.Read
