import FrontierResearch.PairedReturn.Marks

/-! Reading two marked endpoints. Pair projections retain the actual
    endpoints. For slot encodings we can also hit a whole mark. -/
namespace FrontierResearch.PairedReturn.Read
open T Factor Slots Recurrence Marks
open Injective (box)
local infixl:70 " ·ₗ " => T.app
variable {A : Type} {m n p q a b c d : T A} {X Y U V P Q : Closed}

def Clear (m : T A) := ∀ {a b}, ¬ Shape a b m

theorem clearHead (x : A) (p : T A) : Clear (var x ·ₗ p) := by
  intro a b h
  cases h

theorem parts (h : Match (m ·ₗ n) (p ·ₗ q)) (e : Clear (m ·ₗ n)) :
    Match m p ∧ Match n q := by
  cases h with
  | ap i j => exact ⟨i,j⟩
  | mark i => exact (e i).elim

theorem bodies {s t : T (Option A)} (h : Match (lam s) (lam t)) (e : Clear (lam s)) :
    Match s t := by
  cases h with
  | abs i => exact i
  | mark i => exact (e i).elim

theorem clearNoLam (h : ∀ v, ¬ Red m (lam v)) : Clear m := by
  intro a b k
  obtain ⟨_,r⟩ := expose k
  exact h _ r

theorem noNormal (h : Shape a b m) : normal m = false := by
  induction h with
  | raw | both | one => rfl
  | layer _ ih => simp only [wrap,normal,absHead,BohmSeed.normalRen,ih]; rfl

theorem same (h : Match m n) (r : normal m = true) : m = n := by
  induction h with
  | v => rfl
  | ap _ _ i j =>
    simp only [normal,Bool.and_eq_true] at r
    rw [i r.1.2,j r.2]
  | abs _ i => exact congrArg lam (i r)
  | mark l => cases (noNormal l).symm.trans r

theorem witnessMeet {i : Nat} (h : Meet (witness i) X) : Beta X (witness i) := by
  obtain ⟨_,_,l,r,g⟩ := h
  have n : normal (witness i) = true := BohmSeed.tagNormal i
  have t : Rigid (witness i) := normalRigid n
  cases t.eq l
  cases same g n
  exact r.sound

theorem boxRed (l : Red (box X Y) P) :
    ∃ a b, P = box a b ∧ Red X a ∧ Red Y b := by
  obtain ⟨_,rfl,h⟩ := Shorten.binder l
  obtain ⟨_,_,rfl,i,j⟩ := Payload.aRed h
  obtain ⟨_,p,rfl⟩ := unrename _ i
  obtain ⟨_,q,rfl⟩ := unrename _ j
  exact ⟨_,_,rfl,p,q⟩

theorem boxClear (a b : T A) : Clear (box a b) := by
  intro u v h
  cases h

theorem boxParts (h : Match (box a b) (box c d)) : Match a c ∧ Match b d := by
  have s := bodies h (boxClear _ _)
  obtain ⟨k,t⟩ := parts s (by intro x y l; cases l)
  exact ⟨(parts k (clearHead _ _)).2.cancelShift,t.cancelShift⟩

theorem boxMeet (h : Meet (box X Y) (box U V)) : Meet X U ∧ Meet Y V := by
  obtain ⟨_,_,l,r,g⟩ := h
  obtain ⟨_,_,rfl,i,j⟩ := boxRed l
  obtain ⟨_,_,rfl,s,t⟩ := boxRed r
  exact ⟨⟨_,_,i,s,(boxParts g).1⟩,⟨_,_,j,t,(boxParts g).2⟩⟩

/-- Only the left endpoint is charged in the descent. -/
def Less (X Y : Closed) (p : T A) := ∃ u v, Red X u ∧ Red Y v ∧ Match u v ∧ nodes u < nodes p

theorem grow {B : Type} {q : T B} (h : Less X Y p) (e : nodes p < nodes q) : Less X Y q := by
  obtain ⟨_,_,l,r,g,t⟩ := h
  exact ⟨_,_,l,r,g,Nat.lt_trans t e⟩

theorem boxLess (l : Red (box X U) P) (r : Red (box Y V) Q) (h : Match P Q) : Less X Y P := by
  obtain ⟨_,_,rfl,i,_⟩ := boxRed l
  obtain ⟨_,_,rfl,j,_⟩ := boxRed r
  exact ⟨_,_,i,j,(boxParts h).1,by simp only [box,nodes,nodesRen]; omega⟩

inductive Direct : {A : Type} → T A → T A → Prop where
  | ap {A : Type} {f g m n : T A} : Match f g → Match m n → Direct (app f m) (app g n)
  | abs {A : Type} {m n : T (Option A)} : Match m n → Direct (lam m) (lam n)

theorem strip (l : Shape a b m) (r : Shape c d n) (h : Match m n) :
    Direct m n ∨ Anchor a b c d := by
  cases h with
  | v => cases l
  | ap i j => exact .inl (.ap i j)
  | abs i => exact .inl (.abs i)
  | mark i j k =>
    obtain ⟨rfl,rfl⟩ := l.det i rfl
    obtain ⟨rfl,rfl⟩ := r.det j rfl
    exact .inr k

theorem directWrap (h : Direct (wrap m) (wrap n)) : Match m n := by
  generalize eq : wrap m = x at h
  generalize eq' : wrap n = y at h
  cases h with
  | ap => cases eq
  | abs g =>
    cases eq
    cases eq'
    exact (parts g (clearHead _ _)).2.cancelShift

theorem aligned (l : Shape a b m) (r : Shape c d n) (h : Match m n) :
    (Match a c ∧ Match b d) ∨ Anchor a b c d := by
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
        rcases strip (.layer v) (.layer d) e with y | ⟨_,f⟩ | ⟨_,f⟩
        · rcases ih d (directWrap y) with j | ⟨f,_⟩ | ⟨f,_⟩
          · exact ⟨j.2.cancelShift,t⟩
          · cases f
          · cases f
        · cases f
        · cases f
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
        · exact .inr (i.imp And.symm And.symm)
    · exact .inr u

end FrontierResearch.PairedReturn.Read
