import FrontierResearch.TheoryReturn.Edge

/-! Slots are preserved at every intermediate term, even under a pending
    binder. In particular the first slot of a pending single application
    must remain a weakening, literally. -/
namespace FrontierResearch.TheoryReturn.Transport
open T Factor Slots Recurrence SuffixReturn Edge
open Bohm (closedSub)
local infixl:70 " ·ₗ " => T.app

open PairedReturn.Read (Clear clearHead)
variable {g : Frame} {A B : Type} {m n a b c d : T A}

theorem sameSub (h : Shape a b m) (s t : A → T B)
    (x : sub s a = sub t a) (y : sub s b = sub t b) : sub s m = sub t m := by
  induction h generalizing B with
  | raw => rw [encSub,encSub,x,y]
  | both _ _ _ ih =>
    simp only [sub,wrapSub,x,y]
    rw [ih (up (up s)) (up (up t)) rfl rfl]
  | one _ _ ih =>
    simp only [sub,wrapSub,y]
    rw [ih (up s) (up t) rfl (by rw [BohmSeed.shift,BohmSeed.shift,x])]
  | layer _ ih => rw [wrapSub,wrapSub,ih s t y x]

theorem litSub {i : Closed} (h : Lit i a) (s t : A → T B) : sub s a = sub t a := by
  obtain ⟨_,_,rfl⟩ := h
  rw [closedSub,closedSub]

theorem support (h : Step g m n) (s t : A → T B) (e : sub s m = sub t m) :
    sub s n = sub t n := by
  induction h generalizing B with
  | v => exact e
  | ap _ _ l r =>
    rw [sub,sub,l s t (app.inj e).1,r s t (app.inj e).2]
  | abs _ i => rw [sub,sub,i _ _ (lam.inj e)]
  | mark _ v z =>
    rcases z with (p|p)|(p|p)
    · exact sameSub v _ _ (litSub p.2.2.1 _ _) (litSub p.2.2.2 _ _)
    · exact sameSub v _ _ (litSub p.2.2.2 _ _) (litSub p.2.2.1 _ _)
    · exact sameSub v _ _ (litSub p.1 _ _) (litSub p.2.1 _ _)
    · exact sameSub v _ _ (litSub p.2.1 _ _) (litSub p.1 _ _)

theorem stays {z : T (Option A)} (h : Step g (ren some m) z) :
    ∃ u, z = ren some u ∧ Step g m u := by
  have e : z = ren some (sub (plug I) z) := by
    rw [renSub,← subId z]
    conv => rhs; rw [subId]
    apply support h
    rw [subId,← renSub,cancel]
  exact ⟨_,e,(e ▸ h : Step g (ren some m) (ren some (sub (plug I) z))).cancelShift⟩

theorem clearParts (h : Step g (a ·ₗ b) n) (l : Clear (a ·ₗ b)) :
    ∃ u v, n = u ·ₗ v ∧ Step g a u ∧ Step g b v := by
  cases h with
  | ap u v => exact ⟨_,_,rfl,u,v⟩
  | mark s => exact (l s).elim

theorem clearLam {a : T (Option A)} (h : Step g (lam a) n) (l : Clear (lam a)) :
    ∃ u, n = lam u ∧ Step g a u := by
  cases h with
  | abs u => exact ⟨_,rfl,u⟩
  | mark s => exact (l s).elim

theorem wrapBody {z : T (Option A)} (h : Step g (var none ·ₗ ren some m) z) :
    ∃ u, z = var none ·ₗ ren some u ∧ Step g m u := by
  obtain ⟨_,_,rfl,e,f⟩ := clearParts h (clearHead _ _)
  obtain ⟨_,rfl,t⟩ := stays f
  cases e with
  | v => exact ⟨_,rfl,t⟩
  | mark l => cases l

theorem throughWrap {x : A} (l : Shape (var x) a m) (h : Step g (wrap m) n) :
    ∃ u, n = wrap u ∧ Step g m u := by
  generalize e : wrap m = y at h
  cases h with
  | ap => cases e
  | v => cases e
  | abs k =>
    cases e
    obtain ⟨_,rfl,f⟩ := wrapBody k
    exact ⟨_,rfl,f⟩
  | mark s _ t =>
    obtain ⟨_,rfl⟩ := (Shape.layer l).det s e
    obtain ⟨_,d⟩ := t.reverse.first
    exact d.notVar.elim

theorem varSame {x : A} (h : Step g (var x) n) : n = var x := by
  cases h with
  | v => rfl
  | mark l => cases l

theorem firstVar {x : A}
    (h : (Step g (var x) c ∧ Step g b d) ∨ Slot g (var x) b c d) :
    c = var x ∧ Step g b d := by
  rcases h with t|t
  · exact ⟨varSame t.1,t.2⟩
  · obtain ⟨_,e⟩ := t.first
    exact e.notVar.elim

theorem carry (l : Shape a b m) (e : Step g m n) :
    ∃ c d, Shape c d n ∧ ((Step g a c ∧ Step g b d) ∨ Slot g a b c d) := by
  induction l with
  | raw x y =>
    cases e with
    | mark i j h =>
      obtain ⟨rfl,rfl⟩ := (Shape.raw x y).det i rfl
      exact ⟨_,_,j,.inr h⟩
    | ap k t =>
      obtain ⟨_,_,rfl,u,v⟩ := clearParts k (by intro i j z; cases z)
      obtain ⟨_,_,rfl,p,q⟩ := clearParts u (by intro i j z; cases z)
      cases p.same (by rfl)
      cases q.same (by rfl)
      exact ⟨_,_,.raw _ _,.inl ⟨v,t⟩⟩
  | both x y l ih =>
    cases e with
    | mark i j h =>
      obtain ⟨rfl,rfl⟩ := (Shape.both x y l).det i rfl
      exact ⟨_,_,j,.inr h⟩
    | ap k t =>
      obtain ⟨_,_,rfl,u,v⟩ := clearParts k (by intro i j z; cases z)
      obtain ⟨_,rfl,f⟩ := clearLam u (by intro i j z; cases z)
      obtain ⟨_,rfl,h⟩ := clearLam f (by intro i j z; cases z)
      obtain ⟨_,rfl,r⟩ := throughWrap l h
      obtain ⟨_,_,s,d⟩ := ih r
      obtain ⟨rfl,a⟩ := firstVar d
      cases varSame a
      exact ⟨_,_,.both _ _ s,.inl ⟨v,t⟩⟩
  | one y l ih =>
    cases e with
    | mark i j h =>
      obtain ⟨rfl,rfl⟩ := (Shape.one y l).det i rfl
      exact ⟨_,_,j,.inr h⟩
    | ap k t =>
      obtain ⟨_,rfl,h⟩ := clearLam k (by intro i j z; cases z)
      obtain ⟨_,rfl,r⟩ := throughWrap l h
      obtain ⟨_,_,s,d⟩ := ih r
      obtain ⟨rfl,a⟩ := firstVar d
      obtain ⟨_,rfl,v⟩ := stays a
      exact ⟨_,_,.one _ s,.inl ⟨v,t⟩⟩
  | layer l ih =>
    generalize e₁ : wrap _ = y at e
    cases e with
    | v | ap => cases e₁
    | mark i j h =>
      obtain ⟨rfl,rfl⟩ := (Shape.layer l).det i e₁
      exact ⟨_,_,j,.inr h⟩
    | abs k =>
      cases e₁
      obtain ⟨_,rfl,r⟩ := wrapBody k
      obtain ⟨_,_,s,d⟩ := ih r
      exact ⟨_,_,.layer s,d.imp And.symm Slot.reverse⟩

end FrontierResearch.TheoryReturn.Transport
