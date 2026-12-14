import FrontierResearch.SlotEvaluation.Change

/-! After a change the tail of a wrapper can depend on its binder.
Applying the identity suffices to track each field at every slot result. -/
namespace FrontierResearch.SlotEvaluation.Expose
open T Factor BohmSeed Bohm Recurrence Probes Slots Change
set_option autoImplicit false
variable {A : Type} {i j k n : Nat} {C E F G H Q R U V W X Y Z u v x y : Closed} {q : Nat → Closed}
local infixl:70 " ·ₗ " => T.app

variable {a b c d m n t f : T A}

def Recovers (n a b : T A) :=
  ∀ (s : A → Closed) {x y : Closed}, Beta (sub s n) (enc x y) →
    Beta (sub s a) x ∧ Beta (sub s b) y

def next (v : T (Option A)) := sub (plug (closedIn ident)) v

theorem expose (e : Edit f (wrap m) n) :
    ∃ v, n = lam (var none ·ₗ v) ∧ Edit f m (next v) := by
  cases e with
  | bind g =>
    cases g with
    | ap h k =>
      cases h
      have u := k.contract (Edit.refl _ (closedIn ident))
      rw [cancel] at u
      exact ⟨_,rfl,u⟩

theorem strip (v : T (Option A)) (s : A → Closed) :
    Beta (sub s (lam (var none ·ₗ v)) ·ₗ ident) (sub s (next v)) := by
  apply Beta.trans .root
  rw [next,contractSub,closedSub,closedSelf,sub,sub]
  exact identFixed _

theorem reverse (a b : Closed) : Beta (enc a b ·ₗ ident) (enc b a) := by
  apply (Beta.app (unroll _ _).sound .refl).trans
  apply Beta.trans .root
  rw [sub,cancel]; exact identFixed _

theorem fields (e : Edit f (enc a b) n) :
    ∃ c d, n = enc c d ∧ Edit f a c ∧ Edit f b d := by
  cases e with
  | ap l r =>
    cases l with
    | ap i j =>
      cases i with
      | ap u v =>
        rw [u.normalEq rfl,v.normalEq rfl]
        exact ⟨_,_,rfl,j,r⟩

theorem extract (r : Ready m) (e : Edit f m n) :
    ∃ a b c d, Beta m (enc a b) ∧ Edit f a c ∧ Edit f b d ∧ Recovers n c d := by
  induction r generalizing n with
  | raw a b =>
    obtain ⟨_,_,rfl,h,k⟩ := fields e
    refine ⟨_,_,_,_,.refl,h,k,?_⟩
    intro s x y g
    exact Slots.recover g
  | layer _ ih =>
    obtain ⟨v,rfl,k⟩ := expose e
    obtain ⟨a,b,c,d,u,p,q,h⟩ := ih k
    refine ⟨b,a,d,c,?_,q,p,?_⟩
    · exact (Beta.lam (.app .refl (weaken u some))).trans (unroll b a).sound.symm
    intro s x y g
    exact (h s ((strip v s).symm.trans ((Beta.app g .refl).trans (reverse _ _)))).symm

theorem inspect (e : Edit f m n) (u : Beta m (enc a b)) :
    ∃ r s c d, Beta a r ∧ Beta b s ∧ Edit f r c ∧ Edit f s d ∧ Recovers n c d := by
  obtain ⟨_,l,t⟩ := churchRosser.mp u
  obtain ⟨_,_,_,_,g⟩ := (Shape.raw a b).follow t
  obtain ⟨_,j,h⟩ := g.finish
  obtain ⟨_,w,k⟩ := e.along (l.trans j)
  obtain ⟨_,_,_,_,p,x,y,v⟩ := extract h k
  obtain ⟨d,r⟩ := Slots.recover ((t.trans j).sound.trans p)
  exact ⟨_,_,_,_,d,r,x,y,fun s _ _ q => v s ((instantiate w.sound s).symm.trans q)⟩


end FrontierResearch.SlotEvaluation.Expose
