import FrontierResearch.FiniteReturn.Gap
import FrontierResearch.FiniteReturn.Wait

/-! Finite tests in the diagonal argument. The existence of a program
implementing the self-reference on codes is an ordinary proof. -/
namespace FrontierResearch.FiniteReturn.Late
open T Factor Bohm Projection Slots SwapLabels Directed.Budget
open Wait (Zero)
local infixl:70 " ·ₗ " => T.app
variable {C U V X u v x y : Closed} {n : Nat}

def left := omegaTerm
def right := omegaTerm ·ₗ omegaTerm
def HeadBy (b : Nat) (X : Closed) := ∃ t, Rounds b X (lam t)
def JoinBy (b : Nat) (x y : Closed) := ∃ t, Rounds b x t ∧ Rounds b y t

theorem zeroLeft : Zero left := by
  intro _ h
  cases omegaRigid.eq h

theorem zeroRight : Zero right := Wait.zeroApp zeroLeft _

theorem zeroBeta (h : Beta X x) (z : Zero x) : Zero X := by
  intro _ p
  obtain ⟨_,g,k⟩ := churchRosser.mp (p.sound.symm.trans h)
  obtain ⟨_,rfl,_⟩ := Shorten.binder g
  exact z _ k

theorem noNormal (j : Nat) : ¬ Beta left (witness j) := by
  intro v
  obtain ⟨_,l,r⟩ := churchRosser.mp v
  cases Rigid.eq (normalRigid (BohmSeed.tagNormal j)) r
  exact zeroLeft _ l

theorem proper (h : PairRel 1 u v left right) : Beta u left ∧ Beta v right := by
  rcases h with h | h | ⟨_,_,k⟩
  · exact h
  · exact (sameViewsNotBeta.2.2.2 h.2).elim
  · rcases k with k|k <;> exact (noNormal _ k.1).elim

theorem atData (r : Realizes 1 C) (l : Laws C U V)
    (e : Beta X (out C x y)) (p : Beta (U ·ₗ X) (label C u v)) :
    PairRel 1 u v x y :=
  (r _ _ _ _).mp (p.symm.trans ((Beta.app .refl e).trans (l.2 _ _)))

theorem forbid (r : Realizes 1 C) (l : Laws C U V)
    (e : Beta X (out C left right)) (p : Beta (U ·ₗ X) (label C u v)) :
    ¬ HeadBy n u ∧ ¬ HeadBy n v ∧ ¬ JoinBy n u v := by
  obtain ⟨g,k⟩ := proper (atData r l e p)
  refine ⟨fun ⟨_,t⟩ => zeroBeta g zeroLeft _ (erase t),
    fun ⟨_,t⟩ => zeroBeta k zeroRight _ (erase t),?_⟩
  rintro ⟨_,a,b⟩
  exact sameViewsNotBeta.2.2.2 (g.symm.trans
    ((erase a).sound.trans ((erase b).sound.symm.trans k)))

theorem appears (h : Compare n X (enc x y)) : HeadBy (n+3) X := by
  obtain ⟨_,d⟩ := Delay.head x y
  obtain ⟨_,l,r⟩ := h.right ⟨_,d,.refl⟩
  obtain ⟨_,rfl,_⟩ := Shorten.binder r
  exact ⟨_,l⟩

def Early (b : Nat) (u v : Closed) := HeadBy b u ∨ HeadBy b v ∨ JoinBy b u v

/-- The two contradictory branches for an actual certificate, and the
chosen final datum. No bound on the cost of this final equality is required. -/
theorem diagonal (r : Realizes 1 C) (l : Laws C U V)
    (p : Beta (U ·ₗ X) (label C u v))
    (one : HeadBy (n+3) X → Beta X left)
    (two : ¬ HeadBy (n+3) X → Early n u v → Beta X (out C left right))
    (done : ¬ HeadBy (n+3) X → ¬ Early n u v → Beta X (out C x y)) :
    Beta X (out C x y) ∧ PairRel 1 u v x y ∧ ¬ Early n u v ∧
      ∀ a d, ¬ Compare n X (enc a d) := by
  have h : ¬ HeadBy (n+3) X := by
    intro t
    have z := zeroBeta (one t) zeroLeft
    obtain ⟨_,f⟩ := t
    exact z _ (erase f)
  have z : ¬ Early n u v := by
    intro t
    obtain ⟨a,b,c⟩ := forbid (n := n) r l (two h t) p
    rcases t with g|g|g
    · exact a g
    · exact b g
    · exact c g
  exact ⟨done h z,atData r l (done h z) p,z,fun _ _ d => h (appears d)⟩

theorem last (r : Realizes 1 C) (l : Laws C U V)
    (e : Beta X (pointAt C (1 : Fin 2))) (p : Beta (U ·ₗ X) (label C u v)) :
    SwapPair (n := 1) 0 u v := by
  obtain ⟨a,b,f,g⟩ := occurs (i := (1 : Fin 2)) r
  have w := (r u v (witness 0) (witness 1)).mp (p.symm.trans
    ((Beta.app .refl (e.trans (encCongr f g).symm)).trans ((l.2 a b).trans f)))
  rcases w with t|t|⟨i,t,_⟩
  · exact .inl t
  · exact (witnessNe (by decide) t.2).elim
  · have k : i = 0 := by apply Fin.ext; omega
    cases k
    exact t

end FrontierResearch.FiniteReturn.Late
