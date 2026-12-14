import FrontierResearch.ReturnedArguments.Mass

/-! Two branch costs at tagged points of a reversed slot map. Any two
different tags with convertible points must admit the exact split. -/
namespace FrontierResearch.ReturnedArguments.Split
open T Read Mass FrontierResearch.Slots DemandedSeeds.Collision Recurrence
set_option autoImplicit false
variable {A B : Type} {i j k n b : Nat} {s t : Bool}

local infixl:70 " ·ₗ " => T.app
variable {a : Head.Body} {U V F R : Closed} {l : List Closed}

def Presents (a : Head.Body) (U V : Closed) :=
  ∀ X, output a X = wrap (enc (U ·ₗ X) (V ·ₗ X))

theorem fire (a : Head.Body) (i : Nat) : Red (state a i) (output a (state a i)) := by
  let d := Head.loop a
  let b := sub Head.insert a
  let t := witness i
  have u : WeakHead.Head (state a i) (lam (sub (up (plug d)) b) ·ₗ t) := .left .root
  have v : WeakHead.Head (lam (sub (up (plug d)) b) ·ₗ t) (output a (state a i)) := by
    unfold output state Head.tagged
    rw [← Head.compose]
    exact .root
  exact .step u.par (.step v.par .refl)

theorem both (d : Presents a U V) (h : i ≠ j)
    (f : Red (state a i) R) (g : Red (state a j) R) :
    Red (output a (state a i)) R ∧ Red (output a (state a j)) R := by
  rcases casesState f with ⟨_,rfl⟩ | r <;> rcases casesState g with ⟨_,e⟩ | s
  · exact (h (witnessDistinct _ _ (by rw [(T.app.inj e).2]; exact .refl))).elim
  · rw [d] at s
    obtain ⟨_,e,_⟩ := Shorten.binder s
    cases e
  · rw [d] at r
    obtain ⟨_,u,_⟩ := Shorten.binder r
    cases u.symm.trans e
  · exact ⟨r,s⟩

def LabelCost (a : Head.Body) (i j : Nat) (U : Closed) (p : Nat) :=
  Least (U ·ₗ state a i) (U ·ₗ state a j) p

theorem exactCost (d : Presents a U V) (h : i ≠ j)
    (u : LabelCost a i j U k) (v : LabelCost a i j V n) :
    Least (state a i) (state a j) (k+n+cost+3) := by
  have e : Least (output a (state a i)) (output a (state a j)) (k+n+cost+3) := by
    rw [d,d]
    exact wrapped (exactPair u v)
  obtain ⟨_,x,y,g⟩ := e.1
  refine ⟨⟨_,(fire _ _).trans x,(fire _ _).trans y,g⟩,?_⟩
  intro r z w
  have t := both d h z w
  exact e.2 _ t.1 t.2

theorem required (d : Presents a U V) (w : Acts F a) (c : Covers F l) (h : i ≠ j) :
    ∃ k n, LabelCost a i j U k ∧ LabelCost a i j V n ∧
      Least (state a i) (state a j) (k+n+cost+3) := by
  have e := collision w c i j
  obtain ⟨k,u⟩ := existsLeast (Beta.app (Beta.refl (m := U)) e)
  obtain ⟨n,v⟩ := existsLeast (Beta.app (Beta.refl (m := V)) e)
  exact ⟨k,n,u,v,exactCost d h u v⟩


def template (U V : Closed) : Head.Body :=
  wrap (enc (ren some U ·ₗ var none) (ren some V ·ₗ var none))

theorem presents (U V : Closed) : Presents (template U V) U V := by
  intro X
  simp only [template,output,wrapSub,encSub,sub,cancel,plug]

theorem reversed (w : ∀ X, Beta (F ·ₗ X) (wrap (enc (U ·ₗ X) (V ·ₗ X))))
    (c : Covers F l) (h : i ≠ j) :
    ∃ k n, LabelCost (template U V) i j U k ∧ LabelCost (template U V) i j V n ∧
      Least (state (template U V) i) (state (template U V) j) (k+n+32) := by
  have e : Acts F (template U V) := fun X => by rw [presents U V X]; exact w X
  have b := required (presents U V) e c h
  simpa only [Nat.add_assoc, show cost + 3 = 32 by rfl] using b


end FrontierResearch.ReturnedArguments.Split
