import FrontierResearch.LiteralReturn.Range

/-! The explicit extension has infinitely many fixed classes outside the
    data. Both the comparison with a datum and the comparison between
    different escapes descend on the size of the actual common term. -/
namespace FrontierResearch.LiteralReturn
open T Slots Stages Recurrence Projection
open Injective (box subBox)
open TwoClasses.Return (encSmaller)
local infixl:70 " ·ₗ " => T.app
variable {c : Data} {i j : Nat} {X Y P R u v : Closed}

def candidate (c : Data) := after (assemble (op c 1) (op c 2))
def next (c : Data) (X : Closed) :=
  enc (J c (box X (witness 2))) (J c (box X (witness 1)))

theorem candidateApply (c : Data) (X : Closed) : Beta (candidate c ·ₗ X) (next c X) :=
  (afterApply _ _).trans ((Beta.app .refl (assembleApply _ _ _)).trans
    ((swap _ _).trans (encCongr (applyOp c 2 X) (applyOp c 1 X))))

theorem onData (g : Covers c) (h : InRange (op c 0) X) :
    Beta (candidate c ·ₗ X) (L ·ₗ X) := by
  obtain ⟨a,b,t⟩ := rangeIff.mp h
  obtain ⟨p,q⟩ := dataEquations g a b
  have r := (assembleApply (op c 1) (op c 2) _).trans (encCongr p q)
  exact (afterApply _ _).trans (Beta.app .refl
    ((Beta.app .refl t).trans (r.trans t.symm)))

theorem dataCount (s : Script c) (g : Covers c) :
    Exactly (fun X => InRange (op c 0) X ∧ Fixed (candidate c) X) 2 := by
  obtain ⟨f,h,k⟩ := restricted (kernel s g)
  refine ⟨f,h,fun X => Iff.trans ?_ (k X)⟩
  exact ⟨fun ⟨r,p⟩ => ⟨r,(onData g r).symm.trans p⟩,fun ⟨r,p⟩ => ⟨r,(onData g r).trans p⟩⟩

def template (c : Data) (i : Nat) : Body :=
  sub (fun _ => box (var none) (BohmSeed.tag i)) (lam (body c))
def payload (c : Data) := enc (template c 2) (template c 1)
def escape (c : Data) (i : Nat) := Head.tagged (payload c) (witness i)

theorem plugTemplate (c : Data) (X : Closed) (i : Nat) :
    sub (plug X) (template c i) = J c (box X (witness i)) := by
  unfold template J Shorten.out
  rw [subSub]
  congr 1
  funext t
  cases t with
  | some x => nomatch x
  | none => rw [subBox,BohmSeed.tagSub]; rfl

theorem plugPayload (c : Data) (X : Closed) : sub (plug X) (payload c) = next c X := by
  rw [payload,encSub,plugTemplate,plugTemplate]
  rfl

theorem fixedEscape (c : Data) (i : Nat) : Fixed (candidate c) (escape c i) := by
  apply (candidateApply c _).trans
  rw [← plugPayload]
  exact Beta.root.symm.trans (Head.taggedFixed (payload c) (witness i))

theorem stopsEscape (l : Red (escape c i) P) :
    (∃ f, P = f ·ₗ witness i) ∨ Red (next c (escape c i)) P := by
  let d := Head.loop (payload c)
  let a := sub Head.insert (payload c)
  let t := witness i
  have tag : Rigid t := rigidLam (rigidSpine _ _)
  have u : WeakHead.Head (escape c i) (lam (sub (up (plug d)) a) ·ₗ t) := .left .root
  rcases Shorten.expose u l with pending | later
  · exact .inl (Shorten.lastArg _ tag pending)
  have v : WeakHead.Head (lam (sub (up (plug d)) a) ·ₗ t) (next c (escape c i)) := by
    rw [← plugPayload,escape,Head.tagged,← Head.compose]
    exact .root
  rcases Shorten.expose v later with pending | done
  · exact .inl (Shorten.lastArg _ tag pending)
  · exact .inr done

theorem noWitness (l : Red (J c X) (witness i)) : False := by
  unfold J at l
  rw [outBody] at l
  obtain ⟨_,e,g⟩ := Shorten.binder l
  cases lam.inj e
  obtain ⟨_,_,_,_,_,h,t,_⟩ := stageCases g
  cases i with
  | zero => cases h
  | succ j =>
    cases (app.inj h).1.symm
    cases t

theorem pendingImpossible {f : Closed} (l : Red (enc X (J c Y)) (f ·ₗ witness i)) : False := by
  obtain ⟨_,_,_,j,g⟩ := (Shape.raw _ _).follow l
  cases g <;> exact noWitness j

theorem noDatum (s : Script c) {u v R : Closed}
    (l : Red (escape c i) R) (r : Red (dataAt c u v) R) : False := by
  rcases stopsEscape l with ⟨_,rfl⟩ | a
  · exact pendingImpossible r
  obtain ⟨_,p,q,t⟩ := encSmaller a r
  have h : box (escape c i) (witness 2) ≠ box (box u v) (witness 0) :=
    fun e => SwapLabels.witnessNe (i := 2) (j := 0) (by decide)
      (by rw [(separateBox e).2]; exact .refl)
  rcases readTag s (by decide) h p q with ⟨e,_⟩ | ⟨_,_,_,f,g,k⟩
  · cases e
  · exact noDatum s f g
termination_by nodes R
decreasing_by omega

theorem outside (s : Script c) (i : Nat) : ¬ InRange (op c 0) (escape c i) := by
  intro d
  obtain ⟨a,b,e⟩ := rangeIff.mp d
  obtain ⟨_,l,r⟩ := churchRosser.mp (e.trans (outs c a b))
  exact noDatum s l r

theorem distinctEscapes (s : Script c) {R : Closed} (ne : i ≠ j)
    (l : Red (escape c i) R) (r : Red (escape c j) R) : False := by
  rcases stopsEscape l with ⟨_,e⟩ | a <;> rcases stopsEscape r with ⟨_,f⟩ | b
  · exact ne (witnessDistinct _ _ (by rw [(app.inj (e.symm.trans f)).2]; exact .refl))
  · cases e
    exact pendingImpossible b
  · cases f
    exact pendingImpossible a
  obtain ⟨_,p,q,t⟩ := encSmaller a b
  have h : box (escape c i) (witness 2) ≠ box (escape c j) (witness 2) := by
    intro e
    have k := (app.inj (separateBox e).1).2
    exact ne (witnessDistinct _ _ (by rw [k]; exact .refl))
  rcases readTag s (by decide) h p q with ⟨_,_,u,v,k⟩ | ⟨_,_,_,u,v,_⟩
  · exact distinctEscapes s ne u v
  · exact noDatum s u v
termination_by nodes R
decreasing_by omega

theorem infiniteOutside (s : Script c) :
    (∀ i, ¬ InRange (op c 0) (escape c i)) ∧ Infinite (candidate c) := by
  refine ⟨outside s,escape c,fixedEscape c,?_⟩
  intro i j h
  obtain ⟨_,l,r⟩ := churchRosser.mp h
  exact Classical.byContradiction fun e => distinctEscapes s e l r

end FrontierResearch.LiteralReturn
