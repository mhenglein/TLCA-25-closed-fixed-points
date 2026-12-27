# TwoReadings.lean

Historical Lean input for related/geometry/scalar. See [scope and replay](../../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
/- Prepend Reflection.lean. An originally open occurrence closed
   at one zero has a representative in just that one name.
   Lift the actual site of the change, with no restriction
   on other presentations of its enclosing context. -/
namespace FrontierResearch.GeometryReflection
open T Bohm Recurrence OpenLabels.Fill
open OpenLabels.Wait (Zero)
set_option autoImplicit false
variable {A : Type} {V p Y : Closed} {m : T A}
    {s : A → Option Closed} {f : A → T A}

def atValue (C : T Unit) (v : Closed) := sub (fun _ => v) C

theorem singleName (h : Data s f) (z : A) (b : ∀ i w, s i = some w → i = z)
    (a : f z = closedIn p) (e : Beta (sub f m) (closedIn V)) :
    ∃ C : T Unit, Red m (ren (fun _ => z) C) ∧ Beta (atValue C p) V := by
  obtain ⟨_,r,q⟩ := churchRosser.mp e
  obtain ⟨W,d,rfl⟩ := unrename _ q
  obtain ⟨E,k,c⟩ := pull (first h _) r
  let L : T Unit := ren (fun _ => ()) E
  have l : ren (fun _ : Unit => z) L = E := foldNames c z b
  have w := reading h c
  rw [← l,subRen,a] at w
  have J := Probes.subRed (fun _ => Factor.I (A := Empty)) w
  change Red (sub _ (sub _ L)) (sub _ (closedIn W)) at J
  rw [subSub,closedSub,closedSelf] at J
  simp only [closedSub,closedSelf] at J
  exact ⟨L,by rw [l]; exact k,J.sound.trans d.sound.symm⟩

theorem atOther {C : T Unit} {g : A → T A} {z : A}
    (l : Red m (ren (fun _ => z) C)) (v : g z = closedIn Y) :
    Red (sub g m) (closedIn (atValue C Y)) := by
  have w := Probes.subRed g l
  rw [subRen,v] at w
  rw [closedIn,atValue,renSub]
  exact w

def Passes (p Y V : Closed) :=
  ∃ M K, Beta (atValue M p) V ∧ Beta (atValue K (atValue M p)) p ∧
    ¬ Beta (atValue K (atValue M Y)) p

theorem firstChange (h : Data s f) (z : A) (b : ∀ i w, s i = some w → i = z)
    (a : f z = closedIn p) (e : Beta (sub f m) (closedIn V))
    {g : A → T A} (v : g z = closedIn Y)
    (Q : T A → Closed) (comp : ∀ u w, Beta u w → Beta (Q u) (Q w))
    (K : T Unit) (context : ∀ W, Beta (Q (closedIn W)) (atValue K W))
    (before : ¬ Beta (Q (sub g m)) p) (after : Beta (Q (closedIn V)) p) :
    Passes p Y V := by
  obtain ⟨M,l,r⟩ := singleName h z b a e
  refine ⟨M,K,r,?_,?_⟩
  · have c := betaSub (fun _ : Unit => r) K
    exact c.trans ((context V).symm.trans after)
  · intro j
    have d := comp _ _ (atOther l v).sound
    exact before (d.trans ((context _).trans j))

#print axioms singleName
#print axioms firstChange
end FrontierResearch.GeometryReflection

```
