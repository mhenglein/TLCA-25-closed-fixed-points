# Reflection.lean

Historical Lean input for related/geometry/scalar. See [scope and replay](../../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
import FrontierResearch.JoinCost.Zero

/- Is a beta class of zeros insensitive to a closed filling already
   available before that filling at an arbitrary depth? Test with
   one distinguished name among any number of other free names.
   Here independence means absence of a *necessary* open presentation.
   No enriched reduction system or global claim is formalized here. -/
namespace FrontierResearch.GeometryReflection
open T Bohm Recurrence OpenLabels.Fill
open OpenLabels.Wait (Zero)
set_option autoImplicit false
variable {A B : Type} {X V p W : Closed} {m n : T A}
    {s : A → Option Closed} {f : A → T A}

def Data (s : A → Option Closed) (f : A → T A) :=
  (∀ a, s a = none → f a = var a) ∧
  ∀ a X, s a = some X → f a = closedIn X ∧ Zero X

theorem dataLift (h : Data s f) : Data (OpenLabels.Fill.lift s) (up f) := by
  constructor
  · rintro (_|a) e
    · rfl
    · rw [up,h.1 a e]; rfl
  · rintro (_|a) Y e
    · cases e
    · obtain ⟨k,w⟩ := h.2 a Y e
      exact ⟨by rw [up,k,renClosed],w⟩

theorem first (h : Data s f) (m : T A) : Fills s m (sub f m) := by
  induction m with
  | var a =>
    cases e : s a with
    | none => rw [sub,h.1 a e]; exact .v e
    | some X =>
      obtain ⟨d,x⟩ := h.2 a X e
      rw [sub,d]
      exact .atZero e x .refl
  | app _ _ ih jh => exact .ap (ih h) (jh h)
  | lam _ ih => exact .abs (ih (dataLift h))

theorem reading (h : Data s f) (a : Fills s m n) : Red (sub f m) n := by
  induction a with
  | v e => rw [sub,h.1 _ e]; exact .refl
  | atZero e _ r => rw [sub,(h.2 _ _ e).1]; exact Generator.renameRed r _
  | ap _ _ ih jh => exact .app (ih h) (jh h)
  | abs _ ih => exact .lam (ih (dataLift h))

theorem sameNames {r t : A → B} (a : Fills s m n)
    (b : ∀ i w, s i = some w → r i = t i) (e : ren r n = ren t n) :
    ren r m = ren t m := by
  induction a generalizing B with
  | v => exact e
  | atZero h _ _ => rw [ren,ren,b _ _ h]
  | ap _ _ ih jh =>
    rw [ren,ren] at e ⊢
    rw [ih b (app.inj e).1,jh b (app.inj e).2]
  | abs _ ih =>
    rw [ren,ren] at e ⊢
    refine congrArg lam (ih ?_ (lam.inj e))
    rintro (_|i) w d
    · cases d
    · exact congrArg some (b i w d)

def Independent (V p : Closed) :=
  ∀ E : T Unit, Beta (sub (fun _ => p) E) V → ∃ U : Closed, Red E (closedIn U)

theorem foldNames (a : Fills s m (closedIn W)) (z : A)
    (b : ∀ i w, s i = some w → i = z) :
    ren (fun _ : Unit => z) (ren (fun _ => ()) m) = m := by
  rw [renRen]
  have p := sameNames (r := fun _ => z) (t := id) a (fun i w g => (b i w g).symm) (by rw [renClosed,renClosed])
  have e : ren id m = m := by rw [BohmSeed.renAsSub]; exact subId _
  exact p.trans e

theorem reflectFilled (h : Data s f) (z : A) (b : ∀ i w, s i = some w → i = z)
    (a : f z = closedIn X) (x : Beta X p)
    (u : Independent V p) (e : Beta (sub f m) (closedIn V)) :
    Beta m (closedIn V) := by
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
  have t := (betaSub (fun _ : Unit => x.symm) L).trans (J.sound.trans d.sound.symm)
  obtain ⟨Y,y⟩ := u L t
  have y' := Generator.renameRed y (fun _ => z)
  rw [l,renClosed] at y'
  have A1 := Probes.subRed (fun _ => p) y
  rw [closedSub,closedSelf] at A1
  have v := A1.sound.symm.trans t
  obtain ⟨_,i,j⟩ := churchRosser.mp v
  exact (k.trans y').sound.trans ((Generator.renameRed i _).sound.trans
    (Generator.renameRed j _).sound.symm)

#print axioms reflectFilled
end FrontierResearch.GeometryReflection

```
