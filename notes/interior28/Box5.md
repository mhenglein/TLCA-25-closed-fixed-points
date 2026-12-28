# A constant operator inside the print · Lean input

28 December 2026 · [Reproduction](certificates-replay.md)

[Review](../../reviews/interior28/certificates.md). This control uses a fixed F, independent of the recursive parameter. Use ShotDigit for the actual operator which depends on it.

SHA-256 `004defa5ccdfc99c20bcd9a10dfdbd524732b1a52f167b400b3068463cac7da9`

```lean
import FrontierResearch.Canonical
import FrontierResearch.Recurrence
import FrontierResearch.Generator
import FrontierResearch.FiniteTemplates.Program

namespace FrontierResearch.PrintSlotExact5
open T WeakHead Bohm Factor BohmSeed Recurrence Stages
open FrontierResearch.Canonical
open FrontierResearch.Generator (renInj)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false

def packOpen {A : Type} (z : T A) : T A :=
  lam (var none ·ₗ ren some z)

theorem packOpenSub {A B : Type} (s : A → T B) (z : T A) :
    sub s (packOpen z) = packOpen (sub s z) := by
  unfold packOpen
  simp only [sub, renSub, BohmSeed.shift, up]

theorem packOpenClosed {A : Type} (z : Closed) :
    packOpen (Bohm.closedIn (A := A) z) =
      Bohm.closedIn (A := A) (Factor.pack z) := by
  unfold packOpen Factor.pack Bohm.closedIn
  simp only [ren, renRen]
  rfl

def stripP {A : Type} (x : T A) : T A :=
  FrontierResearch.FiniteTemplates.Program.strip x

def payload (decoder F : Closed) : T (Option (Option Empty)) :=
  (Bohm.closedIn (A := Option (Option Empty)) decoder) ·ₗ
    stripP (var none) ·ₗ Bohm.closedIn (A := Option (Option Empty)) F

def decoderBody (decoder F : Closed) : Closed :=
  lam (lam (packOpen (payload decoder F)))

def decoderE (decoder F : Closed) : Closed :=
  Stages.Y ·ₗ decoderBody decoder F

def decoderEntry (decoder F t : Closed) : Closed := decoderE decoder F ·ₗ t

theorem bodyPath (decoder F e r : Closed) :
    Path (decoderBody decoder F ·ₗ e ·ₗ r)
      (Factor.pack (decoder ·ₗ stripP r ·ₗ F)) := by
  unfold decoderBody
  apply Path.step (.left .root)
  apply Path.step .root
  rw [packOpenSub (s := up (plug e)) (z := payload decoder F)]
  rw [packOpenSub (s := plug r)
    (z := sub (up (plug e)) (payload decoder F))]
  simp only [payload, stripP, FrontierResearch.FiniteTemplates.Program.strip,
    sub, up, plug, closedSub, closedSelf, tagSub]
  exact .refl

theorem entryPath (decoder F t : Closed) :
    Path (decoderEntry decoder F t)
      (Factor.pack (decoder ·ₗ stripP t ·ₗ F)) := by
  unfold decoderEntry decoderE
  refine (Stages.left (Stages.fixedUnroll (decoderBody decoder F)) t).trans ?_
  exact bodyPath decoder F (decoderE decoder F) t

theorem packThrough {m d f x : Closed}
    (h : Path m (Factor.pack (d ·ₗ f)))
    (r : Red m (Factor.pack x)) :
    Red (d ·ₗ f) x := by
  have p : Red (Factor.pack (d ·ₗ f)) (Factor.pack x) :=
    FrontierResearch.Canonical.through h r
  obtain ⟨z, rz, eq⟩ := Recurrence.packRed _ p
  have zx : z = x := by
    apply renInj some (fun _ _ q => Option.some.inj q)
    exact (T.app.inj (T.lam.inj eq)).2.symm
  exact zx ▸ rz

theorem entryLiteral {decoder F t x Y : Closed}
    (dec : Beta (decoder ·ₗ stripP t) Y)
    (r : Red (decoderEntry decoder F t) (Factor.pack x)) :
    ∃ D, Beta D Y ∧ Red (D ·ₗ F) x := by
  refine ⟨decoder ·ₗ stripP t, dec, ?_⟩
  exact packThrough (entryPath decoder F t) r

end FrontierResearch.PrintSlotExact5
```
