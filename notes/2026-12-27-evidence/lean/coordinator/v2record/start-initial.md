# start-initial.lean

Historical Lean input for coordinator/v2record. See [scope and replay](../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
import FrontierResearch
open FrontierResearch FrontierResearch.T
namespace R4v2
-- Does the common opening yield the same corner when u fires on only
-- one side, both copies of the key change on the other, and P also
-- occurs as the unchanged terminal? Keep both list contexts arbitrary.
abbrev Under := T (Option Empty)
def pair (k x : Closed) : Closed :=
  lam (app (app (var none) (ren some k)) (ren some x))
def list (prefix tail : Under) (k x : Closed) : Closed :=
  lam (app (app prefix (app (var none) (ren some (pair k x)))) tail)
def body (z : Closed) (f g : Under) (k x : Closed) :=
  app (app z k) (list f g k x)
def wait (o p : Closed) := app (app (const o) ident) p
theorem liftBody {k k' x x' : Closed} (z : Closed) (f g : Under)
    (a : Par k k') (b : Par x x') :
    Par (body z f g k x) (body z f g k' x') := by
  have r : Par (pair k x) (pair k' x') :=
    .lam (.app (.app (.refl _) (a.rename some)) (b.rename some))
  exact .app (.app (.refl _) a)
    (.lam (.app (.app (.refl _) (.app (.refl _) (r.rename some))) (.refl _)))
theorem supply {m n : Closed} (p : Closed) (h : Par m n) :
    Par (wait m p) (app n p) := by
  have e := Par.root (h.rename some) (Par.refl ident)
  rw [cancel] at e
  exact .app e (.refl _)
theorem commonStart (z : Closed) (f g : Under) {d d' p x : Closed}
    (keys : Par d d') (start : Par p x) :
    let O := body z f g
    Par (wait (O d p) p) (app (O d x) p) ∧
    Par (wait (O d p) p) (wait (O d' x) p) ∧
    Par (app (O d x) p) (app (O d' x) p) ∧
    Par (wait (O d' x) p) (app (O d' x) p) :=
  ⟨supply p (liftBody z f g (.refl _) start),
   .app (.app (.lam ((liftBody z f g keys start).rename some)) (.refl _)) (.refl _),
   .app (liftBody z f g keys (.refl _)) (.refl _),
   supply p (.refl _)⟩
#print commonStart
#print axioms commonStart
end R4v2

```
