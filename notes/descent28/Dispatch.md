# Dispatch · Lean input

28 December 2026 · [ordinary argument](../../reviews/descent28/waits.md) · [axioms](../../results/descent28/Dispatch.txt)

For a modified wait with a literal head selection, compare two successful waits. The weak head path and body equality are hypotheses. No program index construction, global bound or reader separation is formalized.

SHA-256 `f307ce61e845542589b00d45303eeaffce4d59ce575094de5430d61764429787`

```lean
import FrontierResearch.LiteralReturn.Dispatch
import FrontierResearch.OpenLabels.Wait

/- Exact endpoint split for a successful retained-numeral wait.  The
   selector/compiler hypotheses are deliberately abstracted to the Path and
   substitution facts supplied by Dispatch.select/consume. -/
namespace S28Dispatch
open FrontierResearch T Stages WeakHead Factor LiteralReturn
local infixl:70 " ·ₗ " => T.app

theorem pendingArgs {n n' g g' P z z' : Closed}
    (hn : normal n = true) (hn' : normal n' = true)
    (e : P = g ·ₗ z) (e' : P = g' ·ₗ z')
    (r : Red n z) (r' : Red n' z') : n = n' := by
  have q : g ·ₗ z = g' ·ₗ z' := e.symm.trans e'
  have az : z = z' := (app.inj q).2
  exact (Rigid.eq (normalRigid hn) r).symm.trans
    (az.trans (Rigid.eq (normalRigid hn') r'))

theorem noAppFromLam {b : Body} {g z : Closed}
    (r : Red (lam b) (g ·ₗ z)) : False := by
  obtain ⟨_, e, _⟩ := Shorten.binder r
  cases e

theorem successfulSplit {F n R P : Closed} {b : Body}
    (selected : Path F (lam b))
    (body : sub (plug n) b = R)
    (r : Red (F ·ₗ n) P) :
    (∃ g z, P = g ·ₗ z ∧ Red n z) ∨ Red R P := by
  rcases LiteralReturn.Dispatch.consume selected r with q | q
  · exact .inl q
  · rw [body] at q
    exact .inr q

theorem compareSuccessful
    {F F' n n' R R' P : Closed} {b b' bR bR' : Body}
    (selected : Path F (lam b))
    (body : sub (plug n) b = R)
    (selected' : Path F' (lam b'))
    (body' : sub (plug n') b' = R')
    (isAbs : R = lam bR) (isAbs' : R' = lam bR')
    (hn : normal n = true) (hn' : normal n' = true)
    (l : Red (F ·ₗ n) P) (r : Red (F' ·ₗ n') P) :
    n = n' ∨ (Red R P ∧ Red R' P) := by
  rcases successfulSplit selected body l with p | a <;>
    rcases successfulSplit selected' body' r with q | d
  · obtain ⟨g,z,e,u⟩ := p
    obtain ⟨g',z',e',v⟩ := q
    exact .inl (pendingArgs hn hn' e e' u v)
  · obtain ⟨g,z,e,u⟩ := p
    rw [isAbs'] at d
    rw [e] at d
    exact (noAppFromLam d).elim
  · obtain ⟨g,z,e,u⟩ := q
    rw [isAbs] at a
    rw [e] at a
    exact (noAppFromLam a).elim
  · exact .inr ⟨a,d⟩

theorem failureWait {F n : Closed} (zeroF : OpenLabels.Wait.Zero F) :
    OpenLabels.Wait.Zero (F ·ₗ n) :=
  OpenLabels.Wait.slotZero zeroF n

end S28Dispatch
#print axioms S28Dispatch.compareSuccessful
#print axioms S28Dispatch.failureWait
```
