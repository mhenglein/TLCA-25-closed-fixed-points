# DiagonalFirst · Lean input

The first rigidity proof failed on field notation. See [Diagonal](Diagonal.md). Expected failure, excluded from the positive results.

[Transcript](../../../results/wave27/example/DiagonalFirst.txt) · [Replay](../README.md#replay) · SHA-256 `dc834d35c228f62a1dc131981b6b57ecca479740e72e9481bc7aabc23142373a`

```lean
import FrontierResearch.Relevant
/- Two tests force an open term to project a single coordinate.
   Application to retractions onto simultaneous readings follows below. -/
namespace FrontierResearch.Wave27Diagonal
open T Relevant
local infixl:70 " ·ₗ " => T.app
variable {A B : Type}

def sz {A : Type} : T A → Nat
  | var _ => 1
  | app f x => sz f + sz x + 1
  | lam m => sz m + 1

theorem renSize (m : T A) (f : A → B) : sz (ren f m) = sz m := by
  induction m generalizing B with
  | var => rfl
  | app _ _ a b => rw [ren,sz,a,b,sz]
  | lam _ a => rw [ren,sz,a,sz]

theorem agrees (t : T A) (s r : A → T B) (n : Nat)
    (locals : ∀ a, s a = r a ∨ n ≤ sz (s a)) (small : sz (sub s t) < n) :
    sub s t = sub r t := by
  induction t generalizing B with
  | var x => exact (locals x).resolve_right (Nat.not_le.mpr small)
  | app _ _ a b =>
    rw [sub,sz] at small
    rw [sub, sub, a _ _ locals (by omega), b _ _ locals (by omega)]
  | lam _ ih =>
    rw [sub,sz] at small
    rw [sub,sub]
    apply congrArg lam
    apply ih _ _ _ (by omega)
    rintro (_|x)
    · exact .inl rfl
    rcases locals x with e|e
    · exact .inl (by rw [up,up,e])
    · exact .inr (by rw [up,renSize];exact e)

def pin : Closed := mark 0

theorem specialize {m n : T A} (red : Red m n) (s : A → T B) :
    Beta (sub s m) (sub s n) := by
  induction red with
  | refl => exact .refl
  | step p _ ih => exact (p.subst (fun x => Par.refl (s x))).sound.trans ih

theorem forced (t : T A)
    (h : Beta (sub (fun _ => pin) t) pin)
    (k : Beta (sub (fun _ => ident) t) ident) :
    ∃ a : A, Red t (var a) := by
  let s : A → Closed := fun _ => pin
  let r : A → Closed := fun _ => ident
  obtain ⟨_,l,right⟩ := churchRosser.mp h
  have E := (markRigid 0).eq right
  subst_vars
  have f : Filling 0 s := fun _ => .inr rfl
  obtain ⟨u,red,eq⟩ := f.pull l
  have loc : ∀ a, s a = r a ∨ sz pin ≤ sz (s a) := fun _ => .inr (Nat.le_refl _)
  have impossible (q : sub s u = sub r u) : False := by
    have d := rigidBeta (markRigid 0) (rigidLam (rigidSpine none 0))
      (show Beta pin ident from by
        have e := (specialize red r).symm.trans k
        rw [← q,eq] at e
        exact e)
    cases d
  cases u with
  | var x => exact ⟨x,red⟩
  | lam => cases eq
  | app v w =>
    have len := congrArg sz eq
    rw [sub,sz] at len
    apply False.elim
    apply impossible
    rw [sub,sub,agrees v s r _ loc (by omega),agrees w s r _ loc (by omega)]
```
