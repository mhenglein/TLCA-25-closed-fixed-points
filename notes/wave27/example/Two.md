# Two · Lean input

One constant test and a separated tuple missing the test value force the identity. See [application](diagonal-application.md). Passed with warnings treated as errors.

[Transcript](../../../results/wave27/example/Two.txt) · [Replay](../README.md#replay) · SHA-256 `f544cb9dec04d71d406d6137e9a64f7a36999cbdcee0668a5723bc839d1e0d09`

```lean
import FrontierResearch.Relevant
/- One diagonal test leaves only projections and the constant pin.
   A separated tuple avoiding the pin forces all projections to be correct. -/
namespace FrontierResearch.Wave27Two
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


theorem dichotomy (t : T A)
    (h : Beta (sub (fun _ => pin) t) pin) :
    (∃ a : A, Red t (var a)) ∨ (∀ r : A → Closed, Beta (sub r t) pin) := by
  let s : A → Closed := fun _ => pin
  obtain ⟨w₀,l,right⟩ := churchRosser.mp h
  have E : w₀ = pin := Rigid.eq (markRigid 0) right
  subst w₀
  have f : Filling 0 s := fun _ => .inr rfl
  obtain ⟨u,red,eq⟩ := f.pull l
  cases u with
  | var x => exact .inl ⟨x,red⟩
  | lam => cases eq
  | app v w =>
    right
    intro r
    have loc : ∀ a, s a = r a ∨ sz pin ≤ sz (s a) := fun _ => .inr (Nat.le_refl _)
    have len := congrArg sz eq
    rw [sub,sz] at len
    have same : sub s (app v w) = sub r (app v w) := by
      rw [sub,sub,agrees v s r _ loc (by omega),agrees w s r _ loc (by omega)]
    have b := specialize red r
    rw [← same,eq] at b
    exact b

def respects (r : A → T A) (v : A → Closed) :=
  ∀ i, Beta (sub v (r i)) (v i)

theorem identity (r : A → T A) (v : A → Closed)
    (sep : ∀ i j, Beta (v i) (v j) → i = j)
    (avoid : ∀ i, ¬ Beta pin (v i))
    (p : respects r (fun _ => pin)) (vfix : respects r v)
    (x : A → Closed) : respects r x := by
  intro i
  rcases dichotomy _ (p i) with ⟨j,h⟩ | h
  · have e := sep j i ((specialize h v).symm.trans (vfix i))
    subst j
    exact specialize h x
  · exact False.elim (avoid i ((h v).symm.trans (vfix i)))

-- The point fixed by the map can differ from the generators of its range.
def reading (g x : A → Closed) :=
  ∃ Y : Closed, ∀ i, Beta (Y ·ₗ g i) (x i)

theorem noReturn (g v : A → Closed)
    (sep : ∀ i j, Beta (v i) (v j) → i = j)
    (avoid : ∀ i, ¬ Beta pin (v i))
    (missing : ∃ w, ¬ reading g w)
    (r : A → T A) (p : respects r (fun _ => pin)) (vfix : respects r v)
    (into : ∀ x : A → Closed, reading g (fun i => sub x (r i))) : False := by
  obtain ⟨w,miss⟩ := missing
  obtain ⟨y,e⟩ := into w
  exact miss ⟨y,fun i => (e i).trans (identity r v sep avoid p vfix w i)⟩

#print axioms dichotomy
#print axioms identity
#print axioms noReturn
end FrontierResearch.Wave27Two
```
