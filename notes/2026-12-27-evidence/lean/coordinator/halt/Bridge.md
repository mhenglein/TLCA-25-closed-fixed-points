# Bridge.lean

Historical Lean input for coordinator/halt. See [scope and replay](../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
import FrontierResearch.UniformViews.Expose

/- For the halt in a returning computation, can filling one data tuple
   recover s s, while substituting a strict half B for s keeps the free
   data in an unsolvable header? Works on finite terms with arbitrary
   capture-avoiding substitutions. No evaluation bound is assumed. -/
namespace HaltBridge
open FrontierResearch FrontierResearch.T FrontierResearch.Probes
open FrontierResearch.UniformViews FrontierResearch.WeakHead
set_option autoImplicit false

variable {A C : Type} {m n : T A} {x : A} {i : Nat}

def Quiet (m : T A) : Prop :=
  ∀ {w : T A} {x : A}, Red m w → BohmView.Head x w → False

theorem Quiet.next (q : Quiet m) (r : Red m n) : Quiet n :=
  fun h v => q (r.trans h) v

theorem Quiet.change (q : Quiet m) (e : Beta m n) : Quiet n := by
  intro w y h v
  obtain ⟨_,l,r⟩ := churchRosser.mp (e.trans h.sound)
  exact q l (headRed v r)

def Strict (b : T A) := ∀ w, Quiet (app b w) → Quiet w

theorem demand {u : T (Option A)} (d : BohmView.Head none u)
    {w z : T A} (r : Red w z) (v : BohmView.Head x z) :
    ∃ t, Red (sub (plug w) u) t ∧ BohmView.Head x t := by
  induction d with
  | var => exact ⟨_,r,v⟩
  | app _ ih =>
    obtain ⟨_,a,b⟩ := ih
    exact ⟨_,a.app .refl,.app b⟩

theorem strict {u : T (Option A)} (d : BohmView.Head none u)
    (e : Beta m (lam u)) : Strict m := by
  intro w q t y r v
  have a : Quiet (sub (plug w) u) := Quiet.next (q.change (Beta.app e .refl))
    (Red.step WeakHead.Head.root.par .refl)
  obtain ⟨_,l,h⟩ := demand d r v
  exact a l h

/-- B's four other slots and final slot can be completely arbitrary. -/
theorem half (a b c d e : T (Option A)) :
    Strict (lam (app (app (app (app (app (var none) a) b) c) d) e)) :=
  strict (.app (.app (.app (.app (.app .var))))) .refl

theorem fromStack {t : T A} (r : Spine.Stack (var x) i t) :
    BohmView.Head x t := by
  induction r with
  | nil => exact .var
  | push _ ih => exact .app ih

theorem stopped (d : BohmView.Head x m) (h : WeakHead.Head m n) : False := by
  induction d generalizing n with
  | var => cases h
  | app r ih =>
    cases h with
    | root => cases r
    | left b => exact ih b

variable {a : Option A → T C} {z : C} {b : T A} {u : T (Option A)}

/-- In the observed weak-head path no step can have been caused by a
    replacement. Data heads would survive with b. The other name remains
    a variable under a. -/
theorem follow {t : T C} (e : a none = var z) (q : Quiet (sub (plug b) u))
    (p : Path (sub a u) t) :
    ∃ v, Red u v ∧ sub a v = t := by
  generalize h : sub a u = y at p
  induction p generalizing u with
  | refl => exact ⟨_,.refl,h⟩
  | step r _ ih =>
    rw [← h] at r
    rcases Expose.pull r with ⟨x,_,s⟩ | ⟨v,d,w⟩
    · cases x with
      | none => exact (stopped ((fromStack s).subst a e) r).elim
      | some x => exact (q .refl ((fromStack s).subst (plug b) (z := x) rfl)).elim
    have l := Red.step d.par .refl
    obtain ⟨_,f,g⟩ := ih (q.next (subRed _ l)) w
    exact ⟨_,l.trans f,g⟩

theorem onlyVar (q : Quiet (sub (plug b) u))
    (h : sub a u = var z) : u = var none := by
  cases u with
  | var x =>
    cases x with
    | none => rfl
    | some x => exact (q (x := x) .refl .var).elim
  | lam | app => cases h

theorem onlyApp {t : T C} (e : a none = var z) (q : Quiet (sub (plug b) u))
    (h : sub a u = app (var z) t) :
    ∃ v, u = app (var none) v ∧ sub a v = t := by
  cases u with
  | var x =>
    cases x with
    | none => rw [sub,e] at h; cases h
    | some x => exact (q (x := x) .refl .var).elim
  | lam => cases h
  | app l r =>
    obtain ⟨j,k⟩ := T.app.inj h
    have silent : Quiet (sub (plug b) l) := by
      intro w x g f
      exact q (g.app .refl) (.app f)
    exact ⟨_,congrArg (fun y => app y r) (onlyVar silent j),k⟩

theorem recover (e : a none = var z) (d : Strict b) (q : Quiet (sub (plug b) u))
    (r : Red (sub a u) (spine z i)) : Red u (spine none i) := by
  induction i generalizing u with
  | zero =>
    obtain ⟨_,p,h⟩ := factor r
    rw [spine] at h
    cases h
    obtain ⟨_,f,g⟩ := follow e q p
    rw [onlyVar (q.next (subRed _ f)) g] at f
    exact f
  | succ i ih =>
    obtain ⟨_,p,h⟩ := factor r
    rw [spine] at h
    cases h with
    | app j k =>
      cases j
      obtain ⟨v,f,g⟩ := follow e q p
      obtain ⟨w,rfl,l⟩ := onlyApp e (q.next (subRed _ f)) g
      rw [← l] at k
      exact f.trans (.app .refl (ih (d _ (q.next (subRed _ f))) k))

theorem bridge (e : a none = var z) (d : Strict b) (q : Quiet (sub (plug b) u))
    (r : Beta (sub a u) (spine z i)) : Red u (spine none i) := by
  obtain ⟨_,l,h⟩ := churchRosser.mp r
  rw [Rigid.eq (rigidSpine z i) h] at l
  exact recover e d q l

theorem halt {v : T A} (e : a none = var z) (d : Strict b)
    (q : Quiet v) (g : Beta (sub (plug b) u) v)
    (r : Beta (sub a u) (app (var z) (var z))) : Beta v (app b b) := by
  have k := bridge (i := 1) e d (q.change g.symm) r
  exact g.symm.trans (subRed (plug b) k).sound

#print axioms bridge
#print axioms halt

end HaltBridge

```
