import FrontierResearch.RotatingSeeds.Partition

/-! Reaching the chosen program up to conversion is not enough for
descent. On a positive answer every application reduct must still have
a common application reduct with the specified pending call. -/
namespace FrontierResearch.RotatingSeeds.Pending
open T WeakHead Stages
set_option autoImplicit false
variable {A : Type} {u v x y z : T A} {a : T (Option A)}

theorem forget {k : Nat} (h : Trace k u v) : Red u v := by
  induction h with
  | refl => exact .refl
  | step j _ ih => exact .step j.par ih

theorem supply (p : Path u (lam a)) (d : Red (app u v) z) :
    (∃ r s, z = app r s ∧ Red u r ∧ Red v s) ∨ Red (sub (plug v) a) z := by
  obtain ⟨_,l,r⟩ := factor d
  obtain ⟨_,t⟩ := count l
  rcases cut p t with ⟨_,rfl,b,_⟩|⟨_,_,b⟩
  · cases r with
    | app f g => exact .inl ⟨_,_,rfl,(forget b).trans f.red,g⟩
  · exact .inr ((forget b).trans r.red)

theorem stuck (h : ∀ b, ¬ Red u (lam b)) (d : Red (app u v) z) :
    ∃ r s, z = app r s ∧ Red u r ∧ Red v s := by
  generalize e : app u v = m at d
  induction d generalizing u v with
  | refl => exact ⟨_,_,e.symm,.refl,.refl⟩
  | step p _ ih =>
    cases e
    cases p with
    | root => exact (h _ .refl).elim
    | app b c =>
      obtain ⟨_,_,a1,f,g⟩ := ih (fun k r => h k (.step b r)) rfl
      exact ⟨_,_,a1,.step b f,.step c g⟩

def Delivers (m b : T A) :=
  ∀ {r s}, Red m (app r s) → ∃ p q, Red (app r s) (app p q) ∧ Red b (app p q)

theorem joined (f : Beta u x) (g : Beta v y) :
    ∃ p q, Red (app u v) (app p q) ∧ Red (app x y) (app p q) := by
  obtain ⟨_,d,h⟩ := churchRosser.mp f
  obtain ⟨_,e,k⟩ := churchRosser.mp g
  exact ⟨_,_,d.app e,h.app k⟩

theorem pair {b : T (Option (Option A))}
    (p : Path u (lam (lam b))) (f : Beta u x) (g : Beta v y) :
    Delivers (app u v) (app x y) := by
  intro r s d
  rcases supply p d with ⟨_,_,e,l,w⟩|h
  · obtain ⟨rfl,rfl⟩ := app.inj e
    exact joined (l.sound.symm.trans f) (w.sound.symm.trans g)
  · obtain ⟨_,e,_⟩ := Shorten.binder h
    cases e

theorem replace (h : Red u v) {m n : T (Option A)} (d : Red m n) :
    Red (sub (plug u) m) (sub (plug v) n) := by
  have a1 : Red (sub (plug u) m) (sub (plug u) n) :=
    d.map (fun g => g.subst (fun _ => .refl _))
  apply a1.trans
  clear a1 d
  induction h with
  | refl => exact .refl
  | step g _ ih =>
    refine .step (Par.subst (.refl n) ?_) ih
    intro i
    cases i with
    | none => exact g
    | some => exact .refl _

theorem before {h j : T (Option A)} {r s : T A}
    (p : Path u (lam (app h j))) (a1 : ∀ b, ¬ Red h (lam b))
    (l : Red u r) (w : Red v s) (f : Beta (sub (plug v) h) x) (g : Beta (sub (plug v) j) y) :
    ∃ m n, Red (app r s) (app m n) ∧ Red (app x y) (app m n) := by
  obtain ⟨_,i,d⟩ := churchRosser.mp (l.sound.symm.trans p.red.sound)
  obtain ⟨_,rfl,b⟩ := Shorten.binder d
  obtain ⟨_,_,rfl,k,t⟩ := stuck a1 b
  obtain ⟨_,_,q,e⟩ := joined ((replace w k).sound.symm.trans f) ((replace w t).sound.symm.trans g)
  exact ⟨_,_,(i.app .refl).trans (.step WeakHead.Head.root.par q),e⟩

theorem deliver {h j : T (Option A)} {b : T (Option (Option A))}
    (p : Path u (lam (app h j))) (a1 : ∀ c, ¬ Red h (lam c))
    (q : Path (sub (plug v) h) (lam (lam b)))
    (f : Beta (sub (plug v) h) x) (g : Beta (sub (plug v) j) y) :
    Delivers (app u v) (app x y) := by
  intro r s d
  rcases supply p d with ⟨_,_,e,l,w⟩|z1
  · obtain ⟨rfl,rfl⟩ := app.inj e
    exact before p a1 l w f g
  · exact pair q f g z1

end FrontierResearch.RotatingSeeds.Pending
