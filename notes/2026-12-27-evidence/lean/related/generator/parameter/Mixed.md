# Mixed.lean

Historical Lean input for related/generator/parameter. See [scope and replay](../../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean

/-! Private continuation after Cycles.lean. Mixed readings can change
    any subterm to a protected solution of speed r, and replace a
    distinguished free letter by anything, including under binders.
    Can a stage at r then be confused with a stage at s different from r? -/
namespace FrontierResearch.Mixed
open T Cycles
open BohmView (Head)
open WeakHead (Path)
variable {A B : Type} {m n o p q : T A} {r s j k a b : Nat} {x : A}

def Only (r : Nat) (m : T A) := ∀ {s}, Hit s m → r = s

theorem onlyUns (h : Uns m) (g : Hit r m) : Only r m :=
  fun u => uniqueHit h g u

theorem Only.subst (h : Only r m) (σ : A → T B) : Only r (sub σ m) := by
  rintro s ⟨C,τ,us,vs,q,e,w,d,b,i,X,t,g⟩
  rw [subSub] at g
  exact h ⟨C,_,us,vs,q,e,w,d,b,i,X,t,g⟩

theorem Only.rename (h : Only r m) (f : A → B) : Only r (ren f m) := by
  rw [BohmSeed.renAsSub]
  exact h.subst _

theorem Only.add (h : Only r m) (u : T A) : Only r (app m u) := by
  rintro s ⟨C,τ,us,vs,q,e,w,d,b,i,X,t,g⟩
  exact h ⟨C,τ,sub τ u :: us,vs,q,e,w,d,b,i,X,t,g⟩

theorem Only.beta (h : Only r m) (u : Beta m n) : Only r n := by
  rintro s ⟨C,τ,us,vs,q,e,w,d,b,i,X,t,g⟩
  exact h ⟨C,τ,us,vs,q,e,w,d,b,i,X,t,(betaFeed (subBeta τ u) us).trans g⟩

/-- Left at the placeholder is neutral. The right of a guard admits hits
    only at r under *any* substitution, and may be paired to anything. -/
inductive Bond (r : Nat) : {A : Type} → A → T A → T A → Prop where
  | hole {A : Type} {x : A} {m n : T A} : Head x m → Bond r x m n
  | guard {A : Type} {x : A} {m n : T A} : Only r n → Bond r x m n
  | var {A : Type} {x y : A} : Bond r x (var y) (var y)
  | app {A : Type} {x : A} {m n p q : T A} :
      Bond r x m p → Bond r x n q → Bond r x (app m n) (app p q)
  | lam {A : Type} {x : A} {a b : T (Option A)} :
      Bond r (some x) a b → Bond r x (lam a) (lam b)

theorem Bond.rename (h : Bond r x m n) (f : A → B) :
    Bond r (f x) (ren f m) (ren f n) := by
  induction h generalizing B with
  | hole e => exact .hole (e.rename f)
  | guard e => exact .guard (e.rename f)
  | var => exact .var
  | app _ _ l g => exact .app (l f) (g f)
  | lam _ ih => exact .lam (ih (Option.map f))

theorem Bond.subst (h : Bond r x m n) {σ τ : A → T B} {y : B} (e : σ x = T.var y)
    (d : ∀ i, Bond r y (σ i) (τ i)) : Bond r y (sub σ m) (sub τ n) := by
  induction h generalizing B with
  | hole a => exact .hole (a.subst _ e)
  | guard a => exact .guard (a.subst τ)
  | var => exact d _
  | app _ _ l g => exact .app (l e d) (g e d)
  | lam _ ih =>
    refine .lam (ih ?_ ?_)
    · rw [up,e]; rfl
    · intro i
      cases i with
      | none => exact .var
      | some i => exact (d i).rename some

theorem Bond.apply {u v : T (Option A)} (h : Bond r (some x) u v) (g : Bond r x m n) :
    Bond r x (sub (plug m) u) (sub (plug n) v) := by
  refine h.subst rfl ?_
  intro i
  cases i with
  | none => exact g
  | some => exact .var

theorem send (h : Bond r x m n) (d : Par m p) : ∃ t, Par n t ∧ Bond r x p t := by
  induction d with
  | var => exact ⟨_,.refl _,h⟩
  | lam _ ih =>
    cases h with
    | hole a => cases a
    | guard a => exact ⟨_,.refl _,.guard a⟩
    | lam a =>
      obtain ⟨_,b,f⟩ := ih a
      exact ⟨_,.lam b,.lam f⟩
  | app l g ih jh =>
    cases h with
    | hole a => exact ⟨_,.refl _,.hole (a.par (.app l g))⟩
    | guard a => exact ⟨_,.refl _,.guard a⟩
    | app a b =>
      obtain ⟨_,u,f⟩ := ih a
      obtain ⟨_,v,e⟩ := jh b
      exact ⟨_,.app u v,.app f e⟩
  | root _ _ ih jh =>
    cases h with
    | hole a => cases a with | app a => cases a
    | guard a => exact ⟨_,.refl _,.guard a⟩
    | app a b =>
      cases a with
      | hole a => cases a
      | guard a => exact ⟨_,.refl _,.guard (a.add _)⟩
      | lam a =>
        obtain ⟨_,u,f⟩ := ih a
        obtain ⟨_,v,e⟩ := jh b
        exact ⟨_,.root u v,.apply f e⟩

theorem receive (h : Bond r x m n) (d : Par n p) : ∃ t, Par m t ∧ Bond r x t p := by
  induction d with
  | var => exact ⟨_,.refl _,h⟩
  | lam a ih =>
    cases h with
    | hole e => exact ⟨_,.refl _,.hole e⟩
    | guard e => exact ⟨_,.refl _,.guard (e.beta (.lam a.sound))⟩
    | lam g =>
      obtain ⟨_,b,f⟩ := ih g
      exact ⟨_,.lam b,.lam f⟩
  | app l g ih jh =>
    cases h with
    | hole a => exact ⟨_,.refl _,.hole a⟩
    | guard a => exact ⟨_,.refl _,.guard (a.beta (.app l.sound g.sound))⟩
    | app a b =>
      obtain ⟨_,u,f⟩ := ih a
      obtain ⟨_,v,e⟩ := jh b
      exact ⟨_,.app u v,.app f e⟩
  | root l g ih jh =>
    cases h with
    | hole a => exact ⟨_,.refl _,.hole a⟩
    | guard a => exact ⟨_,.refl _,.guard (a.beta (Par.root l g).sound)⟩
    | app a b =>
      cases a with
      | hole a => exact ⟨_,.refl _,.hole (.app a)⟩
      | guard a => exact ⟨_,.refl _,.guard (Only.beta (a.add _) (Par.root l g).sound)⟩
      | lam a =>
        obtain ⟨_,u,f⟩ := ih a
        obtain ⟨_,v,e⟩ := jh b
        exact ⟨_,.root u v,.apply f e⟩

theorem Bond.go (h : Bond r x m n) (u : Red m p) :
    ∃ t, Red n t ∧ Bond r x p t := by
  induction u generalizing n with
  | refl => exact ⟨_,.refl,h⟩
  | step a _ ih =>
    obtain ⟨_,d,g⟩ := send h a
    obtain ⟨_,f,w⟩ := ih g
    exact ⟨_,.step d f,w⟩

theorem Bond.come (h : Bond r x m n) (u : Red n p) :
    ∃ t, Red m t ∧ Bond r x t p := by
  induction u generalizing m with
  | refl => exact ⟨_,.refl,h⟩
  | step a _ ih =>
    obtain ⟨_,d,g⟩ := receive h a
    obtain ⟨_,f,w⟩ := ih g
    exact ⟨_,.step d f,w⟩


/-- On a right reading still able to hit another speed, no guard can
    be on the active path of a weak head step. -/
theorem move (h : Bond r x m n) (u : ¬ Only r n) (e : Step a m p) :
    ∃ t, Step a n t ∧ Bond r x p t := by
  induction e generalizing n with
  | root f =>
    cases h with
    | hole h => cases h with | app h => cases h
    | guard h => exact (u h).elim
    | app a b =>
      cases a with
      | hole h => cases h
      | guard h => exact (u (h.add _)).elim
      | lam a => exact ⟨_,.root f,a.apply b⟩
  | left f e ih =>
    cases h with
    | hole h => cases h with | app h => exact (noFlow h e).elim
    | guard h => exact (u h).elim
    | app a b =>
      obtain ⟨_,w,g⟩ := ih a (fun h => u (h.add _))
      exact ⟨_,.left f w,.app g b⟩

def Active (r : Nat) (x : A) (m n : T A) := Bond r x m n ∧ ¬ Only r n

theorem Active.across (h : Active r x m n) (e : Step a m p) :
    ∃ t, Step a n t ∧ Active r x p t := by
  obtain ⟨_,w,g⟩ := move h.1 h.2 e
  exact ⟨_,w,g,fun f => h.2 (f.beta w.erase.par.sound.symm)⟩

theorem Active.path (h : Active r x m n) (e : Path m p) :
    ∃ t, Path n t ∧ Active r x p t := by
  induction e generalizing n with
  | refl => exact ⟨_,.refl,h⟩
  | step a _ ih =>
    obtain ⟨_,u⟩ := depth a
    obtain ⟨_,d,g⟩ := h.across u
    obtain ⟨_,f,w⟩ := ih g
    exact ⟨_,.step d.erase f,w⟩

theorem Active.step (h : Active r x m n) (e : Step a m p) (f : Step b n q) :
    a = b ∧ Active r x p q := by
  obtain ⟨_,w,g⟩ := h.across e
  obtain ⟨rfl,rfl⟩ := w.det f
  exact ⟨rfl,g⟩

variable {C D : T A → Prop} {l d : Nat}
theorem Active.back (h : Active r x m n) (c : Program C a j)
    (u : On C a m) (e : Path n p) :
    ∃ t, On C a t ∧ Active r x t p := by
  induction e generalizing m with
  | refl => exact ⟨_,u,h⟩
  | step f _ ih =>
    obtain ⟨_,_,g,_,w⟩ := c.next u
    obtain ⟨_,d,l⟩ := h.across g
    cases f.det d.erase
    exact ih l w

theorem Active.lower (h : Active r x m n) (c : Program D b k)
    (u : Block a j m o) (v : On D b n) : b ≤ a := by
  induction u generalizing n with
  | last g =>
    obtain ⟨_,_,f,e,_⟩ := c.next v
    rw [(h.step g f).1]
    exact e
  | more _ g _ ih =>
    obtain ⟨_,_,f,_,w⟩ := c.next v
    exact ih (h.step g f).2 w

theorem Active.upper (h : Active r x m n) (c : Program C a j)
    (u : On C a m) (v : Block b k n p) : a ≤ b := by
  induction v generalizing m with
  | last g =>
    obtain ⟨_,_,f,e,_⟩ := c.next u
    rw [← (h.step f g).1]
    exact e
  | more _ g _ ih =>
    obtain ⟨_,_,f,_,w⟩ := c.next u
    exact ih (h.step f g).2 w

theorem Active.align (h : Active r x m n) (u : Block a j m o) (v : Block a k n p) :
    j = k ∧ Active r x o p := by
  induction u generalizing n k with
  | last f =>
    cases v with
    | last g => exact ⟨rfl,(h.step f g).2⟩
    | more l g _ => exact (Nat.ne_of_lt l (h.step f g).1).elim
  | more l f _ ih =>
    cases v with
    | last g => exact (Nat.ne_of_lt l (h.step f g).1.symm).elim
    | more _ g q =>
      obtain ⟨a,w⟩ := ih (h.step f g).2 q
      exact ⟨congrArg Nat.succ a,w⟩

theorem Active.same (h : Active r x m n) (c : Program C a j) (d : Program D b k)
    (u : On C a m) (v : On D b n) : j = k := by
  obtain ⟨_,_,e,f⟩ := u
  obtain ⟨_,_,g,l⟩ := v
  have p := h.lower d e ⟨_,_,g,l⟩
  have q := h.upper c ⟨_,_,e,f⟩ g
  cases Nat.le_antisymm p q
  have t := (h.align e g).2
  obtain ⟨_,y,_⟩ := c.repeatBlock f
  obtain ⟨_,z,_⟩ := d.repeatBlock l
  exact (t.align y z).1

theorem Active.compare (h : Active r x m n) (c : Program C a j) (d : Program D b k)
    (u : C o) (v : D p) (y : Beta m o) (z : Beta n p) : j = k := by
  obtain ⟨_,ym,yo⟩ := churchRosser.mp y
  obtain ⟨_,wn,wg⟩ := h.1.go ym
  obtain ⟨_,zn,zp⟩ := churchRosser.mp (wn.sound.symm.trans z)
  obtain ⟨_,em,eg⟩ := wg.come zn
  have t : Active r x _ _ := ⟨eg,fun q => h.2 (q.beta (wn.trans zn).sound.symm)⟩
  obtain ⟨_,f,a⟩ := c.persist u (yo.trans em)
  obtain ⟨_,l,mn⟩ := t.path f
  obtain ⟨_,g,b⟩ := d.persist v (zp.trans l.red)
  obtain ⟨_,w,ab⟩ := mn.back c (c.start a) g
  exact ab.same c d w (d.start b)

theorem mixedSpeed (h : Bond r x m n) (c : Can r a o) (d : Can s b p)
    (y : Beta m o) (z : Beta n p) : r = s := by
  by_cases only : Only r n
  · obtain ⟨q,e,w,i,u,v,X,t,us,_,rfl⟩ := d
    apply only
    refine ⟨A,T.var,[],us,q,e,w,i,u,v,X,t,?_⟩
    rw [feed,subId]
    exact z
  · exact Nat.add_left_cancel
      (Active.compare ⟨h,only⟩ (canon _ _) (canon _ _) c d y z)

#print axioms send
#print axioms receive
#print axioms mixedSpeed


def half : T A := lam (app (var none) (var none))
def omegaLoop : T A := app half half

theorem halfRigid : Rigid (half : T A) := by
  intro t u
  cases u with
  | lam d =>
    cases d with
    | app a b => cases a; cases b; rfl

theorem omegaRigid : Rigid (omegaLoop : T A) := by
  intro t u
  cases u with
  | app a b => rw [halfRigid a,halfRigid b]; rfl
  | root a b =>
    cases a with
    | app l g =>
      cases l; cases g
      rw [halfRigid b]
      rfl

theorem oz (us : List (T A)) (u : Red (feed omegaLoop us) n) :
    ∃ vs, n = feed omegaLoop vs := by
  generalize e : feed omegaLoop us = t at u
  induction u generalizing us with
  | refl => exact ⟨_,e.symm⟩
  | step a _ ih =>
    rw [← e] at a
    obtain ⟨_,vs,f,_,rfl⟩ := stackCut us a
    rw [omegaRigid f] at ih
    exact ih vs rfl

theorem loopPath (s : Step a m m) (h : Path m n) : n = m := by
  induction h with
  | refl => rfl
  | step g _ ih =>
    cases s.erase.det g
    exact ih s

theorem flatBlock (s : Step a m m) (h : Block b k m n) : a = b := by
  induction h with
  | last d => exact (s.det d).1
  | more _ d _ ih =>
    cases (s.det d).2
    exact ih s

theorem flatLast (s : Step a m m) (h : Block b (k+1) m n) : False := by
  obtain rfl := flatBlock s h
  cases h with
  | more e g _ => exact Nat.ne_of_lt e (s.det g).1

theorem omegaOnly (r : Nat) : Only r (omegaLoop : T A) := by
  rintro s ⟨B,σ,us,vs,q,e,w,d,b,i,X,t,g⟩
  obtain ⟨_,l,h⟩ := churchRosser.mp g
  obtain ⟨ys,same⟩ := oz us l
  have v : Step (0+ys.length) (feed omegaLoop ys) (feed omegaLoop ys) :=
    Step.add (m := omegaLoop) (n := omegaLoop) (.root rfl) ys
  rw [same] at h
  have c := canon s vs.length (A := B)
  obtain ⟨_,p,f⟩ := c.persist ⟨q,e,w,d,b,i,X,t,vs,rfl,rfl⟩ h
  rw [loopPath v p] at f
  obtain ⟨_,a,_⟩ := c.repeatBlock f
  rw [Nat.add_comm] at a
  exact (flatLast v a).elim

theorem anyKey (r : Nat) (m n v : T A) :
    Bond r x m (app (app omegaLoop n) v) :=
  .guard (Only.add (Only.add (omegaOnly r) _) _)

theorem anyLoaded (m : T A) (u : Uns n) (h : Hit r n) (g : Beta (app n o) p) :
    Bond r x m p := .guard (Only.beta (Only.add (onlyUns u h) o) g)

#print axioms omegaOnly
#print axioms anyLoaded
end FrontierResearch.Mixed

```
