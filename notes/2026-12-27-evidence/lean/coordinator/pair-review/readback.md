# readback.lean

Historical Lean input for coordinator/pair-review. See [scope and replay](../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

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


end HaltBridge

/- Question 2. Can a term specializing to the literal closed pair
   reach an open header with a closed terminal while keeping data in
   its right half? No assumption on the syntactic shape of the source. -/
namespace ClosedHalt
open FrontierResearch FrontierResearch.T FrontierResearch.Probes
open FrontierResearch.UniformViews FrontierResearch.WeakHead HaltBridge
set_option autoImplicit false
local infixl:70 " ⬝ " => T.app
variable {A C : Type} {m n p q t l v : T A} {a : A → Closed}

def embed (b : Closed) : T A := sub Empty.elim b
def Ground (m : T A) := ∃ b, m = embed b
def Settles (m : T A) := ∃ n, Red m n ∧ Ground n
def Zero (m : T A) := ∀ j, ¬ Red m (lam j)

theorem subEmbed (a : A → Closed) (X : Closed) :
    sub a (embed X) = X := by
  rw [embed,subSub]
  exact (congrArg (fun f => sub f X) (show (fun i : Empty => sub a (Empty.elim i)) = var
    from funext (fun i => nomatch i))).trans (subId X)

theorem Ground.next (g : Ground m) (r : Red m n) : Ground n := by
  obtain ⟨b,rfl⟩ := g
  obtain ⟨_,_,e⟩ := pullRed (s := Empty.elim) (m := b) (fun i => nomatch i) r
  exact ⟨_,e.symm⟩

theorem Ground.arg (g : Ground (m ⬝ n)) : Ground n := by
  obtain ⟨b,e⟩ := g
  cases b with
  | var x => exact nomatch x
  | app _ _ => exact ⟨_,(T.app.inj e).2⟩
  | lam => cases e

theorem Ground.noHead {x : A} (g : Ground m) (h : BohmView.Head x m) : False := by
  induction h with
  | var =>
    obtain ⟨b,e⟩ := g
    cases b with
    | var i => exact nomatch i
    | app | lam => cases e
  | app _ ih =>
    obtain ⟨b,e⟩ := g
    cases b with
    | var i => exact nomatch i
    | app _ _ => exact ih ⟨_,(T.app.inj e).1⟩
    | lam => cases e

theorem Settles.change (g : Settles m) (e : Beta m n) : Settles n := by
  obtain ⟨_,r,h⟩ := g
  obtain ⟨_,l,t⟩ := churchRosser.mp (e.symm.trans r.sound)
  exact ⟨_,l,h.next t⟩

theorem Settles.quiet (g : Settles m) : Quiet m := by
  obtain ⟨_,r,h⟩ := g
  have z : Quiet _ := fun k d => (h.next k).noHead d
  intro _ _ k d
  exact z.change r.sound.symm k d

theorem Settles.norm {X : Closed} (g : Settles m) (h : Red (sub a m) X)
    (d : Rigid X) : Red m (embed X) := by
  obtain ⟨_,r,b,rfl⟩ := g
  have j := subRed a r
  rw [subEmbed] at j
  obtain ⟨_,l,k⟩ := j.confluent h
  rw [Rigid.eq d k] at l
  exact r.trans (subRed Empty.elim l)

theorem Zero.next (z : Zero m) (r : Red m n) : Zero n :=
  fun _ h => z _ (r.trans h)

theorem Zero.split (z : Zero m) (r : Red (m ⬝ n) p) :
    ∃ c d, p = c ⬝ d ∧ Red m c ∧ Red n d := by
  generalize e : m ⬝ n = t at r
  induction r generalizing m n with
  | refl => exact ⟨_,_,e.symm,.refl,.refl⟩
  | step a _ ih =>
    rw [← e] at a
    cases a with
    | root => exact (z _ .refl).elim
    | app l k =>
      obtain ⟨_,_,h,v,w⟩ := ih (z.next (.step l .refl)) rfl
      exact ⟨_,_,h,.step l v,.step k w⟩

theorem Zero.last (z : Zero m) (g : Settles (m ⬝ n)) : Settles n := by
  obtain ⟨_,r,h⟩ := g
  obtain ⟨_,_,rfl,_,s⟩ := z.split r
  exact ⟨_,s,h.arg⟩

theorem Zero.ends (z : Zero m) (w : Zero p) (e : Beta (m ⬝ n) (p ⬝ q)) :
    Beta n q := by
  obtain ⟨_,r,s⟩ := churchRosser.mp e
  obtain ⟨_,_,rfl,_,l⟩ := z.split r
  obtain ⟨_,_,u,_,k⟩ := w.split s
  rw [← (T.app.inj u).2] at k
  exact l.sound.trans k.sound.symm

theorem Quiet.op (h : Quiet (m ⬝ n)) : Quiet m :=
  fun r d => h (r.app .refl) (.app d)

theorem project {f : A → T C} {u : T C} (h : Quiet m)
    (r : Path (sub f m) u) : ∃ t, Red m t ∧ sub f t = u := by
  generalize e : sub f m = y at r
  induction r generalizing m with
  | refl => exact ⟨_,.refl,e⟩
  | step g _ ih =>
    rw [← e] at g
    rcases Expose.pull g with ⟨_,_,s⟩|⟨_,d,j⟩
    · exact (h .refl (fromStack s)).elim
    obtain ⟨_,p,z⟩ := ih (h.next (.step d.par .refl)) j
    exact ⟨_,.step d.par p,z⟩

theorem liftApp {f : A → T C} {b c : T C} (h : Quiet m)
    (r : Red (sub f m) (b ⬝ c)) :
    ∃ u v, Red m (u ⬝ v) ∧ Red (sub f u) b ∧ Red (sub f v) c := by
  obtain ⟨_,p,g⟩ := factor r
  cases g with
  | app l t =>
    obtain ⟨u,j,k⟩ := project h p
    cases u with
    | var => exact (h j .var).elim
    | lam => cases k
    | app _ _ =>
      obtain ⟨g,i⟩ := T.app.inj k
      rw [← g] at l
      rw [← i] at t
      exact ⟨_,_,j,l.red,t⟩

theorem liftLam {f : A → T C} {b : T (Option C)} (h : Quiet m)
    (r : Red (sub f m) (lam b)) :
    ∃ u, Red m (lam u) ∧ Red (sub (up f) u) b := by
  obtain ⟨_,p,g⟩ := factor r
  cases g with
  | lam l =>
    obtain ⟨u,j,k⟩ := project h p
    cases u with
    | var => exact (h j .var).elim
    | app => cases k
    | lam _ =>
      rw [← T.lam.inj k] at l
      exact ⟨_,j,l⟩

variable {b c : T (Option A)} {j : T (Option Empty)}

theorem need {w : T A} (d : BohmView.Head none b)
    (q : Quiet (sub (plug w) b ⬝ t)) :
    ∃ u, Quiet (w ⬝ u) := by
  induction d generalizing t with
  | var => exact ⟨_,q⟩
  | app _ ih => exact ih (Quiet.op q)

theorem back {f : A → T C} {h : T (Option C)}
    (z : Quiet (sub (plug m) b)) (e : Below (sub (up f) b) h)
    (d : BohmView.Head none h) : BohmView.Head none b := by
  induction d generalizing b with
  | var =>
    cases b with
    | var x =>
      cases x with
      | none => exact .var
      | some x => exact (z (x := x) .refl .var).elim
    | lam | app => cases e
  | app _ ih =>
    cases b with
    | var x =>
      cases x with
      | none => exact .var
      | some x => exact (z (x := x) .refl .var).elim
    | lam => cases e
    | app _ _ =>
      cases e with
      | app k _ => exact .app (ih (Quiet.op z) k)

def shell (b : T (Option A)) : T A := lam (b ⬝ spine none 1)

structure Shape (j : T (Option Empty)) : Prop where
  head : BohmView.Head none j
  normal : Rigid (shell j)
  block : Zero (sub (plug (shell j)) j)

/-- Actual applications, with both operands allowed to change before
    firing, and all their descendants. -/
theorem inside (h : Shape j) (g : Quiet (m ⬝ n))
    (r : Red (sub a m) (shell j)) :
    ∃ b c, Red m (lam (b ⬝ c)) ∧ BohmView.Head none b ∧
      Red (sub (up a) b) j ∧ Red (sub (up a) c) (spine none 1) ∧
      Quiet (sub (plug n) b ⬝ sub (plug n) c) := by
  obtain ⟨u,l,k⟩ := liftLam (Quiet.op g) r
  have t : Quiet (sub (plug n) u) := fun r d =>
    g (((l.app .refl).trans (.step WeakHead.Head.root.par .refl)).trans r) d
  obtain ⟨_,p,e⟩ := factor k
  obtain ⟨v,f,i⟩ := follow (a := up a) (z := none) rfl t p
  have w : Quiet (sub (plug n) v) := fun r d => t ((subRed _ f).trans r) d
  rw [← i] at e
  cases v with
  | var x =>
    cases x with
    | none => cases e
    | some x => exact (w (x := x) .refl .var).elim
  | lam => cases e
  | app b c =>
    cases e with
    | app j' k' =>
      exact ⟨_,_,l.trans f.lam,back (Quiet.op w) j' h.head,j'.red,k',w⟩

theorem demanding (h : Shape j) (g : Quiet (m ⬝ n))
    (r : Red (sub a m) (shell j)) : Strict m ∧ ∃ x, Quiet (n ⬝ x) := by
  obtain ⟨_,_,l,d,_,_,w⟩ := inside h g r
  exact ⟨strict (.app d) l.sound,need d w⟩

theorem stopped (h : Shape j)
    (r : Red (sub (up a) b) j) (v : Red (sub a m) (shell j)) :
    Zero (sub (plug m) b) := by
  intro u l
  have o := subRed a l
  rw [contractSub] at o
  have e : Beta (sub (plug (sub a m)) (sub (up a) b)) (sub (plug (shell j)) j) := by
    exact (Bohm.betaSub (t := plug (shell j)) (fun x => by
      cases x with
      | none => exact v.sound
      | some => exact .refl) _).trans (subRed _ r).sound
  obtain ⟨_,p,z⟩ := churchRosser.mp (e.symm.trans o.sound)
  obtain ⟨_,l,k⟩ := factor z
  cases l with
  | refl => cases k; exact h.block _ p
  | step g _ => cases g

theorem openRoot {d : T (Option A)} (r : Red m (lam d)) :
    Red (m ⬝ n) (sub (plug n) d) :=
  (r.app .refl).trans (.step WeakHead.Head.root.par .refl)

/-- The suffix carrying a live self-application. -/
inductive Tail (m : T A) : T A → Prop where
  | start {u v : T A} : Red m u → Red m v → Tail m (u ⬝ v)
  | keep {u v : T A} : Zero u → Tail m v → Tail m (u ⬝ v)

theorem Tail.close (k : Tail m n) (g : Ground n) : Settles m := by
  induction k with
  | start _ r => exact ⟨_,r,g.arg⟩
  | keep _ _ ih => exact ih g.arg


theorem HeadZero {x : A} (h : BohmView.Head x m) : Zero m := by
  intro _ r
  cases headRed h r

theorem form {t : T (Option A)} (d : BohmView.Head none b)
    (r : Red (shell b) (lam t)) :
    ∃ c, t = c ⬝ spine none 1 ∧ Red b c := by
  obtain ⟨_,p,z⟩ := factor r
  cases p with
  | step k _ => cases k
  | refl =>
    cases z with
    | lam v =>
      obtain ⟨_,_,rfl,i,l⟩ := (HeadZero d).split v
      rw [Rigid.eq (rigidSpine none 1) l]
      exact ⟨_,rfl,i⟩

theorem survives {u : T A} (r : Red (sub a u) (shell j))
    (h : Shape j) (l : Red u v) : Red (sub a v) (shell j) := by
  obtain ⟨_,g,k⟩ := (subRed a l).confluent r
  rw [Rigid.eq h.normal k] at g
  exact g

theorem advance (h : Shape j) (d : BohmView.Head none b)
    (e : Red (sub (up a) b) j) (k : Tail (shell b) m) (r : Par m n) :
    Tail (shell b) n := by
  induction k generalizing n with
  | keep z _ ih =>
    cases r with
    | root => exact (z _ .refl).elim
    | app f g => exact .keep (z.next (.step f .refl)) (ih g)
  | start l t =>
    cases r with
    | app f g => exact .start (l.trans (.step f .refl)) (t.trans (.step g .refl))
    | root f g =>
      have t' := t.trans (.step g .refl)
      have sa : Red (sub a (shell b)) (shell j) := (e.app .refl).lam
      have sv := survives sa h t'
      obtain ⟨w,rfl,mv⟩ := form d (l.trans (.step (.lam f) .refl))
      obtain ⟨_,sc,last⟩ := (subRed (up a) mv).confluent e
      have rigid : Rigid j := by
        intro _ g
        exact (T.app.inj (T.lam.inj (h.normal (.lam (.app g (.refl _)))))).1
      rw [Rigid.eq rigid last] at sc
      exact .keep (stopped h sc sv) (.start t' t')

theorem endure (h : Shape j) (d : BohmView.Head none b)
    (e : Red (sub (up a) b) j) (k : Tail (shell b) m) (r : Red m n) :
    Tail (shell b) n := by
  induction r with
  | refl => exact k
  | step f _ ih => exact ih (advance h d e k f)

theorem rightRigid (h : Shape j) (r : Red (sub a m) (shell j))
    (f : Settles (m ⬝ m)) : Red m (embed (shell j)) := by
  obtain ⟨b,c,l,d,e,k,_⟩ := inside h f.quiet r
  have opened : Settles (sub (plug m) b ⬝ sub (plug m) c) :=
    f.change (openRoot l).sound
  have last := (stopped h e r).last opened
  have strictM : Strict m := strict (.app d) l.sound
  have t := recover (a := up a) (z := none) rfl strictM last.quiet k
  have m' : Red m (shell b) := l.trans (Red.lam (Red.app .refl t))
  obtain ⟨_,v,g⟩ := f.change (m'.app m').sound
  have foot := endure h d e (.start .refl .refl) v
  obtain ⟨_,j',ground⟩ := foot.close g
  exact Settles.norm ⟨_,m'.trans j',ground⟩ r h.normal

theorem pair (h : Shape j) (r : Red (sub a m) (shell j ⬝ shell j))
    (z : Zero p) (q : Quiet p) (g : Settles t) (u : Beta m (p ⬝ t)) :
    ∃ b, Red m (shell b ⬝ embed (shell j)) ∧ BohmView.Head none b ∧
        Red (sub (up a) b) j := by
  have silent : Quiet (p ⬝ t) := by
    intro w x e d
    obtain ⟨_,_,rfl,i,_⟩ := z.split e
    cases d with | app h => exact q i h
  have base : Quiet m := by
    intro w x e d
    exact silent.change u.symm e d
  obtain ⟨l,n,i,v,w⟩ := liftApp base r
  obtain ⟨b,c,k,d,y,f,gg⟩ := inside h (base.next i) v
  obtain ⟨x,hn⟩ := need d gg
  have dn := (demanding h hn w).1
  have go : Red m (sub (plug n) b ⬝ sub (plug n) c) :=
    i.trans (openRoot k)
  have last := (stopped h y w).ends z (go.sound.symm.trans u)
  have v' : Red c (spine none 1) :=
    recover (a := up a) (z := none) rfl dn (Settles.quiet (g.change last.symm)) f
  have tail : Settles (n ⬝ n) :=
    g.change (last.symm.trans (subRed (plug n) v').sound)
  have force := rightRigid h w tail
  exact ⟨_,i.trans ((k.trans (Red.app .refl v').lam).app force),d,y⟩


/- Each name is left a variable on at least one of the two sides. -/
variable {E F : Type} {f : E → T F} {s : E → T A} {w : T E}

def Apart (f : E → T F) (s : E → T A) :=
  ∀ i, (∃ z, f i = var z) ∨ ∃ y, s i = var y

def put (s : E → T A) (v : T A) (i : Option E) := sub (plug v) (up s i)

theorem putSome (s : E → T A) (v : T A) (x : E) :
    put s v (some x) = s x := cancel _ _

theorem Apart.more (d : Apart f s) (v : T A) : Apart (up f) (put s v) := by
  intro i
  cases i with
  | none => exact .inl ⟨_,rfl⟩
  | some i =>
    rcases d i with ⟨z,k⟩ | ⟨y,k⟩
    · exact .inl ⟨some z,by rw [up,k]; rfl⟩
    · exact .inr ⟨y,by rw [putSome,k]⟩

theorem apart (a : A → Closed) (v : T A) : Apart (up a) (plug v) := by
  intro i
  cases i with
  | none => exact .inl ⟨_,rfl⟩
  | some i => exact .inr ⟨_,rfl⟩

theorem both {u : T F} (d : Apart f s) (q : Quiet (sub s w))
    (p : Path (sub f w) u) : ∃ t, Red w t ∧ sub f t = u := by
  generalize e : sub f w = y at p
  induction p generalizing w with
  | refl => exact ⟨_,.refl,e⟩
  | step g _ ih =>
    rw [← e] at g
    rcases Expose.pull g with ⟨i,_,l⟩|⟨_,j,k⟩
    · rcases d i with ⟨_,u⟩|⟨_,u⟩
      · exact (HaltBridge.stopped ((fromStack l).subst f u) g).elim
      · exact (q .refl ((fromStack l).subst s u)).elim
    obtain ⟨_,r,x⟩ := ih (q.next (subRed _ (.step j.par .refl))) k
    exact ⟨_,.step j.par r,x⟩

theorem binder {u : T (Option F)} (d : Apart f s) (q : Quiet (sub s w))
    (r : Red (sub f w) (lam u)) :
    ∃ t, Red w (lam t) ∧ Red (sub (up f) t) u := by
  obtain ⟨_,p,g⟩ := factor r
  cases g with
  | lam k =>
    obtain ⟨w,j,l⟩ := both d q p
    cases w with
    | var i =>
      rcases d i with ⟨_,u⟩|⟨_,u⟩
      · rw [sub,u] at l; cases l
      · have a := subRed s j
        rw [sub,u] at a
        exact (q a .var).elim
    | app => cases l
    | lam =>
      rw [← T.lam.inj l] at k
      exact ⟨_,j,k⟩

theorem lastName {u : T (Option E)} (d : Apart f s) (x : T A)
    (q : Quiet (sub (put s x) u)) (r : Red (sub (up f) u) (var none)) :
    Red u (var none) := by
  obtain ⟨_,p,g⟩ := factor r
  cases g
  obtain ⟨w,j,l⟩ := both (d.more x) q p
  cases w with
  | app | lam => cases l
  | var i =>
    cases i with
    | none => exact j
    | some i =>
      rcases d i with ⟨_,v⟩|⟨_,v⟩
      · rw [sub,up,v,ren] at l; cases l
      · have k := subRed (put s x) j
        rw [sub,putSome,v] at k
        exact (q k .var).elim

theorem putApp {u : T (Option E)} (l : Red w (lam u)) (x : T A) :
    Red (sub s w ⬝ x) (sub (put s x) u) := by
  unfold put
  rw [← subSub]
  exact openRoot (subRed s l)

def choose : T A := lam (lam (lam (var none)))

theorem selector (d : Apart f s) (x y z : T A)
    (q : Quiet (sub s w ⬝ x ⬝ y ⬝ z)) (r : Red (sub f w) choose) :
    Red w choose := by
  obtain ⟨u,l,i⟩ := binder d (Quiet.op (Quiet.op (Quiet.op q))) r
  have a1 := putApp (s := s) l x
  have h1 : Quiet (sub (put s x) u ⬝ y ⬝ z) := fun h k => q (((a1.app .refl).app .refl).trans h) k
  obtain ⟨v,k,j⟩ := binder (d.more x) (Quiet.op (Quiet.op h1)) i
  have a2 := putApp (s := put s x) k y
  have h2 : Quiet (sub (put (put s x) y) v ⬝ z) := fun h k => h1 ((a2.app .refl).trans h) k
  obtain ⟨_,t,v⟩ := binder ((d.more x).more y) (Quiet.op h2) j
  have a3 := putApp (s := put (put s x) y) t z
  have m := lastName ((d.more x).more y) z (Quiet.next h2 a3) v
  exact l.trans (k.trans (t.trans m.lam).lam).lam

theorem peel {u v : T (Option Empty)} (h : BohmView.Head none b)
    (r : Red (sub (up a) b) (u ⬝ v)) :
    ∃ k t, b = k ⬝ t ∧ BohmView.Head none k ∧
        Red (sub (up a) k) u ∧ Red (sub (up a) t) v := by
  cases h with
  | var => cases Rigid.eq (rigidSpine none 0) r
  | app d =>
    have d' := d.subst (up a) (z := none) rfl
    obtain ⟨_,_,e,l,t⟩ := (HeadZero d').split r
    obtain ⟨rfl,rfl⟩ := T.app.inj e
    exact ⟨_,_,rfl,d,l,t⟩

theorem bare (h : BohmView.Head none b)
    (r : Red (sub (up a) b) (var none)) : b = var none := by
  cases h with
  | var => rfl
  | app d =>
    obtain ⟨_,_,e,_⟩ := (HeadZero (d.subst (up a) (z := none) rfl)).split r
    cases e

def arm (m q d i : T (Option A)) := var none ⬝ m ⬝ q ⬝ d ⬝ i
def run (d i : T (Option A)) := arm choose (var none) d i
def body (d i : T (Option Empty)) : T A := embed (shell (run d i))

variable {D I : T (Option Empty)}

theorem expanded (h : BohmView.Head none b)
    (r : Red (sub (up a) b) (run D I)) :
    ∃ m u d i, b = arm m u d i ∧ Red (sub (up a) m) choose ∧
      Red (sub (up a) u) (var none) ∧ Red (sub (up a) d) D ∧ Red (sub (up a) i) I := by
  obtain ⟨_,_,rfl,h₁,v,l⟩ := peel h r
  obtain ⟨_,_,rfl,h₂,w,k⟩ := peel h₁ v
  obtain ⟨_,_,rfl,h₃,y,t⟩ := peel h₂ w
  obtain ⟨_,_,rfl,h₄,p,s⟩ := peel h₃ y
  cases bare h₄ p
  exact ⟨_,_,_,_,rfl,s,t,k,l⟩

theorem op5 {u v : T A} (h : Quiet (m ⬝ n ⬝ p ⬝ q ⬝ t ⬝ u ⬝ v)) :
    Quiet (m ⬝ n) := by
  intro _ _ e d
  exact h (((((e.app .refl).app .refl).app .refl).app .refl).app .refl)
    (.app (.app (.app (.app (.app d)))))

theorem mustChoose {m u d i : T (Option A)}
    (z : Quiet (shell (arm m u d i) ⬝ body D I))
    (l : Red (sub (up a) m) choose) :
    Red m choose := by
  let B : T A := body D I
  let f := plug B
  let r := sub f m
  let e := up (Empty.elim : Empty → T A)
  let d₀ := sub (plug r) (sub e D)
  let i₀ := sub (plug r) (sub e I)
  have w : Red (shell (arm m u d i) ⬝ B)
      (r ⬝ choose ⬝ r ⬝ d₀ ⬝ i₀ ⬝ (r ⬝ r) ⬝ sub f u ⬝ sub f d ⬝ sub f i ⬝ (B ⬝ B)) :=
    .step WeakHead.Head.root.par (.step
      (.app (.app (.app (.app WeakHead.Head.root.par (.refl _)) (.refl _)) (.refl _)) (.refl _))
      .refl)
  exact selector (apart a B) choose r d₀ (Quiet.op (op5 (z.next w))) l

theorem execute (h : Shape (run D I))
    (r : Red (sub a m) (shell (run D I) ⬝ shell (run D I)))
    (z : Zero p) (e : Quiet p) (g : Settles t) (u : Beta m (p ⬝ t)) :
    ∃ k d i, Red m (shell (arm choose k d i) ⬝ body D I) ∧
      Red (sub (up a) k) (var none) ∧ Red (sub (up a) d) D ∧ Red (sub (up a) i) I := by
  obtain ⟨_,v,d',l⟩ := pair h r z e g u
  obtain ⟨_,_,_,_,rfl,c',b',k',i'⟩ := expanded d' l
  have quiet : Quiet (p ⬝ t) := by
    intro w x e' h'
    obtain ⟨_,_,rfl,i,_⟩ := z.split e'
    cases h' with | app f => exact e i f
  have s := mustChoose (D := D) (I := I) (Quiet.change quiet (u.symm.trans v.sound)) c'
  exact ⟨_,_,_,v.trans (Red.app (Red.lam
    (((((Red.app .refl s).app .refl).app .refl).app .refl).app .refl)) .refl),b',k',i'⟩


theorem nameOrData (l : Red (sub (up a) b) (var none)) :
    ∃ k, Red b k ∧ (k = var none ∨ ∃ x, BohmView.Head (some x) k) := by
  obtain ⟨_,p,g⟩ := factor l
  cases g
  clear l
  generalize e : sub (up a) b = y at p
  generalize h : (@var (Option Empty) none) = t at p
  induction p generalizing b with
  | refl =>
    have i := e.trans h.symm
    cases b with
    | var x =>
      cases x with
      | none => exact ⟨_,.refl,.inl rfl⟩
      | some x => exact ⟨_,.refl,.inr ⟨x,.var⟩⟩
    | lam | app => cases i
  | step q _ ih =>
    rw [← e] at q
    rcases Expose.pull q with ⟨x,_,s⟩|⟨_,j,k⟩
    · cases x with
      | none => exact (HaltBridge.stopped ((fromStack s).subst (up a) (z := none) rfl) q).elim
      | some x => exact ⟨_,.refl,.inr ⟨x,fromStack s⟩⟩
    obtain ⟨_,l,i⟩ := ih k h
    exact ⟨_,.step j.par l,i⟩

/-- Only one open neutral slot can affect the old self-application.
    The two later inputs d and i enter the ignored slots of the
    particular decoder in the ordinary result. -/
theorem classify (h : Shape (run D I))
    (r : Red (sub a m) (shell (run D I) ⬝ shell (run D I)))
    (z : Zero p) (e : Quiet p) (g : Settles t) (u : Beta m (p ⬝ t)) :
    ∃ k d i, Red m (shell (arm choose k d i) ⬝ body D I) ∧
      Red (sub (up a) k) (var none) ∧ Red (sub (up a) d) D ∧ Red (sub (up a) i) I ∧
      (k = var none ∨ ∃ x, BohmView.Head (some x) k) := by
  obtain ⟨_,_,_,v,q,w,y⟩ := execute h r z e g u
  obtain ⟨_,l,k⟩ := nameOrData q
  obtain ⟨_,j,f⟩ := (subRed (up a) l).confluent q
  rw [Rigid.eq (rigidSpine none 0) f] at j
  exact ⟨_,_,_,v.trans (Red.app (Red.lam
    ((((Red.app .refl l).app .refl).app .refl).app .refl)) .refl),j,w,y,k⟩

#print axioms HaltBridge.bridge
#print axioms rightRigid
#print axioms pair
#print axioms classify

end ClosedHalt

#eval Lean.versionString
#print ClosedHalt.Shape
#print ClosedHalt.run
#print ClosedHalt.shell
#check @ClosedHalt.rightRigid
#check @ClosedHalt.pair
#check @ClosedHalt.selector
#check @ClosedHalt.classify
#print axioms ClosedHalt.selector

```
