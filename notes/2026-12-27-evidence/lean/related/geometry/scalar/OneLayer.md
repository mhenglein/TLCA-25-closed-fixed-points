# OneLayer.lean

Historical Lean input for related/geometry/scalar. See [scope and replay](../../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
/- Prepend Split.lean. Name a literal call, follow all its descendants,
   and test the possibility that a change appears only after composing
   many open layers of an operator. All the intermediate fillings can
   have independent reducts and local binders. -/
namespace Geometry.Split
open FrontierResearch FrontierResearch.T FrontierResearch.WeakHead
open FrontierResearch.Factor FrontierResearch.Recurrence
open Geometry.Tags
set_option autoImplicit false
variable {A B C : Type} {x y z u v w m n : T A}
    {Q a X p Y F : Closed} {H L : T Unit} {i : A} {j : B}
local infixl:70 " ◇ " => T.app

def readAt (D : T Unit) (p : Closed) := sub (fun _ => p) D

def Stays (Q a Y p : Closed) (D : T Unit) :=
  ∀ R S, Red D R → Track Q a Y R S → Beta (readAt S p) p

def inp (i : A) (D : T Unit) : T A := ren (fun _ => i) D

inductive Place (H : T Unit) : {A : Type} → A → T A → T A → Prop where
  | plain {A : Type} {i u : A} : u ≠ i → Place H i (var u) (var u)
  | slot {A : Type} {i : A} {D : T Unit} :
      Red H D → Place H i (var i) (inp i D)
  | app {A : Type} {i : A} {x y u v : T A} :
      Place H i x u → Place H i y v → Place H i (x ◇ y) (u ◇ v)
  | lam {A : Type} {i : A} {x y : T (Option A)} :
      Place H (some i) x y → Place H i (T.lam x) (T.lam y)

theorem Place.rename (r : Place H i x y) (e : A → B) (ok : ∀ a, e a = e i → a = i) :
    Place H (e i) (ren e x) (ren e y) := by
  induction r generalizing B with
  | plain d => exact .plain (fun m => d (ok _ m))
  | slot d => rw [inp,renRen]; exact .slot d
  | app _ _ l k => exact .app (l _ ok) (k _ ok)
  | lam _ l =>
    apply Place.lam
    refine l (Option.map e) ?_
    rintro (_|a) r
    · cases r
    · exact congrArg some (ok _ (Option.some.inj r))

theorem Place.subst (r : Place H i x y) {f g : A → T B}
    (c : f i = var j) (d : g i = var j)
    (k : ∀ a, a ≠ i → Place H j (f a) (g a)) :
    Place H j (sub f x) (sub g y) := by
  induction r generalizing B with
  | plain e => exact k _ e
  | slot e =>
    rw [sub,c,inp,subRen,d,← BohmSeed.renAsSub]
    exact .slot e
  | app _ _ l r => exact .app (l c d k) (r c d k)
  | lam _ l =>
    refine .lam (l (by rw [up,c]; rfl) (by rw [up,d]; rfl) ?_)
    rintro (_|a) e
    · exact .plain (by intro eq; cases eq)
    · exact (k a (fun b => e (congrArg some b))).rename some
        (fun _ w => Option.some.inj w)

theorem Place.abs {b : T (Option A)} (r : Place H i x (T.lam b)) (h : ¬ Can H) :
    ∃ c, x = T.lam c ∧ Place H (some i) c b := by
  generalize e : T.lam b = v at r
  cases r with
  | plain => cases e
  | app => cases e
  | @slot _ _ D l =>
    cases D with
    | var | app => cases e
    | lam => exact (h ⟨_,l⟩).elim
  | lam g => cases e; exact ⟨_,rfl,g⟩

theorem Place.step (r : Place H i x y) (h : ¬ Can H) (p : Par y z) :
    ∃ m, Par x m ∧ Place H i m z := by
  induction r with
  | plain d => cases p; exact ⟨_,.var _,.plain d⟩
  | slot e =>
    obtain ⟨_,u,rfl⟩ := unrenameStep _ p
    exact ⟨_,.var _,.slot (e.trans (.step u .refl))⟩
  | lam _ k =>
    cases p with
    | lam t =>
      obtain ⟨_,a,b⟩ := k t
      exact ⟨_,.lam a,.lam b⟩
  | app l g f k =>
    cases p with
    | app a b =>
      obtain ⟨_,e,w⟩ := f a
      obtain ⟨_,t,u⟩ := k b
      exact ⟨_,.app e t,.app w u⟩
    | root a b =>
      obtain ⟨_,rfl,m⟩ := l.abs h
      obtain ⟨_,d,t⟩ := f (Par.lam a)
      cases d with
      | lam e =>
        obtain ⟨_,he,w⟩ := t.abs h
        cases he
        obtain ⟨_,c,v⟩ := k b
        refine ⟨_,.root e c,w.subst (j := _) rfl rfl ?_⟩
        rintro (_|a) ne
        · exact v
        · exact .plain (fun d => ne (congrArg some d))

theorem Place.follow (r : Place H i x y) (h : ¬ Can H) (p : Red y z) :
    ∃ m, Red x m ∧ Place H i m z := by
  induction p generalizing x with
  | refl => exact ⟨_,.refl,r⟩
  | step t _ k =>
    obtain ⟨_,e,u⟩ := r.step h t
    obtain ⟨_,v,w⟩ := k u
    exact ⟨_,.step e v,w⟩

theorem build (H : T Unit) (i : A) (x : T A) (g : A → T A)
    (h : g i = inp i H) (n : ∀ b, b ≠ i → g b = var b) :
    Place H i x (sub g x) := by
  induction x with
  | var b =>
    by_cases q : b = i
    · rw [q,sub,h]; exact .slot .refl
    · rw [sub,n b q]; exact .plain q
  | app _ _ f l => exact .app (f _ _ h n) (l _ _ h n)
  | lam _ f =>
    refine .lam (f _ _ ?_ ?_)
    · rw [up,h,inp,renRen]; rfl
    · rintro (_|b) d
      · rfl
      · rw [up,n b (fun e => d (congrArg some e))]; rfl


def Uses (H : T Unit) := ∀ D, Red H D → ∀ {A : Type} (i j : A),
  inp i D = inp j D → i = j

theorem placeSub (s : A → T B) (h : Red m n) : Red (sub s m) (sub s n) :=
  h.map (fun d => d.subst (fun _ => .refl _))

theorem uses (h : ¬ Beta (readAt H p) (readAt H Y)) : Uses H := by
  classical
  intro D r A i j e
  apply Classical.byContradiction
  intro d
  have b := congrArg (sub (fun k : A => if k = i then p else Y)) e
  rw [inp,inp,subRen,subRen] at b
  simp [Ne.symm d] at b
  have w := placeSub (fun _ => p) r
  have t := placeSub (fun _ => Y) r
  rw [b] at w
  exact h (w.sound.trans t.sound.symm)

theorem Place.same (r : Place H i x y) (h : Uses H)
    {f g : A → B} (d : f i ≠ g i) (e : ren f y = ren g y) : x = y := by
  induction r generalizing B with
  | plain => rfl
  | slot w =>
    rw [inp,renRen,renRen] at e
    exact (d (h _ w _ _ e)).elim
  | app _ _ l k =>
    rw [ren,ren] at e
    rw [l d (T.app.inj e).1,k d (T.app.inj e).2]
  | lam _ l =>
    rw [ren,ren] at e
    rw [l (fun u => d (Option.some.inj u)) (T.lam.inj e)]

theorem callRen (Q a : Closed) (r : A → B) :
    ren r (call Q a) = call Q a := by
  change ren r (U Q _ _) = _
  rw [URen,codeRen]
  rfl

theorem Place.whole (r : Place H i x (call Q a)) (h : Uses H) :
    x = call Q a := by
  refine r.same (f := fun _ => true) (g := fun _ => false) h (by decide) ?_
  rw [callRen,callRen]

theorem Track.sameRen (r : Track Q a Y x y) {f g : A → B}
    (e : ren f x = ren g x) : ren f y = ren g y := by
  induction r generalizing B with
  | var => exact e
  | mark => rw [codeRen,codeRen]
  | app _ _ l k =>
    rw [ren,ren] at e ⊢
    rw [l (T.app.inj e).1,k (T.app.inj e).2]
  | lam _ l =>
    rw [ren,ren] at e ⊢
    rw [l (T.lam.inj e)]

theorem Track.fromInp {D : T Unit} (r : Track Q a Y (inp i D) y) :
    ∃ W, y = inp i W ∧ Track Q a Y D W := by
  have e : ren (fun _ => i) y = ren id y := by
    refine r.sameRen ?_
    rw [inp,renRen,renRen]
    rfl
  rw [renId _ id (fun _ => rfl)] at e
  refine ⟨ren (fun _ => ()) y,?_,?_⟩
  · rw [inp,renRen]; exact e.symm
  · have u := r.rename (fun _ => ())
    rw [inp,renRen,renId _ _ (fun j => by cases j; rfl)] at u
    exact u

theorem plugInp (D : T Unit) {f : A → T B} (e : f i = code p) :
    sub f (inp i D) = code (readAt D p) := by
  rw [inp,subRen,e,readAt,Tags.code,Tags.code,renSub]

theorem Place.split (r : Place H i x y) (h : Uses H) (t : Stays Q a Y p H)
    (w : Track Q a Y y z) {f : A → T B} (e : f i = code p) :
    ∃ u, Track Q a Y x u ∧ Beta (sub f z) (sub f u) := by
  induction r generalizing B with
  | plain =>
    cases w
    exact ⟨_,.var _,.refl⟩
  | slot q =>
    obtain ⟨_,rfl,u⟩ := w.fromInp
    refine ⟨_,.var _,?_⟩
    rw [sub,e,plugInp _ e]
    exact Factor.weaken (t _ _ q u) _
  | lam _ k =>
    obtain ⟨_,rfl,b⟩ := w.abs
    obtain ⟨_,a,c⟩ := k b (f := up f) (by rw [up,e,codeRen])
    exact ⟨_,.lam a,.lam c⟩
  | app l g k n =>
    cases w with
    | mark =>
      have d := (Place.app l g).whole h
      rw [d]
      exact ⟨_,.mark,.refl⟩
    | app a b =>
      obtain ⟨_,q,o⟩ := k a e
      obtain ⟨_,s,v⟩ := n b e
      exact ⟨_,.app q s,.app o v⟩

theorem compose (h : Uses H) (c : ¬ Can H) (t : Stays Q a Y p H) (w : Stays Q a Y p L) :
    Stays Q a Y p (sub (fun _ => H) L) := by
  intro x y g r
  have b : Place H () L (sub (fun _ => H) L) :=
    build H () L _ (by rw [inp,renId _ _ (fun j => by cases j; rfl)])
      (by rintro ⟨⟩ n; exact (n rfl).elim)
  obtain ⟨_,l,u⟩ := b.follow c g
  obtain ⟨_,v,z⟩ := u.split h t r (f := fun _ => p) (codeSelf _).symm
  exact z.trans (w _ _ l v)

#print axioms compose

def tower (F : Closed) : Nat → T Unit
  | 0 => var ()
  | k+1 => Tags.code F ◇ tower F k

theorem towerFix (f : Fixed F p) (k : Nat) :
    Beta (readAt (tower F k) p) p := by
  induction k with
  | zero => exact .refl
  | succ k h =>
    simp only [tower,readAt,sub,codeSub,codeSelf]
    exact (Beta.app .refl h).trans f

theorem blindFrom (h : ¬ Can p) (d : Beta (readAt H p) p) : ¬ Can H := by
  rintro ⟨_,u⟩
  have b := (placeSub (fun _ => p) u).sound.symm.trans d
  obtain ⟨_,v,w⟩ := churchRosser.mp b
  obtain ⟨_,rfl,_⟩ := Shorten.binder v
  exact h ⟨_,w⟩

theorem fromVariable (r : Red (var i) x) : x = var i := by
  generalize e : var i = m at r
  induction r with
  | refl => rfl
  | step t _ f =>
    cases e
    cases t
    exact f rfl

theorem towerStays (f : Fixed F p) (g : Fixed F Y) (d : ¬ Beta p Y) (h : ¬ Can p)
    (w : Stays Q a Y p (tower F 1)) (k : Nat) : Stays Q a Y p (tower F k) := by
  induction k with
  | zero =>
    intro x y g t
    cases fromVariable g
    cases t
    exact .refl
  | succ k l =>
    have r := towerFix f k
    have b := uses (H := tower F k) (p := p) (Y := Y)
      (fun z => d (r.symm.trans (z.trans (towerFix g k))))
    have k1 := compose b (blindFrom h r) l w
    simp only [tower,sub,codeSub] at k1
    exact k1

theorem readBeta (p : Closed) (r : Beta H L) : Beta (readAt H p) (readAt L p) := by
  obtain ⟨_,u,v⟩ := churchRosser.mp r
  exact (placeSub (fun _ => p) u).sound.trans (placeSub (fun _ => p) v).sound.symm

def turn (x y : T A) : Bool → T A
  | false => x
  | true => y

theorem axes (D : T Bool) (k : Nat)
    (f : Fixed F p) (g : Fixed F Y) (d : ¬ Beta p Y) (h : ¬ Can p)
    (q : normal Q = true) (b : normal a = true) (fix : Fixed (Q ◇ ident) Y)
    (a1 : Beta (sub (turn (var ()) (call Q a)) D) (tower F k))
    (a2 : Beta (sub (turn p Y) D) Y) :
    ¬ Stays Q a Y p (tower F 1) := by
  intro w
  have u : Track Q a Y (sub (turn (var ()) (call Q a)) D)
      (sub (turn (var ()) (Tags.code Y)) D) := by
    refine (Track.same D).subst ?_
    rintro (_|_)
    · exact .var _
    · exact .mark
  obtain ⟨_,l,r⟩ := churchRosser.mp a1
  obtain ⟨_,t,j⟩ := u.follow l q b fix
  have c := towerStays f g d h w k _ _ r t
  have z := (readBeta p j).trans c
  have e : (fun i => sub (fun _ => p) (turn (var ()) (Tags.code Y) i)) = turn p Y := by
    funext j
    cases j
    · rfl
    · rw [turn,codeSub,codeSelf]; rfl
  rw [readAt,subSub,e] at z
  exact d (z.symm.trans a2)

theorem oneLayer (q : normal Q = true) (b : normal a = true) (fix : Fixed (Q ◇ ident) Y)
    (bad : ¬ Stays Q a Y p H) :
    ∃ W, ¬ Beta W p ∧ ∀ L, Red H L → ∃ R S, Red L R ∧ Track Q a Y R S ∧ Beta (readAt S p) W := by
  classical
  apply Classical.byContradiction
  intro v
  apply bad
  intro R S r t
  apply Classical.byContradiction
  intro miss
  apply v
  refine ⟨_,miss,?_⟩
  intro L l
  obtain ⟨_,j,k⟩ := l.confluent r
  obtain ⟨_,u,n⟩ := t.follow k q b fix
  exact ⟨_,_,j,u,(readBeta p n).symm⟩

#print axioms axes
#print axioms oneLayer
end Geometry.Split

```
