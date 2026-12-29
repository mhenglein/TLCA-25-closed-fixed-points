# Can every closed action remain the same while both open equations need arbitrarily high powers? · Lean input

29 December 2026 · [Reproduction](moving-replay.md)

[Proof](moving-depth.md). This is the appended fragment. First reconstruct the [Pivot10](Pivot10.md) input. Inspect Present.mass, printedTag, tagLive, cut, lower, exactly, ringOpen, joinTrail and finiteBound. Full input SHA-256 `5893ac1b5aaec6bddc204ffccaf1e05906e4d4d2703f1579ebec6735070182e9`.

SHA-256 `fa406f64c3f521b58dc0be60a353ae5a56892ef28c23b6685cc10612e5bb5853`

```lean
namespace FrontierResearch.Shifted
open T Factor Recurrence FixedTraces Shorten WeakHead Bohm FreshLink
open Cloak (Body f fill Stream streamStep beginStream beginAt run word)
open CurryRow (Chooses Hit)
open Injective (box)
open Pivot (Pinned Together Across)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {A B : Type} {h z V u v w r s t : Closed} {x y a b m n : Body}
  {σ τ : A → T B} {k l : Nat}

def Present (m : Body) := ∀ t : Closed, ¬ Beta m (ren some t)
def Heavy (m : Body) := ∀ k : Nat, ∃ t : Closed, ∀ r, Red (fill t m) r → k ≤ bsize r

theorem smaller {l : Nat} (e : ∀ i, bsize (σ i) < l → τ i = σ i) (M : T A)
    (h : bsize (sub σ M) < l) : sub τ M = sub σ M := by
  induction M generalizing B with
  | var i => exact e i h
  | app x y g v =>
    rw [sub,bsize] at h
    rw [sub,sub,g e (by omega),v e (by omega)]
  | lam x g =>
    rw [sub,bsize] at h
    apply congrArg lam
    apply g _ (by omega)
    rintro (_|i) q
    · rfl
    rw [up,bsizeRen] at q
    rw [up,up,e i q]


theorem Present.mass (d : Present m) : Heavy m := by
  intro k
  let t : Closed := PriceFan.fan (k+1) o
  have large : k < bsize t := by
    rw [show t = PriceFan.fan (k+1) o from rfl,PriceFan.fanSize]
    simp only [o,FreshLink.d,bsize]
    omega
  have quiet := Naked.plugQuiet (PriceFan.fanRigid (k+1) (o : Closed) rigO) rfl
  refine ⟨t,?_⟩
  intro r p
  apply Nat.le_of_not_gt
  intro size
  obtain ⟨n,q,eq⟩ := quiet.pullRed p
  apply d r
  apply Beta.trans q.sound
  have small : bsize (ren some r) < bsize t := by rw [bsizeRen];omega
  rw [←eq,renSub] at small ⊢
  have agree : ∀ i, bsize (ren some (plug t i)) < bsize t →
      var i = ren some (plug t i) := by
    rintro (_|i)
    · rw [bsizeRen,plug]
      exact fun e => (Nat.lt_irrefl _ e).elim
    cases i
  have c := smaller agree n small
  rw [subId] at c
  rw [←c]
  exact .refl

theorem Heavy.present (d : Heavy m) : Present m := by
  intro t u
  obtain ⟨_,p,q⟩ := churchRosser.mp u
  obtain ⟨r,_,rfl⟩ := unrename _ q
  obtain ⟨s,e⟩ := d (bsize r+1)
  have w := Probes.subRed (plug s) p
  rw [cancel] at w
  exact Nat.not_succ_le_self _ (e _ w)

theorem signal : Present f := by
  intro t e
  have l := Probes.closedNotVar (none : Option Empty) t
  rw [Pivot.Build.embed] at l
  exact l e.symm

theorem printedTag {r : Closed} (p : Red (Arc.give false z h (box I t)) r) :
    ∃ v, Red t v ∧ bsize v < bsize r := by
  rcases Arc.parts p with early|late
  · obtain ⟨_,_,rfl,_,a⟩ := early
    obtain ⟨_,e,_,lt⟩ := Arc.boxDrop a a
    obtain ⟨_,rfl,q⟩ := binder e
    obtain ⟨_,_,rfl,b⟩ := Arc.varDrop q
    obtain ⟨_,c,rfl⟩ := unrename _ b
    exact ⟨_,c,by simp only [bsize,bsizeRen] at lt ⊢;omega⟩
  obtain ⟨_,_,_,eqr,_,a⟩ := late
  rw [ringClosed] at a
  obtain ⟨_,v,_,q,_,lt⟩ := sameListLook _ _ _ _ a a
  have sm : bsize v < bsize r := by rw [eqr,bsize];omega
  obtain ⟨_,g,j⟩ := printedTag q
  exact ⟨_,g,by omega⟩
termination_by bsize r

def tag (h z : Closed) (x : Body) :=
  ren some (run false h z) ·ₗ box o (box I x)

theorem tagFill (t h z : Closed) (x : Body) :
    fill t (tag h z x) = Twin.raw h z (fill t x) := by
  rw [fill,tag,sub,cancel,Injective.subBox,Injective.subBox]
  rfl

theorem tagLive (d : Present m) : Present (tag h z m) := by
  apply Heavy.present
  intro k
  obtain ⟨t,q⟩ := d.mass k
  refine ⟨t,?_⟩
  intro r l
  rw [tagFill] at l
  obtain ⟨v,p,e⟩ := printedTag l
  have j := q _ p
  omega

#print axioms Present.mass
#print axioms printedTag
#print axioms tagLive


theorem layerLive {p : Body} (d : Present m) (g : Beta p (layer a b m)) : Present p := by
  intro t u
  obtain ⟨_,q,e⟩ := churchRosser.mp (g.symm.trans u)
  obtain ⟨r,_,rfl⟩ := unrename _ e
  obtain ⟨s,w⟩ := d.mass (bsize r)
  have cut := Probes.subRed (plug s) q
  rw [layerSub,cancel] at cut
  obtain ⟨_,_,rfl,_,a⟩ := headOnly _ _ cut
  rw [ringClosed] at a
  obtain ⟨_,_,_,z,_,l⟩ := sameListLook _ _ _ _ a a
  have v := w _ z
  simp only [bsize] at v
  omega

def poke (z x n : Body) := sub (Fork.value (wrap z x)) n

theorem openStep {u' : Body} (z x : Body) (q : Stream u') :
    ∃ r, Stream r ∧ Beta (poke z x u') (layer z (poke z x r) x) := by
  obtain ⟨r,l,n⟩ := streamStep q
  have d := Probes.subRed (Fork.value (wrap z x)) l.red
  exact ⟨_,n,d.sound.trans (wrapAt _ _ _)⟩

theorem real (z x : Body) (h : Closed) :
    poke z x (beginAt h) = word (ren some h) z x := by
  have q : (fun i : Empty => Fork.value (wrap z x) (some i)) = fun i => var (some i) := by
    funext i;cases i
  rw [poke,beginAt,sub,subRen,q,←BohmSeed.renAsSub]
  rfl

theorem pokeLive {z : Body} (p : Present x) (q : Stream m) : Present (poke z x m) := by
  obtain ⟨_,_,k⟩ := openStep z x q
  exact layerLive p k

#print axioms layerLive
#print axioms pokeLive


theorem signalVoid (l : Together V none f m) (d : Present m) : False := by
  obtain ⟨_,_,p,r,a⟩ := l
  rw [Pivot.signal p] at a
  cases a with
  | first e => exact Probes.closedNotVar _ _ e.sound
  | name h => exact h rfl
  | second e =>
    rw [Pivot.Build.embed] at e
    exact d _ (r.sound.trans e.sound.symm)

theorem one {u' z1 z2 : Body} (v : Naked.Cold V) (q : Stream u') (w : Stream n)
    (b : Present z2) (d : Present y) (t : Together V none (poke z1 f u') (poke z2 y n)) :
    False := by
  obtain ⟨_,_,p⟩ := openStep z1 f q
  obtain ⟨_,e,g⟩ := openStep z2 y w
  obtain ⟨_,_,l,r,s⟩ := t.move v p g
  obtain ⟨_,_,rfl,_,lp⟩ := Pivot.headOpen _ _ l
  obtain ⟨_,_,rfl,_,lq⟩ := Pivot.headOpen _ _ r
  rw [Streak.listEq] at lp lq
  obtain ⟨u,_,_,cases',x',y',r'',_⟩ := Pivot.Test.look v _ _ _ _ _ _ lp lq s.pair.2
  have jn : Together V none f u := ⟨_,_,x',y',r''⟩
  rcases cases' with rfl|a
  · exact signalVoid jn d
  rcases Pivot.printed a with right|left
  · exact signalVoid (jn.move v .refl right) (pokeLive d e)
  exact signalVoid (jn.move v .refl left) b

def drive (h z : Closed) : Nat → Body
  | 0 => f
  | k+1 => word (ren some h) (tag h z (drive h z k)) (drive h z k)

theorem next (h z : Closed) (k : Nat) :
    drive h z (k+1) = poke (tag h z (drive h z k)) (drive h z k) (beginAt h) := (real _ _ _).symm

theorem driveLive (e : Chooses h) (z : Closed) (k : Nat) : Present (drive h z k) := by
  induction k with
  | zero => exact signal
  | succ k ih =>
    rw [next]
    exact pokeLive ih (beginStream e)

def Axes (h z V : Closed) (k l : Nat) (e : T Bool) :=
  Beta (sub (Fork.hand f (ren some V)) e) (drive h z k) ∧
  Beta (sub (Fork.hand (ren some V) f) e) (drive h z l)

theorem noOne (e : Chooses h) (v : Naked.Cold V) {b : T Bool} (p : Axes h z V 1 l b) :
    False := by
  have g := (Pivot.side b V).move v p.1 p.2
  cases l with
  | zero => exact signalVoid g.swap (driveLive e _ _)
  | succ k =>
    rw [next,next] at g
    exact one v (beginStream e) (beginStream e) (tagLive (driveLive e _ _)) (driveLive e _ _) g

#print axioms noOne


inductive Line : Nat → Body → Prop where
  | start : Line 0 f
  | layer {k : Nat} {m a b : Body} : Line k b → Stream m → Line (k+1) (poke a b m)

inductive Thick : Nat → Body → Prop where
  | zero {x : Body} : Present x → Thick 0 x
  | layer {k : Nat} {m a b : Body} : Thick k a → Thick k b → Stream m →
      Thick (k+1) (poke a b m)

theorem Thick.live (e : Thick k x) : Present x := by
  induction e with
  | zero h => exact h
  | layer _ _ h _ g => exact pokeLive g h

theorem Thick.down (e : Thick k x) (g : l ≤ k) : Thick l x := by
  induction e generalizing l with
  | zero h =>
    obtain rfl : l = 0 := by omega
    exact .zero h
  | layer a b h p q =>
    cases l with
    | zero => exact .zero (pokeLive b.live h)
    | succ l => exact .layer (p (by omega)) (q (by omega)) h

theorem cut (v : Naked.Cold V) (p : Line k m) (q : Thick k n)
    (u : Together V none m n) : False := by
  induction p generalizing n with
  | start => exact signalVoid u q.live
  | @layer k a z t b d ih =>
    cases q with
    | @layer _ a' z' t' c' b' d' =>
      obtain ⟨_,_,p⟩ := openStep z t d
      obtain ⟨_,e,g⟩ := openStep z' t' d'
      obtain ⟨_,_,l,r,s⟩ := u.move v p g
      obtain ⟨_,_,rfl,_,lp⟩ := Pivot.headOpen _ _ l
      obtain ⟨_,_,rfl,_,lq⟩ := Pivot.headOpen _ _ r
      rw [Streak.listEq] at lp lq
      obtain ⟨w,_,_,cases',x',y',r'',_⟩ := Pivot.Test.look v _ _ _ _ _ _ lp lq s.pair.2
      have jn : Together V none t w := ⟨_,_,x',y',r''⟩
      rcases cases' with rfl|a
      · exact ih b' jn
      rcases Pivot.printed a with right|left
      · exact ih ((Thick.layer c' b' e).down (by omega)) (jn.move v .refl right)
      exact ih c' (jn.move v .refl left)

def pad (h z : Closed) : Nat → Body → Body
  | 0, x => tag h z x
  | k+1, x => word (ren some h) (pad h z k x) (pad h z k x)

def turn (h z : Closed) (d : Nat) (x : Body) := word (ren some h) (pad h z d x) x

def it (h z : Closed) (d : Nat) : Nat → Body
  | 0 => f
  | k+1 => turn h z d (it h z d k)

theorem frontEq (h z : Closed) (j k : Nat) :
    it h z j (k+1) = poke (pad h z j (it h z j k)) (it h z j k) (beginAt h) :=
  (real _ _ _).symm

theorem original (h z : Closed) (k : Nat) : it h z 0 k = drive h z k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [it,turn,pad,ih,drive]

theorem thickness (e : Chooses h) (z : Closed) (k : Nat) (d : Present x) :
    Thick k (pad h z k x) := by
  induction k with
  | zero => exact .zero (tagLive d)
  | succ k ih =>
    rw [pad,←real]
    exact .layer ih ih (beginStream e)

theorem layers (e : Chooses h) (z : Closed) (j k : Nat) :
    Line k (it h z j k) ∧ Thick (min k (j+1)) (it h z j k) := by
  induction k with
  | zero => exact ⟨.start,.zero signal⟩
  | succ k ih =>
    rw [frontEq]
    refine ⟨.layer ih.1 (beginStream e),?_⟩
    rw [show min (k+1) (j+1) = min k j + 1 from by omega]
    exact .layer ((thickness e z j ih.2.live).down (by omega)) (ih.2.down (by omega))
      (beginStream e)

def TestAt (h z V : Closed) (d k l : Nat) (e : T Bool) :=
  Beta (sub (Fork.hand f (ren some V)) e) (it h z d k) ∧
  Beta (sub (Fork.hand (ren some V) f) e) (it h z d l)

variable {j : Nat} {c : T Bool}

theorem lower (e : Chooses h) (v : Naked.Cold V) (p : TestAt h z V j k l c) :
    j+1 < k ∧ j+1 < l := by
  have g := (Pivot.side c V).move v p.1 p.2
  obtain ⟨p,q⟩ := layers e z j k
  obtain ⟨r,s⟩ := layers e z j l
  rcases Nat.le_total k l with a|a
  · have t : ¬ k ≤ min l (j+1) := fun b => cut v p (s.down b) g
    omega
  have t : ¬ l ≤ min k (j+1) := fun b => cut v r (q.down b) g.swap
  omega

#print axioms cut
#print axioms lower


def Collapse (h z : Closed) := ∀ t, Beta (Twin.raw h z t) z
def machine (h z : Closed) (j : Nat) := lam (turn h z j f)

theorem base (e : Chooses h) (d : Collapse h z) : Hit h z z := by
  have g := d I
  exact (CurryRow.rowCongr h z g.symm).trans ((Twin.rawHit e z I).trans g)

theorem wrapParam (d : Beta s t) (w : Closed) : Beta (wrap s w) (wrap t w) := by
  have e (u : Closed) : Beta (lam (wrap f (ren some w)) ·ₗ u) (wrap u w) := by
    apply Beta.trans Beta.root
    rw [wrapSub,cancel]
    exact .refl
  exact (e _).symm.trans ((Beta.app .refl d).trans (e _))

theorem padFill (e : Chooses h) (d : Collapse h z) (u : Closed) (k : Nat) (m : Body) :
    Beta (fill u (pad h z k m)) z := by
  induction k with
  | zero => rw [pad,tagFill]; exact d _
  | succ k ih =>
    rw [pad,fill,word,sub,cancel,wrapSub]
    exact (Beta.app .refl (wrapParam ih _)).trans
      ((CurryRow.rowCongr h z ih).trans (base e d))

theorem turnFill (e : Chooses h) (d : Collapse h z) (u : Closed) (k : Nat) (m : Body) :
    Beta (fill u (turn h z k m)) (word h z (fill u m)) := by
  rw [fill,turn,word,sub,cancel,wrapSub]
  exact .app .refl (wrapParam (padFill e d u k m) _)

theorem onClosed (e : Chooses h) (d : Collapse h z) (u : Closed) (k : Nat) :
    Beta (machine h z k ·ₗ u) (word h z u) :=
  Beta.root.trans (turnFill e d u k f)

theorem exactly (e : Chooses h) (d : Collapse h z) (u : Closed) (k : Nat) :
    Fixed (machine h z k) u ↔ Hit h z u :=
  ⟨fun g => (onClosed e d u k).symm.trans g,
   fun g => (onClosed e d u k).trans g⟩

theorem keep (x : Body) (u : Closed) :
    sub (Fork.value x) (ren some u) = ren some u := by
  have e : (fun i : Empty => Fork.value x (some i)) = fun i => var (some i) := by
    funext i;cases i
  rw [subRen,e,←BohmSeed.renAsSub]

theorem padOpen (h z : Closed) (j : Nat) (x y : Body) :
    sub (Fork.value x) (pad h z j y) = pad h z j (sub (Fork.value x) y) := by
  induction j with
  | zero =>
    rw [pad,tag,sub,Injective.subBox,Injective.subBox,keep,pad]
    rfl
  | succ j ih =>
    rw [pad,word,sub,wrapSub,keep,ih,pad]
    rfl

theorem ringOpen (h z : Closed) (j : Nat) (x : Body) :
    Beta (ren some (machine h z j) ·ₗ x) (turn h z j x) := by
  rw [machine,ren]
  apply Beta.trans Beta.root
  rw [subRen]
  have e : (fun i : Option Empty => plug x (Option.map some i)) = Fork.value x := by
    funext i;cases i with
    | none => rfl
    | some i => cases i
  rw [e,turn,word,sub,wrapSub,keep,padOpen]
  exact .refl

#print axioms onClosed
#print axioms exactly
#print axioms ringOpen


inductive Trail (z V : Closed) : Nat → Body → Prop where
  | start : Trail z V 0 f
  | above {k : Nat} {m a b : Body} : Trail z V k b → Stream m →
      Beta (fill V a) z → Beta (fill V (poke a b m)) V → Trail z V (k+1) (poke a b m)

theorem Trail.value (e : Trail z V k x) : Beta (fill V x) V := by
  cases e with
  | start => exact .refl
  | above _ _ _ l => exact l

theorem Trail.unfold (v : Pinned V)
    (p : Trail z V k b) (d : Stream m) (t : Beta (fill V a) z)
    (u : Beta (fill V (poke a b m)) V) :
    ∃ r, Trail z V (k+1) r ∧ Beta (poke a b m) (layer a r b) := by
  obtain ⟨_,e,g⟩ := openStep a b d
  obtain ⟨_,l⟩ := v
  have c := Twin.betaSub (plug V) g
  rw [layerSub] at c
  exact ⟨_,.above p e t (CurryRow.peelMark (c.symm.trans (u.trans l))),g⟩

theorem track (e : Chooses h) (d : Collapse h z) (v : Hit h z V) (j k : Nat) :
    Trail z V k (it h z j k) := by
  induction k with
  | zero => exact .start
  | succ k ih =>
    rw [frontEq]
    apply Trail.above ih (beginStream e) (padFill e d _ _ _)
    rw [←frontEq,it]
    exact (turnFill e d _ _ _).trans ((CurryRow.rowCongr _ _ ih.value).trans v)

theorem joinTrail (v : Pinned V) (p : Trail z V k m) (q : Trail z V l n)
    (u : Together V none m n) : Beta V z := by
  have both : ∀ {i a}, Trail z V i a → Present a := by
    intro i a h
    induction h with
    | start => exact signal
    | above _ g _ _ ih => exact pokeLive ih g
  induction p generalizing l n with
  | start => exact False.elim (signalVoid u (both q))
  | @above k a t b h d t0 b0 ih =>
    cases q with
    | start => exact False.elim (signalVoid u.swap (pokeLive (both h) d))
    | @above l a' t' b' h' d' t1 b1 =>
      obtain ⟨_,_,p⟩ := Trail.unfold v h d t0 b0
      obtain ⟨_,e,g⟩ := Trail.unfold v h' d' t1 b1
      obtain ⟨_,_,l,r,s⟩ := u.move v.cold p g
      obtain ⟨_,_,rfl,_,lp⟩ := Pivot.headOpen _ _ l
      obtain ⟨_,_,rfl,_,lq⟩ := Pivot.headOpen _ _ r
      rw [Streak.listEq] at lp lq
      obtain ⟨w,_,_,cases',x',y',r'',_⟩ := Pivot.Test.look v.cold _ _ _ _ _ _ lp lq s.pair.2
      have jn : Together V none b w := ⟨_,_,x',y',r''⟩
      rcases cases' with rfl|a
      · exact ih h' jn
      rcases Pivot.printed a with right|left
      · exact ih e (jn.move v.cold .refl right)
      have i := (jn.move v.cold .refl left).join (plug V) (by rw [closedSelf];rfl)
      exact h.value.symm.trans (i.trans t1)

theorem bound (e : Chooses h) (d : Collapse h z)
    (v : Fixed (machine h z j) V) (p : TestAt h z V j k l c) :
    Beta V z ∧ j+1 < k ∧ j+1 < l := by
  have u := (exactly e d V j).mp v
  have w := Pivot.pinned e u
  exact ⟨joinTrail w (track e d u j k) (track e d u j l)
    ((Pivot.side c V).move w.cold p.1 p.2),lower e w.cold p⟩

theorem finiteBound (e : Chooses h) (d : ¬ Infinite (CurryRow.sel h z))
    (v : Fixed (machine h z j) V) (p : TestAt h z V j k l c) :
    Beta V z ∧ j+1 < k ∧ j+1 < l :=
  bound e (Twin.mustCollapse e d) v p

#print axioms joinTrail
#print axioms finiteBound

end FrontierResearch.Shifted
```
