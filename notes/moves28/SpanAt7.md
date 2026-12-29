# Which powers of the two programs have one binary presentation? · Lean input

29 December 2026 · [Reproduction](sharp-replay.md)

[Proof](sharp.md). This is the appended fragment. First reconstruct the [Shifted7](Shifted7.md) input. Inspect Pair, cross, middleMore, block, rawLayer, Extra.sure, Extra.altClosed, powers, initial, exposed, sameAction and sameExample. Full input SHA-256 `d717354ca69503998d928a07a6aaae9c4bb786f569207d62c4502ec52455ae2d`.

SHA-256 `7f3606c72a7f54adff246c2a21c34afafbbf2724f659cac65c71cbb7ccd76f3c`

```lean
namespace FrontierResearch.SpanAt
open T Factor Recurrence FixedTraces Shorten WeakHead Bohm FreshLink
open Cloak (Body f fill word)
open CurryRow (Chooses Hit)
open Injective (box)
open Shifted (Collapse tag tagFill TestAt machine it turn pad)
open Pivot.Build (merge mergeSub wide wideSub)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {A B : Type} {h z V u v w r s t : Closed} {x y a b m n : Body}
  {σ τ : A → T B} {k l j : Nat}

theorem put (σ τ : A → T B) (d : ∀ i, Beta (σ i) (τ i)) (m : T A) :
    Beta (sub σ m) (sub τ m) := by
  induction m generalizing B with
  | var i => exact d i
  | app _ _ l r => exact .app (l _ _ d) (r _ _ d)
  | lam _ g =>
    apply Beta.lam
    apply g
    rintro (_|i)
    · exact .refl
    exact weaken (d i) some

theorem wrapCongr {x y z a : T A} (d : Beta x y) (e : Beta z a) :
    Beta (wrap x z) (wrap y a) := by
  have g : ∀ i, Beta (Fork.hand x z i) (Fork.hand y a i) := by
    rintro (_|_)
    · exact d
    · exact e
  have p := put _ _ g (wrap (var false) (var true))
  rw [wrapSub,wrapSub] at p
  exact p

def tri (m n p : T A) : Option Bool → T A
  | none => m
  | some false => n
  | some true => p

theorem wideCongr {x y z a b c : T A} (d : Beta x y) (e : Beta z a) (l : Beta b c) :
    Beta (wide x z b) (wide y a c) := by
  have g : ∀ i, Beta (tri x z b i) (tri y a c i) := by
    rintro (_|(_|_))
    · exact d
    · exact e
    · exact l
  have p := put _ _ g (wide (var none) (var (some false)) (var (some true)))
  rw [wideSub,wideSub] at p
  exact p

theorem right (x y : T A) : Beta (wide x y x) (wrap x y) :=
  .lam (.app .refl (Pivot.Build.right _ _ _))

theorem left (x y : T A) : Beta (wide x x y) (wrap x y) :=
  .lam (.app .refl (Pivot.Build.left _ _ _))

def Pair (z : Closed) (x y : Body) := ∃ b : T Bool,
    Beta (sub (Fork.hand f (ren some z)) b) x ∧ Beta (sub (Fork.hand (ren some z) f) b) y

def At (z : Closed) (b : Body) := Beta (fill z b) z

theorem Pair.move (d : Pair z x y) (e : Beta x a) (g : Beta y b) : Pair z a b := by
  obtain ⟨_,l,r⟩ := d
  exact ⟨_,l.trans e,r.trans g⟩

theorem Pair.swap (d : Pair z x y) : Pair z y x := by
  obtain ⟨b,l,r⟩ := d
  have comp (u v : Body) : (fun i => Fork.hand u v (!i)) = Fork.hand v u := by
    funext i;cases i <;>rfl
  refine ⟨ren Bool.not b,?_,?_⟩
  · rw [subRen,comp]; exact r
  · rw [subRen,comp]; exact l

theorem At.closed (d : At z x) : Pair z x (ren some z) := by
  have l : Fork.value f = var := by
    funext i;cases i with
    | none => rfl
    | some i => cases i
  have r : Fork.value (ren some z) = fun i => ren some (plug z i) := by
    funext i;cases i with
    | none => rfl
    | some i => cases i
  refine ⟨ren (fun _ => false) x,?_,?_⟩
  · rw [Fork.feed,Fork.hand,l,subId];exact .refl
  rw [Fork.feed,Fork.hand,r,←renSub]
  exact weaken d some

theorem direct (h : Closed) (p : Pair z a b) (q : Pair z x y) :
    Pair z (word (ren some h) a x) (word (ren some h) b y) := by
  obtain ⟨g,l,r⟩ := p
  obtain ⟨u,i,j⟩ := q
  refine ⟨word (closedIn h) g u,?_,?_⟩
  · rw [word,sub,wrapSub,closedSub,Pivot.Build.embed]
    exact .app .refl (wrapCongr l i)
  · rw [word,sub,wrapSub,closedSub,Pivot.Build.embed]
    exact .app .refl (wrapCongr r j)

theorem cross (h : Closed) (p : Pair z a b) (q : Pair z x b) (r : Pair z a y) :
    Pair z (word (ren some h) a x) (word (ren some h) b y) := by
  obtain ⟨g,l,s⟩ := p
  obtain ⟨u,i,j⟩ := q
  obtain ⟨v,e,d⟩ := r
  refine ⟨closedIn h ·ₗ wide g u v,?_,?_⟩
  · rw [sub,wideSub,closedSub,Pivot.Build.embed]
    exact .app .refl ((wideCongr l i e).trans (right _ _))
  · rw [sub,wideSub,closedSub,Pivot.Build.embed]
    exact .app .refl ((wideCongr s j d).trans (left _ _))

#print axioms At.closed
#print axioms direct
#print axioms cross


def Lift (h z : Closed) (x : Body) := word (ren some h) (ren some z) x

def Sure (h z : Closed) := ∀ x : Body, Beta (Lift h z (tag h z x)) (tag h z x)

def Seen (h z : Closed) := Beta (Twin.raw h z z) z

theorem Seen.hit (v : Seen h z) (e : Chooses h) : Hit h z z :=
  (CurryRow.rowCongr h z v.symm).trans ((Twin.rawHit e z z).trans v)

theorem At.seed (z : Closed) : At z f := .refl

theorem At.member (z : Closed) : At z (ren some z) := by
  rw [At,fill,cancel]
  exact .refl

theorem At.next (p : At z x) (q : At z y) (e : Hit h z z) :
    At z (word (ren some h) x y) := by
  rw [At,fill,word,sub,cancel,wrapSub]
  exact (Beta.app .refl (wrapCongr p q)).trans e

theorem At.source (v : Seen h z) (p : At z x) : At z (tag h z x) := by
  rw [At,tagFill]
  exact (Beta.app .refl (Injective.boxCongr .refl (Injective.boxCongr .refl p))).trans v

theorem At.raise (e : Chooses h) (v : Seen h z) (p : At z x) (k : Nat) :
    At z (pad h z k x) := by
  induction k with
  | zero => exact At.source v p
  | succ k ih => exact At.next ih ih (v.hit e)

theorem points (e : Chooses h) (v : Seen h z) (j k : Nat) :
    At z (it h z j k) := by
  induction k with
  | zero => exact At.seed z
  | succ k ih => exact At.next (At.raise e v ih j) ih (v.hit e)

theorem top (v : Seen h z) (u : Sure h z) (p : At z x) (q : At z y) :
    Pair z (tag h z x) (tag h z y) := by
  have s := At.source v p
  have t := At.source v q
  exact (cross h (At.member z).closed s.closed t.closed.swap).move (u x) (u y)

theorem tail (e : Chooses h) (v : Seen h z) (u : Sure h z) (p : At z x) (q : At z y)
    (k : Nat) : Pair z (pad h z k x) (tag h z y) := by
  induction k with
  | zero => exact top v u p q
  | succ k ih =>
    exact (direct h (At.raise e v p k).closed ih).move .refl (u _)

theorem ladder (e : Chooses h) (v : Seen h z) (u : Sure h z) (p : At z x) (q : At z y)
    (k l : Nat) : Pair z (pad h z k x) (pad h z l y) := by
  induction k generalizing l with
  | zero => exact (tail e v u q p l).swap
  | succ k ih =>
    cases l with
    | zero => exact tail e v u p q _
    | succ l => exact direct h (ih l) (ih l)

theorem middle (e : Chooses h) (v : Seen h z) (u : Sure h z) (q : At z y)
    (j k : Nat) : Pair z (it h z j (k+1)) (pad h z k y) := by
  induction k with
  | zero =>
    have r := At.raise e v (At.seed z) j
    exact (cross h r.closed (At.seed z).closed
      (tail e v u (At.seed z) q j)).move .refl (u y)
  | succ k ih => exact direct h (ladder e v u (points e v j _) q _ _) ih

theorem sharp (e : Chooses h) (v : Seen h z) (u : Sure h z) (j : Nat) :
    ∃ b, TestAt h z z j (j+2) (j+2) b := by
  have t := points e v j (j+1)
  have w := middle e v u t j j
  exact cross h (ladder e v u t t j j) w w.swap

#print axioms points
#print axioms ladder
#print axioms middle
#print axioms sharp


variable {i d : Nat}

theorem middleMore (e : Chooses h) (v : Seen h z) (u : Sure h z) (q : At z y)
    (j k i : Nat) : Pair z (it h z j (i+k+1)) (pad h z k y) := by
  induction k with
  | zero =>
    have w := points e v j i
    have r := At.raise e v w j
    exact (cross h r.closed w.closed (tail e v u w q j)).move .refl (u _)
  | succ k ih => exact direct h (ladder e v u (points e v j _) q _ _) ih

theorem upper (e : Chooses h) (v : Seen h z) (u : Sure h z)
    (ka : i+2 ≤ k) (lb : j+2 ≤ l) :
    Pair z (it h z j k) (it h z i l) := by
  obtain ⟨k',rfl⟩ : ∃ t, k = t+i+1+1 := ⟨k-(i+2),by omega⟩
  obtain ⟨l',rfl⟩ : ∃ t, l = t+j+1+1 := ⟨l-(j+2),by omega⟩
  have p := points e v j (k'+i+1)
  have q := points e v i (l'+j+1)
  exact cross h (ladder e v u p q j i) (middleMore e v u q j i k')
    (middleMore e v u p i j l').swap

def OpenChooses (h : Closed) := ∀ w : Body,
  Beta (w ·ₗ (ren some h ·ₗ w)) (ren some h ·ₗ w)

theorem rawLayer (h z : Closed) (x : Body) :
    Beta (tag h z x) (layer (ren some z) (Lift h z (tag h z x)) (tag h z x)) := by
  unfold tag
  rw [Relay.renRun]
  apply (Cloak.goPath _ _ _ _).red.sound.trans
  exact .app (.app (Pinch.readPacket _).sound .refl) .refl

theorem openSure (e : OpenChooses h) : Sure h z := by
  intro x
  exact ((e _).symm.trans (wrapAt _ _ _)).trans (rawLayer _ _ _).symm

theorem curry : OpenChooses CurryRow.curr := by
  intro x
  have w : ren some CurryRow.curr = (lam (point (var none)) : Body) := by
    simp only [CurryRow.curr,ren,point,delta]
    rfl
  have p : Beta (ren some CurryRow.curr ·ₗ x) (point x) := by
    rw [w]
    apply Beta.trans Beta.root
    rw [CurryRow.pointSub]
    exact .refl
  apply (Beta.app .refl p).trans
  apply Beta.trans _ p.symm
  apply Beta.symm
  unfold point
  apply Beta.trans Beta.root
  simp only [sub,plug,cancel]
  exact .refl

theorem interval (e : Chooses h) (v : Seen h z) (u : Sure h z) :
    (∃ b, TestAt h z z j k l b) ↔ j+2 ≤ k ∧ j+2 ≤ l := by
  constructor
  · rintro ⟨_,p⟩
    exact Shifted.lower e (Pivot.pinned e (v.hit e)).cold p
  rintro ⟨a,b⟩
  exact upper e v u a b

#print axioms upper
#print axioms rawLayer
#print axioms openSure
#print axioms curry
#print axioms interval


open Shifted (Line Thick poke Present openStep)
open Pivot (Together)

inductive Rightward (j : Nat) : Body → Prop where
  | start : Rightward j f
  | above {m a b : Body} : Rightward j b → Thick j a → Cloak.Stream m →
      Rightward j (poke a b m)

theorem towards (e : Chooses h) (z : Closed) (j k : Nat) : Rightward j (it h z j k) := by
  induction k with
  | zero => exact .start
  | succ k ih =>
    rw [Shifted.frontEq]
    exact .above ih (Shifted.thickness e z j (Shifted.layers e z j k).2.live) (Cloak.beginStream e)

theorem nameLeft (p : Line k x) : Present x := by
  induction p with
  | start => exact Shifted.signal
  | layer _ g ih => exact Shifted.pokeLive ih g

theorem nameRight (p : Rightward j x) : Present x := by
  induction p with
  | start => exact Shifted.signal
  | above _ _ g ih => exact Shifted.pokeLive ih g

theorem block (v : Naked.Cold V) (p : Line k m) (q : Rightward j n)
    (u : Together V none m n) (d : k ≤ j+1) : False := by
  induction p generalizing n with
  | start => exact Shifted.signalVoid u (nameRight q)
  | @layer k a z t b h ih =>
    cases q with
    | start => exact Shifted.signalVoid u.swap (Shifted.pokeLive (nameLeft b) h)
    | @above a' z' t' c' b' d' =>
      obtain ⟨_,_,p⟩ := openStep z t h
      obtain ⟨_,e,g⟩ := openStep z' t' d'
      obtain ⟨_,_,l,r,s⟩ := u.move v p g
      obtain ⟨_,_,rfl,_,lp⟩ := Pivot.headOpen _ _ l
      obtain ⟨_,_,rfl,_,lq⟩ := Pivot.headOpen _ _ r
      rw [Streak.listEq] at lp lq
      obtain ⟨w,_,_,cases',x',y',r'',_⟩ := Pivot.Test.look v _ _ _ _ _ _ lp lq s.pair.2
      have jn : Together V none t w := ⟨_,_,x',y',r''⟩
      rcases cases' with rfl|a
      · exact ih c' jn (by omega)
      rcases Pivot.printed a with right|left
      · exact ih (.above c' b' e) (jn.move v .refl right) (by omega)
      exact Shifted.cut v b (b'.down (by omega)) (jn.move v .refl left)

theorem mixedLower (e : Chooses h) (v : Naked.Cold V)
    (p : Pair V (it h z j k) (it h z i l)) : i+2 ≤ k ∧ j+2 ≤ l := by
  obtain ⟨b,t,r⟩ := p
  have g := (Pivot.side b V).move v t r
  have a : ¬ k ≤ i+1 := block v (Shifted.layers e z j k).1 (towards e z i l) g
  have c : ¬ l ≤ j+1 := block v (Shifted.layers e z i l).1 (towards e z j k) g.swap
  omega

theorem spectrum (e : Chooses h) (v : Seen h z) (u : Sure h z) :
    Pair z (it h z j k) (it h z i l) ↔ i+2 ≤ k ∧ j+2 ≤ l :=
  ⟨mixedLower e (Pivot.pinned e (v.hit e)).cold,fun q => upper e v u q.1 q.2⟩

def sameLabel (h : Closed) : Closed := lam (Pinch.raw (ren some h) f (box I f))

theorem sameAt (h w : Closed) : Beta (sameLabel h ·ₗ w) (Twin.raw h w w) := by
  apply Beta.trans Beta.root
  rw [Pinch.rawSub,cancel,Injective.subBox]
  exact .refl

theorem realize (h : Closed) : Seen h (point (sameLabel h)) :=
  (sameAt _ _).symm.trans (pointFixed _)

theorem exampleSharp (i j k l : Nat) :
    let h := CurryRow.curr
    let z := point (sameLabel h)
    Pair z (it h z j k) (it h z i l) ↔ i+2 ≤ k ∧ j+2 ≤ l :=
  spectrum CurryRow.currOk (realize _) (openSure curry)

#print axioms mixedLower
#print axioms spectrum
#print axioms exampleSharp


namespace Extra

def stepper (h : Closed) : Closed := lam (f ·ₗ (ren some h ·ₗ f))

theorem stepAt (h w : Closed) : Beta (stepper h ·ₗ w) (w ·ₗ (h ·ₗ w)) := by
  apply Beta.trans Beta.root
  rw [sub,sub,cancel]
  exact .refl

theorem equal (e : Chooses h) (w : Closed) : Beta (stepper h ·ₗ w) (h ·ₗ w) :=
  (stepAt h w).trans (e w)

theorem still (e : Chooses h) : Chooses (stepper h) :=
  fun w => (Beta.app .refl (equal e w)).trans ((e w).trans (equal e w).symm)

theorem opened (h : Closed) (w : Body) :
    Beta (ren some (stepper h) ·ₗ w) (w ·ₗ (ren some h ·ₗ w)) := by
  rw [stepper,ren]
  apply Beta.trans Beta.root
  rw [subRen]
  have e : (fun i : Option Empty => plug w (Option.map some i)) = Fork.value w := by
    funext i;cases i with
    | none => rfl
    | some i => cases i
  rw [e,sub,sub,Shifted.keep]
  exact .refl

theorem sure (h z : Closed) (x : Body) :
    Beta (Lift (stepper h) z (tag h z x)) (tag h z x) :=
  (opened h _).trans ((wrapAt _ _ _).trans (rawLayer _ _ _).symm)

theorem hit (e : Chooses h) (v : Seen h z) : Hit (stepper h) z z :=
  (equal e _).trans (v.hit e)

def stage (h z : Closed) : Nat → Body → Body
  | 0, x => tag h z x
  | k+1, x => word (ren some (stepper h)) (stage h z k x) (stage h z k x)

def turnAt (h z : Closed) (j : Nat) (x : Body) : Body :=
  word (ren some (stepper h)) (stage h z j x) x

def loop (h z : Closed) (j : Nat) : Nat → Body
  | 0 => f
  | k+1 => turnAt h z j (loop h z j k)

def alt (h z : Closed) (j : Nat) : Closed := lam (turnAt h z j f)

theorem stageClosed (e : Chooses h) (z u : Closed) (j : Nat) (x : Body) :
    Beta (fill u (stage h z j x)) (fill u (pad h z j x)) := by
  induction j with
  | zero => exact .refl
  | succ j ih =>
    rw [stage,pad]
    simp only [fill,word,sub,cancel,wrapSub]
    exact (equal e _).trans (.app .refl (wrapCongr ih ih))

theorem altClosed (e : Chooses h) (z u : Closed) (j : Nat) :
    Beta (alt h z j ·ₗ u) (machine h z j ·ₗ u) := by
  apply (Beta.trans Beta.root)
  apply Beta.trans _ Beta.root.symm
  simp only [turnAt,turn,word,sub,cancel,wrapSub]
  exact (equal e _).trans (.app .refl (wrapCongr (stageClosed e z u j f) .refl))

theorem putStage (h z : Closed) (j : Nat) (x y : Body) :
    sub (Fork.value x) (stage h z j y) = stage h z j (sub (Fork.value x) y) := by
  induction j with
  | zero => exact Shifted.padOpen h z 0 x y
  | succ j ih =>
    rw [stage,word,sub,wrapSub,Shifted.keep,ih,stage]
    rfl

theorem altOpen (h z : Closed) (j : Nat) (x : Body) :
    Beta (ren some (alt h z j) ·ₗ x) (turnAt h z j x) := by
  rw [alt,ren]
  apply Beta.trans Beta.root
  rw [subRen]
  have e : (fun i : Option Empty => plug x (Option.map some i)) = Fork.value x := by
    funext i;cases i with
    | none => rfl
    | some i => cases i
  rw [e,turnAt,word,sub,wrapSub,Shifted.keep,putStage]
  exact .refl

#print axioms still
#print axioms sure
#print axioms altClosed
#print axioms altOpen
end Extra


namespace Extra
theorem liftAt (e : Chooses h) (v : Seen h z) (p : At z x) (k : Nat) :
    At z (stage h z k x) := by
  induction k with
  | zero => exact At.source v p
  | succ k ih => exact At.next ih ih (hit e v)

theorem points (e : Chooses h) (v : Seen h z) (j k : Nat) :
    At z (loop h z j k) := by
  induction k with
  | zero => exact At.seed z
  | succ k ih => exact At.next (liftAt e v ih j) ih (hit e v)

theorem top (v : Seen h z) (p : At z x) (q : At z y) :
    Pair z (tag h z x) (tag h z y) := by
  have s := At.source v p
  have t := At.source v q
  exact (cross (stepper h) (At.member z).closed s.closed t.closed.swap).move (sure h z x) (sure h z y)

theorem tail (e : Chooses h) (v : Seen h z) (p : At z x) (q : At z y)
    (k : Nat) : Pair z (stage h z k x) (tag h z y) := by
  induction k with
  | zero => exact top v p q
  | succ k ih =>
    exact (direct (stepper h) (liftAt e v p k).closed ih).move .refl (sure h z _)

theorem ladder (e : Chooses h) (v : Seen h z) (p : At z x) (q : At z y)
    (k l : Nat) : Pair z (stage h z k x) (stage h z l y) := by
  induction k generalizing l with
  | zero => exact (tail e v q p l).swap
  | succ k ih =>
    cases l with
    | zero => exact tail e v p q _
    | succ l => exact direct (stepper h) (ih l) (ih l)


theorem middleMore (e : Chooses h) (v : Seen h z) (q : At z y)
    (j k i : Nat) : Pair z (loop h z j (i+k+1)) (stage h z k y) := by
  induction k with
  | zero =>
    have w := points e v j i
    have r := liftAt e v w j
    exact (cross (stepper h) r.closed w.closed (tail e v w q j)).move .refl (sure h z _)
  | succ k ih => exact direct (stepper h) (ladder e v (points e v j _) q _ _) ih

theorem upper (e : Chooses h) (v : Seen h z)
    (ka : i+2 ≤ k) (lb : j+2 ≤ l) :
    Pair z (loop h z j k) (loop h z i l) := by
  obtain ⟨k',rfl⟩ : ∃ t, k = t+i+1+1 := ⟨k-(i+2),by omega⟩
  obtain ⟨l',rfl⟩ : ∃ t, l = t+j+1+1 := ⟨l-(j+2),by omega⟩
  have p := points e v j (k'+i+1)
  have q := points e v i (l'+j+1)
  exact cross (stepper h) (ladder e v p q j i) (middleMore e v q j i k')
    (middleMore e v p i j l').swap



theorem thick (e : Chooses h) (z : Closed) (j : Nat) (d : Present x) :
    Thick j (stage h z j x) := by
  induction j with
  | zero => exact .zero (Shifted.tagLive d)
  | succ k ih =>
    rw [stage,←Shifted.real]
    exact .layer ih ih (Cloak.beginStream (still e))

theorem arms (e : Chooses h) (z : Closed) (j k : Nat) :
    Line k (loop h z j k) ∧ Rightward j (loop h z j k) := by
  induction k with
  | zero => exact ⟨.start,.start⟩
  | succ k ih =>
    rw [loop,turnAt,←Shifted.real]
    have w := Cloak.beginStream (still e)
    exact ⟨.layer ih.1 w,.above ih.2 (thick e z _ (nameLeft ih.1)) w⟩

theorem lower (e : Chooses h) (v : Naked.Cold V)
    (p : Pair V (loop h z j k) (loop h z i l)) : i+2 ≤ k ∧ j+2 ≤ l := by
  obtain ⟨b,t,r⟩ := p
  have g := (Pivot.side b V).move v t r
  have a : ¬ k ≤ i+1 := block v (arms e z j k).1 (arms e z i l).2 g
  have c : ¬ l ≤ j+1 := block v (arms e z i l).1 (arms e z j k).2 g.swap
  omega

theorem spectrum (e : Chooses h) (v : Seen h z) :
    Pair z (loop h z j k) (loop h z i l) ↔ i+2 ≤ k ∧ j+2 ≤ l :=
  ⟨lower e (Pivot.pinned e (v.hit e)).cold,fun q => upper e v q.1 q.2⟩

theorem carrier (e : Chooses h) (w : ¬ Infinite (CurryRow.sel h z)) (j : Nat) :
    (∀ a, Beta (alt h z j ·ₗ a) (word h z a)) ∧
    (∀ k l, Pair z (loop h z j k) (loop h z j l) ↔ j+2 ≤ k ∧ j+2 ≤ l) :=
  ⟨fun a => (altClosed e z a j).trans (Shifted.onClosed e (Twin.mustCollapse e w) a j),
   fun _ _ => spectrum e (Twin.mustCollapse e w _)⟩

#print axioms thick
#print axioms upper
#print axioms spectrum
#print axioms carrier
end Extra


def application (g : Closed) : Nat → Body
  | 0 => f
  | k+1 => ren some g ·ₗ application g k

theorem powers (h z : Closed) (j k : Nat) :
    Beta (application (machine h z j) k) (it h z j k) ∧
    Beta (application (Extra.alt h z j) k) (Extra.loop h z j k) := by
  induction k with
  | zero => exact ⟨.refl,.refl⟩
  | succ k ih => exact ⟨(Beta.app .refl ih.1).trans (Shifted.ringOpen h z j _),
      (Beta.app .refl ih.2).trans (Extra.altOpen h z j _)⟩

theorem Pair.transfer (d : Beta x a) (e : Beta y b) : Pair z x y ↔ Pair z a b :=
  ⟨fun p => p.move d e, fun p => p.move d.symm e.symm⟩

theorem initial (e : Chooses h) (v : Seen h z) (u : Sure h z) :
    Pair z (application (machine h z j) k) (application (machine h z i) l) ↔
      i+2 ≤ k ∧ j+2 ≤ l :=
  (Pair.transfer (powers _ _ _ _).1 (powers _ _ _ _).1).trans (spectrum e v u)

theorem exposed (e : Chooses h) (v : Seen h z) :
    Pair z (application (Extra.alt h z j) k) (application (Extra.alt h z i) l) ↔
      i+2 ≤ k ∧ j+2 ≤ l :=
  (Pair.transfer (powers _ _ _ _).2 (powers _ _ _ _).2).trans (Extra.spectrum e v)

theorem sameAction (e : Chooses h) (d : ¬ Infinite (CurryRow.sel h z)) (i j k l : Nat) :
    (∀ a, Beta (Extra.alt h z j ·ₗ a) (word h z a)) ∧
    (∀ a, Fixed (Extra.alt h z j) a ↔ Hit h z a) ∧
    (Pair z (application (Extra.alt h z j) k) (application (Extra.alt h z i) l) ↔
      i+2 ≤ k ∧ j+2 ≤ l) := by
  have g := (Extra.carrier e d j).1
  exact ⟨g, fun a => ⟨fun w => (g a).symm.trans w,fun w => (g a).trans w⟩,
    exposed e (Twin.mustCollapse e d _)⟩

theorem sameExample (h : Closed) (e : Chooses h) (i j k l : Nat) :
    let a := point (sameLabel h)
    Pair a (application (Extra.alt h a j) k) (application (Extra.alt h a i) l) ↔
      i+2 ≤ k ∧ j+2 ≤ l :=
  exposed e (realize _)

#print axioms initial
#print axioms exposed
#print axioms sameAction
#print axioms sameExample

end FrontierResearch.SpanAt
```
