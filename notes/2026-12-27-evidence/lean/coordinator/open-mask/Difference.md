# Difference.lean

Historical Lean input for coordinator/open-mask. See [scope and replay](../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
import FrontierResearch.FastestPoint.Development

/- Does a finite open certificate of arbitrary depth keep all negative
   contributions away from a finite reading's intrinsic mark?
   Weighted kernel adapted from Reprice, with signed differences.
   The geometric persistence premises are called out explicitly. -/
namespace MaskDifference
open FrontierResearch
set_option autoImplicit false
variable {A B C : Type}
inductive W : Type → Type 1 where
  | var {A : Type} : Int → A → W A
  | app {A : Type} : Int → W A → W A → W A
  | lam {A : Type} : Int → W (Option A) → W A

def pay (p : Int) : W A → W A
  | .var q i => .var (q+p) i
  | .app q f a => .app (q+p) f a
  | .lam q m => .lam (q+p) m
def rn {A B : Type} (f : A → B) : W A → W B
  | .var q i => .var q (f i)
  | .app q x y => .app q (rn f x) (rn f y)
  | .lam q x => .lam q (rn (Option.map f) x)
def extend (s : A → W B) : Option A → W (Option B)
  | none => .var 0 none
  | some i => rn some (s i)
def single (a : W A) : Option A → W A
  | none => a
  | some i => .var 0 i
def sb {A B : Type} (s : A → W B) : W A → W B
  | .var q i => pay q (s i)
  | .app q x y => .app q (sb s x) (sb s y)
  | .lam q x => .lam q (sb (extend s) x)
def erase {A : Type} : W A → T A
  | .var _ i => .var i
  | .app _ x y => .app (erase x) (erase y)
  | .lam _ x => .lam (erase x)

variable {a b c d : W A}
theorem commute (u v : Int) (x : W A) : pay u (pay v x) = pay v (pay u x) := by
  cases x <;> simp only [pay, Int.add_right_comm _ v u]
@[simp] theorem free (x : W A) : pay 0 x = x := by cases x <;> simp [pay]
@[simp] theorem rnPay (f : A → B) (p : Int) (x : W A) :
    rn f (pay p x) = pay p (rn f x) := by cases x <;> rfl
@[simp] theorem sbPay (s : A → W B) (p : Int) (x : W A) :
    sb s (pay p x) = pay p (sb s x) := by
  cases x with
  | var w i => cases h : s i <;> simp only [pay, sb, h, Int.add_assoc]
  | app | lam => rfl
theorem rr (x : W A) (f : A → B) (g : B → C) :
    rn g (rn f x) = rn (fun i => g (f i)) x := by
  induction x generalizing B C with
  | var => rfl
  | app _ _ _ l r => simp only [rn, l, r]
  | lam _ _ ih =>
    simp only [rn, ih]; congr 2
    funext j; cases j <;> rfl
theorem sr (x : W A) (f : A → B) (s : B → W C) :
    sb s (rn f x) = sb (fun i => s (f i)) x := by
  induction x generalizing B C with
  | var => rfl
  | app _ _ _ l r => simp only [rn, sb, l, r]
  | lam _ _ ih =>
    simp only [rn,sb,ih]; congr 2
    funext i; cases i <;> rfl
theorem rs (x : W A) (s : A → W B) (f : B → C) :
    rn f (sb s x) = sb (fun i => rn f (s i)) x := by
  induction x generalizing B C with
  | var => simp only [sb,rnPay]
  | app _ _ _ l r => simp only [rn,sb,l,r]
  | lam _ _ ih =>
    simp only [rn,sb,ih]; congr 2
    funext i; cases i with
    | none => rfl
    | some => simp only [extend,rr]; rfl
theorem ss (x : W A) (s : A → W B) (t : B → W C) :
    sb t (sb s x) = sb (fun i => sb t (s i)) x := by
  induction x generalizing B C with
  | var => simp only [sb,sbPay]
  | app _ _ _ l r => simp only [sb,l,r]
  | lam _ _ ih =>
    simp only [sb,ih]; congr 2
    funext i; cases i with
    | none => rfl
    | some => simp only [extend,sr,rs]
theorem sbId (x : W A) : sb (W.var 0) x = x := by
  induction x with
  | var w i => simp only [sb,pay,Int.zero_add]
  | app _ _ _ l r => simp only [sb,l,r]
  | @lam A _ _ ih =>
    have e : @extend A A (W.var 0) = W.var 0 := by funext i; cases i <;> rfl
    rw [sb,e,ih]
theorem cr (x : W (Option A)) (y : W A) (f : A → B) :
    rn f (sb (single y) x) = sb (single (rn f y)) (rn (Option.map f) x) := by
  rw [rs,sr]; congr 1; funext i; cases i <;> rfl
theorem cs (x : W (Option A)) (y : W A) (s : A → W B) :
    sb s (sb (single y) x) = sb (single (sb s y)) (sb (extend s) x) := by
  rw [ss,ss]; congr 1; funext i; cases i with
  | none => exact (free _).symm
  | some i =>
    change pay 0 (s i) = sb _ (rn some (s i))
    rw [free,sr]; exact (sbId _).symm

inductive P : {A : Type} → W A → W A → Prop where
  | vr {A : Type} {q : Int} {x : A} : P (.var q x) (.var q x)
  | fn {A : Type} {q : Int} {m n : W (Option A)} : P m n → P (.lam q m) (.lam q n)
  | ap {A : Type} {q : Int} {m n u v : W A} :
      P m n → P u v → P (.app q m u) (.app q n v)
  | fire {A : Type} {p q : Int} {m n : W (Option A)} {u v : W A} :
      P m n → P u v → P (.app p (.lam q m) u) (pay (p+q) (sb (single v) n))

theorem idle (x : W A) : P x x := by
  induction x with
  | var => exact .vr
  | lam _ _ h => exact .fn h
  | app _ _ _ l r => exact .ap l r
theorem P.more (h : P a b) (w : Int) : P (pay w a) (pay w b) := by
  cases h with
  | vr => exact .vr
  | fn h => exact .fn h
  | ap l r => exact .ap l r
  | @fire _ p q m n u v l r =>
    have z (x : W A) : pay w (pay (p+q) x) = pay (p+w+q) x := by
      cases x <;> simp only [pay] <;> congr 1 <;> omega
    rw [z]; exact .fire l r
theorem P.map (h : P a b) (f : A → B) : P (rn f a) (rn f b) := by
  induction h generalizing B with
  | vr => exact .vr
  | fn _ k => exact .fn (k _)
  | ap _ _ l r => exact .ap (l _) (r _)
  | fire _ _ l r => rw [rnPay,cr]; exact .fire (l _) (r _)
theorem extP {s t : A → W B} (h : ∀ i, P (s i) (t i)) :
    ∀ x, P (extend s x) (extend t x)
  | none => .vr
  | some i => (h i).map _
theorem P.pack (h : P a b) {s t : A → W B} (u : ∀ i, P (s i) (t i)) :
    P (sb s a) (sb t b) := by
  induction h generalizing B with
  | vr => exact (u _).more _
  | fn _ k => exact .fn (k (extP u))
  | ap _ _ l r => exact .ap (l u) (r u)
  | fire _ _ l r => rw [sbPay,cs]; exact .fire (l (extP u)) (r u)
theorem P.ins {x y : W (Option A)} (h : P x y) (k : P a b) (p : Int) :
    P (pay p (sb (single a) x)) (pay p (sb (single b) y)) := by
  apply P.more; apply h.pack; intro i; cases i with
  | none => exact k
  | some => exact .vr
theorem tile (u : P a b) (v : P a c) : ∃ d, P b d ∧ P c d := by
  induction u with
  | vr => cases v; exact ⟨_,.vr,.vr⟩
  | fn _ f =>
    cases v with
    | fn e =>
      obtain ⟨_,l,r⟩ := f e
      exact ⟨_,.fn l,.fn r⟩
  | ap i _ fl fr =>
    cases v with
    | ap j k =>
      obtain ⟨_,l,r⟩ := fl j
      obtain ⟨_,t,w⟩ := fr k
      exact ⟨_,.ap l t,.ap r w⟩
    | fire j k =>
      cases i
      obtain ⟨_,l,r⟩ := fl (.fn j)
      obtain ⟨_,t,w⟩ := fr k
      cases l with
      | fn l =>
        cases r with
        | fn r => exact ⟨_,.fire l t, r.ins w _⟩
  | fire _ _ fl fr =>
    cases v with
    | ap j k =>
      cases j with
      | fn j =>
        obtain ⟨_,l,r⟩ := fl j
        obtain ⟨_,t,w⟩ := fr k
        exact ⟨_, l.ins t _,.fire r w⟩
    | fire j k =>
      obtain ⟨_,l,r⟩ := fl j
      obtain ⟨_,t,w⟩ := fr k
      exact ⟨_,l.ins t _,r.ins w _⟩
#print axioms tile

theorem erasePay (p : Int) (x : W A) : erase (pay p x) = erase x := by cases x <;> rfl
theorem eraseRn (f : A → B) (x : W A) : erase (rn f x) = ren f (erase x) := by
  induction x generalizing B with
  | var => rfl
  | app _ _ _ l r => simp only [rn,erase,ren,l,r]
  | lam _ _ ih => simp only [rn,erase,ren,ih]
theorem eraseSb (s : A → W B) (x : W A) :
    erase (sb s x) = sub (fun i => erase (s i)) (erase x) := by
  induction x generalizing B with
  | var => exact erasePay _ _
  | app _ _ _ l r => simp only [sb,erase,sub,l,r]
  | lam _ _ f =>
    simp only [sb,erase,sub,f]
    congr 2; funext i; cases i with
    | none => rfl
    | some => exact eraseRn _ _
theorem P.raw (h : P a b) : Par (erase a) (erase b) := by
  induction h with
  | vr => exact .var _
  | fn _ l => exact .lam l
  | ap _ _ l r => exact .app l r
  | @fire A _ _ _ _ _ v _ _ l r =>
    have e : (fun i => erase (single v i)) = plug (erase v) := by funext i; cases i <;> rfl
    rw [erasePay,eraseSb,e]
    exact .root l r
theorem lift {x y : T A} (h : Par x y) (a : W A) (e : erase a = x) :
    ∃ b, P a b ∧ erase b = y := by
  induction h with
  | var => cases a <;> cases e; exact ⟨_,.vr,rfl⟩
  | lam _ f =>
    cases a with
    | lam _ u =>
      obtain ⟨_,r,t⟩ := f u (T.lam.inj e)
      exact ⟨_,.fn r, congrArg T.lam t⟩
    | _ => cases e
  | app _ _ l r =>
    cases a with
    | app _ u v =>
      obtain ⟨_,i,j⟩ := l u (T.app.inj e).1
      obtain ⟨_,k,m⟩ := r v (T.app.inj e).2
      refine ⟨_,.ap i k,?_⟩; rw [erase,j,m]
    | _ => cases e
  | root _ _ l r =>
    cases a with
    | app _ u v =>
      obtain ⟨e1,e2⟩ := T.app.inj e
      cases u with
      | lam _ u =>
        obtain ⟨_,i,j⟩ := l u (T.lam.inj e1)
        obtain ⟨w,k,m⟩ := r v e2
        have h : (fun n => erase (single w n)) = plug (erase w) := by funext n; cases n <;> rfl
        refine ⟨_,.fire i k,?_⟩
        rw [erasePay,eraseSb,h,m,j]
      | _ => cases e1
    | _ => cases e

inductive R : W A → W A → Prop where
  | done {x} : R x x
  | step {x y z} : P x y → R y z → R x z
theorem R.thenR (h : R a b) (k : R b c) : R a c := by
  induction h with
  | done => exact k
  | step i _ f => exact .step i (f k)
theorem strip (h : P a b) (g : R a c) : ∃ d, R b d ∧ P c d := by
  induction g generalizing b with
  | done => exact ⟨_,.done,h⟩
  | step k _ f =>
    obtain ⟨_,l,r⟩ := tile h k
    obtain ⟨_,p,q⟩ := f r
    exact ⟨_,.step l p,q⟩
theorem conf (h : R a b) (g : R a c) : ∃ d, R b d ∧ R c d := by
  induction h generalizing c with
  | done => exact ⟨_,g,.done⟩
  | step k _ f =>
    obtain ⟨_,l,r⟩ := strip k g
    obtain ⟨_,p,q⟩ := f l
    exact ⟨_,p,.step r q⟩

/- An arbitrary simultaneous substitution may have negative weights.
   Lift the open path first, retaining positivity there. -/
inductive Pos : {A : Type} → W A → Prop where
  | var {A : Type} {q : Int} {x : A} : 0 ≤ q → Pos (.var q x)
  | lam {A : Type} {q : Int} {m : W (Option A)} : 0 ≤ q → Pos m → Pos (.lam q m)
  | app {A : Type} {q : Int} {m n : W A} : 0 ≤ q → Pos m → Pos n → Pos (.app q m n)
theorem Pos.renamed (h : Pos a) (f : A → B) : Pos (rn f a) := by
  induction h generalizing B with
  | var w => exact .var w
  | lam w _ i => exact .lam w (i _)
  | app w _ _ l r => exact .app w (l _) (r _)
theorem Pos.plus (h : Pos a) {w : Int} (k : 0 ≤ w) : Pos (pay w a) := by
  cases h with
  | var q => exact .var (by omega)
  | lam q u => exact .lam (by omega) u
  | app q u v => exact .app (by omega) u v
theorem Pos.inst (h : Pos a) {s : A → W B} (e : ∀ i, Pos (s i)) : Pos (sb s a) := by
  induction h generalizing B with
  | var w => exact (e _).plus w
  | app w _ _ l r => exact .app w (l e) (r e)
  | lam w _ i =>
    apply Pos.lam w
    apply i
    intro x; cases x with
    | none => exact .var (by decide)
    | some j => exact (e j).renamed _
theorem Pos.forward (u : P a b) (h : Pos a) : Pos b := by
  induction u with
  | vr => exact h
  | fn _ k => cases h with | lam w t => exact .lam w (k t)
  | ap _ _ l r => cases h with | app w t s => exact .app w (l t) (r s)
  | fire _ _ l r =>
    cases h with
    | app w t s =>
      cases t with
      | lam v t =>
        apply Pos.plus _ (by omega)
        apply (l t).inst
        intro x
        cases x with
        | none => exact r s
        | some => exact .var (by decide)
theorem replay {y : T A} (h : Red (erase a) y) (e : Pos a) (s : A → W B) :
    ∃ c : W A, erase c = y ∧ Pos c ∧ R (sb s a) (sb s c) := by
  generalize he : erase a = x at h
  induction h generalizing a with
  | refl => exact ⟨_,he,e,.done⟩
  | step q _ ih =>
    obtain ⟨b,hb,hb'⟩ := lift q a he
    obtain ⟨c,hc,g,u⟩ := ih (e.forward hb) hb'
    exact ⟨c,hc,g,.step (hb.pack (fun i => idle (s i))) u⟩
#print axioms replay

/- Does an arbitrary negative mark have room on one root path for one
   more list field than an actual reading? 0 = function, 1 = argument,
   2 = binder body. No assumption that the two paths name the same site. -/
abbrev Addr := List Nat
def freeAt {A : Type} (x : A) : W A → Prop
  | .var _ z => x = z
  | .app _ l r => freeAt x l ∨ freeAt x r
  | .lam _ m => freeAt (some x) m
abbrev Test := ∀ {A : Type}, W A → Addr → Prop
inductive Slot (Q : Test) : {A : Type} → A → W A → Addr → Prop where
  | here {A : Type} {x : A} {l t : W (Option A)} {p : Addr} {w u v r : Int} :
      ¬ freeAt (some x) (.app v l t) → Q t p →
      Slot Q x (.app w (.var u x) (.lam r (.app v l t))) (1::2::1::p)
  | left {A : Type} {x : A} {l t : W A} {p : Addr} {w : Int} :
      Slot Q x l p → Slot Q x (.app w l t) (0::p)
  | right {A : Type} {x : A} {l t : W A} {p : Addr} {w : Int} :
      Slot Q x t p → Slot Q x (.app w l t) (1::p)
  | body {A : Type} {x : A} {l : W (Option A)} {p : Addr} {w : Int} :
      Slot Q (some x) l p → Slot Q x (.lam w l) (2::p)
theorem Slot.found {Q : Test} {x : A} {p : Addr} (h : Slot Q x a p) : freeAt x a := by
  induction h with
  | here => exact .inl rfl
  | left _ k => exact .inl k
  | right _ k => exact .inr k
  | body _ k => exact k
theorem exclusive {Q S : Test}
    (fail : ∀ {A} (m : W A) (p : Addr), Q m p → S m p → False)
    {x : A} {p : Addr} (l : Slot Q x a p) (r : Slot S x a p) : False := by
  induction l with
  | here h q =>
    cases r with
    | here _ s => exact fail _ _ q s
    | right k => exact h k.found
  | left _ k =>
    cases r with
    | left u => exact k u
  | right j k =>
    cases r with
    | here h _ => exact h j.found
    | right u => exact k u
  | body _ k =>
    cases r with
    | body u => exact k u
def enter (Q : Test) : Test := fun {_} m p =>
  match m,p with
  | .app _ (.app _ _ (.lam _ v)) _, 0::1::2::q => Slot Q none v q
  | _,_ => False
def steps : Nat → Test
  | 0 => fun _ _ => True
  | n+1 => enter (@steps n)
def stop : Nat → Test
  | 0 => fun _ p => (∀ q : Addr, p ≠ 0::1::q)
  | n+1 => enter (@stop n)
theorem splitExclusive {Q S : Test}
    (h : ∀ {A} (m : W A) (p : Addr), Q m p → S m p → False)
    (m : W A) (p : Addr) : enter Q m p → enter S m p → False := by
  unfold enter
  split
  · intro l r; exact exclusive h l r
  · exact fun f _ => f
theorem noRoom (n : Nat) (m : W A) (p : Addr) :
    stop n m p → steps (n+1) m p → False := by
  induction n generalizing A p with
  | zero =>
    simp only [stop,steps,enter]
    intro h g
    split at g
    · exact h _ rfl
    · exact g
  | succ n ih =>
    rw [stop,steps]
    exact splitExclusive ih m p

def loc {A : Type} : W A → Addr → Option Int
  | .var w _, [] | .app w _ _, [] | .lam w _, [] => some w
  | .app _ l _, 0::q => loc l q
  | .app _ _ r, 1::q => loc r q
  | .lam _ l, 2::q => loc l q
  | _, _ => none
def guarded (n : Nat) (m : W A) :=
  ∀ (v : W A), R m v → ∀ (p : Addr) (w : Int), loc v p = some w → w < 0 → steps n v p
def shown (n : Nat) (m : W A) (d : Int) :=
  ∀ (v : W A), R m v → ∃ p, loc v p = some d ∧ stop n v p

/- The hypotheses refer to the two continuations of a single source.
   Arbitrary choices of new sites are allowed on either continuation. -/
theorem finiteObservation {n : Nat} {delta : Int}
    (read : R a b) (visible : shown n b delta)
    (openPath : R a c) (hide : guarded (n+1) c) : 0 ≤ delta := by
  obtain ⟨v,h,k⟩ := conf read openPath
  obtain ⟨p,hp,u⟩ := visible v h
  by_cases e : delta < 0
  · exact False.elim (noRoom n v p u (hide v k p delta hp e))
  · omega

theorem stepsRight {w : Int} {r : W A} (q : Addr) :
    stop 0 (.app w a r) (1::q) := by
  intro t h
  cases h
theorem stepsKey {w u : Int} {k r : W A} (q : Addr) :
    stop 0 (.app w (.app u k a) r) (0::0::q) := by
  intro t h
  cases h
#print axioms conf
#print axioms lift
#print axioms P.raw
#print axioms exclusive
#print axioms noRoom
#print axioms finiteObservation

end MaskDifference

```
