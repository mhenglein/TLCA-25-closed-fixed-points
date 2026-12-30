# Delete.lean

Historical Lean input for related/parent-lexical. See [scope and replay](../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
import FrontierResearch

/- Does deletion of an origin when its binder disappears commute with
   actual beta? A lambda label records at most one exterior binder.
   Establish labelled parallel diamond, erasure, then test a repeated
   comparison in which the right old arm acquires the label. -/
namespace ScopedLex
open FrontierResearch
set_option autoImplicit false
variable {A B C : Type}
inductive Q : Type → Type 1 where
  | var {A : Type} : A → Q A
  | app {A : Type} : Q A → Q A → Q A
  | lam {A : Type} : Option A → Q (Option A) → Q A
open Q

def erase {A : Type} : Q A → T A
  | var x => .var x
  | app m n => .app (erase m) (erase n)
  | lam _ m => .lam (erase m)

def rn {A B : Type} (f : A → B) : Q A → Q B
  | var x => var (f x)
  | app m n => app (rn f m) (rn f n)
  | lam o m => lam (o.map f) (rn (Option.map f) m)

def liftP (f : A → Option B) : Option A → Option (Option B)
  | none => some none
  | some a => (f a).map some

def liftS (s : A → Q B) : Option A → Q (Option B)
  | none => var none
  | some a => rn some (s a)

def sb {A B : Type} (p : A → Option B) (s : A → Q B) : Q A → Q B
  | var x => s x
  | app m n => app (sb p s m) (sb p s n)
  | lam o m => lam (o.bind p) (sb (liftP p) (liftS s) m)

def one (a : Q A) : Option A → Q A
  | none => a
  | some i => var i

def fire (m : Q (Option A)) (x : Q A) : Q A := sb id (one x) m

theorem rr (m : Q A) (f : A → B) (g : B → C) :
    rn g (rn f m) = rn (fun x => g (f x)) m := by
  induction m generalizing B C with
  | var => rfl
  | app _ _ l r => simp only [rn, l, r]
  | lam o _ h =>
    simp only [rn,h]
    congr 1
    · cases o <;> rfl
    · congr 1; funext i; cases i <;> rfl

theorem sr (m : Q A) (f : A → B) (p : B → Option C) (s : B → Q C) :
    sb p s (rn f m) = sb (fun i => p (f i)) (fun i => s (f i)) m := by
  induction m generalizing B C with
  | var => rfl
  | app _ _ l r => simp only [rn, sb, l, r]
  | lam o _ h =>
    simp only [rn, sb, h]
    congr 1
    · cases o <;> rfl
    · congr 1 <;> funext i <;> cases i <;> rfl

theorem rs (m : Q A) (p : A → Option B) (s : A → Q B) (f : B → C) :
    rn f (sb p s m) = sb (fun i => (p i).map f) (fun i => rn f (s i)) m := by
  induction m generalizing B C with
  | var => rfl
  | app _ _ l r => simp only [rn, sb, l, r]
  | lam o _ h =>
    simp only [rn, sb, h]
    congr 1
    · cases o <;> rfl
    · congr 1
      · funext i; cases i with
        | none => rfl
        | some i => simp only [liftP]; cases p i <;> rfl
      · funext i; cases i with
        | none => rfl
        | some => simp only [liftS, rr]; rfl

theorem ss (m : Q A) (p : A → Option B) (s : A → Q B) (q : B → Option C) (t : B → Q C) :
    sb q t (sb p s m) = sb (fun i => (p i).bind q) (fun i => sb q t (s i)) m := by
  induction m generalizing B C with
  | var => rfl
  | app _ _ l r => simp only [sb,l,r]
  | lam o _ h =>
    simp only [sb, h]
    congr 1
    · cases o <;> rfl
    · congr 1
      · funext i; cases i with
        | none => rfl
        | some i => simp only [liftP]; cases p i <;> rfl
      · funext i; cases i with
        | none => rfl
        | some => simp only [liftS, sr, rs]; rfl

theorem sid (m : Q A) : sb some var m = m := by
  induction m with
  | var => rfl
  | app _ _ l r => rw [sb, l, r]
  | @lam A o b h =>
    have u : @liftS A A var = var := by funext i; cases i <;> rfl
    have v : @liftP A A some = some := by funext i; cases i <;> rfl
    rw [sb, u, v, h]; cases o <;> rfl

theorem fr (m : Q (Option A)) (x : Q A) (f : A → B) :
    rn f (fire m x) = fire (rn (Option.map f) m) (rn f x) := by
  simp only [fire,rs,sr]
  congr 1 <;> funext i <;> cases i <;> rfl

theorem fs (m : Q (Option A)) (x : Q A) (p : A → Option B) (s : A → Q B) :
    sb p s (fire m x) = fire (sb (liftP p) (liftS s) m) (sb p s x) := by
  simp only [fire,ss]
  congr 1
  · funext i; cases i with
    | none => rfl
    | some i => change p i = ((p i).map some).bind id; cases p i <;> rfl
  · funext i; cases i with
    | none => rfl
    | some i => simp only [one, liftS, sr]; exact (sid (s i)).symm

theorem er (m : Q A) (f : A → B) : erase (rn f m) = ren f (erase m) := by
  induction m generalizing B with
  | var => rfl
  | app _ _ l r => rw [rn,erase,erase,ren,l,r]
  | lam _ _ h => rw [rn,erase,erase,ren,h]

theorem es (m : Q A) (p : A → Option B) (s : A → Q B) :
    erase (sb p s m) = sub (fun i => erase (s i)) (erase m) := by
  induction m generalizing B with
  | var => rfl
  | app _ _ l r => rw [sb,erase,erase,sub,l,r]
  | lam _ _ h =>
    rw [sb,erase,erase,sub,h]; congr 2; funext i
    cases i with
    | none => rfl
    | some => exact er _ _

inductive P : {A : Type} → Q A → Q A → Prop where
  | vr {A : Type} {i : A} : P (var i) (var i)
  | ap {A : Type} {m n x y : Q A} : P m n → P x y → P (app m x) (app n y)
  | fn {A : Type} {m n : Q (Option A)} {o : Option A} : P m n → P (lam o m) (lam o n)
  | step {A : Type} {m n : Q (Option A)} {o : Option A} {x y : Q A} :
      P m n → P x y → P (app (lam o m) x) (fire n y)

variable {a b c d : Q A}
theorem P.ordinary (h : P a b) : Par (erase a) (erase b) := by
  induction h with
  | vr => exact .var _
  | ap _ _ l r => exact .app l r
  | fn _ k => exact .lam k
  | @step A m n o x y _ _ l r =>
    rw [fire,es]
    have w : (fun i => erase (one y i)) = plug (erase y) := by funext i; cases i <;> rfl
    rw [w]; exact .root l r

theorem idle (m : Q A) : P m m := by
  induction m with
  | var => exact .vr
  | app _ _ l r => exact .ap l r
  | lam _ _ h => exact .fn h

theorem P.map (h : P a b) (f : A → B) : P (rn f a) (rn f b) := by
  induction h generalizing B with
  | vr => exact .vr
  | ap _ _ l r => exact .ap (l _) (r _)
  | fn _ k => exact .fn (k _)
  | step _ _ l r => rw [fr]; exact .step (l _) (r _)

theorem lifted {s t : A → Q B} (h : ∀ i, P (s i) (t i)) :
    ∀ x, P (liftS s x) (liftS t x)
  | none => .vr
  | some i => (h i).map _

theorem P.pack (h : P a b) {s t : A → Q B} (p : A → Option B) (u : ∀ i, P (s i) (t i)) :
    P (sb p s a) (sb p t b) := by
  induction h generalizing B with
  | vr => exact u _
  | fn _ k => exact .fn (k _ (lifted u))
  | ap _ _ l r => exact .ap (l _ u) (r _ u)
  | step _ _ l r => rw [fs]; exact .step (l _ (lifted u)) (r _ u)

theorem P.ins {x y : Q (Option A)} (h : P x y) (k : P a b) :
    P (fire x a) (fire y b) := by
  apply h.pack; intro i; cases i with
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
    | step j k =>
      cases i
      obtain ⟨_,l,r⟩ := fl (.fn j)
      obtain ⟨_,t,w⟩ := fr k
      cases l with
      | fn l =>
        cases r with
        | fn r => exact ⟨_,.step l t, r.ins w⟩
  | step i j fl fr =>
    cases v with
    | ap s t =>
      cases s with
      | fn s =>
        obtain ⟨_,l,r⟩ := fl s
        obtain ⟨_,l',r'⟩ := fr t
        exact ⟨_,l.ins l',.step r r'⟩
    | step s t =>
      obtain ⟨_,l,r⟩ := fl s
      obtain ⟨_,l',r'⟩ := fr t
      exact ⟨_,l.ins l',r.ins r'⟩

#print axioms P.ordinary
#print axioms tile
/- The binder on I names the outer a if it has this ancestor.
   keep also the initial d close in L0, so that firing strips a mark. -/
def I (a : Option A) : Q A := lam a (var none)
def L (paid : Bool) (x : Q A) : Q A :=
  lam none (app (app (var none) (I (if paid then some none else none))) (rn some x))
def L0 (x : Q A) : Q A :=
  app (lam none (lam (some none)
    (app (app (var none) (var (some none))) (rn some (rn some x))))) (I none)
theorem unfold0 (x : Q A) : P (L0 x) (L false x) := by
  let m := lam (some none) (app (app (var none) (var (some none))) (rn some (rn some x)))
  have h : P (L0 x) (fire m (I none)) := .step (idle _) (idle _)
  have e : fire m (I none) = L false x := by
    simp only [m, fire, sb, sr, L]
    congr 2
    exact (rs x some var some).symm.trans (congrArg (rn some) (sid x))
  rw [← e]; exact h
def T0 : Q Empty := lam none (L true (app (var none) (var none)))
def C0 := app T0 T0
def R : Q Unit :=
  lam none (lam (some none)
    (app (var (some (some ())))
      (app (app (var (some none)) (var (some none))) (L0 (var none)))))
def C1 : Q Unit := rn Empty.elim C0
def xx (x : Q Unit) := app (app R R) x
def shell (x : Q Unit) := app (var ()) x
def U (b : Bool) := xx (L b C1)
theorem out0 : P C0 (L true C0) := by
  let m : Q (Option Empty) := L true (app (var none) (var none))
  have h : P C0 (fire m T0) := .step (idle _) (idle _)
  exact h
theorem out : P C1 (L true C1) := by
  exact out0.map Empty.elim
theorem inc : P (xx C1) (U true) := .ap (idle _) out
theorem hits (x : Q Unit) :
    ∃ a b, P (xx x) a ∧ P a b ∧ P b (shell (xx (L false x))) := by
  unfold xx R
  refine ⟨_,shell (xx (L0 x)),.ap (.step (idle _) (idle _)) (idle _),?_,?_⟩
  · exact .step (idle _) (idle _)
  · exact .ap .vr (.ap (idle _) (unfold0 _))

theorem same : erase (U false) = erase (U true) := rfl
theorem change : U false ≠ U true := by
  intro h; cases h
#print axioms inc
#print axioms hits
#print axioms change

def frames (q : Bool) : Nat → Q Unit
  | 0 => C1
  | n+1 => L q (frames q n)
def wrap : Nat → Q Unit → Q Unit
  | 0, x => x
  | n+1, x => shell (wrap n x)
theorem frameStep (b : Bool) {x y : Q Unit} (h : P x y) : P (L b x) (L b y) :=
  .fn (.ap (idle _) (h.map some))
theorem grow (n : Nat) : P (frames true n) (frames true (n+1)) := by
  induction n with
  | zero => exact out
  | succ k h => exact frameStep true h

inductive Chain : {A : Type} → Q A → Q A → Prop where
  | done {A : Type} {x : Q A} : Chain x x
  | plus {A : Type} {x y z : Q A} : P x y → Chain y z → Chain x z
theorem Chain.pre (h : Chain a b) (x : Q A) : Chain (app x a) (app x b) := by
  induction h with
  | done => exact .done
  | plus h _ f => exact .plus (.ap (idle _) h) f
theorem Chain.join (h : Chain a b) (k : Chain b c) : Chain a c := by
  induction h with
  | done => exact k
  | plus u _ g => exact .plus u (g k)
theorem Chain.sub (h : Chain a b) (p : A → Option B) (s : A → Q B) :
    Chain (sb p s a) (sb p s b) := by
  induction h with
  | done => exact .done
  | plus u _ g => exact .plus (u.pack p (fun _ => idle _)) g
theorem wraps (h : Chain a b) (n : Nat) (e : A = Unit) :
    Chain (wrap n (e ▸ a)) (wrap n (e ▸ b)) := by
  subst e
  induction n with
  | zero => exact h
  | succ _ g => exact g.pre _
theorem left (n : Nat) :
    Chain (xx C1) (wrap n (xx (frames false n))) := by
  induction n with
  | zero => exact .done
  | succ k h =>
    obtain ⟨_,_,u,v,w⟩ := hits (frames false k)
    have z : Chain (xx (frames false k)) (shell (xx (frames false (k+1)))) :=
      .plus u (.plus v (.plus w .done))
    have comm (x : Q Unit) (j : Nat) : wrap j (shell x) = wrap (j+1) x := by
      induction j with
      | zero => rfl
      | succ _ g => exact congrArg shell g
    have d := wraps z k rfl
    simp only [comm] at d
    exact h.join d
theorem right (n : Nat) : Chain (xx C1) (xx (frames true n)) := by
  induction n with
  | zero => exact .done
  | succ k h => exact h.join (.plus (.ap (idle _) (grow k)) .done)
theorem sameFrames (n : Nat) : erase (frames false n) = erase (frames true n) := by
  induction n with
  | zero => rfl
  | succ k h => simp only [frames,L,erase,er,h]; rfl

theorem different (n : Nat) : frames false (n+1) ≠ frames true (n+1) := by
  intro h; cases h
theorem closed (j : Q Empty) (n : Nat) :
    let close := sb (fun _ : Unit => none) (fun _ => j)
    Chain (close (xx C1)) (close (wrap n (xx (frames false n)))) ∧
    Chain (close (xx C1)) (close (xx (frames true n))) ∧
    erase (close (frames false n)) = erase (close (frames true n)) ∧
    close (frames false (n+1)) ≠ close (frames true (n+1)) := by
  dsimp only
  refine ⟨(left n).sub _ _,(right n).sub _ _,?_,?_⟩
  · rw [es,es,sameFrames]
  · intro h; cases h
#print axioms closed
end ScopedLex


```
