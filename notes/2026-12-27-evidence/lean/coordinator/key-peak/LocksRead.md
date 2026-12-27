# LocksRead.lean

Historical Lean input for coordinator/key-peak. See [scope and replay](../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
import FrontierResearch
import FrontierResearch.BohmSeed
import FrontierResearch.Shorten
/- Question. Can one term reach the two crossing contractions at a variable?
   The basic head lemmas are reused from the scalar peak check. -/
namespace Currency
open FrontierResearch FrontierResearch.T FrontierResearch.WeakHead
open FrontierResearch.BohmSeed (normalRen)
open FrontierResearch.Recurrence FrontierResearch.Factor
set_option autoImplicit false
variable {A B : Type} {x y z u v : T A}
local infixl:70 " ◇ " => T.app

theorem fixedNF (n : normal y = true) (h : Beta x y) : Red x y := by
  obtain ⟨_,p,q⟩ := churchRosser.mp h
  cases Rigid.eq (normalRigid n) q
  exact p

theorem sr (h : Red x y) (f : A → T B) : Red (sub f x) (sub f y) :=
  h.map (fun k => k.subst (fun _ => .refl _))

def Can (x : T A) := ∃ c, Red x (lam c)
theorem zeroApp (d : ¬ Can x) (e : Red (x ◇ y) z) :
    ∃ f t, z = f ◇ t ∧ Red x f ∧ Red y t := by
  generalize he : x ◇ y = h at e
  induction e generalizing x y with
  | refl => exact ⟨_,_,he.symm,.refl,.refl⟩
  | step p _ f =>
    cases he
    cases p with
    | root => exact False.elim (d ⟨_,.refl⟩)
    | app a b =>
      have k : ¬ Can _ := fun ⟨c,l⟩ => d ⟨c,.step a l⟩
      obtain ⟨_,_,rfl,r,s⟩ := f k rfl
      exact ⟨_,_,rfl,.step a r,.step b s⟩


theorem canLeft (h : Can (x ◇ y)) : Can x := by
  by_cases k : Can x
  · exact k
  obtain ⟨_,f⟩ := h
  obtain ⟨_,_,e,_⟩ := zeroApp k f
  cases e
inductive Row (i : A) : T A → Prop where
  | start : Row i (var i)
  | next {m n} : Row i m → Row i (m ◇ n)

theorem rowNo {i : A} (h : Row i x) : ¬Can x := by
  induction h with
  | start =>
    rintro ⟨_,q⟩
    have d := Rigid.eq (m := var i) (normalRigid rfl) q
    cases d
  | next _ l => exact fun d => l (canLeft d)

theorem rowHead {i : A} (h : Row i x) (q : Head x y) : False := by
  induction h generalizing y with
  | start => cases q
  | next h ih =>
    cases q with
    | root => cases h
    | left f => exact ih f

theorem rowSub {i : A} {j : B} (h : Row i x) {f : A → T B} (d : f i = var j) :
    Row j (sub f x) := by
  induction h with
  | start => rw [sub,d]; exact .start
  | next _ l => exact .next l

theorem rowBack {i : A} (h : Row i y) (q : Below x y) : Row i x := by
  induction h generalizing x with
  | start => cases q; exact .start
  | next _ l => cases q with | app a _ => exact .next (l a)

theorem casesHead (x : T A) :
    (∃ i, Row i x) ∨ (∃ b, x = lam b) ∨ (∃ v, Head x v) := by
  induction x with
  | var i => exact .inl ⟨i,.start⟩
  | lam => exact .inr (.inl ⟨_,rfl⟩)
  | app _ _ f _ =>
    rcases f with ⟨i,e⟩|⟨b,rfl⟩|⟨t,k⟩
    · exact .inl ⟨i,.next e⟩
    · exact .inr (.inr ⟨_,.root⟩)
    · exact .inr (.inr ⟨_,.left k⟩)

theorem hs (h : Head x y) (s : A → T B) : Head (sub s x) (sub s y) := by
  induction h with
  | root => rw [contractSub]; exact .root
  | left _ l => exact .left l

theorem ps (h : Path x y) (s : A → T B) : Path (sub s x) (sub s y) := by
  induction h with
  | refl => exact .refl
  | step a _ l => exact .step (hs a s) l

theorem expose {f : A → T B} {w : T B} {j : B} (h : Red (sub f x) w) (r : Row j w) :
    ∃ i m, Path x m ∧ Row i m := by
  obtain ⟨_,p,q⟩ := factor h
  have g := rowBack r q
  clear h q r
  generalize e : sub f x = z at p
  induction p generalizing x with
  | refl =>
    rw [←e] at g
    rcases casesHead x with ⟨_,d⟩|⟨_,rfl⟩|⟨_,d⟩
    · exact ⟨_,_,.refl,d⟩
    · cases g
    · exact False.elim (rowHead g (hs d f))
  | step a _ l =>
    rw [←e] at a
    rcases casesHead x with ⟨_,d⟩|⟨_,rfl⟩|⟨_,d⟩
    · exact ⟨_,_,.refl,d⟩
    · cases a
    · cases a.det (hs d f)
      obtain ⟨_,_,k,s⟩ := l g rfl
      exact ⟨_,_,.step d k,s⟩

theorem atRow {i : A} {j : B} {f : A → T B} {m n : T B}
    (h : Row i x) (e : f i = var j) (p : Red (sub f x) (m ◇ n)) :
    ∃ u v, x = u ◇ v ∧ Row i u ∧ Red (sub f u) m ∧ Red (sub f v) n := by
  cases h with
  | start =>
    rw [sub,e] at p
    have k := Rigid.eq (m := var j) (normalRigid rfl) p
    cases k
  | next a =>
    obtain ⟨_,_,g,r,s⟩ := zeroApp (rowNo (rowSub a e)) p
    cases g
    exact ⟨_,_,rfl,a,r,s⟩

theorem startRow {i : A} {j : B} {f : A → T B}
    (h : Row i x) (e : f i = var j) (p : Red (sub f x) (var j)) :
    x = var i := by
  cases h with
  | start => rfl
  | next a =>
    obtain ⟨_,_,g,_⟩ := zeroApp (rowNo (rowSub a e)) p
    cases g

theorem afterNF {f : A → T B} {w : T B} (h : Red (sub f x) w)
    (n : normal w = true) (p : Red x y) : Red (sub f y) w :=
  fixedNF n ((sr p f).sound.symm.trans h.sound)

theorem leftShape {m : T (Option A)} {x y : T A}
    (p : Below x (lam m ◇ y)) :
    ∃ b v, x = lam b ◇ v ∧ Red b m ∧ Red v y := by
  cases p with
  | app e g => cases e with | lam h => exact ⟨_,_,rfl,h,g⟩

theorem ordered (p : Path x y) (q : Path x z) : Path y z ∨ Path z y := by
  induction p with
  | refl => exact .inl q
  | step a h l =>
    cases q with
    | refl => exact .inr (.step a h)
    | step b r =>
      cases a.det b
      exact l r


theorem rowCarry {i : A} (r : Row i x) (q : Red x y) : Row i y := by
  obtain ⟨_,p,h⟩ := factor q
  cases p with
  | step a => exact (rowHead r a).elim
  | refl =>
    clear q
    induction h with
    | var => exact r
    | lam => cases r
    | app _ _ ih => cases r with | next t => exact .next (ih t)

theorem rowSingle {i j : A} (p : Row i x) (r : Row j x) : i = j := by
  induction p with
  | start => cases r; rfl
  | next _ h => cases r with | next a => exact h a

theorem rowHit {i : A} {j k : B} {f : A → T B} {w : T B} (h : Row i x)
    (e : f i = var j) (q : Red (sub f x) w) (r : Row k w) : j = k :=
  rowSingle (rowCarry (rowSub h e) q) r

abbrev Two (A : Type) := T (Option (Option A))
abbrev takeY (c : T (Option A)) := plug c
abbrev takeX (d : T A) := up (plug d)
abbrev r₀ : T (Option A) := var none
abbrev mat (a : A) (s t u : T (Option A)) := var (some a) ◇ s ◇ t ◇ u

theorem matRow (a : A) (s t u : T (Option A)) :
    Row (some a) (mat a s t u) := .next (.next (.next .start))

theorem inheritSlot {t : Two A} {c : T (Option A)} {d : T A} {w : T (Option A)}
    (p : Red (sub (takeY c) t) w) (q : Red (sub (takeX d) t) r₀)
    (nf : normal w = true) (side : (∃ b, w = lam b) ∨ w = r₀)
    (a : ¬Red (ren some d) r₀) : Red c w := by
  obtain ⟨i,m,h,g⟩ := expose q .start
  have p' := afterNF p nf h.red
  have q' := afterNF q rfl h.red
  rcases i with _|(_|i)
  · have eq := startRow g (f := takeX d) (j := none) rfl q'
    subst m
    exact p'
  · rcases side with ⟨b,e⟩|e
    · subst w
      exact False.elim (rowNo (rowSub g (f := takeY c) (j := none) rfl) ⟨b,p'⟩)
    · subst w
      have eq := startRow g (f := takeY c) (j := none) rfl p'
      subst m
      exact False.elim (a q')
  · have eq := rowHit g (f := takeX d) (j := some i) rfl q' .start
    cases eq

theorem pairHit {f g : A → T B} {i : A} {j : B} (h : Row i x)
    (u : f i = var j) (v : g i = var j) {s t l r : T B}
    (p : Red (sub f x) (s ◇ t)) (q : Red (sub g x) (l ◇ r)) :
    ∃ a b, Row i a ∧ Red (sub f a) s ∧ Red (sub g a) l ∧
                         Red (sub f b) t ∧ Red (sub g b) r := by
  obtain ⟨a,b,rfl,h',p₁,p₂⟩ := atRow h u p
  obtain ⟨_,_,e,_,q₁,q₂⟩ := atRow h v q
  cases e
  exact ⟨a,b,h',p₁,q₁,p₂,q₂⟩


abbrev mark (a : A) (b : T A) (s : Bool) :=
  mat a (if s then r₀ else ren some b) r₀ (if s then ren some b else r₀)

abbrev side (a : A) (b : T A) (s : Bool) := lam (mark a b s) ◇ b

theorem markNF (a : A) {b : T A} (n : normal b = true) (s : Bool) :
    normal (mark a b s) = true := by
  cases s <;> simp [r₀,normal,absHead,normalRen,n]

theorem marker {a : A} {b : T A} {s : Bool}
    (m : Two A) (c : T (Option A)) (d : T A)
    (n : normal b = true) (k : ∃ t, b = lam t) (z : Red d b)
    (p : Red (sub (takeY c) m) (mark a b s))
    (q : Red (sub (takeX d) m) (mark a b (!s))) : False := by
  have bn : normal (ren some b) = true := by rw [normalRen,n]
  obtain ⟨t,rfl⟩ := k
  have no : ¬ Red (ren some d) r₀ := by
    intro w
    have e : Red (ren some d) (ren some (lam t)) :=
      z.map (fun p => p.rename some)
    have h := fixedNF (y := r₀) rfl (e.sound.symm.trans w.sound)
    cases Rigid.eq (normalRigid bn) h
  obtain ⟨i,u,h,g⟩ := expose p (matRow _ _ _ _)
  have p' := afterNF p (markNF a n _) h.red
  have q' := afterNF q (markNF a n _) h.red
  rcases i with _|(_|i)
  · have e := rowHit g (f := takeX d) (j := none) rfl q' (matRow _ _ _ _)
    cases e
  · have e := rowHit g (f := takeY c) (j := none) rfl p' (matRow _ _ _ _)
    cases e
  · have f : takeY c (some (some i)) = var (some i) := rfl
    have l : takeX d (some (some i)) = var (some i) := rfl
    obtain ⟨u₁,w₃,h₁,p₁,q₁,m₃,n₃⟩ := pairHit g f l p' q'
    obtain ⟨u₂,w₂,h₂,p₂,q₂,m₂,n₂⟩ := pairHit h₁ f l p₁ q₁
    obtain ⟨_,w₁,_,_,_,m₁,n₁⟩ := pairHit h₂ f l p₂ q₂
    have b1 := inheritSlot (d := d) m₂ n₂ rfl (.inr rfl) no
    have b2 : Red c (ren some (lam t)) := by
      cases s
      · exact inheritSlot (d := d) m₁ n₁ bn (.inl ⟨_,rfl⟩) no
      · exact inheritSlot (d := d) m₃ n₃ bn (.inl ⟨_,rfl⟩) no
    have eq := fixedNF bn (b1.sound.symm.trans b2.sound)
    cases Rigid.eq (m := r₀) (normalRigid rfl) eq


theorem late {a : A} {b : T A} {s : Bool}
    (n : normal b = true) (k : ∃ t, b = lam t)
    {d : T A} (z : Red d b) {l r : T (Option A)}
    (p : Path l r) (g : Below r (mark a b s))
    (q : Red (sub (plug d) l) (side a b (!s))) : False := by
  induction p with
  | refl =>
    have u := rowSub (rowBack (matRow _ _ _ _) g) (f := plug d) (j := a) rfl
    have e := rowCarry u q
    cases e with | next h => cases h
  | step t r ih =>
    rcases Shorten.expose (hs t (plug d)) q with h|h
    · obtain ⟨_,_,e,f,_⟩ := leftShape h
      cases t with
      | root =>
        cases e
        exact marker _ _ d n k z (r.red.trans g.red) f
      | left j =>
        have u := hs j (plug d)
        rw [sub] at e
        have eq := (T.app.inj e).1
        rw [eq] at u
        cases u
    · exact ih g h

theorem early {a : A} {b : T A} {s : Bool}
    (n : normal b = true) (k : ∃ t, b = lam t)
    (j : Below x (side a b s)) (p : Path x y) (l : Below y (side a b (!s))) :
    False := by
  obtain ⟨u,d,rfl,h,t⟩ := leftShape j
  cases p with
  | refl =>
    obtain ⟨_,_,e,f,_⟩ := leftShape l
    cases e
    have w := fixedNF (markNF a n (!s)) (h.sound.symm.trans f.sound)
    have ee := Rigid.eq (normalRigid (markNF a n s)) w
    obtain ⟨r,rfl⟩ := k
    cases s <;> cases ee
  | step i p =>
    cases i with
    | root =>
      obtain ⟨_,r,g⟩ := factor h
      exact late n k t r g (p.red.trans l.red)
    | left u => cases u

theorem cross {a : A} {b : T A}
    (n : normal b = true) (k : ∃ t, b = lam t)
    (l : Red x (side a b true)) (r : Red x (side a b false)) : False := by
  obtain ⟨_,p,h⟩ := factor l
  obtain ⟨_,q,e⟩ := factor r
  rcases ordered p q with d | d
  · exact early n k h d e
  · exact early n k e d h


end Currency

namespace PaidMarker
open FrontierResearch FrontierResearch.T
set_option autoImplicit false

structure Mark where
  op : Closed
  arg : Closed

variable {A B : Type} {k : Mark} {m n p q : T A} {i j : Nat}

def Safe (k : Mark) (m n : T A) : Prop :=
  ∀ s : A → Closed, Beta (sub s m) k.op → Beta (sub s n) k.arg → False

theorem Safe.renaming (e : Safe k m n) (r : A → B) :
    Safe k (ren r m) (ren r n) := by
  intro s l a
  rw [subRen] at l a
  exact e _ l a

theorem Safe.inst (e : Safe k m n) (r : A → T B) :
    Safe k (sub r m) (sub r n) := by
  intro s l a
  rw [subSub] at l a
  exact e _ l a

theorem Safe.advance (e : Safe k m n) (u : Par m p) (v : Par n q) :
    Safe k p q := by
  intro s l a
  exact e s ((u.subst (fun x => Par.refl (s x))).sound.trans l)
    ((v.subst (fun x => Par.refl (s x))).sound.trans a)

inductive Free (k : Mark) : {A : Type} → T A → T A → Prop where
  | var {A : Type} (x : A) : Free k (var x) (var x)
  | lam {A : Type} {m p : T (Option A)} : Free k m p → Free k (lam m) (lam p)
  | app {A : Type} {m p n q : T A} : Free k m p → Free k n q → Free k (app m n) (app p q)
  | root {A : Type} {m p : T (Option A)} {n q : T A} :
      Safe k (lam m) n → Free k m p → Free k n q →
      Free k (app (lam m) n) (sub (plug q) p)

theorem Free.plain (h : Free k m n) : Par m n := by
  induction h with
  | var => exact .var _
  | app _ _ l r => exact .app l r
  | lam _ b => exact .lam b
  | root _ _ _ l r => exact .root l r

theorem Free.rename (h : Free k m n) (r : A → B) : Free k (ren r m) (ren r n) := by
  induction h generalizing B with
  | var => exact .var _
  | app _ _ l t => exact .app (l _) (t _)
  | lam _ b => exact .lam (b _)
  | root e _ _ l t =>
    rw [contractRen]
    exact .root (e.renaming r) (l _) (t _)

theorem upFree {s t : A → T B} (h : ∀ x, Free k (s x) (t x)) :
    ∀ x, Free k (up s x) (up t x)
  | none => .var _
  | some x => (h x).rename some

theorem Free.subst (h : Free k m n) {s t : A → T B} (hs : ∀ x, Free k (s x) (t x)) :
    Free k (sub s m) (sub t n) := by
  induction h generalizing B with
  | var => exact hs _
  | app _ _ l r => exact .app (l hs) (r hs)
  | lam _ b => exact .lam (b (upFree hs))
  | root e _ _ l r =>
    rw [contractSub]
    exact .root (e.inst _) (l (upFree hs)) (r hs)

theorem Free.contract {a b : T (Option A)} (h : Free k a b) (l : Free k m n) :
    Free k (sub (plug m) a) (sub (plug n) b) := by
  apply h.subst
  intro x
  cases x with
  | none => exact l
  | some => exact .var _

theorem Free.join (h : Free k m n) (a : Par m p) : ∃ q, Par n q ∧ Free k p q := by
  induction h with
  | var => cases a; exact ⟨_, .var _, .var _⟩
  | lam _ ih =>
    cases a with
    | lam b =>
      obtain ⟨_, l, r⟩ := ih b
      exact ⟨_, .lam l, .lam r⟩
  | app hleft _ il ir =>
    cases a with
    | app a b =>
      obtain ⟨_, l, l'⟩ := il a
      obtain ⟨_, r, r'⟩ := ir b
      exact ⟨_, .app l r, .app l' r'⟩
    | root a b =>
      cases hleft
      obtain ⟨_, l, l'⟩ := il (.lam a)
      obtain ⟨_, r, r'⟩ := ir b
      cases l' with
      | lam u =>
        cases l with
        | lam v => exact ⟨_, .root v r, u.contract r'⟩
  | root e _ _ il ir =>
    cases a with
    | app a b =>
      cases a with
      | lam u =>
        obtain ⟨_, l, l'⟩ := il u
        obtain ⟨_, r, r'⟩ := ir b
        exact ⟨_, l.contract r, .root (e.advance (.lam u) b) l' r'⟩
    | root a b =>
      obtain ⟨_, l, l'⟩ := il a
      obtain ⟨_, r, r'⟩ := ir b
      exact ⟨_, l.contract r, l'.contract r'⟩

theorem Free.strip (h : Free k m n) (a : Red m p) : ∃ q, Red n q ∧ Free k p q := by
  induction a generalizing n with
  | refl => exact ⟨_,.refl,h⟩
  | step a _ ih =>
    obtain ⟨_, b, c⟩ := h.join a
    obtain ⟨_, u, v⟩ := ih c
    exact ⟨_,.step b u,v⟩

inductive Path (k : Mark) : Nat → T A → T A → Prop where
  | done {m : T A} : Path k 0 m m
  | zero {i : Nat} {m n p : T A} : Free k m n → Path k i n p → Path k i m p
  | pay {i : Nat} {m n p : T A} : Par m n → Path k i n p → Path k (i+1) m p

theorem Path.red (h : Path k i m n) : Red m n := by
  induction h with
  | done => exact .refl
  | zero a _ b => exact .step a.plain b
  | pay a _ b => exact .step a b

theorem Path.add (h : Path k i m n) (w : Path k j n p) : Path k (i+j) m p := by
  induction h with
  | done => simpa using w
  | zero a _ ih => exact .zero a (ih w)
  | pay a _ ih => rw [Nat.succ_add]; exact .pay a (ih w)

theorem Path.rectangle (h : Path k i m n) (w : Red m p) :
    ∃ q, Path k i p q ∧ Red n q := by
  induction h generalizing p with
  | done => exact ⟨_,.done,w⟩
  | zero a _ ih =>
    obtain ⟨_, u, v⟩ := a.strip w
    obtain ⟨_, s, t⟩ := ih u
    exact ⟨_,.zero v s,t⟩
  | pay a _ ih =>
    obtain ⟨_, u, v⟩ := w.strip a
    obtain ⟨_, s, t⟩ := ih v
    exact ⟨_,.pay u s,t⟩

def Meet (k : Mark) (i : Nat) (m n : T A) := ∃ q, Path k i m q ∧ Red n q

theorem Meet.sound (h : Meet k i m n) : Beta m n := by
  obtain ⟨_,a,b⟩ := h
  exact a.red.sound.trans b.sound.symm

theorem complete (h : Beta m n) : ∃ i, Meet k i m n := by
  obtain ⟨t,a,b⟩ := churchRosser.mp h
  suffices ∃ i, Path k i m t by
    obtain ⟨_, s⟩ := this
    exact ⟨_,t,s,b⟩
  clear b h
  induction a with
  | refl => exact ⟨_,.done⟩
  | step r _ ih =>
    obtain ⟨_,p⟩ := ih
    exact ⟨_,.pay r p⟩

theorem Meet.left (h : Meet k i m n) (e : Red m p) : Meet k i p n := by
  obtain ⟨_,a,b⟩ := h
  obtain ⟨_,s,t⟩ := a.rectangle e
  exact ⟨_,s,b.trans t⟩

theorem Meet.triangle (h : Meet k i m n) (w : Meet k j n p) :
    Meet k (i+j) m p := by
  obtain ⟨_,a,b⟩ := h
  obtain ⟨_,u,v⟩ := w
  obtain ⟨_,s,t⟩ := u.rectangle b
  exact ⟨_,a.add s,v.trans t⟩

theorem Meet.right (h : Meet k i m n) (w : Path k 0 n p) :
    Meet k i m p := by
  simpa only [Nat.add_zero] using h.triangle (show Meet k 0 n p from ⟨_,w,.refl⟩)

theorem priced (e : Red m n) : ∃ i, Path k i m n := by
  induction e with
  | refl => exact ⟨_,.done⟩
  | step r _ ih =>
    obtain ⟨_,w⟩ := ih
    exact ⟨_,.pay r w⟩

theorem Free.self (k : Mark) (m : T A) : Free k m m := by
  induction m with
  | var => exact .var _
  | app _ _ l r => exact .app l r
  | lam _ b => exact .lam b

theorem Path.inst (h : Path k i m n) (s : A → T B) :
    Path k i (sub s m) (sub s n) := by
  induction h with
  | done => exact .done
  | zero a _ w => exact .zero (a.subst (fun x => Free.self k (s x))) w
  | pay a _ w => exact .pay (a.subst (fun x => Par.refl (s x))) w

theorem unscope (h : Meet k i (ren some m) (ren some n)) : Meet k i m n := by
  obtain ⟨_,a,b⟩ := h
  have x := a.inst (plug n)
  obtain ⟨_,j⟩ := priced (k:=k) b
  have y := j.inst (plug n)
  rw [cancel] at x y
  exact ⟨_,x,y.red⟩

abbrev O := T (Option Empty)
def z : O := var none
def out (x : O) := app z x

local infixl:70 " ⬝ " => T.app
def pk (m n : T A) := lam (var none ⬝ ren some m ⬝ ren some n)
theorem binder {t : T (Option A)} (g : Path k i (lam t) q) :
    ∃ a, q = lam a ∧ Path k i t a := by
  generalize e : lam t = z at g
  induction g generalizing t with
  | done => exact ⟨_,e.symm,.done⟩
  | zero a _ ih =>
    cases e
    cases a with
    | lam j =>
      obtain ⟨_,l,b⟩ := ih rfl
      exact ⟨_,l,.zero j b⟩
  | pay a _ ih =>
    cases e
    cases a with
    | lam j =>
      obtain ⟨_,l,b⟩ := ih rfl
      exact ⟨_,l,.pay j b⟩

theorem two {x u z : O} (h : Path k i (out x ⬝ u) z) :
    ∃ y w, z = out y ⬝ w ∧ Path k i x y ∧ Path k i u w := by
  generalize e : out x ⬝ u = t at h
  induction h generalizing x u with
  | done => exact ⟨_,_,e.symm,.done,.done⟩
  | zero a _ ih =>
    subst_vars
    cases a with
    | app f g =>
      cases f with
      | app d j =>
        cases d
        obtain ⟨_,_,w,q,r⟩ := ih rfl
        exact ⟨_,_,w,.zero j q,.zero g r⟩
  | pay a _ ih =>
    subst_vars
    cases a with
    | app f g =>
      cases f with
      | app d j =>
        cases d
        obtain ⟨_,_,w,q,r⟩ := ih rfl
        exact ⟨_,_,w,.pay j q,.pay g r⟩

variable {b c d x y t u : Closed}


end PaidMarker

namespace PairedKey
open FrontierResearch FrontierResearch.T FrontierResearch.Factor FrontierResearch.Recurrence
open FrontierResearch.BohmSeed (normalRen)
open PaidMarker
set_option autoImplicit false
local infixl:70 " ◇ " => T.app
variable {A : Type} {k : Mark} {i j : Nat} {b : T (Option A)} {m n x y : T A}

theorem parId (nf : normal x = true) (h : Par x y) : y = x :=
  Rigid.eq (normalRigid nf) (.step h .refl)

theorem wait (nf : normal b = true) (nm : normal m = true)
    (d : ¬Safe k (lam b) m) (p : Path k i (lam b ◇ m) x) :
    x = lam b ◇ m ∨ ∃ l, i = l+1 ∧ Path k l (sub (plug m) b) x := by
  generalize he : lam b ◇ m = w at p
  induction p with
  | done => exact .inl rfl
  | zero a _ ih =>
    cases he
    cases a with
    | root h => exact (d h).elim
    | app f g =>
      cases parId (show normal (lam b) = true from nf) f.plain
      cases parId nm g.plain
      exact ih rfl
  | pay a t ih =>
    cases he
    cases a with
    | root f g =>
      cases parId nf f
      cases parId nm g
      exact .inr ⟨_,rfl,t⟩
    | app f g =>
      cases parId (show normal (lam b) = true from nf) f
      cases parId nm g
      rcases ih rfl with e | ⟨l,rfl,h⟩
      · exact .inl e
      · exact .inr ⟨l+1,rfl,.pay (Par.refl _) h⟩

theorem drop (nf : normal b = true) (nm : normal m = true)
    (d : ¬Safe k (lam b) m) (h : Meet k (i+1) (lam b ◇ m) x) :
    Meet k i (sub (plug m) b) x := by
  obtain ⟨t,l,r⟩ := h
  rcases wait nf nm d l with e | ⟨j,e,h⟩
  · subst t
    have q : ∀ a : Nat, Path k a (sub (plug m) b) (sub (plug m) b) := by
      intro a
      induction a with
      | zero => exact .done
      | succ _ w => exact .pay (Par.refl _) w
    exact ⟨_,q i,r.trans (.step (.root (Par.refl _) (Par.refl _)) .refl)⟩
  · cases e
    exact ⟨_,h,r⟩

open FrontierResearch.WeakHead in
theorem endForm {x t u : O} (h : Red x (out t ◇ u)) :
    ∃ a b, WeakHead.Path x (out a ◇ b) ∧ Red b u := by
  obtain ⟨_,p,s⟩ := factor h
  cases s with
  | app f g =>
    cases f with
    | app a _ => cases a; exact ⟨_,_,p,g⟩

theorem same {a b c d : O} (h : WeakHead.Path (out a ◇ b) (out c ◇ d)) :
    b = d := by
  cases h with
  | refl => rfl
  | step s =>
    cases s with
    | left u => cases u with | left w => cases w

theorem extract {a b c d t : O} (h : Meet k i (out a ◇ b) t)
    (p : Meet k j (out c ◇ d) t) :
    ∃ u, Meet k i b u ∧ Meet k j d u := by
  obtain ⟨_,l,r⟩ := h
  obtain ⟨_,s,f⟩ := p
  obtain ⟨_,_,rfl,_,g⟩ := two l
  obtain ⟨_,_,rfl,_,w⟩ := two s
  obtain ⟨_,v,q,t₁⟩ := endForm r
  obtain ⟨_,u,y,t₂⟩ := endForm f
  have e : v = u := (Currency.ordered q y).elim same (fun a => (same a).symm)
  subst u
  exact ⟨v,⟨_,g,t₁⟩,⟨_,w,t₂⟩⟩


variable {C : Type} {v : T C} {B E : Closed}

def sealed (a : Closed) : T A := ren Empty.elim a
theorem stable (a : Closed) (s : A → T C) :
    sub s (sealed a) = sealed a := by
  have eq : (fun x : Empty => s (Empty.elim x)) =
      (fun x : Empty => var (Empty.elim x : C)) := by funext x; cases x
  rw [sealed,subRen,eq,sealed,← subRen a Empty.elim T.var,subId]

theorem own (a : Closed) (s : A → Closed) :
    sub s (sealed a) = a := by
  rw [sealed,subRen]
  have e : (fun x : Empty => s (Empty.elim x)) = T.var := by funext a; cases a
  rw [e,subId]

theorem closedGuard (a : Closed) (r : A → C) :
    ren r (sealed a) = sealed a := by
  rw [sealed,renRen,sealed]
  congr 1
  funext x; cases x

abbrev bill (B : Closed) : Mark := ⟨B,B⟩
abbrev Arm := T (Option (Option Empty))
abbrev outer (t : O) : Arm := ren some t
abbrev v₀ : Arm := var (some none)
abbrev r₁ : Arm := var none
abbrev shift (B E : Closed) (L : O) : Arm :=
  v₀ ◇ r₁ ◇ ((r₁ ◇ sealed E) ◇ outer L ◇ sealed B)

def half (B E : Closed) (s : Bool) : Nat → O
  | 0 => lam (Currency.mark none (sealed B) s)
  | j+1 => lam (shift B E (half B E s j))
def pending (B E : Closed) (s : Bool) (j : Nat) := half B E s j ◇ sealed B

theorem nf (b : normal B = true) (e : normal E = true) (s : Bool) (j : Nat) :
    normal (half B E s j) = true := by
  induction j with
  | zero =>
    exact Currency.markNF none (by rw [sealed,normalRen,b]) s
  | succ j ih =>
    simp only [half,normal,shift,v₀,r₁,absHead,outer,normalRen,sealed,ih,b,e]; rfl

theorem direct {B : Closed} (m : Arm) (f : Closed)
    (p : Red (sub (fun _ => f) (lam m)) B) :
    ¬ Safe (bill B) (lam m) (sealed B) := by
  intro h
  exact h (fun _ => f) p.sound (by rw [own]; exact .refl)


theorem beta1 (t : T (Option A)) (u : T A) :
    Red (lam t ◇ u) (sub (plug u) t) := .step (.root (Par.refl _) (Par.refl _)) .refl

theorem etaAbs (h : ∃ t, B = lam t) :
    Red (lam (sealed B ◇ var none)) B := by
  obtain ⟨t,rfl⟩ := h
  apply Red.lam
  rw [sealed,ren]
  have e := beta1 (ren (Option.map (Empty.elim : Empty → Option Empty)) t) (var none)
  rw [subRen] at e
  have eq : (fun x => plug (var (none : Option Empty))
      (Option.map (Empty.elim : Empty → Option Empty) x)) = T.var := by
    funext x; cases x with
    | none => rfl
    | some i => cases i
  rw [eq,subId] at e
  exact e

def choose2 (B : Closed) : Closed := lam (lam (sealed B ◇ var (some none)))
def choose3 (B : Closed) : Closed := lam (lam (lam (sealed B ◇ var (some none))))

theorem second (x y : T A) :
    Red (sealed (choose2 B) ◇ x ◇ y) (sealed B ◇ x) := by
  unfold choose2
  rw [sealed,ren,ren,ren,closedGuard]
  apply Red.trans ((beta1 _ _).app .refl)
  simp only [sub,stable,ren,Option.map,up,plug]
  apply Red.trans (beta1 _ _)
  rw [sub,stable,cancel]
  exact .refl

theorem third (x y t : T A) :
    Red (sealed (choose3 B) ◇ x ◇ y ◇ t) (sealed B ◇ y) := by
  unfold choose3
  rw [sealed,ren,ren,ren,ren,closedGuard]
  apply Red.trans (((beta1 _ _).app .refl).app .refl)
  simp only [sub,stable,ren,Option.map,up]
  apply Red.trans ((beta1 _ _).app .refl)
  simp only [sub,stable,up,plug]
  apply Red.trans (beta1 _ _)
  rw [sub,stable,cancel]
  exact .refl

theorem noFree (h : ∃ t, B = lam t) (E : Closed) (s : Bool) (j : Nat) :
    ¬ Safe (bill B) (half B E s j) (sealed B) := by
  have eq (z : Closed) : ren some z = (sealed z : O) := by
    have e : (some : Empty → Option Empty) = Empty.elim := by funext a; cases a
    rw [e]; rfl
  cases j with
  | zero =>
    rw [half]
    apply direct _ (choose3 B)
    apply Red.trans _ (etaAbs h)
    apply Red.lam
    cases s <;> simp only [Currency.r₀,sub,up,eq] <;> apply third
  | succ j =>
    rw [half]
    apply direct _ (choose2 B)
    apply Red.trans _ (etaAbs h)
    apply Red.lam
    simp only [sub,up,eq]
    apply second

structure Setup (B E : Closed) : Prop where
  normalB : normal B = true
  normalE : normal E = true
  callable : ∃ t, B = lam t
  run : Red (B ◇ E) (lam (var none))

theorem openShift (s : Setup B E) (a : Bool) (n : Nat) :
    Red (sub (plug (sealed B)) (shift B E (half B E a n)))
        (out (sealed B) ◇ pending B E a n) := by
  have u : Red ((sealed B : O) ◇ sealed E) (lam (var none)) :=
    s.run.map (f := ren Empty.elim) (fun d => d.rename _)
  simp only [outer,sub,plug,stable,cancel]
  apply Red.app .refl
  apply Red.app _ .refl
  apply Red.trans (u.app .refl)
  exact beta1 _ _

theorem nextArm (s : Setup B E) {d : O} {a : Bool}
    (h : Meet (bill B) (i+1) (pending B E a (j+1)) d) :
    Meet (bill B) i (out (sealed B) ◇ pending B E a j) d := by
  have u := noFree s.callable E a (j+1)
  have f := nf s.normalB s.normalE a (j+1)
  have r : normal (sealed B : O) = true := by rw [sealed,normalRen,s.normalB]
  rw [half] at u f
  rw [pending,half] at h
  exact (drop (b:=shift B E (half B E a j)) f r u h).left (openShift s a j)

theorem baseArm (s : Setup B E) {d : O} {a : Bool}
    (h : Meet (bill B) 0 (pending B E a 0) d) :
    Red d (Currency.side none (sealed B) a) := by
  obtain ⟨_,p,q⟩ := h
  have r : normal (sealed B : O) = true := by rw [sealed,normalRen,s.normalB]
  have u := noFree s.callable E a 0
  rw [half] at u
  rw [pending,half] at p
  rcases wait (Currency.markNF none r a) r u p with e | ⟨_,e,_⟩
  · rw [e] at q; exact q
  · cases e

theorem twin (s : Setup B E) (n : Nat) {d : O}
    (l : Meet (bill B) n (pending B E true n) d)
    (r : Meet (bill B) n (pending B E false n) d) : False := by
  induction n generalizing d with
  | zero =>
    have e : normal (sealed B : O) = true := by rw [sealed,normalRen,s.normalB]
    have w : ∃ b, (sealed B : O) = lam b := by
      obtain ⟨_,g⟩ := s.callable
      rw [g,sealed,ren]; exact ⟨_,rfl⟩
    exact Currency.cross e w (baseArm s l) (baseArm s r)
  | succ n ih =>
    obtain ⟨_,l',r'⟩ := extract (nextArm s l) (nextArm s r)
    exact ih l' r'

theorem closedTwin (s : Setup B E) (n : Nat) {d : Closed}
    (l : Meet (bill B) n (lam (pending B E true n)) d)
    (r : Meet (bill B) n (lam (pending B E false n)) d) : False := by
  obtain ⟨_,p,q⟩ := l
  obtain ⟨_,p',q'⟩ := r
  obtain ⟨_,rfl,h⟩ := binder p
  obtain ⟨_,rfl,h'⟩ := binder p'
  obtain ⟨_,f,g⟩ := WeakHead.factor q
  obtain ⟨_,f',g'⟩ := WeakHead.factor q'
  cases g with
  | lam a =>
    cases g' with
    | lam b =>
      rcases Currency.ordered f f' with e|e
      · cases e with
        | refl => exact twin s n ⟨_,h,a⟩ ⟨_,h',b⟩
        | step j => cases j
      · cases e with
        | refl => exact twin s n ⟨_,h,a⟩ ⟨_,h',b⟩
        | step j => cases j


def shared (B : Closed) : Nat → O
  | 0 => out (sealed B) ◇ sealed B ◇ sealed B
  | j+1 => out (sealed B) ◇ shared B j

theorem equalEnd (s : Setup B E) (a : Bool) (n : Nat) :
    Red (pending B E a n) (shared B n) := by
  induction n with
  | zero =>
    rw [pending,half,shared]
    apply Red.trans (beta1 _ _)
    cases a <;> simp [Currency.r₀,sub,plug,cancel] <;> exact .refl
  | succ n ih =>
    rw [pending,half,shared]
    exact (beta1 _ _).trans ((openShift s a n).trans (.app .refl ih))

theorem sharedNF (s : Setup B E) (j : Nat) :
    normal (lam (shared B j)) = true := by
  rw [normal]
  induction j with
  | zero =>
    simp only [shared,out,z,normal,absHead,sealed,normalRen,s.normalB]; rfl
  | succ j ih =>
    simp only [shared,out,z,normal,absHead,sealed,normalRen,s.normalB,ih]; rfl

theorem joint (s : Setup B E) (n : Nat) :
    Beta (lam (pending B E true n)) (lam (pending B E false n)) :=
  (equalEnd s true n).lam.sound.trans (equalEnd s false n).lam.sound.symm

#print axioms closedTwin
#print axioms sharedNF
#print axioms joint
end PairedKey

#eval Lean.versionString
open FrontierResearch FrontierResearch.T PaidMarker
#print PaidMarker.Safe
#print PaidMarker.Path
#print PaidMarker.Meet
#print PairedKey.Setup
#check @WeakHead.factor
#check @Currency.expose
#check @Currency.inheritSlot
#check @Currency.marker
#check @Currency.cross
#check @PairedKey.drop
#check @PairedKey.extract
#check @PairedKey.closedTwin
#check @PairedKey.equalEnd
#check @PairedKey.sharedNF
#check @PairedKey.joint
#print axioms Currency.cross
namespace PairedKey
theorem auditOpen {A : Type} {B E : Closed} (s : Setup B E) (n : Nat) {q : T A}
    (l : Meet (bill B) n (sealed (lam (pending B E true n))) q)
    (r : Meet (bill B) n (sealed (lam (pending B E false n))) q) : False := by
  let f : A → Closed := fun _ => B
  have narrow {x : Closed} (a : Meet (bill B) n (sealed x) q) :
      Meet (bill B) n x (sub f q) := by
    obtain ⟨_,u,v⟩ := a
    have d := u.inst f
    rw [own] at d
    exact ⟨_,d,Currency.sr v f⟩
  exact closedTwin s n (narrow l) (narrow r)
#check @auditOpen
#print axioms auditOpen
end PairedKey

```
