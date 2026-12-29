# Changing multiple zeros · Lean input

28 December 2026 · [Reproduction](inert-replay.md)

After [Normal](Normal.md), independently of the [two-input version](Single.md). The predicates on the two sides of the edit relation may differ.

SHA-256 `2397fb9357cb5e17ca455e5503d3ea4effe653efc1f46841cb17ba9f18dd051a`

```lean
namespace FrontierResearch.CrossSeed.Batch
open T Factor Bohm BohmSeed Recurrence Generator
open OpenLabels.Wait (Zero)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {A B : Type} {p q l r : T A} {D E : Closed → Prop} {X Y : Closed}

structure Safe (D : Closed → Prop) : Prop where
  inert : ∀ {u}, D u → OpenLabels.Wait.Zero u
  step : ∀ {u v}, D u → Par u v → D v

def Allowed (x u : Closed) := Zero u ∧ ¬ Beta x u

theorem anyZero : Safe OpenLabels.Wait.Zero :=
  ⟨fun h => h,fun d e _ h => d _ (.step e h)⟩

theorem safe (x : Closed) : Safe (Allowed x) :=
  ⟨fun h => h.1,fun d e =>
    ⟨anyZero.step d.1 e,fun h => d.2 (h.trans (Red.step e .refl).sound.symm)⟩⟩

inductive Spot (D : Closed → Prop) : {A : Type} → T A → Prop where
  | start {A : Type} {u : Closed} : D u → Spot D (closedIn u : T A)

theorem Spot.begin (h : D X) : Spot D X := by
  have a : Spot D (closedIn X : Closed) := .start h
  rwa [closedSelf] at a

theorem Spot.out (p : Spot D X) : D X := by
  cases p with
  | start h => rw [closedSelf]; exact h

theorem Spot.dark (d : Safe D) (s : Spot D p) : absHead p = false := by
  cases s with
  | @start u h =>
    cases u with
    | var => rfl
    | lam => exact (d.inert h _ .refl).elim
    | app => rfl

theorem Spot.moves (d : Safe D) (s : Spot D p) (e : Par p q) : Spot D q := by
  cases s with
  | @start u h =>
    obtain ⟨_,f,rfl⟩ := unrenameStep u e
    exact .start (d.step h f)

theorem Spot.rename (s : Spot D p) (f : A → B) : Spot D (ren f p) := by
  cases s with
  | start h =>
    rw [closedIn,renRen]
    have w : (fun x : Empty => f (Empty.elim x)) = Empty.elim := by
      funext x; nomatch x
    rw [w]
    exact .start h

theorem Spot.subst (s : Spot D p) (f : A → T B) : Spot D (sub f p) := by
  cases s with
  | start h => rw [closedSub]; exact .start h

inductive Pairing (D E : Closed → Prop) : {A : Type} → T A → T A → Prop where
  | cut {A : Type} {p q : T A} : Spot D p → Spot E q → Pairing D E p q
  | var {A : Type} (x : A) : Pairing D E (var x) (var x)
  | app {A : Type} {m n x y : T A} : Pairing D E m x → Pairing D E n y → Pairing D E (app m n) (app x y)
  | lam {A : Type} {m n : T (Option A)} : Pairing D E m n → Pairing D E (lam m) (lam n)

theorem Pairing.refl (p : T A) : Pairing D E p p := by
  induction p with
  | var => exact .var _
  | app _ _ a b => exact .app a b
  | lam _ a => exact .lam a

theorem Pairing.rename (s : Pairing D E p q) (f : A → B) : Pairing D E (ren f p) (ren f q) := by
  induction s generalizing B with
  | cut h k => exact .cut (h.rename f) (k.rename f)
  | var => exact .var _
  | app _ _ a b => exact .app (a f) (b f)
  | lam _ a => exact .lam (a _)

theorem Pairing.subst (s : Pairing D E p q) {f g : A → T B} (h : ∀ i, Pairing D E (f i) (g i)) :
    Pairing D E (sub f p) (sub g q) := by
  induction s generalizing B with
  | cut u v => exact .cut (u.subst f) (v.subst g)
  | var => exact h _
  | app _ _ a b => exact .app (a h) (b h)
  | lam _ a =>
    apply Pairing.lam
    apply a
    rintro (_|i)
    · exact .var _
    · exact (h i).rename some

theorem Pairing.push (d : Safe D) (e : Pairing D E p q) (s : Par p r) :
    ∃ t, Par q t ∧ Pairing D E r t := by
  induction s with
  | var =>
    cases e with
    | cut h w => exact ⟨_,.refl _,.cut h w⟩
    | var => exact ⟨_,.refl _,.var _⟩
  | lam v ih =>
    cases e with
    | cut h _ => cases Spot.dark d h
    | lam a =>
      obtain ⟨_,k,f⟩ := ih a
      exact ⟨_,.lam k,.lam f⟩
  | app g h l r =>
    cases e with
    | cut a b => exact ⟨_,.refl _,.cut (a.moves d (.app g h)) b⟩
    | app a b =>
      obtain ⟨_,k,f⟩ := l a
      obtain ⟨_,i,j⟩ := r b
      exact ⟨_,.app k i,.app f j⟩
  | root g h l r =>
    cases e with
    | cut a b => exact ⟨_,.refl _,.cut (a.moves d (.root g h)) b⟩
    | app a b =>
      cases a with
      | cut k _ => cases Spot.dark d k
      | lam a =>
        obtain ⟨_,k,f⟩ := l a
        obtain ⟨_,i,j⟩ := r b
        refine ⟨_,.root k i,f.subst ?_⟩
        rintro (_|_)
        · exact j
        exact .var _

theorem Pairing.pushRed (d : Safe D) (e : Pairing D E p q) (s : Red p r) :
    ∃ t, Red q t ∧ Pairing D E r t := by
  induction s generalizing q with
  | refl => exact ⟨_,.refl,e⟩
  | step a _ ih =>
    obtain ⟨_,h,b⟩ := e.push d a
    obtain ⟨_,m,n⟩ := ih b
    exact ⟨_,.step h m,n⟩

theorem Pairing.flip (a : Pairing D E p q) : Pairing E D q p := by
  induction a with
  | cut a b => exact .cut b a
  | var x => exact .var x
  | app _ _ a b => exact .app a b
  | lam _ a => exact .lam a

theorem Pairing.preserve (d : Safe E) (p : Pairing D E X Y) (a : Zero X) : Zero Y := by
  intro b r
  obtain ⟨t,h,e⟩ := p.flip.pushRed d r
  cases e with
  | cut g _ => cases Spot.dark d g
  | lam => exact a _ h

theorem closedNormal (m : T A) (no : A → False) (n : normal m = true) : absHead m = true := by
  induction m with
  | var x => exact (no x).elim
  | lam => rfl
  | app f x ih =>
    obtain ⟨w,_⟩ := Bool.and_eq_true_iff.mp n
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp w
    rw [ih no b] at a
    contradiction

theorem Pairing.clean (d : Safe D) (s : Pairing D E p q) (n : normal p = true) : p = q := by
  induction s with
  | cut a _ =>
    cases a with
    | @start u h =>
      rw [closedIn,normalRen] at n
      have g := closedNormal u Empty.elim n
      cases u with
      | lam => exact (d.inert h _ .refl).elim
      | _ => contradiction
  | var => rfl
  | app _ _ a b =>
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp n
    rw [a (Bool.and_eq_true_iff.mp l).2,b r]
  | lam _ a => exact congrArg T.lam (a n)

#print axioms Pairing.preserve
#print axioms Pairing.clean
end FrontierResearch.CrossSeed.Batch

namespace FrontierResearch.CrossSeed.Batch
open T Factor Bohm BohmSeed Injective
open OpenLabels.Wait (Zero)
open ZeroReturn.Sequence (cancelBoth)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {k x r s t u v w y : Closed} {i n : Nat}

inductive Chain (x : Closed) : Nat → Closed → Prop where
  | start : Chain x 0 x
  | next {h z : Closed} {m : Nat} :
      OpenLabels.Wait.Zero h → Chain x m z → Chain x (m+1) (h ·ₗ z)

theorem terminal (a : Zero k) (p : Red (value k i) r) :
    ∃ n, ∀ w, Pairing (Allowed (value k i)) OpenLabels.Wait.Zero r w → Chain (value k i) n w := by
  generalize he : sizeOf r = m
  induction m using Nat.strongRecOn generalizing r with
  | ind m ih =>
    have root (e : Spot (Allowed (value k i)) r) := e.out.2 p.sound
    rcases shape a p with rfl | ⟨h,t,rfl,c,_,f⟩
    · refine ⟨0, ?_⟩
      intro w edit
      cases edit with
      | cut e _ => exact (root e).elim
      | app u d =>
        have left := u.clean (safe _) (normArm k i)
        have right := d.clean (safe _) (normArm k i)
        subst_vars
        exact .start
    · obtain ⟨n,b⟩ := ih (sizeOf t) (by simp at he; omega) f rfl
      refine ⟨n+1, ?_⟩
      intro w edit
      cases edit with
      | cut e _ => exact (root e).elim
      | app u d => exact .next (u.preserve anyZero c) (b _ d)

theorem uniform (a : Zero k) (p : Beta s (value k i)) :
    ∃ n, ∀ w, Pairing (Allowed (value k i)) OpenLabels.Wait.Zero s w →
      ∃ y, Red w y ∧ Chain (value k i) n y := by
  obtain ⟨r,l,t⟩ := churchRosser.mp p
  obtain ⟨n,g⟩ := terminal a t
  refine ⟨n, fun _ e => ?_⟩
  obtain ⟨y,d,h⟩ := e.pushRed (safe _) l
  exact ⟨y,d,g y h⟩

theorem force (a : Zero k) (b : Zero v) (start : Fixed k x)
    (chain : Chain x n y) (t : Closed) (d : Beta y (it v (n+1) t)) : Beta k v := by
  induction chain with
  | start => exact (cancelBoth a b (start.trans d)).1
  | next h _ ih => exact ih (cancelBoth h b d).2

theorem cost (a : Zero k) (p : Beta s (value k i)) :
    ∃ n, ∀ w, Pairing (Allowed (value k i)) OpenLabels.Wait.Zero s w →
      ∀ v t : Closed, OpenLabels.Wait.Zero v → Beta w (it v (n+1) t) → Beta k v := by
  obtain ⟨n,g⟩ := uniform a p
  refine ⟨n,fun w e v t b d => ?_⟩
  obtain ⟨_,l,c⟩ := g w e
  exact force a b (solves _ _) c t (l.sound.symm.trans d)

theorem pairMove (x : Closed) {a b c d : Closed}
    (l : Allowed x a) (r : Allowed x b) (p : Zero c) (q : Zero d) (s : Closed) :
    Pairing (Allowed x) OpenLabels.Wait.Zero (s ·ₗ box a b) (s ·ₗ box c d) := by
  have f : Pairing (Allowed x) OpenLabels.Wait.Zero a c := .cut (.begin l) (.begin p)
  have g : Pairing (Allowed x) OpenLabels.Wait.Zero b d := .cut (.begin r) (.begin q)
  exact .app (.refl _) (.lam (.app (.app (.var _) (f.rename some)) (g.rename some)))

theorem pairCost (a : Zero k) {b c : Closed}
    (l : Allowed (value k i) b) (r : Allowed (value k i) c)
    (p : Beta (s ·ₗ box b c) (value k i)) :
    ∃ n, ∀ d e v t : Closed,
      OpenLabels.Wait.Zero d → OpenLabels.Wait.Zero e → OpenLabels.Wait.Zero v →
      Beta (s ·ₗ box d e) (it v (n+1) t) → Beta k v := by
  obtain ⟨n,g⟩ := cost a p
  exact ⟨n,fun _ _ _ _ u h => g _ (pairMove _ l r u h _) _ _⟩

#print axioms terminal
#print axioms uniform
#print axioms cost
#print axioms pairCost
end FrontierResearch.CrossSeed.Batch
```
