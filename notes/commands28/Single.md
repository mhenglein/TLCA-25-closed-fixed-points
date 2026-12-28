# Changing a single zero · Lean input

28 December 2026 · [Reproduction](inert-replay.md)

After [Normal](Normal.md). Includes the possible exception and the choice of an infinite subsequence.

SHA-256 `13d50fb1c4fff4d07f90902a62e7d4eb9454d8f17bdf107b7ad483add4a28af4`

```lean
namespace FrontierResearch.CrossSeed
open T Factor Bohm BohmSeed Recurrence Generator
open OpenLabels.Wait (Zero)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {A B : Type} {p q l r : T A} {D E X Y : Closed}

inductive Spot (D : Closed) : {A : Type} → T A → Prop where
  | start {A : Type} {u : Closed} : Red D u → Spot D (closedIn u : T A)

theorem Spot.begin (D : Closed) : Spot D D := by
  have a : Spot D (closedIn D : Closed) := .start .refl
  rwa [closedSelf] at a

theorem Spot.out (p : Spot D X) : Red D X := by
  cases p with
  | start h => rw [closedSelf]; exact h

theorem Spot.dark (d : Zero D) (s : Spot D p) : absHead p = false := by
  cases s with
  | @start u h =>
    cases u with
    | var => rfl
    | lam => exact (d _ h).elim
    | app => rfl

theorem Spot.moves (s : Spot D p) (e : Par p q) : Spot D q := by
  cases s with
  | @start u h =>
    obtain ⟨_,f,rfl⟩ := unrenameStep u e
    exact .start (h.trans (.step f .refl))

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

inductive Pairing (D E : Closed) : {A : Type} → T A → T A → Prop where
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

theorem Pairing.push (d : Zero D) (e : Pairing D E p q) (s : Par p r) :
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
    | cut a b => exact ⟨_,.refl _,.cut (a.moves (.app g h)) b⟩
    | app a b =>
      obtain ⟨_,k,f⟩ := l a
      obtain ⟨_,i,j⟩ := r b
      exact ⟨_,.app k i,.app f j⟩
  | root g h l r =>
    cases e with
    | cut a b => exact ⟨_,.refl _,.cut (a.moves (.root g h)) b⟩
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

theorem Pairing.pushRed (d : Zero D) (e : Pairing D E p q) (s : Red p r) :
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

theorem Pairing.preserve (d : Zero E) (p : Pairing D E X Y) (a : Zero X) : Zero Y := by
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

theorem Pairing.clean (d : Zero D) (s : Pairing D E p q) (n : normal p = true) : p = q := by
  induction s with
  | cut a _ =>
    cases a with
    | @start u h =>
      rw [closedIn,normalRen] at n
      have g := closedNormal u Empty.elim n
      cases u with
      | lam => exact (d _ h).elim
      | _ => contradiction
  | var => rfl
  | app _ _ a b =>
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp n
    rw [a (Bool.and_eq_true_iff.mp l).2,b r]
  | lam _ a => exact congrArg T.lam (a n)

#print axioms Pairing.preserve
#print axioms Pairing.clean
end FrontierResearch.CrossSeed

namespace FrontierResearch.CrossSeed
open T Factor Bohm BohmSeed
open OpenLabels.Wait (Zero)
open ZeroReturn.Sequence (cancelBoth)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {k v w r s : Closed} {i : Nat}

theorem changed (a : Zero k) (b : Zero v) (ne : ¬ Beta (value k i) k)
    (l : Red (value k i) r) (edit : Pairing k v r w) (g : Fixed v w) : Beta k v := by
  generalize he : sizeOf r = n
  induction n using Nat.strongRecOn generalizing r w with
  | ind n ih =>
    have root (e : Spot k r) := ne (l.sound.trans e.out.sound.symm)
    rcases shape a l with rfl | ⟨h,t,rfl,c,_,f⟩
    · cases edit with
      | cut e _ => exact (root e).elim
      | app u d =>
        have left := u.clean a (normArm k i)
        have right := d.clean a (normArm k i)
        subst_vars
        exact (cancelBoth a b ((solves k i).trans g.symm)).1
    · cases edit with
      | cut e _ => exact (root e).elim
      | app u d =>
        have e := (cancelBoth b (u.preserve b c) g).2
        exact ih (sizeOf t) (by simp at he; omega) f d
          ((Beta.app .refl e.symm).trans (g.trans e)) rfl

theorem twoTests (a : Zero k) (b : Zero v) (ne : ¬ Beta (value k i) k)
    (h : Beta (s ·ₗ k) (value k i)) (p : Fixed v (s ·ₗ v)) : Beta k v := by
  obtain ⟨r,l,t⟩ := churchRosser.mp h
  have edit : Pairing k v (s ·ₗ k) (s ·ₗ v) := .app (.refl s) (.cut (.begin _) (.begin _))
  obtain ⟨w,d,e⟩ := edit.pushRed a l
  exact changed a b ne t e ((Beta.app .refl d.sound.symm).trans (p.trans d.sound))

theorem separatedFamily (a : Zero k) :
    ∃ x : Nat → Closed,
      (∀ i, Fixed k (x i)) ∧ (∀ i j, Beta (x i) (x j) → i = j) ∧
      ∀ i s v, OpenLabels.Wait.Zero v → Beta (s ·ₗ k) (x i) → Fixed v (s ·ₗ v) → Beta k v := by
  classical
  let idx (i : Nat) := if Beta (value k (2*i)) k then 2*i+1 else 2*i
  have notSelf (i : Nat) : ¬ Beta (value k (idx i)) k := by
    intro h
    unfold idx at h
    split at h
    · next q => have := inject a (q.trans h.symm); omega
    · contradiction
  refine ⟨fun i => value k (idx i), fun _ => solves _ _, ?_,
    fun i _ _ b h p => twoTests a b (notSelf i) h p⟩
  intro i j h
  have e := inject a (i := idx i) (j := idx j) h
  unfold idx at e
  split at e <;> split at e <;> omega

#print axioms changed
#print axioms twoTests
#print axioms separatedFamily
end FrontierResearch.CrossSeed
```
