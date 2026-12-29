# Pulling a cover back through arbitrary zeros · Lean input

28 December 2026 · [Reproduction](suppliers-replay.md)

[Argument](suppliers.md). Append this exact fragment to the [base input](../interior28/LitRen2.md). The hash is for this fragment. The manifest hashes the complete input. No claim of a general fixed count.

SHA-256 `8d743e0d1b26853f4601acfb809cd0cd23066118fad6f430047087108bc4400b`

```lean
namespace FrontierResearch.W25
open T Factor WeakHead P28Cover Address
open FastestPoint.Development (dev)
open Size13Audit.Cycles (devFill Flat cofinal)
open Bohm (closedIn closedSub closedSelf)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {A B C : Type} {m n p : T A} {r : T B} {x : A} {y : B} {s : A → T B}

/-- Head steps cannot switch to an argument at an active expression. -/
theorem reflectRun (h : Active m) (t : A → T B) (a : Path (sub t m) r) :
    ∃ n, Active n ∧ r = sub t n := by
  generalize e : sub t m = u at a
  induction a generalizing m with
  | refl => exact ⟨m,h,e.symm⟩
  | step g _ ih =>
    cases e
    obtain ⟨_,q⟩ := moving h
    exact ih (activeRed h (.step q.par .refl)) ((Canonical.headSub q t).det g)

theorem substitute (h : Active m) (t : A → T B) : Active (sub t m) := by
  intro u e
  obtain ⟨_,p,q⟩ := WeakHead.factor e
  obtain ⟨n,d,rfl⟩ := reflectRun h t p
  obtain ⟨a,b,c,rfl,j⟩ := d n .refl
  rw [sub] at q
  cases q with
  | app l _ =>
    obtain ⟨_,z,w⟩ := l.red.confluent (Probes.subRed t j)
    obtain ⟨v,_,rfl⟩ := Address.lamRed w
    exact ⟨_,_,v,rfl,z⟩

inductive Sheet : {A : Type} → A → T A → Prop where
  | hidden {A : Type} {x : A} {m : T A} : Active m → Sheet x m
  | other {A : Type} {x z : A} : z ≠ x → Sheet x (var z)
  | app {A : Type} {x : A} {l r : T A} : Sheet x l → Sheet x r → Sheet x (l ·ₗ r)
  | lam {A : Type} {x : A} {b : T (Option A)} : Sheet (some x) b → Sheet x (lam b)

theorem Sheet.shield (h : Sheet x m) : Shield x m := by
  induction h with
  | hidden a => exact .hidden (dark a)
  | other a => exact .other a
  | app _ _ l r => exact .app l r
  | lam _ i => exact .lam i

theorem Sheet.rename (h : Sheet x m) (f : A → B) (w : ∀ z, z ≠ x → f z ≠ f x) :
    Sheet (f x) (ren f m) := by
  induction h generalizing B with
  | hidden a =>
    rw [BohmSeed.renAsSub]
    exact .hidden (substitute a _)
  | other d => exact .other (w _ d)
  | app _ _ l r => exact .app (l f w) (r f w)
  | lam _ i =>
    apply Sheet.lam
    apply i (Option.map f)
    rintro (_|z) a
    · simp
    · exact fun k => w z (fun b => a (congrArg some b)) (Option.some.inj k)

theorem Sheet.fill (h : Sheet x m) (t : A → T B) (w : ∀ z, z ≠ x → Sheet y (t z)) :
    Sheet y (sub t m) := by
  induction h generalizing B with
  | hidden a => exact .hidden (substitute a _)
  | other d => exact w _ d
  | app _ _ l r => exact .app (l t w) (r t w)
  | lam _ i =>
    apply Sheet.lam
    apply i
    rintro (_|z) a
    · exact .other (by simp)
    · exact (w z (fun b => a (congrArg some b))).rename some
        (fun _ d u => d (Option.some.inj u))

theorem Sheet.parallel (h : Sheet x m) (w : Par m n) : Sheet x n := by
  induction w with
  | var => exact h
  | lam _ i =>
    cases h with
    | hidden a => exact .hidden (activeRed a (.step (.lam (by assumption)) .refl))
    | lam j => exact .lam (i j)
  | app a b l r =>
    cases h with
    | hidden k => exact .hidden (activeRed k (.step (.app a b) .refl))
    | app j k => exact .app (l j) (r k)
  | root a b l r =>
    cases h with
    | hidden k => exact .hidden (activeRed k (.step (.root a b) .refl))
    | app j k =>
      cases j with
      | hidden f => obtain ⟨_,_,_,q,_⟩ := f _ .refl; cases q
      | lam z =>
        apply (l z).fill
        rintro (_|u) d
        · exact r k
        · exact .other (fun e => d (congrArg some e))

theorem Sheet.reduce (h : Sheet x m) (w : Red m n) : Sheet x n := by
  induction w with
  | refl => exact h
  | step a _ ih => exact ih (h.parallel a)

def Roof (x : A) (m : T A) := ∃ n, Red m n ∧ Sheet x n

theorem Roof.move (h : Roof x m) (r : Beta m n) : Roof x n := by
  obtain ⟨u,k,c⟩ := h
  obtain ⟨_,a,b⟩ := churchRosser.mp (r.symm.trans k.sound)
  exact ⟨_,a,c.reduce b⟩

#print axioms Roof.move

def full (m : T A) : Nat → T A
  | 0 => m
  | k+1 => dev (full m k)

theorem fullRed (m : T A) (k : Nat) : Red m (full m k) := by
  induction k with
  | zero => exact .refl
  | succ k i => exact i.trans (.step (FastestPoint.Development.all _) .refl)

def Zeroes (s : A → T B) := ∀ x, Inert (s x)

theorem Zeroes.up (h : Zeroes s) : Zeroes (FrontierResearch.up s) := by
  rintro (_|z)
  · exact inertVar _
  · exact inertRen (h z) _

theorem Zeroes.flat (h : Zeroes s) : Flat s := by
  intro z
  have a := h z
  cases e : s z with
  | lam b => rw [e] at a; exact False.elim (a b .refl)
  | var | app => rfl

theorem Zeroes.full (h : Zeroes s) (k : Nat) :
    Zeroes (fun z => W25.full (s z) k) :=
  fun z b r => h z b ((fullRed (s z) k).trans r)

theorem fullSub (h : Zeroes s) (m : T A) (k : Nat) :
    full (sub s m) k = sub (fun z => full (s z) k) (full m k) := by
  induction k with
  | zero => rfl
  | succ k i => rw [full,i,devFill _ (h.full k).flat]; rfl

theorem above {q : T A} (r : Red m q) : ∃ k, Red q (full m k) :=
  cofinal (full m) (fun _ => .refl) r

theorem headBack (h : Zeroes s) {b : T (Option B)}
    (r : Red (sub s m) (lam b)) : ∃ c, Red m (lam c) := by
  obtain ⟨k,w⟩ := above r
  rw [fullSub h] at w
  obtain ⟨_,_,e⟩ := Address.lamRed w
  have t := fullRed m k
  cases u : full m k with
  | var z =>
    rw [u,sub] at e
    have bad : Inert (full (s z) k) := h.full k z
    rw [e] at bad
    exact (bad _ .refl).elim
  | lam => rw [u] at t; exact ⟨_,t⟩
  | app => rw [u,sub] at e; cases e

theorem sameName (v : s x = var y) (k : Nat) : full (s x) k = var y := by
  induction k with
  | zero => exact v
  | succ k i => rw [full,i,dev]

/-- A hidden site can become a single substituted variable. Then it has
    erased the distinguished name. Otherwise activity reflects. -/
theorem hiddenBack (h : Zeroes s) (v : s x = var y) (g : Active (sub s m)) : Roof x m := by
  by_cases a : ∃ z, Red m (var z)
  · obtain ⟨z,r⟩ := a
    refine ⟨_,r,.other ?_⟩
    intro w
    subst z
    have q := Probes.subRed s r
    rw [sub,v] at q
    obtain ⟨_,_,_,f,_⟩ := g _ q
    cases f
  · refine ⟨_,.refl,.hidden ?_⟩
    intro t r
    have q := Probes.subRed s r
    obtain ⟨_,_,_,f,u⟩ := g _ q
    cases t with
    | var => exact (a ⟨_,r⟩).elim
    | lam => cases f
    | app =>
      rw [sub] at f
      cases f
      obtain ⟨_,p⟩ := headBack h u
      exact ⟨_,_,_,rfl,p⟩

theorem pullSheet (h : Zeroes s) (v : s x = var y) (g : Sheet y (sub s m)) : Roof x m := by
  induction m generalizing B with
  | var z =>
    refine ⟨_,.refl,.other ?_⟩
    intro w
    subst z
    rw [sub,v] at g
    cases g with
    | hidden a => obtain ⟨_,_,_,f,_⟩ := a _ .refl; cases f
    | other a => exact a rfl
  | app l r i j =>
    rw [sub] at g
    cases g with
    | hidden a => exact hiddenBack h v a
    | app a b =>
      obtain ⟨_,u,f⟩ := i h v a
      obtain ⟨_,w,k⟩ := j h v b
      exact ⟨_,.app u w,.app f k⟩
  | lam b i =>
    rw [sub] at g
    cases g with
    | hidden a => exact hiddenBack h v a
    | lam w =>
      obtain ⟨_,r,k⟩ := i h.up (show up s (some x) = var (some y) by rw [up,v]; rfl) w
      exact ⟨_,.lam r,.lam k⟩

theorem pullRoof (h : Zeroes s) (v : s x = var y) (g : Roof y (sub s m)) : Roof x m := by
  obtain ⟨_,e,w⟩ := g
  obtain ⟨k,u⟩ := above e
  have a := w.reduce u
  rw [fullSub h] at a
  exact (pullSheet (h.full k) (sameName v k) a).move (fullRed m k).sound.symm

#print axioms pullRoof

theorem fullApp (h : Inert m) (p : T A) (k : Nat) :
    full (m ·ₗ p) k = full m k ·ₗ full p k := by
  induction k with
  | zero => rfl
  | succ k i =>
    have w := fullRed m k
    rw [full,i,full,full]
    cases e : full m k with
    | lam b => rw [e] at w; exact (h b w).elim
    | var | app => rfl

theorem peelZero (t : Inert p) (h : Roof x (m ·ₗ p)) : Roof x m := by
  by_cases a : ∃ b, Red m (lam b)
  · obtain ⟨b,w⟩ := a
    have d := h.move ((Beta.app w.sound .refl).trans .root)
    have z : Zeroes (plug p) := by
      rintro (_|j)
      · exact t
      · exact inertVar _
    obtain ⟨_,r,e⟩ := pullRoof z (x := some x) rfl d
    exact ⟨_,w.trans (.lam r),.lam e⟩
  · have z : Inert m := fun b r => a ⟨b,r⟩
    obtain ⟨_,u,f⟩ := h
    obtain ⟨k,d⟩ := above u
    have s := f.reduce d
    rw [fullApp z] at s
    cases s with
    | app j _ => exact ⟨_,fullRed m k,j⟩
    | hidden j =>
      obtain ⟨_,_,_,w,q⟩ := j _ .refl
      cases w
      exact (z _ ((fullRed m k).trans q)).elim

theorem peelMany {ts : List (T A)} (t : ∀ p ∈ ts, Inert p)
    (h : Roof x (ts.foldl T.app m)) : Roof x m := by
  induction ts generalizing m with
  | nil => exact h
  | cons p l ih =>
    exact peelZero (t p (.head _)) (ih (fun u r => t u (.tail _ r)) h)

#print axioms peelMany

open DuplicationGroups.Views (Agree)
variable {J L V : Closed}

def name (J : Closed) : T Unit := closedIn J ·ₗ var ()
def ask (J q : Closed) : T Unit := name J ·ₗ closedIn q

theorem agree (h : Roof () (name J)) (x y : Closed) : Agree (J ·ₗ x) (J ·ₗ y) := by
  obtain ⟨m,r,u⟩ := h
  have special (z : Closed) : Beta (J ·ₗ z) (sub (fun _ => z) m) := by
    have d := Probes.subRed (fun _ => z) r
    simp only [name,sub,closedSub,closedSelf] at d
    exact d.sound
  exact .trans (.beta (special x)) (.trans
    (.pair (noDifference u.shield _ _ (by rintro ⟨⟩ a; exact (a rfl).elim))) (.beta (special y).symm))

theorem blindAtZero {q : Closed} (z : Inert q) (h : Roof () (ask J q)) (x y L : Closed) :
    Agree (L ·ₗ (J ·ₗ x)) (L ·ₗ (J ·ₗ y)) :=
  DuplicationGroups.Views.apply (.beta .refl)
    (agree (peelZero (inertRen z Empty.elim) h) x y)

theorem noReadback {q : Closed} (z : Inert q) (h : Roof () (ask J q))
    (l : ∀ x : Closed, Beta (L ·ₗ (J ·ₗ x)) x) : False := by
  have w := (blindAtZero z h omegaTerm ident L).trans (.beta (l ident))
  exact Probes.omegaNotI ((l omegaTerm).symm.trans (DuplicationGroups.Views.normal w rfl))

#print axioms noReadback

/-- For a closed zero argument even the forward direction has no extra premise. -/
theorem closedSheet (x : A) (q : Closed) : Sheet x (closedIn q) := by
  have t {U : Type} (b : T U) (v : U → A) (d : ∀ a, v a ≠ x) : Sheet x (ren v b) := by
    induction b generalizing A with
    | var a => exact .other (d a)
    | app _ _ l r => exact .app (l x v d) (r x v d)
    | lam _ i =>
      apply Sheet.lam
      apply i
      rintro (_|a)
      · simp
      · exact fun h => d a (Option.some.inj h)
  exact t _ Empty.elim (fun a => nomatch a)

theorem sameCover (q : Closed) (z : Inert q) :
    Roof x (m ·ₗ closedIn q) ↔ Roof x m := by
  refine ⟨peelZero (inertRen z Empty.elim),?_⟩
  rintro ⟨u,r,c⟩
  exact ⟨_,Red.app r .refl,.app c (closedSheet x q)⟩

def stack (m : T A) : List Closed → T A
  | [] => m
  | p :: ps => stack (m ·ₗ closedIn p) ps

theorem sameStack {ps : List Closed} (z : ∀ p ∈ ps, Inert p) :
    Roof x (stack m ps) ↔ Roof x m := by
  induction ps generalizing m with
  | nil => exact Iff.rfl
  | cons p l ih =>
    rw [stack]
    exact (ih (fun u r => z u (.tail _ r))).trans (sameCover p (z p (.head _)))

theorem visible {ps : List Closed} (z : ∀ p ∈ ps, Inert p)
    (l : Beta (L ·ₗ (J ·ₗ omegaTerm)) omegaTerm)
    (r : Beta (L ·ₗ (J ·ₗ ident)) ident) : ¬ Roof () (stack (name J) ps) := by
  intro h
  have j := agree ((sameStack z).mp h) omegaTerm ident
  have u := (DuplicationGroups.Views.apply (DuplicationGroups.Views.Agree.beta
    (Beta.refl (m := L))) j).trans (.beta r)
  exact Probes.omegaNotI (l.symm.trans (DuplicationGroups.Views.normal u rfl))

#print axioms sameStack
#print axioms visible
end FrontierResearch.W25
```
