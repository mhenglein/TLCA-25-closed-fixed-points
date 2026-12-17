"""Test arbitrary arities, mixed calls and the last selector operand."""
print(r"""import FrontierResearch.OpenLabels.Fill
import FrontierResearch.Probes

open FrontierResearch FrontierResearch.T FrontierResearch.Bohm
open FrontierResearch.Factor FrontierResearch.Generator
open FrontierResearch.WeakHead
namespace Menu
set_option autoImplicit false
local infixl:70 " ·ₗ " => T.app
variable {V B : Type}

def drop (j : Nat) (u : T V) : T V :=
  match j with
  | 0 => u
  | l+1 => lam (ren some (drop l u))

def spine (t : T V) : List Closed → T V
  | [] => t
  | a :: xs => spine (t ·ₗ closedIn a) xs

theorem subdrop (j : Nat) (u : T V) (s : V → T B) :
    sub s (drop j u) = drop j (sub s u) := by
  induction j with
  | zero => rfl
  | succ n ih =>
    rw [drop,drop,sub,subRen,← ih,renSub]
    rfl

theorem subspine (t : T V) (l : List Closed) (s : V → T B) :
    sub s (spine t l) = spine (sub s t) l := by
  induction l generalizing t with
  | nil => rfl
  | cons a l ih => rw [spine,ih,sub,closedSub,spine]

theorem concat (t : T V) (l r : List Closed) :
    spine (spine t l) r = spine t (l ++ r) := by
  induction l generalizing t with
  | nil => rfl
  | cons a l ih => exact ih _

theorem right {m n : T V} (h : Red m n) (l : List Closed) :
    Red (spine m l) (spine n l) := by
  induction l generalizing m n with
  | nil => exact h
  | cons a l ih => exact ih (.app h .refl)

theorem drops (t : Closed) (l : List Closed) :
    Red (spine (drop l.length t) l) t := by
  induction l with
  | nil => exact .refl
  | cons a l ih =>
    rw [spine,List.length_cons,drop]
    apply Red.trans (right fire _)
    rw [cancel]
    exact ih

def takeQ (j : Nat) : Closed :=
  lam (lam (drop j (var none ·ₗ I)))

theorem decode (m q : Closed) (l : List Closed) :
    Red (spine (takeQ l.length ·ₗ m ·ₗ q) l) (q ·ₗ I) := by
  apply Red.trans (right (Red.app fire .refl) _)
  simp only [sub,subdrop,up]
  apply Red.trans (right fire _)
  simp only [sub,subdrop,plug]
  exact drops _ _

def L (a : List Closed) := takeQ (4+2*a.length)
def P (q t : Closed) (a : List Closed) : Closed :=
  lam (spine (var none ·ₗ closedIn (L a) ·ₗ closedIn q ·ₗ closedIn t) a ·ₗ
       (var none ·ₗ var none))

theorem first (q t x : Closed) (a : List Closed) :
    Red (P q t a ·ₗ x) (spine (x ·ₗ L a ·ₗ q ·ₗ t) a ·ₗ (x ·ₗ x)) := by
  apply Red.trans fire
  simp only [sub,subspine,plug,closedSub,closedSelf]
  exact .refl

theorem mixed (q t v : Closed) (a : List Closed) :
    Red (P q v a ·ₗ P q t a) (q ·ₗ I ·ₗ (P q t a ·ₗ P q t a)) := by
  apply Red.trans (first _ _ _ _)
  refine Red.trans (.app (right (Red.app (Red.app (first q t (L a) a) .refl) .refl) a) .refl)
    (Red.app ?_ .refl)
  let l := [t] ++ a ++ [L a ·ₗ L a,q,v] ++ a
  have e : l.length = 4+2*a.length := by simp [l]; omega
  have p := decode (L a) q l
  rw [e] at p
  unfold l at p
  rw [← concat,← concat,← concat] at p
  simp only [spine,closedSelf] at p
  exact p

theorem every (q F t : Closed) (a : List Closed) (h : Red (q ·ₗ I) F) :
    Fixed F (P q t a ·ₗ P q t a) :=
  ((mixed q t t a).trans (.app h .refl)).sound.symm

-- A selector with free arms must expose the exact chosen arm.
theorem rigid {m n : T V} (h : normal m = true) (r : Red m n) : n = m := by
  induction r with
  | refl => rfl
  | step p _ ih =>
    cases normalRigid h p
    exact ih h

theorem picked {u : T V} {x : V} (f : V → Closed)
    (h : Beta u (var x)) : Path (sub f u) (f x) := by
  obtain ⟨_,a,b⟩ := churchRosser.mp h
  cases rigid rfl b
  obtain ⟨_,p,s⟩ := WeakHead.factor a
  have go {l k : T V} (r : Path l k) : Path (sub f l) (sub f k) := by
    induction r with
    | refl => exact .refl
    | step g _ ih =>
      refine .step ?_ ih
      clear ih
      have hs {a b : T V} (h : WeakHead.Head a b) :
          WeakHead.Head (sub f a) (sub f b) := by
        induction h with
        | root => rw [contractSub]; exact .root
        | left _ i => exact .left i
      exact hs g
  cases s with
  | var => exact go p

def handler (p : Closed) : Closed := lam (var none ·ₗ closedIn p ·ₗ closedIn p)
inductive Target : Closed → Prop
  | terminal (b : T (Option Empty)) (v : Closed) (n : v ≠ I) : Target (lam b ·ₗ v)
  | wrapper (v : Closed) : Target (omegaTerm ·ₗ v)

theorem disjoint {a : T (Option Empty)} {x : Closed} (r : Red x omegaTerm)
    (l : Red x (lam a)) : False := by
  obtain ⟨_,s,t⟩ := r.confluent l
  obtain ⟨_,e,_⟩ := Shorten.binder t
  rw [omegaControl.2.1 _ s] at e
  cases e

theorem lastI {x z : Closed} {a : T (Option Empty)}
    (h : Red x (lam a)) (t : Target z) (s : Below (x ·ₗ I) z) : False := by
  cases t with
  | terminal b v n =>
    cases s with | app _ r => exact n (rigid rfl r)
  | wrapper v =>
    cases s with | app l _ => exact disjoint l.red h

theorem early {p z : Closed} {a : T (Option Empty)} (ep : p = lam a)
    (t : Target z) (s : Below (I ·ₗ p ·ₗ p) z) : False := by
  cases t with
  | terminal b v n =>
    cases s with | app l _ => cases l
  | wrapper v =>
    subst p
    cases s with | app l _ => exact disjoint l.red (fire (body:=var none))

theorem printer {x z : Closed} {a : T (Option Empty)} (p : Path x (handler (lam a)))
    (t : Target z) (r : Red (x ·ₗ I) z) : Red (lam a ·ₗ lam a) z := by
  generalize e : handler (lam a) = y at p
  induction p with
  | refl =>
    subst e
    rcases Shorten.expose (.root (b:=var none ·ₗ closedIn (lam a) ·ₗ closedIn (lam a))) r
      with b|u
    · exact (lastI .refl t b).elim
    · simp only [sub,closedSub,closedSelf,plug] at u
      rcases Shorten.expose (.left (.root (b:=var none))) u with b|v
      · exact (early rfl t b).elim
      · exact v
  | step g l ih =>
    rcases Shorten.expose (.left g) r with b|u
    · subst e
      exact (lastI (.step g.par l.red) t b).elim
    · exact ih u e

-- Test the actual choice of half, with no normalization of q or t assumed.
theorem chosenHalf {V : Type} {u : T V} {x : V} (f : V → Closed)
    (q t : Closed) (a : List Closed) (s : Beta u (var x))
    (arm : f x = handler (P q t a)) {z : Closed} (target : Target z)
    (r : Red (sub f u ·ₗ I) z) : Red (P q t a ·ₗ P q t a) z := by
  have h := picked f s
  rw [arm] at h
  exact printer h target r

theorem halfNotI (q t : Closed) (a : List Closed) : P q t a ≠ I := by
  intro e
  cases e

#print axioms drops
#print axioms decode
#print axioms first
#print axioms mixed
#print axioms every
#print axioms picked
#print axioms lastI
#print axioms early
#print axioms printer
#print axioms chosenHalf
#print axioms halfNotI

end Menu""")
