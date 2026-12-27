# DelayTest.lean

Historical Lean input for related/divergence/review-products. See [scope and replay](../../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
import FrontierResearch.Directed.Delay

/- Does the g-round charge and the residual selector in (5) survive
   arbitrary parallel work under binders? General U with six binders. -/
namespace FrontierResearch.ProductAudit
open T Factor Directed.Budget Directed.Delay
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {A B : Type} {i k g : Nat} {U N C D t u s v J : Closed}

def Tall : {A : Type} → Nat → T A → Prop
  | _, 0, _ => True
  | _, n+1, lam b => Tall n b
  | _, _+1, _ => False

theorem tallSub {x : T A} (h : Tall k x) (f : A → T B) : Tall k (sub f x) := by
  induction k generalizing A B with
  | zero => trivial
  | succ n ih =>
    cases x with
    | lam b => exact ih h (up f)
    | _ => exact False.elim h

theorem tallRen {x : T A} (h : Tall k x) (f : A → B) : Tall k (ren f x) := by
  induction k generalizing A B with
  | zero => trivial
  | succ n ih =>
    cases x with
    | lam b => exact ih h (Option.map f)
    | _ => exact False.elim h

theorem tallPar {x y : T A} (h : Tall k x) (r : Par x y) : Tall k y := by
  induction k generalizing A with
  | zero => trivial
  | succ n ih =>
    cases r with
    | lam l => exact ih h l
    | _ => exact False.elim h

def Room (k : Nat) (x : T A) : Prop :=
  match x with
  | app a _ => Room (k+1) a
  | _ => Tall k x

theorem toRoom {x : T A} (h : Tall (k+1) x) : Room (k+1) x := by
  cases x with
  | lam => exact h
  | _ => exact False.elim h

theorem roomPar {x y : T A} (h : Room (k+1) x) (r : Par x y) : Room (k+1) y := by
  induction r generalizing k with
  | var => exact h
  | lam l =>
    simp only [Room,Tall] at h ⊢
    exact tallPar h l
  | app _ _ ih _ => exact ih h
  | root l _ =>
    simp only [Room,Tall] at h
    exact toRoom (tallSub (tallPar h l) _)

def Penultimate (u x : Closed) := ∀ a b y, x = a ·ₗ b ·ₗ y → b = u

theorem afterTag {a : Closed} (h : Tall 2 a) (r : Red (a ·ₗ v) J) :
    Penultimate u J := by
  generalize e : a ·ₗ v = x at r
  induction r generalizing a v with
  | refl =>
    cases e
    intro l b y q
    have d := (app.inj q).1
    rw [d] at h
    exact False.elim h
  | step p s ih =>
    cases e
    cases p with
    | app l _ => exact ih (tallPar h l) rfl
    | @root a m n x y l e =>
      change Tall 1 m at h
      have d := tallSub (tallPar h l) (plug y)
      have ret {p q : Closed} (d : Tall 1 p) (e : Red p q) : Tall 1 q := by
        induction e with
        | refl => exact d
        | step f _ ih' => exact ih' (tallPar d f)
      have z := ret d s
      intro l b y q
      rw [q] at z
      exact False.elim z

theorem kept {a : Closed} (h : Room 3 a) (nu : normal u = true)
    (r : Red (a ·ₗ u ·ₗ v) J) : Penultimate u J := by
  generalize e : a ·ₗ u ·ₗ v = x at r
  induction r generalizing a v with
  | refl => exact fun _ _ _ q => (app.inj (app.inj (e.trans q)).1).2.symm
  | step p s ih =>
    cases e
    cases p with
    | app l _ =>
      cases l with
      | app q d =>
        exact ih (roomPar h q) (by rw [normalRigid nu d])
      | root q _ =>
        simp only [Room,Tall] at h
        exact afterTag (tallSub (tallPar h q) _) s

def pre (g : Nat) (U N C D : Closed) := chain g (suspend g U) ·ₗ N ·ₗ C ·ₗ D

theorem roomChain {m : Closed} (g : Nat) (h : Room (k+g) m) : Room k (chain g m) := by
  induction g generalizing k m with
  | zero => exact h
  | succ n ih =>
    rw [chain]
    apply ih
    rw [Room]
    rw [show k+n.succ = k+n+1 from rfl] at h
    exact h

theorem roomPre (g : Nat) (a : Tall 6 U) : Room 3 (pre g U N C D) := by
  have t : Tall (6+g) (suspend g U) := by
    induction g with
    | zero => exact a
    | succ k ih => exact tallRen ih some
  apply roomChain (k:=6) g
  rw [show 6+g = 5+g+1 by omega] at t ⊢
  exact toRoom t

theorem payOne {a b : Closed} (d : Tick (a ·ₗ t) b)
    (diff : t ≠ u) (final : Penultimate u J) (r : Rounds i (a ·ₗ t ·ₗ s) J) :
    ∃ k s', i = k+1 ∧ Red s s' ∧ Rounds k (b ·ₗ s') J := by
  induction i generalizing s with
  | zero =>
    cases r
    exact (diff (final _ _ _ rfl)).elim
  | succ k ih =>
    cases r with
    | more p h =>
      cases p with
      | app l f =>
        rcases d.2 _ l with eq | eq
        · rw [eq] at h
          obtain ⟨j,s',e,r',g'⟩ := ih h
          exact ⟨k,s',rfl,.step f r',pad g' (by omega)⟩
        · rw [eq] at h
          exact ⟨k,_,rfl,.step f .refl,h⟩

theorem charge (nU : normal U = true) (nN : normal N = true)
    (nC : normal C = true) (nD : normal D = true) (nt : normal t = true)
    (diff : t ≠ u) (final : Penultimate u J)
    (r : Rounds i (pre g U N C D ·ₗ t ·ₗ s) J) :
    ∃ k s', i = k+g ∧ Red s s' ∧ Rounds k (U ·ₗ N ·ₗ C ·ₗ D ·ₗ t ·ₗ s') J := by
  induction g generalizing i s with
  | zero => exact ⟨i,s,rfl,.refl,r⟩
  | succ j ih =>
    have tickNext : Tick (pre (j+1) U N C D ·ₗ t) (pre j U N C D ·ₗ t) := by
      rw [pre,pre,chain,suspend]
      exact (((((tick (suspendNormal j nU)).spine j).arg nN).arg nC).arg nD).arg nt
    obtain ⟨l,s',e,y,z⟩ := payOne tickNext diff final r
    obtain ⟨k,s'',e',y',z'⟩ := ih z
    exact ⟨k,s'',by omega,y.trans y',z'⟩

theorem extract (ht : Tall 6 U) (nU : normal U = true) (nN : normal N = true)
    (nC : normal C = true) (nD : normal D = true) (nt : normal t = true)
    (nu : normal u = true) (diff : t ≠ u)
    (cmp : Compare i (pre g U N C D ·ₗ t ·ₗ s) (pre g U N C D ·ₗ u ·ₗ v)) :
    ∃ k s', i = k+g ∧ Red s s' ∧
       Compare k (U ·ₗ N ·ₗ C ·ₗ D ·ₗ t ·ₗ s') (U ·ₗ N ·ₗ C ·ₗ D ·ₗ u ·ₗ v) := by
  obtain ⟨J,l,r⟩ := cmp
  obtain ⟨k,s',e,y,z⟩ := charge nU nN nC nD nt diff (kept (roomPre _ ht) nu r) l
  obtain ⟨p,h⟩ := count r
  obtain ⟨q,v',_,a,b⟩ := charge nU nN nC nD nu (Ne.symm diff)
    (kept (roomPre _ ht) nt (erase l)) h
  exact ⟨k,s',e,y,J,z,(Red.app .refl a).trans (erase b)⟩
#print axioms extract
end FrontierResearch.ProductAudit

```
