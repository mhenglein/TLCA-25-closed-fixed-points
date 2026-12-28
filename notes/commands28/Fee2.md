# Exposed roots and the least cost of reaching a print · Lean input

28 December 2026 · [Reproduction](surface-replay.md)

Append to TraceTags as specified by the [runner](../../experiments/commands28/surfacechecks.py). [Argument](surface.md) and [hostile review](../../reviews/commands28/surface.md).

SHA-256 `3d232452aa79a897d08b8c7fcff9310fe630efa2f3d7bc527968c03ebaa55467`

```lean
namespace FrontierResearch.Trap28.Call.Surface
open T MeterProject Histories Stages Factor
open WeakHead (Head Path Below)
open OpenLabels.Wait (Zero)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {F x y t u v w m n : Closed} {c : Stages.Data} {b : Bool} {i j : Nat}

def Seen (F y t : Closed) :=
  ∃ m n, Red y (W F m ·ₗ W F n) ∧ Beta m t ∧ Beta n t

def Narrow (F y : Closed) : Prop :=
  ∃ l : List Closed, ∀ t, Seen F y t → ∃ z ∈ l, Beta t z

def Past (F y : Closed) : Prop := ∀ t, ¬ Seen F y t

def Now (F y t : Closed) :=
  ∃ m n, Below y (W F m ·ₗ W F n) ∧ Beta m t ∧ Beta n t

theorem single (a : Now F y t) (b : Now F y u) : Beta t u := by
  obtain ⟨_,_,p,r,_⟩ := a
  obtain ⟨_,_,q,s,_⟩ := b
  cases p with | app m _ =>
    cases q with | app n _ =>
      exact r.symm.trans ((detects (m.red.sound.symm.trans n.red.sound)).trans s)

theorem finitePath (p : Path y x) (h : Past F x) : Narrow F y := by
  induction p with
  | refl => exact ⟨[],fun t a => (h t a).elim⟩
  | @step y z x d _ ih =>
    obtain ⟨l,b⟩ := ih h
    by_cases q : ∃ t, Now F y t
    · obtain ⟨u,e⟩ := q
      refine ⟨u :: l,?_⟩
      rintro t ⟨m,n,r,f,g⟩
      rcases Shorten.expose d r with k|k
      · exact ⟨u,List.mem_cons_self,single (F := F) (y := y) ⟨_,_,k,f,g⟩ e⟩
      obtain ⟨v,s,a⟩ := b t ⟨m,n,k,f,g⟩
      exact ⟨v,List.mem_cons.mpr (.inr s),a⟩
    refine ⟨l,?_⟩
    rintro t ⟨m,n,r,f,g⟩
    rcases Shorten.expose d r with k|k
    · exact (q ⟨t,m,n,k,f,g⟩).elim
    exact b t ⟨_,_,k,f,g⟩

theorem reachesLam {a : T (Option Empty)} (r : Red y (lam a)) (F : Closed) :
    Narrow F y := by
  obtain ⟨_,p,b⟩ := WeakHead.factor r
  apply finitePath p
  cases b with | lam d =>
    rintro t ⟨m,n,h,_⟩
    obtain ⟨_,e,_⟩ := Shorten.binder h
    cases e

theorem reachesZero (r : Red y (x ·ₗ v)) (z : Zero x) (F : Closed) :
    Narrow F y := by
  obtain ⟨_,p,b⟩ := WeakHead.factor r
  apply finitePath p
  cases b with | @app l _ _ _ d _ =>
    rintro t ⟨m,n,h,_⟩
    letI : Target := ⟨I⟩
    obtain ⟨_,k⟩ := Trap28.count h
    have inert {b} (s : Red l (lam b)) : False := by
      obtain ⟨_,u,f⟩ := d.red.confluent s
      obtain ⟨_,e,_⟩ := Shorten.binder f
      exact z _ (e ▸ u)
    obtain ⟨_,_,e,w,_⟩ := inertApp k inert
    cases (app.inj e).1
    exact inert (erase w)

theorem moves (h : Seen F y t) : ∃ u, Red y (F ·ₗ X F u) := by
  obtain ⟨m,n,r,_⟩ := h
  exact ⟨n,r.trans (.step (out _ _ _) ((Meter28.erase (readG F m n)).app .refl))⟩

theorem finiteActual (a : Mark.Chosen c F) (y : Closed) : Narrow F y := by
  by_cases k : ∃ t, Seen F y t
  · obtain ⟨t,b⟩ := k
    obtain ⟨u,d⟩ := moves b
    rcases a with rfl|rfl
    · have h : Red y (Shorten.out (Stages.body c) (X (classifier c) u)) :=
        d.trans Generator.fire
      rw [outBody] at h
      exact reachesLam h _
    apply reachesZero (d.trans coatStep) _ _
    intro a v
    cases omegaControl.2.1 _ v
  exact ⟨[],fun t b => (k ⟨t,b⟩).elim⟩

end FrontierResearch.Trap28.Call.Surface
#print axioms FrontierResearch.Trap28.Call.Surface.finiteActual

namespace FrontierResearch.Trap28.Call.Surface
open T MeterProject Histories Stages Factor
open WeakHead (Head Path Below)
open OpenLabels.Wait (Zero)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {F x y t u v w m n : Closed} {c : Stages.Data} {b : Bool} {i j : Nat}

theorem served (a : Mark.Chosen c F) (e : Seen F y t) : Service F y t := by
  letI := protect F t
  have f : Frame F (End c) := by
    rcases a with rfl|rfl
    · exact plain c
    · exact rigid c
  obtain ⟨m,n,r,h,k⟩ := e
  refine ⟨((Beta.app (changed h) (changed k)).symm.trans r.sound.symm),?_⟩
  intro v
  obtain ⟨_,q,s⟩ := Compare.left v r
  obtain ⟨_,_,lt,_⟩ := peel f h k q s
  exact Nat.not_lt_zero _ lt

theorem frozen (a : Beta u t) (b : Beta v t) (d : @Rounds Empty (protect F t) i
    (W F u ·ₗ W F v) y) (e : i = 0) : ∃ m n, y = W F m ·ₗ W F n ∧ Beta m t ∧ Beta n t := by
  letI := protect F t
  generalize eq : W F u ·ₗ W F v = x at d
  induction d generalizing u v with
  | done =>
    cases eq
    exact ⟨_,_,rfl,a,b⟩
  | @more h j m n p g _ ih =>
    cases eq
    cases g with
    | app f r =>
      obtain ⟨_,p,rfl⟩ := half f.forget
      obtain ⟨_,q,rfl⟩ := half r.forget
      exact ih (p.sound.symm.trans a) (q.sound.symm.trans b) (by omega) rfl
    | root g _ _ =>
      cases toll a b g
      simp at e

theorem zeroContact (h : Beta u t)
    (d : @Compare Empty (protect F t) 0 (X F u) y) : Seen F y t := by
  obtain ⟨_,l,r⟩ := d
  obtain ⟨m,n,rfl,p,q⟩ := frozen h h l rfl
  exact ⟨m,n,r,p,q⟩

def Cheap (F t : Closed) :=
  ∃ u y, Beta u t ∧ @Compare Empty (protect F t) 1 (X F u) y ∧ easy F t y

theorem needs (a : Mark.Chosen c F) (d : Cheap F t) :
    ∃ y, End c y ∧ Seen F y t ∧ Service F y t := by
  letI := protect F t
  have f : Frame F (End c) := by
    rcases a with rfl|rfl
    · exact plain c
    · exact rigid c
  obtain ⟨u,y,h,g,e⟩ := d
  obtain ⟨_,l,r⟩ := g.right e
  obtain ⟨i,v,w,k,q⟩ := peel f h h l r
  have v0 : i = 0 := by omega
  subst i
  obtain ⟨z,s,p⟩ := f.project q
  have b := zeroContact k p
  have m := served a b
  rcases s with rfl|u
  · exact (m.2 e).elim
  exact ⟨_,u,b,m⟩

open FrontierResearch.Data FrontierResearch.Data.D

theorem away (s : Narrow F y) : Typical (fun t => ¬ Seen F y t) := by
  obtain ⟨l,h⟩ := s
  have k (z : Closed) : Typical (fun t => ¬ Beta t z) := by
    have e : Histories.Search (fun t => Beta t z) := by
      exact ⟨fun t d => comparison.verify (p (p t (syntaxOf z)) d),
          comparison.build.after (.pair (.pair (.left .input) (.fixed _)) (.right .input)),
          fun _ => comparison.correct _ _⟩
    have b : Sat (fun t => Beta t z) := fun r d => r.symm.trans d
    by_cases q : Beta (witness 0) z
    · exact Typical.negative e b (t := witness 1)
        (fun v => Nat.zero_ne_one (witnessDistinct _ _ (q.trans v.symm)))
    exact Typical.negative e b q
  refine (Typical.finiteList (R := fun z t => ¬ Beta t z) l (fun z _ => k z)).mono ?_
  intro t u w
  obtain ⟨z,r,b⟩ := h t w
  exact u _ r b

theorem beyond (a : Mark.Chosen c F) (k : Nat) :
    ∃ g : Closed, Zero g ∧ (∀ x y : Closed, Beta (g ·ₗ x) (g ·ₗ y) ↔ Beta x y) ∧
      ∀ x : Closed, (∀ y ∈ segment c k, ¬ Seen F y (g ·ₗ x)) ∧
        (Cheap F (g ·ₗ x) → Late c F k (g ·ₗ x)) := by
  have q := Typical.finiteList (R := fun y t => ¬ Seen F y t) (segment c k)
    (fun y _ => away (finiteActual a y))
  obtain ⟨g,z,v⟩ := q.find
  refine ⟨g,z,fun _ _ => ⟨fun e => (ZeroReturn.Sequence.cancelBoth z z e).2,
    fun e => .app .refl e⟩,fun x => ⟨v x,?_⟩⟩
  intro h
  obtain ⟨y,⟨j,w⟩,d,e⟩ := needs a h
  have l : k ≤ j := by
    apply Classical.byContradiction
    intro b
    exact v x y ((memSegment c k y).mpr ⟨j,by omega,w⟩) d
  refine ⟨j,l,?_⟩
  rcases w with rfl|rfl
  · exact .inl e
  · exact .inr e

end FrontierResearch.Trap28.Call.Surface
#print axioms FrontierResearch.Trap28.Call.Surface.served
#print axioms FrontierResearch.Trap28.Call.Surface.needs
#print axioms FrontierResearch.Trap28.Call.Surface.beyond

namespace FrontierResearch.Trap28.Call.Powers
open T MeterProject Histories Stages Factor
open WeakHead (Head Path Below)
open OpenLabels.Wait (Zero)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {F x y t u v w m n : Closed} {c : Stages.Data} {b : Bool} {i j : Nat}
open Meter28.Deliver (actual job sc encode applyText installAt)
variable {B : Closed → Prop} {h k : Nat}

def nest (F : Closed) : Nat → Closed → Closed
  | 0, x => x
  | j+1, x => F ·ₗ nest F j x

theorem samePoint (h : Nat) (f : Fixed F x) : Beta (nest F h x) x := by
  induction h with
  | zero => exact .refl
  | succ _ e => exact (Beta.app .refl e).trans f

def reach (F t : Closed) (i : Nat) (y : Closed) :=
  ∃ u, Beta u t ∧ @Compare Empty (protect F t) i (X F u) y

def Depth (F t : Closed) (B : Closed → Prop) (h : Nat) :=
  ∀ y, B y → easy F t y ∨
    ∃ x, @Compare Empty (protect F t) 0 y (nest F h x)

theorem one (f : Frame F B) (d : reach F t i (F ·ₗ x)) :
    ∃ j y, j < i ∧ (y = x ∨ B y) ∧ reach F t j y := by
  letI := protect F t
  obtain ⟨u,h,_,l,r⟩ := d
  obtain ⟨j,v,b,w,s⟩ := peel f h h l r
  obtain ⟨y,c,a⟩ := f.project s
  exact ⟨_,_,b,c,v,w,a⟩

theorem advance {y z : Closed} (d : reach F t i y)
    (b : @Compare Empty (protect F t) 0 y z) : reach F t i z := by
  letI := protect F t
  obtain ⟨u,h,c⟩ := d
  exact ⟨u,h,c.right b⟩

theorem limit (f : Frame F B) (a : Depth F t B h)
    (d : reach F t i y) :
    (B y → h ≤ i) ∧ (easy F t y → h < i) ∧
      ∀ k x, y = nest F k x → k ≤ h → k ≤ i := by
  induction i using Nat.strongRecOn generalizing y with
  | ind i ih =>
    have next (z : Closed) (r : reach F t i (F ·ₗ z)) :
        ∃ j, j < i ∧ ((reach F t j z ∧ ¬ B z) ∨ h ≤ j) := by
      obtain ⟨j,v,l,b,k⟩ := one f r
      by_cases m : B v
      · exact ⟨j,l,.inr ((ih j l k).1 m)⟩
      rcases b with rfl|b
      · exact ⟨j,l,.inl ⟨k,m⟩⟩
      exact (m b).elim
    have pay {y : Closed} (d : reach F t i y) (e : easy F t y) : h < i := by
      obtain ⟨j,l,(⟨q,_⟩|r)⟩ := next y (advance d e)
      · exact Nat.lt_trans ((ih j l q).2.1 e) l
      omega
    have climb (k : Nat) (x : Closed) (z : reach F t i (nest F k x)) (le : k ≤ h) :
        k ≤ i := by
      cases k with
      | zero => exact Nat.zero_le _
      | succ k =>
        obtain ⟨j,l,(⟨q,_⟩|r)⟩ := next (nest F k x) z
        · have g := (ih j l q).2.2 k x rfl (by omega)
          omega
        omega
    refine ⟨fun b => ?_,pay d,fun k x e => climb k x (e ▸ d)⟩
    rcases a y b with l|⟨x,g⟩
    · exact Nat.le_of_lt (pay d l)
    exact climb h x (advance d g) (Nat.le_refl _)

theorem top (F t : Closed) : @Rounds Empty (protect F t) 1 (X F t) (F ·ₗ X F t) := by
  letI := protect F t
  have q : Rounds 0 (G F (W F t) t ·ₗ X F t) (F ·ₗ X F t) :=
    turns ((readG _ _ _).app (.refl _))
  exact Steps.more (ℓ := true) (i := 0) (paid (out _ _ _)) q

theorem clocks (F t : Closed) (k : Nat) :
    @Rounds Empty (protect F t) k (X F t) (nest F k (X F t)) := by
  letI := protect F t
  induction k with
  | zero => exact .done
  | succ k ih =>
    have u := map (fun z => F ·ₗ z) (fun d => Pulse.app (.refl _) d) ih
    rw [nest]
    exact (Nat.add_comm 1 k) ▸ append (top F t) u

theorem upper (e : Red y (nest F h (X F t))) : reach F t h y :=
  ⟨_,.refl,_,clocks _ _ _,e⟩

end FrontierResearch.Trap28.Call.Powers
#print axioms FrontierResearch.Trap28.Call.Powers.limit
#print axioms FrontierResearch.Trap28.Call.Powers.upper

namespace FrontierResearch.Trap28.Call.Powers
open T MeterProject Histories Stages Factor
open WeakHead (Head Path Below)
open OpenLabels.Wait (Zero)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {F x y t u v w m n : Closed} {c : Stages.Data} {b : Bool} {i j : Nat}
open Meter28.Deliver (actual job sc encode applyText installAt)
variable {B : Closed → Prop} {h k : Nat}

/-- Any receipt x may be used, with at least h visible powers around it. -/
structure Sheet (c : Stages.Data) (F : Closed) (h : Nat) : Prop where
  jobs : ∀ i, ∃ j x, h ≤ j ∧ Fixed F x ∧ Meter28.Deliver.Zero (entry c i) (nest F j x)
  base : ∀ i, Meter28.Deliver.Zero (twice c i) (point F)
  full : ∀ x, Fixed F x → ∃ j i, Meter28.Deliver.Zero (entry c i) (nest F j x)

theorem frame (a : Mark.Chosen c F) : Frame F (End c) := by
  rcases a with rfl|rfl
  · exact plain c
  · exact rigid c

theorem pointEasy (a : Mark.Chosen c F) (t : Closed) : easy F t (point F) := by
  rcases a with rfl|rfl
  · exact Mark.plainEasy (Mark.plainShape c) t
  · exact Mark.plainEasy (Mark.rigidShape c) t

theorem nestAdd (F x : Closed) (i j : Nat) :
    nest F (i+j) x = nest F i (nest F j x) := by
  induction i with
  | zero => rw [Nat.zero_add]; rfl
  | succ i e => rw [Nat.succ_add,nest,nest,e]

theorem Sheet.depth (a : Mark.Chosen c F) (s : Sheet c F h) (t : Closed) :
    Depth F t (End c) h := by
  rintro _ ⟨i,rfl|rfl⟩
  · obtain ⟨j,x,b,_,d⟩ := s.jobs i
    have e : j = h + (j-h) := by omega
    rw [e,nestAdd] at d
    exact .inr ⟨_,_,turns d,.refl⟩
  exact .inl (delivery (turns (s.base i)) (pointEasy a t))

theorem Sheet.collapse (a : Mark.Chosen c F) (s : Sheet c F h) : Unique F := by
  refine ⟨point F, pointFixed F,?_⟩
  intro x f
  obtain ⟨j,i,e⟩ := s.full x f
  have b := (Meter28.erase e).sound.trans (samePoint j f)
  exact f.symm.trans ((Beta.app .refl b.symm).trans ((Mark.onPair c F a i).trans
    ((Beta.app .refl (Meter28.erase (s.base i)).sound).trans (pointFixed F))))

theorem Sheet.raw (s : Sheet c F h) {y : Closed} (e : End c y) : Fixed F y := by
  rcases e with ⟨i,rfl|rfl⟩
  · obtain ⟨j,x,_,f,d⟩ := s.jobs i
    exact Payload.fixedOfBeta f ((Meter28.erase d).sound.trans (samePoint j f)).symm
  exact Payload.fixedOfBeta (pointFixed F) (Meter28.erase (s.base i)).sound.symm

def Exact (F : Closed) (c : Stages.Data) (t : Closed) (h : Nat) :=
  (∀ i y, End c y → reach F t i y → h ≤ i) ∧
  (∀ i y, easy F t y → reach F t i y → h < i) ∧
  ∃ k, reach F t h (entry c k) ∧ Service F (entry c k) t

theorem Sheet.shape (a : Mark.Chosen c F) (s : Sheet c F h)
    (u : ∀ x, Fixed F x → ∃ i, Red (entry c i) (nest F h x)) :
    Unique F ∧ (∀ y, End c y → Fixed F y) ∧ ∀ t, Exact F c t h := by
  refine ⟨s.collapse a,fun _ e => s.raw e,?_⟩
  intro t
  have v := s.depth a t
  have f := frame a
  refine ⟨fun _ _ b d => (limit f v d).1 b,fun _ _ e d => (limit f v d).2.1 e,?_⟩
  obtain ⟨k,d⟩ := u _ (fixed F t)
  exact ⟨k,upper d,(samePoint _ (fixed F t)).symm.trans d.sound.symm,
    fun b => Nat.lt_irrefl _ ((limit f v (upper d)).2.1 b)⟩

end FrontierResearch.Trap28.Call.Powers
#print axioms FrontierResearch.Trap28.Call.Powers.Sheet.shape

namespace FrontierResearch.Trap28.Call.Powers
open T MeterProject Histories Stages Factor
open WeakHead (Head Path Below)
open OpenLabels.Wait (Zero)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {F x y t u v w m n : Closed} {c : Stages.Data} {b : Bool} {i j : Nat}
open Meter28.Deliver (actual job sc encode applyText installAt)
variable {B : Closed → Prop} {h k : Nat}

/-- Hardness is invariant under a free delivery in either direction.
    The forward direction uses both sides of the diagram. -/
theorem carries (d : @Rounds Empty (protect F t) 0 x y) (a : easy F t x) :
    easy F t y := by
  letI := protect F t
  have q : Rounds 0 (F ·ₗ x) (F ·ₗ y) :=
    map (fun z => F ·ₗ z) (fun v => .app (.refl _) v) d
  exact (Compare.left a (erase d)).right (j := 0) ⟨_,q,.refl⟩

theorem higher (e : easy F t x) (k : Nat) : easy F t (nest F k x) := by
  letI := protect F t
  induction k with
  | zero => exact e
  | succ k ih =>
    obtain ⟨_,l,r⟩ := ih
    rw [nest]
    exact ⟨_,map (fun z => F ·ₗ z) (fun v => .app (.refl _) v) l,Red.refl.app r⟩

theorem fixedRaised (f : Fixed F x) (k : Nat) : Fixed F (nest F k x) :=
  Payload.fixedOfBeta f (samePoint k f).symm

def Row (F : Closed) (H : Nat) (p : Closed → Nat) (z : Closed) :=
  (∃ x, Fixed F x ∧ z = nest F H x) ∨ (∃ u j, p u ≤ j ∧ z = nest F j (X F u))

def Profile (H : Nat) (p : Closed → Nat) :=
  (∀ t, p t ≤ H) ∧ (∀ t u, Beta t u → p t = p u)

structure Book (c : Stages.Data) (F : Closed) (H : Nat) (p : Closed → Nat) : Prop where
  jobs : ∀ i, ∃ z, Row F H p z ∧ Meter28.Deliver.Zero (entry c i) z
  base : ∀ i, Meter28.Deliver.Zero (twice c i) (point F)
  full : ∀ x, Fixed F x → ∃ i, Meter28.Deliver.Zero (entry c i) (nest F H x)
  marks : ∀ t k, ∃ i, k ≤ i ∧ Meter28.Deliver.Zero (entry c i) (nest F (p t) (X F t))

variable {H : Nat} {p : Closed → Nat}

theorem Book.sheet (s : Book c F H p) : Sheet c F 0 := by
  refine ⟨fun i => ?_,s.base,?_⟩
  · obtain ⟨_,r,w⟩ := s.jobs i
    rcases r with ⟨x,e,rfl⟩ | ⟨u,j,b,rfl⟩
    · exact ⟨H,x,Nat.zero_le _,e,w⟩
    · exact ⟨j,_,Nat.zero_le _,fixed F u,w⟩
  intro x f
  exact ⟨H,s.full x f⟩

theorem ramp (e : h ≤ k) (v : Meter28.Deliver.Zero y (nest F k x)) (t : Closed) :
    ∃ z, @Compare Empty (protect F t) 0 y (nest F h z) := by
  have l : k = h + (k-h) := by omega
  rw [l,nestAdd] at v
  exact ⟨_,_,turns v,.refl⟩

theorem Book.height (a : Mark.Chosen c F) (s : Book c F H p) (e : Profile H p)
    (t : Closed) : Depth F t (End c) (p t) := by
  rintro _ ⟨i,rfl|rfl⟩
  · obtain ⟨_,r,w⟩ := s.jobs i
    rcases r with ⟨x,_,rfl⟩ | ⟨u,j,b,rfl⟩
    · exact .inr (ramp (e.1 t) w _)
    by_cases q : Beta u t
    · rw [e.2 u t q] at b
      exact .inr (ramp b w _)
    exact .inl (delivery (turns w) (higher (other q) _))
  exact .inl (delivery (turns (s.base i)) (pointEasy a t))

def Hits (F : Closed) (c : Stages.Data) (t : Closed) (h k : Nat) :=
  ∃ i, k ≤ i ∧ reach F t h (entry c i) ∧ Service F (entry c i) t

theorem Book.shape (a : Mark.Chosen c F) (s : Book c F H p) (e : Profile H p) :
    Unique F ∧ (∀ y, End c y → Fixed F y) ∧
      ∀ t, Exact F c t (p t) ∧ ∀ k, Hits F c t (p t) k := by
  refine ⟨s.sheet.collapse a,fun _ e => s.sheet.raw e,?_⟩
  intro t
  have q := s.height a e t
  have f := frame a
  have hi (k : Nat) : Hits F c t (p t) k := by
    obtain ⟨i,b,w⟩ := s.marks t k
    have d := Meter28.erase w
    exact ⟨i,b,upper d,(samePoint _ (fixed F t)).symm.trans d.sound.symm,
      fun v => Nat.lt_irrefl _ ((limit f q (upper d)).2.1 v)⟩
  obtain ⟨i,_,x,y⟩ := hi 0
  exact ⟨⟨fun _ _ b d => (limit f q d).1 b,fun _ _ v d => (limit f q d).2.1 v,i,x,y⟩,hi⟩

end FrontierResearch.Trap28.Call.Powers
#print axioms FrontierResearch.Trap28.Call.Powers.carries
#print axioms FrontierResearch.Trap28.Call.Powers.Book.shape

namespace FrontierResearch.Trap28.Call.Powers
open T MeterProject Histories Stages Factor
open WeakHead (Head Path Below)
open OpenLabels.Wait (Zero)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {F x y t u v w m n : Closed} {c : Stages.Data} {b : Bool} {i j : Nat}
open Meter28.Deliver (actual job sc encode applyText installAt)
variable {B : Closed → Prop} {h k : Nat}

variable {H : Nat} {p : Closed → Nat} {code : Closed → Nat}
  {K : Closed} {r : Bool} {select : Closed → Nat → Closed}

theorem Book.injective (a : Mark.Chosen c F) (s : Book c F H p) :
    ∀ x y, Beta (F ·ₗ x) (F ·ₗ y) → Beta x y := by
  obtain ⟨_,_,u⟩ := s.sheet.collapse a
  have g : ∀ i, Beta (entry c i) (twice c i) := fun i =>
    (u _ (s.sheet.raw ⟨i,.inl rfl⟩)).trans (u _ (s.sheet.raw ⟨i,.inr rfl⟩)).symm
  have b := (Links.injectiveIff c).mpr g
  rcases a with rfl|rfl
  · exact b
  intro x y e
  have q : Beta (omegaTerm ·ₗ (classifier c ·ₗ x)) (omegaTerm ·ₗ (classifier c ·ₗ y)) :=
    coatStep.sound.symm.trans (e.trans coatStep.sound)
  have z : Zero omegaTerm := by
    intro v h
    cases omegaControl.2.1 _ h
  exact b _ _ (ZeroReturn.Sequence.cancelBoth z z q).2

structure Plan (H : Nat) (p : Closed → Nat) (select : Closed → Nat → Closed) : Prop where
  jobs : ∀ F i, Row F H p (select F i)
  full : ∀ F x, Fixed F x → ∃ i, select F i = nest F H x
  marks : ∀ F t k, ∃ i, k ≤ i ∧ select F i = nest F (p t) (X F t)

structure Program (code : Closed → Nat) (r : Bool) (K : Closed)
    (select : Closed → Nat → Closed) : Prop where
  even : ∀ x i, Red (K ·ₗ sc (code x) ·ₗ sc (2*i))
    (encode (select (Mark.operator r (installAt code x)) i))
  odd : ∀ x i, Red (K ·ₗ sc (code x) ·ₗ sc (2*i+1))
    (encode (point (Mark.operator r (installAt code x))))

theorem install (a : Plan H p select) (w : Program code r K select) :
    let c := installAt code K
    Book c (Mark.operator r c) H p := by
  let F := Mark.operator r (installAt code K)
  have l (i) : Meter28.Deliver.Zero (entry (installAt code K) i) (select F i) :=
    Meter28.Deliver.left (w.even K i)
  refine ⟨fun i => ⟨_,a.jobs _ i,l i⟩,fun i => Meter28.Deliver.right (w.odd K i),?_,?_⟩
  · intro x f
    obtain ⟨i,e⟩ := a.full F x f
    exact ⟨i,e ▸ l i⟩
  intro t k
  obtain ⟨i,u,v⟩ := a.marks F t k
  exact ⟨i,u,v ▸ l i⟩

theorem spectrum (e : Profile H p) (a : Plan H p select) (w : Program code r K select) :
    let c := installAt code K
    let F := Mark.operator r c
    Unique F ∧ (∀ x y, Beta (F ·ₗ x) (F ·ₗ y) → Beta x y) ∧
      (∀ y, End c y → Fixed F y) ∧
      ∀ t, Exact F c t (p t) ∧ ∀ k, Hits F c t (p t) k := by
  have s := install a w
  have g := (Mark.menu r (installAt code K)).1
  obtain ⟨v,u,d⟩ := Book.shape g s e
  exact ⟨v,Book.injective g s,u,d⟩

end FrontierResearch.Trap28.Call.Powers
#print axioms FrontierResearch.Trap28.Call.Powers.spectrum

namespace FrontierResearch.Trap28.Call.Powers
open T MeterProject Histories Stages Factor
open WeakHead (Head Path Below)
open OpenLabels.Wait (Zero)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {F x y t u v w m n : Closed} {c : Stages.Data} {b : Bool} {i j : Nat}
open Meter28.Deliver (actual job sc encode applyText installAt)
variable {B : Closed → Prop} {h k : Nat}

open FrontierResearch.Data FrontierResearch.Data.D

/-- An address denotes one proposed finite proof, with repetitions. -/
inductive Ticket where
  | fixed : Closed → Data.D → Ticket
  | small : Closed → Nat → Data.D → Ticket

def Often (L : Nat → Ticket) :=
  ∀ a k, ∃ i, k ≤ i ∧ L i = a

def Tests (cost : Closed → Nat) (test : Nat → Closed → Data.D → Bool) :=
  ∀ t j, cost t ≤ j ↔ ∃ d, test j t d = true

def select (H : Nat) (L : Nat → Ticket) (test : Nat → Closed → Data.D → Bool)
    (F : Closed) (i : Nat) : Closed :=
  let defaultRow := nest F H (point F)
  match L i with
  | .fixed x d =>
    if comparison.verify (p (p (syntaxOf (F ·ₗ x)) (syntaxOf x)) d) = z
    then nest F H x else defaultRow
  | .small t j d =>
    if test j t d then nest F j (X F t) else defaultRow

variable {L : Nat → Ticket} {cost : Closed → Nat} {test : Nat → Closed → Data.D → Bool}

theorem trials (H : Nat) (a : Often L) (c : Tests cost test) :
    Plan H cost (select H L test) := by
  constructor
  · intro F i
    have d : Row F H cost (nest F H (point F)) := .inl ⟨_,pointFixed _,rfl⟩
    unfold select
    cases L i with
    | fixed x v =>
      dsimp
      split
      · next h => exact .inl ⟨x,(comparison.correct _ _).mpr ⟨_,h⟩,rfl⟩
      exact d
    | small t j v =>
      dsimp
      split
      · next h => exact .inr ⟨t,j,(c t j).mpr ⟨_,h⟩,rfl⟩
      exact d
  · intro F x f
    obtain ⟨v,h⟩ := (comparison.correct _ _).mp f
    obtain ⟨i,_,e⟩ := a (.fixed x v) 0
    exact ⟨i,by simp only [select,e,h,if_true]⟩
  intro F t k
  obtain ⟨v,h⟩ := (c t (cost t)).mp (Nat.le_refl _)
  obtain ⟨i,n,e⟩ := a (.small t (cost t) v) k
  exact ⟨i,n,by simp only [select,e,h,if_true]⟩

theorem compiler {H : Nat} {code : Closed → Nat} {K : Closed} {r : Bool}
    (b : Profile H cost) (a : Often L) (s : Tests cost test)
    (w : Program code r K (select H L test)) :
    let c := installAt code K
    let F := Mark.operator r c
    Unique F ∧ (∀ x y, Beta (F ·ₗ x) (F ·ₗ y) → Beta x y) ∧
      (∀ y, End c y → Fixed F y) ∧
      ∀ t, Exact F c t (cost t) ∧ ∀ k, Hits F c t (cost t) k :=
  spectrum b (trials H a s) w

end FrontierResearch.Trap28.Call.Powers
#print axioms FrontierResearch.Trap28.Call.Powers.trials
#print axioms FrontierResearch.Trap28.Call.Powers.compiler

namespace FrontierResearch.Trap28.Call.Powers
open T MeterProject Histories Stages Factor
open WeakHead (Head Path Below)
open OpenLabels.Wait (Zero)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {F x y t u v w m n : Closed} {c : Stages.Data} {b : Bool} {i j : Nat}
open Meter28.Deliver (actual job sc encode applyText installAt)
variable {B : Closed → Prop} {h k : Nat}

open Surface
open FrontierResearch.Data FrontierResearch.Data.D

theorem zeroIff : reach F t 0 y ↔ Seen F y t := by
  constructor
  · rintro ⟨_,e,r⟩
    exact zeroContact e r
  rintro ⟨m,n,r,f,g⟩
  obtain ⟨w,a,b⟩ := churchRosser.mp (f.trans g.symm)
  have changeTag {z : Closed} (d : Red z w) : Red (W F z) (W F w) := by
    have d1 := d.map (fun h => h.rename some)
    have d2 := d1.map (fun h => h.rename some)
    have d3 := d2.map (fun h => h.rename (Option.map (Option.map some)))
    exact .lam (.app (.app (.app (.app (.app .refl (.lam (.lam d3))) .refl)
      .refl) .refl) .refl)
  exact ⟨w,a.sound.symm.trans f,_,.done,r.trans ((changeTag a).app (changeTag b))⟩

theorem surfaceIff (e : Exact F c t h) :
    (∃ y, End c y ∧ Seen F y t) ↔ h = 0 := by
  constructor
  · rintro ⟨y,b,q⟩
    exact Nat.eq_zero_of_le_zero (e.1 _ _ b (zeroIff.mpr q))
  rintro rfl
  obtain ⟨i,u,_⟩ := e.2.2
  exact ⟨_,⟨i,.inl rfl⟩,zeroIff.mp u⟩

noncomputable def feeAt (r : Closed) (H : Nat) (t : Closed) :=
  @ite Nat (Beta t r) (Classical.propDecidable _) 0 H

def checkFee (r : Closed) (H j : Nat) (t : Closed) (d : Data.D) :=
  decide (H ≤ j) || decide (comparison.verify (p (p (syntaxOf t) (syntaxOf r)) d) = z)

theorem fees (r : Closed) (H : Nat) :
    Profile H (feeAt r H) ∧ Tests (feeAt r H) (checkFee r H) := by
  constructor
  · constructor
    · intro t
      unfold feeAt
      split <;> omega
    intro t u e
    by_cases b : Beta t r
    · have h : Beta u r := e.symm.trans b
      simp [feeAt,h,b]
    have h : ¬ Beta u r := fun f => b (e.trans f)
    simp [feeAt,h,b]
  intro t j
  by_cases h : H ≤ j
  · refine ⟨fun _ => ⟨z,by simp [checkFee,h]⟩,fun _ => ?_⟩
    unfold feeAt
    split <;> omega
  simp only [checkFee, Bool.or_eq_true, decide_eq_true_eq,h,false_or]
  rw [←comparison.correct]
  unfold feeAt
  split
  · simp [*]
  · simp [*]

theorem noNegative (r : Closed) (H : Nat) (k : 0 < H)
    (s : ∀ t, Exact F c t (feeAt r H t)) :
    ¬ Histories.Search (fun t => ¬ ∃ y, End c y ∧ Seen F y t) := by
  have e : (fun t => ¬ ∃ y, End c y ∧ Seen F y t) = (fun t => ¬ Beta t r) := by
    funext t
    rw [surfaceIff (s t)]
    unfold feeAt
    split
    · simp [*]
    · simp [*,Nat.ne_of_gt k]
  rw [e]
  exact apartNotSearch _

end FrontierResearch.Trap28.Call.Powers
#print axioms FrontierResearch.Trap28.Call.Powers.zeroIff
#print axioms FrontierResearch.Trap28.Call.Powers.fees
#print axioms FrontierResearch.Trap28.Call.Powers.noNegative
```
