# Freeze.lean

Historical Lean input for coordinator/key-parameter. See [scope and replay](../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
import FrontierResearch.Directed.Budget
import FrontierResearch.Recurrence

/- What really stays cheap when the old open argument uses z T?
   The first argument of each such z in the projected horizontal
   path is protected. No similar assertion about a second argument. -/
namespace Protected
open FrontierResearch FrontierResearch.T FrontierResearch.Directed.Budget
set_option autoImplicit false

variable {A B : Type} {P : A → Prop} {Q : B → Prop}
  {m n p : T A} {j i : Nat} {s t : A → T B} {d : Closed}

def wide (P : A → Prop) : Option A → Prop
  | none => False
  | some z => P z

def put (d : Closed) : T A := ren Empty.elim d

theorem putRen (d : Closed) (r : A → B) : ren r (put d) = put d := by
  rw [put,renRen,put]
  congr 1
  funext z; exact Empty.elim z

theorem putSub (d : Closed) (s : A → T B) : sub s (put d) = put d := by
  rw [put,subRen]
  have e : (fun x : Empty => s (Empty.elim x)) =
      (fun x : Empty => var (Empty.elim x)) := by funext z; exact Empty.elim z
  rw [e, ← subRen d (Empty.elim : Empty → B) var,subId]
  rfl

inductive Cold (d : Closed) (j : Nat) :
    {A : Type} → (A → Prop) → T A → T A → Prop where
  | var {A : Type} {P : A → Prop} {z : A} : ¬P z → Cold d j P (var z) (var z)
  | mark {A : Type} {P : A → Prop} {z : A} {a : T A} :
      P z → Rounds j (put d) a → Cold d j P (app (var z) a) (app (var z) a)
  | app {A : Type} {P : A → Prop} {a b c e : T A} : Cold d j P a c → Cold d j P b e →
      Cold d j P (app a b) (app c e)
  | lam {A : Type} {P : A → Prop} {a b : T (Option A)} :
      Cold d j (wide P) a b → Cold d j P (lam a) (lam b)
  | root {A : Type} {P : A → Prop} {a b : T (Option A)} {c e : T A} :
      Cold d j (wide P) a b → Cold d j P c e → Cold d j P (app (lam a) c) (sub (plug e) b)

theorem Cold.read {z : A} {u : T A} (hz : P z) (b : Cold d j P (T.app (T.var z) u) n) :
    Rounds j (put d) u ∧ n = T.app (T.var z) u := by
  cases b with
  | mark _ h => exact ⟨h,rfl⟩
  | app b _ => cases b with | var e => exact False.elim (e hz)

theorem Cold.plain (b : Cold d j P m n) : Par m n := by
  induction b with
  | var => exact .var _
  | mark => exact .refl _
  | app _ _ l g => exact .app l g
  | lam _ l => exact .lam l
  | root _ _ l g => exact .root l g

theorem Cold.src (b : Cold d j P m n) : Cold d j P m m := by
  induction b with
  | var e => exact .var e
  | mark h l => exact .mark h l
  | app _ _ l g => exact .app l g
  | lam _ l => exact .lam l
  | root _ _ l g => exact .app (.lam l) g

theorem Cold.rename (b : Cold d j P m n) (r : A → B) (e : ∀ z, P z ↔ Q (r z)) :
    Cold d j Q (ren r m) (ren r n) := by
  induction b generalizing B with
  | var f => exact .var (fun q => f ((e _).mpr q))
  | mark f g =>
    have w := map (ren r) (fun h => h.rename _) g
    rw [putRen] at w
    exact .mark ((e _).mp f) w
  | app _ _ l g => exact .app (l _ e) (g _ e)
  | lam _ l =>
    exact .lam (l _ (by intro z; cases z with | none => rfl | some => exact e _))
  | root _ _ l g =>
    rw [contractRen]
    exact .root (l _ (by intro z; cases z with | none => rfl | some => exact e _)) (g _ e)

def Permitted (d : Closed) (j : Nat) (P : A → Prop) (Q : B → Prop) (s t : A → T B) :=
  ∀ z, (P z → ∃ w, Q w ∧ s z = var w ∧ t z = var w) ∧ (¬P z → Cold d j Q (s z) (t z))

theorem Permitted.more (b : Permitted d j P Q s t) :
    Permitted d j (wide P) (wide Q) (up s) (up t) := by
  intro z
  cases z with
  | none => exact ⟨fun f => False.elim f, fun e => .var (z := none) e⟩
  | some a =>
    constructor
    · intro p
      obtain ⟨w,h,l,r⟩ := (b a).1 p
      exact ⟨some w,h,by rw [up,l]; rfl,by rw [up,r]; rfl⟩
    · intro f
      exact ((b a).2 f).rename some (fun _ => Iff.rfl)

theorem descend (d : Closed) {u : T A} (g : Rounds j (put d) u) :
    ∃ c : Closed, Rounds j d c ∧ ren (Empty.elim : Empty → A) c = u := by
  induction j generalizing d with
  | zero => cases g; exact ⟨_,.done,rfl⟩
  | succ j ih =>
    cases g with
    | more a b =>
      obtain ⟨q,h,rfl⟩ := Recurrence.unrenameStep d (r := Empty.elim) a
      obtain ⟨_,l,rfl⟩ := ih q b
      exact ⟨_,.more h l,rfl⟩

theorem Cold.inst (b : Cold d j P m n) (e : Permitted d j P Q s t) :
    Cold d j Q (sub s m) (sub t n) := by
  induction b generalizing B with
  | var f => exact (e _).2 f
  | @mark A P z u h g =>
    obtain ⟨w,a,l,r⟩ := (e z).1 h
    obtain ⟨c,b',rfl⟩ : ∃ c : Closed, Rounds j d c ∧ ren (Empty.elim : Empty → A) c = u := by
      exact descend d g
    rw [sub,sub,sub,sub,l,r]
    change Cold _ _ _ (T.app _ (sub s (put c))) (T.app _ (sub t (put c)))
    rw [putSub,putSub]
    exact .mark a (map (ren Empty.elim) (fun h => h.rename _) b')
  | app _ _ l g => exact .app (l e) (g e)
  | lam _ l => exact .lam (l e.more)
  | root _ _ l g => rw [contractSub]; exact .root (l e.more) (g e)

theorem Cold.contract {a b : T (Option A)} (l : Cold d j (wide P) a b)
    (g : Cold d j P m n) : Cold d j P (sub (plug m) a) (sub (plug n) b) := by
  apply l.inst
  intro z
  cases z with
  | none => exact ⟨fun f => False.elim f, fun _ => g⟩
  | some x => exact ⟨fun f => ⟨x,f,rfl,rfl⟩,fun f => .var (z := x) f⟩

theorem Cold.endTerm (h : Cold d j P m n) : Cold d j P n n := by
  induction h with
  | var f => exact .var f
  | mark h l => exact .mark h l
  | app _ _ l g => exact .app l g
  | lam _ l => exact .lam l
  | root _ _ l g => exact l.contract g

theorem Cold.join (h : Cold d j P m n) (a : Par m p) :
    ∃ q, Par n q ∧ Cold d (j+1) P p q := by
  induction h with
  | var f => cases a; exact ⟨_, .var _, .var f⟩
  | mark e r =>
    cases a with
    | app k l =>
      cases k
      exact ⟨_, .app (.var _) l, .mark e (append r (.more l .done))⟩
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
  | root _ _ il ir =>
    cases a with
    | app a b =>
      cases a with
      | lam u =>
        obtain ⟨_, l, l'⟩ := il u
        obtain ⟨_, r, r'⟩ := ir b
        exact ⟨_, l.contract r, .root l' r'⟩
    | root a b =>
      obtain ⟨_, l, l'⟩ := il a
      obtain ⟨_, r, r'⟩ := ir b
      exact ⟨_, l.contract r, l'.contract r'⟩

abbrev Path (d : Closed) (j : Nat) (P : A → Prop) (i : Nat) (m n : T A) :=
  Steps (Cold d j P) i m n

theorem across (h : Path d j P i m n) (a : Par m p) :
    ∃ q, Par n q ∧ Path d (j+1) P i p q := by
  induction h generalizing p with
  | done => exact ⟨_,a,.done⟩
  | more b _ ih =>
    obtain ⟨_,u,f⟩ := b.join a
    obtain ⟨_,v,w⟩ := ih u
    exact ⟨_,v,.more f w⟩

theorem rectangle {q : Nat} (h : Path d j P i m n) (a : Rounds q m p) :
    ∃ w, Rounds q n w ∧ Path d (j+q) P i p w := by
  induction a generalizing n j with
  | done => exact ⟨_,.done,h⟩
  | more b _ ih =>
    obtain ⟨_,u,f⟩ := across h b
    obtain ⟨_,v,w⟩ := ih f
    rw [Nat.succ_add] at w
    exact ⟨_,.more u v,w⟩

theorem attach (h : Par m n) {s : A → T B} (b : ∀ x, Cold d j Q (s x) (s x)) :
    Cold d j Q (sub s m) (sub s n) := by
  induction h generalizing B with
  | var => exact b _
  | app _ _ l g => exact .app (l b) (g b)
  | lam _ l =>
    refine .lam (l ?_)
    intro z
    cases z with
    | none => exact .var (fun q => q)
    | some => exact (b _).rename some (fun _ => Iff.rfl)
  | root _ _ l g =>
    rw [contractSub]
    refine .root (l ?_) (g b)
    intro z
    cases z with
    | none => exact .var (fun q => q)
    | some => exact (b _).rename some (fun _ => Iff.rfl)

def theta (d : Closed) (m : T A) := sub (fun z => app (var z) (put d)) m

theorem attachPath (d : Closed) (h : Rounds i m n) :
    Path d 0 (fun _ => True) i (theta d m) (theta d n) := by
  induction h with
  | done => exact .done
  | more a _ ih => exact .more (attach a (fun _ => .mark trivial .done)) ih

/-- At each new grid row one starts with any open left path,
    substitutes z T, then projects over the opposite q rounds. -/
theorem persistent {q : Nat} (h : Rounds i m n) (b : Rounds q (theta d m) p) :
    ∃ w, Rounds q (theta d n) w ∧ Path d q (fun _ => True) i p w := by
  obtain ⟨_,u,f⟩ := rectangle (attachPath d h) b
  rw [Nat.zero_add] at f
  exact ⟨_,u,f⟩

theorem inspect {q : Nat} {z : A} {u : T A}
    (h : Path d q (fun _ => True) (i+1) (app (var z) u) n) :
    Rounds q (put d) u ∧ n = app (var z) u := by
  induction i with
  | zero =>
    cases h with
    | more b t => cases t; exact b.read trivial
  | succ i ih =>
    cases h with
    | more b t =>
      obtain ⟨_,rfl⟩ := b.read trivial
      exact ih t

/-- Two further horizontal stretches at the same bound concatenate
    without any increase on protected occurrences. -/
theorem extend {q r : Nat} (h : Path d q P i m n) (e : Path d q P r n p) :
    Path d q P (i+r) m p := by
  induction h with
  | done => simpa using e
  | more a _ ih =>
    rw [Nat.succ_add]
    exact .more a (ih e)

#print axioms persistent
#print axioms inspect
end Protected

```
