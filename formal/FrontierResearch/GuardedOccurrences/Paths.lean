import FrontierResearch.GuardedOccurrences.Replay

/-! An exact comparison with a forward reduct of a finite iterate.
    The pending cases only hide applications ending in the chosen tag. -/
namespace FrontierResearch.GuardedOccurrences.Paths
open T Factor BohmView BohmSeed Bohm Tail Recurrence Probes FiniteIterates FiniteSections.Live ReturnedArguments.Read WeakHead Replay Generator
open Injective (it itSub itAdd itCongr)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {A B : Type} {i j k : Nat} {C F X Y : Closed} {e : Program}
variable {m n p : T A} {x y : A} {P : A → Prop}

variable {a : T Unit} {u v : Nat → T A}

inductive Matches (a : T Unit) (i : Nat) : {A : Type} → T A → T A → Prop where
  | name {A : Type} (x : A) : Matches a i (var x) (var x)
  | app {A : Type} {l r u v : T A} :
      Matches a i l u → Matches a i r v → Matches a i (l ·ₗ r) (u ·ₗ v)
  | abs {A : Type} {m u : T (Option A)} :
      Matches a i m u → Matches a i (lam m) (lam u)
  | slot {A : Type} {l : T A} (w : T A) :
      Red (closedIn (start a i)) (l ·ₗ tag i) → Matches a i (l ·ₗ tag i) w

theorem pending {l : Closed} (h : Red (start a i) (l ·ₗ witness i))
    (d : Below (closedIn (l ·ₗ witness i)) n) (w : T A) : Matches a i n w := by
  have k : Red (closedIn (start a i)) n := (renameRed h Empty.elim).trans d.red
  change Below (closedIn l ·ₗ ren Empty.elim (tag i : Closed)) n at d
  rw [tagRen] at d
  obtain ⟨_,rfl⟩ := Shorten.lastArg _ (normalRigid (tagNormal i)) d
  exact .slot w k

def Reaches (a : T Unit) (i : Nat) (u : Nat → T A) (r : T A) :=
  ∃ k, ∀ n, k ≤ n → ∃ t, Red (u n) t ∧ Matches a i r t

theorem before (d : Later u v) (h : Reaches a i v m) : Reaches a i u m := by
  obtain ⟨k,r⟩ := d
  obtain ⟨l,s⟩ := h
  refine ⟨max k l,fun j p => ?_⟩
  obtain ⟨_,b,c⟩ := s j (by omega)
  exact ⟨_,(r j (by omega)).trans b,c⟩

theorem projectAll {A : Type} {m n : T A} {u : Nat → T A} (h : Sim a i m u) (d : Red m n) : Reaches a i u n := by
  obtain ⟨_,p,q⟩ := WeakHead.factor d
  obtain ⟨_,s,t⟩ := Replay.path h p
  apply before t
  cases s with
  | name x =>
    cases q
    exact ⟨0,fun _ _ => ⟨_,.refl,.name _⟩⟩
  | abs b =>
    cases q with
    | lam r =>
      obtain ⟨k,w⟩ := projectAll b r
      refine ⟨k,fun j p => ?_⟩
      obtain ⟨_,y,z⟩ := w j p
      exact ⟨_,y.lam,.abs z⟩
  | app l r =>
    cases q with
    | app s t =>
      obtain ⟨k,w⟩ := projectAll l s.red
      obtain ⟨j,b⟩ := projectAll r t
      refine ⟨max k j,fun n g => ?_⟩
      obtain ⟨_,y,z⟩ := w n (by omega)
      obtain ⟨_,f,c⟩ := b n (by omega)
      exact ⟨_,y.app f,.app z c⟩
  | fresh =>
    exact ⟨0,fun _ _ => ⟨_,.refl,pending (l := FrontierResearch.Head.loop (body a) ·ₗ
      FrontierResearch.Head.loop (body a)) .refl q _⟩⟩
  | wait =>
    have g : Red (start a i) (mid a i) := .step (first a i).par .refl
    exact ⟨0,fun _ _ => ⟨_,.refl,pending g q _⟩⟩
termination_by nodes n
decreasing_by all_goals simp_all only [nodes] <;> omega

/-- Follow the right child at every application. Enter binders and
    distinguish a bound end from an occurrence of a free name. -/
def leaf {A : Type} : T A → Option A
  | var x => some x
  | T.app _ r => leaf r
  | T.lam b => (leaf b).join

theorem rightPart {l r : T A} (h : Matches a i (l ·ₗ r) n) (t : r ≠ tag i) :
    ∃ c d, n = c ·ₗ d ∧ Matches a i l c ∧ Matches a i r d := by
  cases h with
  | app k j => exact ⟨_,_,rfl,k,j⟩
  | slot => exact (t rfl).elim

theorem spineMatch (h : Matches a i (spine x j) n) : n = spine x j := by
  induction j generalizing n with
  | zero =>
    rw [spine] at h
    cases h
    rfl
  | succ j ih =>
    rw [spine] at h
    obtain ⟨_,_,rfl,l,r⟩ := rightPart h (by cases j <;> intro e <;> cases e)
    cases l
    rw [ih r]; rfl

theorem tagMatch (h : Matches a i (tag j) n) : n = tag j := by
  cases h with
  | abs r => exact congrArg T.lam (spineMatch r)

theorem turn (d : i ≠ j) (l : Matches a i m n) (r : Matches a j m p) :
    leaf n = leaf m ∨ leaf p = leaf m := by
  induction l with
  | name => exact .inl rfl
  | abs _ ih =>
    cases r with
    | abs t =>
      rcases ih t with h | h
      · left; rw [leaf,leaf,h]
      · right; rw [leaf,leaf,h]
  | app _ b _ ih =>
    cases r with
    | app _ t =>
      have h := ih t
      exact h
    | slot =>
      left
      rw [leaf,leaf,tagMatch b]
  | slot =>
    obtain ⟨_,_,rfl,_,b⟩ := rightPart r (fun e => d (tagInj _ _ e))
    right
    rw [leaf,leaf,tagMatch b]

theorem closedLeaf (m : Closed) : leaf (closedIn m : T A) = none := by
  have w {B : Type} (m : T B) (f : B → A) : leaf (ren f m) = (leaf m).map f := by
    induction m generalizing A with
    | var => rfl
    | app _ _ _ ih => exact ih f
    | lam b ih =>
      rw [ren,leaf,ih,leaf]
      cases leaf b with
      | none => rfl
      | some x => cases x <;> rfl
  rw [closedIn,w]
  cases leaf m with
  | none => rfl
  | some x => nomatch x

def Turns (a : T Unit) (k : Nat) :=
  ∃ b, Red (power a k (var ())) b ∧ leaf b = none

theorem powerAt {R : Closed} (h : Red (start a i) R) :
    Reaches a i (fun n => power a n (var ())) (closedIn R) := by
  exact projectAll (.fresh 0 (fun _ => var ())) (renameRed h Empty.elim)

theorem collision (d : i ≠ j) (h : Beta (start a i) (start a j)) :
    ∃ k, ∀ n, k ≤ n → Turns a n := by
  obtain ⟨_,s,t⟩ := churchRosser.mp h
  obtain ⟨k,p⟩ := powerAt s
  obtain ⟨l,q⟩ := powerAt t
  refine ⟨max k l,fun n z => ?_⟩
  obtain ⟨_,u,v⟩ := p n (by omega)
  obtain ⟨_,r,w⟩ := q n (by omega)
  rcases turn d v w with e | e
  · exact ⟨_,u,e.trans (closedLeaf _)⟩
  · exact ⟨_,r,e.trans (closedLeaf _)⟩

theorem action (h : Terminal.ActsOn F a) : Acts F (body a) := by
  intro X
  rw [output,body,subRen]
  exact h _

theorem eventual (h : Terminal.ActsOn F a) (fin : ¬ Infinite F) :
    ∃ k, ∀ n, k ≤ n → Turns a n := by
  apply Classical.byContradiction
  intro e
  apply fin
  exact ⟨start a,fun i => ReturnedArguments.Read.fixed (action h) _,
    fun _ _ p => Classical.byContradiction fun d => e (collision d p)⟩

theorem plainPower (F : Closed) (k : Nat) (u : T A) :
    power (Terminal.Starts F) k u = it (closedIn F) k u := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [power,ih,Terminal.Starts,useAt,sub,closedSub,it]
    rfl

theorem openPower (fin : ¬ Infinite F) :
    ∃ k, ∀ n, k ≤ n → ∃ b, Red (it (closedIn F) n (var ())) b ∧ leaf b = none := by
  obtain ⟨k,r⟩ := eventual (Terminal.acts F) fin
  refine ⟨k,fun n s => ?_⟩
  obtain ⟨_,t,q⟩ := r n s
  rw [plainPower] at t
  exact ⟨_,t,q⟩

theorem infinite (h : Terminal.ActsOn F a)
    (d : ∀ k, ∃ n, k ≤ n ∧ ¬ Turns a n) : Infinite F := by
  apply Classical.byContradiction
  intro fin
  obtain ⟨k,w⟩ := eventual h fin
  obtain ⟨n,s,t⟩ := d k
  exact t (w n s)

open ReturnedArguments.Cycle (loop Frame)

def under (u : T A) : T A := T.lam (loop ·ₗ ren some u)

theorem underSub (u : T A) (s : A → T B) : sub s (under u) = under (sub s u) := by
  rw [under,sub,sub,FrontierResearch.Head.shift]; rfl

theorem keeps {z : T A} (k : Nat) (d : Red (power (under (var ())) k (var x)) z) :
    leaf z = some x := by
  induction k generalizing A with
  | zero =>
    change Red (var x) z at d
    obtain ⟨_,p,q⟩ := WeakHead.factor d
    cases p with
    | step h => cases h
    | refl => cases q; rfl
  | succ k ih =>
    rw [power,useAt,underSub,sub,under] at d
    obtain ⟨_,rfl,r⟩ := Shorten.binder d
    obtain ⟨_,_,rfl,_,v⟩ := Control.run Frame.top r
    rw [renAsSub,powerSub] at v
    have e := ih (x := some x) v
    rw [leaf,leaf,e]; rfl

/-- An operator whose fixed points all have abstraction reducts. -/
theorem underInfinite : Infinite (T.lam (under (var none)) : Closed) := by
  apply infinite (a := under (var ()))
  · intro x
    have e : Beta (T.lam (under (var none)) ·ₗ x) (sub (plug x) (under (var none))) :=
      .root
    rw [underSub] at e
    rw [useAt,underSub]
    exact e
  intro k
  refine ⟨k,Nat.le_refl _,?_⟩
  rintro ⟨_,r,q⟩
  have h := keeps _ r
  rw [q] at h
  cases h

end FrontierResearch.GuardedOccurrences.Paths
