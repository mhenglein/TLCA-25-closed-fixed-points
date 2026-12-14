import FrontierResearch.GuardedOccurrences.Align

/-! Forward replay of weak head steps on all sufficiently long finite powers.
    A partial call keeps its pending argument under any surrounding binders. -/
namespace FrontierResearch.GuardedOccurrences.Replay
open T Factor BohmView BohmSeed Bohm Tail Recurrence Probes FiniteIterates FiniteSections.Live ReturnedArguments.Read WeakHead
open Injective (it itSub itAdd itCongr)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {A B : Type} {i j k : Nat} {C F X Y : Closed} {e : Program}
variable {m n p : T A} {x y : A} {P : A → Prop}

variable {a : T Unit} {u v : Nat → T A}

def body (a : T Unit) : FrontierResearch.Head.Body := ren (fun _ => none) a
def start (a : T Unit) (i : Nat) := state (body a) i
def mid (a : T Unit) (i : Nat) :=
  lam (sub (up (plug (FrontierResearch.Head.loop (body a))))
    (sub FrontierResearch.Head.insert (body a))) ·ₗ witness i

theorem first (a : T Unit) (i : Nat) : WeakHead.Head (start a i) (mid a i) :=
  .left .root

theorem second (a : T Unit) (i : Nat) :
    WeakHead.Head (mid a i) (useAt a (start a i)) := by
  have e : useAt a (start a i) = output (body a) (start a i) := by
    unfold output body useAt
    rw [subRen]; rfl
  rw [e]
  unfold output mid start state FrontierResearch.Head.tagged
  rw [← FrontierResearch.Head.compose]
  exact .root

theorem liftHead (d : WeakHead.Head m n) (r : A → B) : WeakHead.Head (ren r m) (ren r n) := by
  induction d with
  | left _ ih => exact .left ih
  | root => rw [contractRen]; exact .root

def power (a : T Unit) : Nat → T A → T A
  | 0, z => z
  | k+1, z => useAt a (power a k z)

theorem powerSub (a : T Unit) (k : Nat) (z : T A) (s : A → T B) :
    sub s (power a k z) = power a k (sub s z) := by
  induction k with
  | zero => rfl
  | succ _ ih => rw [power,FiniteSections.Tag.changed,ih,power]

def rest (a : T Unit) (k : Nat) (v : Nat → T A) : Nat → T A :=
  fun n => power a (n-k) (v n)

inductive Sim (a : T Unit) (i : Nat) : {A : Type} → T A → (Nat → T A) → Prop where
  | name {A : Type} (x : A) : Sim a i (var x) (fun _ => var x)
  | app {A : Type} {m n : T A} {u v : Nat → T A} :
      Sim a i m u → Sim a i n v → Sim a i (m ·ₗ n) (fun k => u k ·ₗ v k)
  | abs {A : Type} {m : T (Option A)} {u : Nat → T (Option A)} :
      Sim a i m u → Sim a i (lam m) (fun k => lam (u k))
  | fresh {A : Type} (k : Nat) (v : Nat → T A) :
      Sim a i (closedIn (start a i)) (rest a k v)
  | wait {A : Type} (k : Nat) (v : Nat → T A) :
      Sim a i (closedIn (mid a i)) (rest a k v)

theorem plain (m : T A) : Sim a i m (fun _ => m) := by
  induction m with
  | var => exact .name _
  | app _ _ l r => exact .app l r
  | lam _ ih => exact .abs ih

theorem mapRest (f : A → B) (a : T Unit) (k : Nat) (v : Nat → T A) :
    (fun n => ren f (rest a k v n)) = rest a k (fun n => ren f (v n)) := by
  funext n
  unfold rest
  rw [renAsSub,powerSub,← renAsSub]

theorem rename (h : Sim a i m u) (r : A → B) :
    Sim a i (ren r m) (fun k => ren r (u k)) := by
  induction h generalizing B with
  | name => exact .name _
  | app _ _ l r' => exact .app (l r) (r' r)
  | abs _ ih => exact .abs (ih (Option.map r))
  | fresh k v => rw [Basic.closedRen,mapRest]; exact .fresh _ _
  | wait k v => rw [Basic.closedRen,mapRest]; exact .wait _ _

theorem subRest (f : Nat → A → T B) (a : T Unit) (k : Nat) (v : Nat → T A) :
    (fun n => sub (f n) (rest a k v n)) = rest a k (fun n => sub (f n) (v n)) := by
  funext n
  exact powerSub _ _ _ _

theorem replace (h : Sim a i m u) {s : A → T B} {t : Nat → A → T B}
    (w : ∀ x, Sim a i (s x) (fun k => t k x)) :
    Sim a i (sub s m) (fun k => sub (t k) (u k)) := by
  induction h generalizing B with
  | name x => exact w x
  | app _ _ l r => exact .app (l w) (r w)
  | abs _ ih =>
    apply Sim.abs
    apply ih (t := fun k => up (t k))
    rintro (_ | x)
    · exact .name _
    · exact rename (w x) some
  | fresh => rw [closedSub,subRest]; exact .fresh _ _
  | wait => rw [closedSub,subRest]; exact .wait _ _

theorem emit (a : T Unit) (i k : Nat) (v : Nat → T A) :
    Sim a i (closedIn (useAt a (start a i)))
      (fun n => useAt a (rest a k v n)) := by
  rw [closedIn,useAt,renSub]
  exact replace (plain a) (t := fun n _ => rest a k v n) (fun _ => .fresh _ _)

def Later (u v : Nat → T A) := ∃ k, ∀ n, k ≤ n → Red (u n) (v n)

theorem Later.same (u : Nat → T A) : Later u u := ⟨0,fun _ _ => .refl⟩

theorem Later.join {w : Nat → T A} (h : Later u v) (d : Later v w) : Later u w := by
  obtain ⟨k,p⟩ := h
  obtain ⟨l,q⟩ := d
  exact ⟨max k l,fun n s => (p n (by omega)).trans (q n (by omega))⟩

theorem openCall (a : T Unit) (k : Nat) (v : Nat → T A) :
    Later (rest a k v) (fun n => useAt a (rest a (k+1) v n)) := by
  refine ⟨k+1,fun n d => ?_⟩
  unfold rest
  rw [show n-k = n-(k+1)+1 by omega,power]
  exact .refl

theorem redex {b : T (Option A)} {f : Nat → T (Option A)}
    (l : Sim a i b f) (r : Sim a i m v) :
    Sim a i (sub (plug m) b) (fun k => sub (plug (v k)) (f k)) := by
  apply replace l (t := fun k => plug (v k))
  rintro (_ | x)
  · exact r
  · exact .name _

theorem head (h : Sim a i m u) (p : WeakHead.Head m n) :
    ∃ v, Sim a i n v ∧ Later u v := by
  induction h with
  | name => cases p
  | abs => cases p
  | app l r ih _ =>
    cases p with
    | left d =>
      obtain ⟨v,g,k,t⟩ := ih d
      exact ⟨_,.app g r,k,fun j e => (t j e).app .refl⟩
    | root =>
      cases l with
      | abs t => exact ⟨_,redex t r,0,fun _ _ => .step (.root (.refl _) (.refl _)) .refl⟩
  | fresh k v =>
    cases p.det (liftHead (first a i) Empty.elim)
    exact ⟨_,.wait k v,.same _⟩
  | wait k v =>
    cases p.det (liftHead (second a i) Empty.elim)
    exact ⟨_,emit a i (k+1) v,openCall a k v⟩

theorem path (h : Sim a i m u) (p : WeakHead.Path m n) :
    ∃ v, Sim a i n v ∧ Later u v := by
  induction p generalizing u with
  | refl => exact ⟨_,h,.same _⟩
  | step r _ ih =>
    obtain ⟨_,s,t⟩ := head h r
    obtain ⟨_,w,v⟩ := ih s
    exact ⟨_,w,t.join v⟩

end FrontierResearch.GuardedOccurrences.Replay
