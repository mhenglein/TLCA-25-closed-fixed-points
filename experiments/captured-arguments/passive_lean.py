"""Can development cross variable boundaries and still give an exact final filling?"""
print(r"""import FrontierResearch.JoinCost.Expose
import FrontierResearch.OpenLabels.Fill

open FrontierResearch FrontierResearch.T FrontierResearch.Bohm
open FrontierResearch.Recurrence FrontierResearch.OpenLabels.Fill FrontierResearch.FastestPoint.Development
set_option autoImplicit false
namespace Passive
variable {A B : Type} {m n p q : T A} {s : A → Option Closed} {t : B → Option Closed}

-- Only the operator of an application is restricted. lift protects bound names.
def Clear : {A : Type} → (A → Option Closed) → T A → Prop
  | _, _, var _ => True
  | _, s, lam a => Clear (lift s) a
  | _, s, app u v => (∀ a, u = var a → s a = none) ∧ Clear s u ∧ Clear s v

def Passive (s : A → Option Closed) (m : T A) := ∀ u, Red m u → Clear s u

-- Adapt the relations of OpenLabels.Fill to arbitrary closed values.
inductive Paint : {A : Type} → (A → Option Closed) → T A → T A → Prop where
  | v {A : Type} {s : A → Option Closed} {a : A} : s a = none → Paint s (var a) (var a)
  | mark {A : Type} {s : A → Option Closed} {a : A} {X Y : Closed} :
      s a = some X → Red X Y → Paint s (var a) (closedIn Y)
  | ap {A : Type} {s : A → Option Closed} {m n p q : T A} :
      Paint s m n → Paint s p q → Paint s (app m p) (app n q)
  | abs {A : Type} {s : A → Option Closed} {m n : T (Option A)} :
      Paint (lift s) m n → Paint s (lam m) (lam n)

theorem rename (h : Paint s m n) (r : A → B) (e : ∀ x, t (r x) = s x) :
    Paint t (ren r m) (ren r n) := by
  induction h generalizing B with
  | v g => exact .v ((e _).trans g)
  | mark g p =>
    rw [renClosed]
    exact .mark ((e _).trans g) p
  | ap _ _ l k => exact .ap (l _ e) (k _ e)
  | abs _ ih =>
    apply Paint.abs
    exact ih _ (fun x => by cases x with
      | none => rfl
      | some x => exact e x)

theorem subst (h : Paint s m n) {f g : A → T B}
    (plain : ∀ a, s a = none → Paint t (f a) (g a))
    (kept : ∀ a X, s a = some X → ∃ b, f a = var b ∧ t b = some X) :
    Paint t (sub f m) (sub g n) := by
  induction h generalizing B with
  | v e => exact plain _ e
  | mark e p =>
    obtain ⟨_,w,k⟩ := kept _ _ e
    rw [sub,w,closedSub]
    exact .mark k p
  | ap _ _ l r => exact .ap (l plain kept) (r plain kept)
  | abs _ ih =>
    apply Paint.abs
    apply ih
    · intro a e
      cases a with
      | none => exact .v rfl
      | some x => exact rename (plain x e) some (fun _ => rfl)
    · intro a X e
      cases a with
      | none => cases e
      | some x =>
        obtain ⟨b,w,k⟩ := kept x X e
        exact ⟨some b,by rw [up,w]; rfl,k⟩

theorem contract {a b : T (Option A)} (h : Paint (lift s) a b) (k : Paint s m n) :
    Paint s (sub (plug m) a) (sub (plug n) b) := by
  apply subst h
  · intro x e
    cases x with
    | none => exact k
    | some => exact .v e
  · intro x X e
    cases x with
    | none => cases e
    | some x => exact ⟨x,rfl,e⟩

theorem binder {b : T (Option A)} (h : Paint s m (lam b))
    (clean : ∀ a, m = var a → s a = none) :
    ∃ a, m = lam a ∧ Paint (lift s) a b := by
  generalize e : lam b = k at h
  cases h with
  | abs f => cases e; exact ⟨_,rfl,f⟩
  | mark k _ => rw [clean _ rfl] at k; cases k
  | _ => cases e

-- For a single round the restriction need hold only at its start.
theorem pullStep (h : Paint s m n) (c : Clear s m) (a : Par n p) :
    ∃ u, Par m u ∧ Paint s u p := by
  induction h with
  | v k => cases a; exact ⟨_,.var _,.v k⟩
  | mark k r =>
    obtain ⟨_,u,rfl⟩ := unrenameStep _ a
    exact ⟨_,.var _,.mark k (r.trans (.step u .refl))⟩
  | abs _ ih =>
    cases a with
    | lam g =>
      obtain ⟨_,v,w⟩ := ih c g
      exact ⟨_,.lam v,.abs w⟩
  | ap l _ ih jh =>
    rw [Clear] at c
    cases a with
    | app b d =>
      obtain ⟨_,v,w⟩ := ih c.2.1 b
      obtain ⟨_,u,f⟩ := jh c.2.2 d
      exact ⟨_,.app v u,.ap w f⟩
    | root b d =>
      obtain ⟨_,rfl,_⟩ := binder l c.1
      obtain ⟨_,v,w⟩ := ih c.2.1 (.lam b)
      obtain ⟨_,u,f⟩ := jh c.2.2 d
      cases v with
      | lam v =>
        cases w with
        | abs z => exact ⟨_,.root v u,contract z f⟩

theorem pull (h : Paint s m n) (c : Passive s m) (a : Red n p) :
    ∃ u, Red m u ∧ Paint s u p := by
  induction a generalizing m with
  | refl => exact ⟨_,.refl,h⟩
  | step f _ ih =>
    obtain ⟨_,l,k⟩ := pullStep h (c _ .refl) f
    obtain ⟨_,r,g⟩ := ih k (fun _ w => c _ (.step l w))
    exact ⟨_,.step l r,g⟩

-- Complete development, arbitrary simultaneous instantiation.
theorem commute {f : A → T B} (u : T A) (c : Clear s u)
    (plain : ∀ x, s x = none → Factor.absHead (f x) = false) :
    dev (sub f u) = sub (fun x => dev (f x)) (dev u) := by
  induction u generalizing B with
  | var => rfl
  | lam b ih =>
    have a : ∀ x, lift s x = none → Factor.absHead (up f x) = false := by
      rintro (_|x) h
      · rfl
      · have d := plain x h
        rw [up]
        cases e : f x <;> first | rfl | rw [e] at d; cases d
    rw [sub,dev,dev,sub,ih c a,JoinCost.Expose.upDev]
  | app u v l r =>
    rw [Clear] at c
    have i := l c.2.1 plain
    have j := r c.2.2 plain
    cases u with
    | var x =>
      simp only [sub,dev]
      have p := plain x (c.1 x rfl)
      cases e : f x with
      | var => simp only [dev,j]
      | app => simp only [dev,j]
      | lam => rw [e] at p; cases p
    | app =>
      simp only [sub,dev] at i ⊢
      rw [i,j]
    | lam =>
      simp only [sub,dev] at i ⊢
      rw [contractSub,j,T.lam.inj i]

#print axioms pullStep
#print axioms pull
#print axioms commute
end Passive

namespace Pending
-- none = I, some k = P_k. Project the head and its normal arguments.
inductive Head where
  | init
  | wait
  | last : Nat → Head

abbrev Letters := List (Option Nat)
def tail (n k : Nat) : Letters := List.replicate n none ++ [some k, none]
inductive Stage : Nat → Head → Letters → Prop where
  | initial (k) : Stage k .init (some k :: tail k k)
  | before (k n) : n ≤ k → Stage k .wait (tail n k)
  | after (k) : Stage k (.last k) [none]

theorem unique {n m i j : Nat} {u : Letters}
    (e : tail n i ++ u = tail m j) : i = j ∧ u = [] := by
  induction n generalizing m with
  | zero => cases m <;> simp [tail,List.replicate_succ] at e ⊢; exact e
  | succ n ih =>
    cases m with
    | zero => simp [tail,List.replicate_succ] at e
    | succ m =>
      simp only [tail,List.replicate_succ,List.cons_append,List.cons.injEq] at e
      exact ih e.2

theorem prefixFree {i j : Nat} {h : Head} {a u : Letters}
    (s : Stage i h a) (t : Stage j h (a ++ u)) : i = j ∧ u = [] := by
  generalize e : a ++ u = b at t
  cases s <;> cases t
  · simp only [List.cons_append,List.cons.injEq] at e
    exact unique e.2
  · exact unique e
  · simp at e; exact ⟨rfl,e⟩

#print axioms prefixFree
end Pending

namespace Exceptions
open FrontierResearch.OpenLabels.Fill
variable {A B : Type} {m n p q : T A} {s : A → Option Closed} {t : B → Option Closed}

def Headed (s : A → Option Closed) : T A → Prop
  | var a => ∃ X, s a = some X
  | app l _ => Headed s l
  | lam _ => False

-- An exception is any replacement in scope of a nonempty marked spine.
-- No deadness premise here. The liveness argument in the note uses it separately.
inductive Match : {A : Type} → (A → Option Closed) → T A → T A → Prop where
  | v {A : Type} {s : A → Option Closed} {a : A} : s a = none → Match s (var a) (var a)
  | atSite {A : Type} {s : A → Option Closed} {a : A} {X : Closed} :
      s a = some X → Match s (var a) (closedIn X)
  | lost {A : Type} {s : A → Option Closed} {l r w : T A} :
      Headed s l → Match s (app l r) w
  | ap {A : Type} {s : A → Option Closed} {m n p q : T A} :
      Match s m n → Match s p q → Match s (app m p) (app n q)
  | abs {A : Type} {s : A → Option Closed} {m n : T (Option A)} :
      Match (lift s) m n → Match s (lam m) (lam n)

theorem headRen (h : Headed s m) (r : A → B) (e : ∀ x, t (r x) = s x) :
    Headed t (ren r m) := by
  induction m with
  | var x => rw [ren,Headed,e]; exact h
  | app _ _ ih _ => exact ih h r e
  | lam => exact False.elim h

theorem rename (h : Match s m n) (r : A → B) (e : ∀ x, t (r x) = s x) :
    Match t (ren r m) (ren r n) := by
  induction h generalizing B with
  | v g => exact .v ((e _).trans g)
  | atSite g =>
    rw [renClosed]
    exact .atSite ((e _).trans g)
  | lost h => exact .lost (headRen h r e)
  | ap _ _ l k => exact .ap (l _ e) (k _ e)
  | abs _ ih =>
    apply Match.abs
    exact ih _ (fun x => by cases x with
      | none => rfl
      | some x => exact e x)

theorem headSub {f : A → T B} (h : Headed s m)
    (kept : ∀ a X, s a = some X → ∃ b, f a = var b ∧ t b = some X) :
    Headed t (sub f m) := by
  induction m with
  | var x =>
    obtain ⟨_,k⟩ := h
    obtain ⟨_,p,q⟩ := kept _ _ k
    rw [sub,p,Headed]
    exact ⟨_,q⟩
  | app _ _ ih _ => exact ih h kept
  | lam => exact False.elim h

theorem subst (h : Match s m n) {f g : A → T B}
    (plain : ∀ a, s a = none → Match t (f a) (g a))
    (kept : ∀ a X, s a = some X → ∃ b, f a = var b ∧ t b = some X) :
    Match t (sub f m) (sub g n) := by
  induction h generalizing B with
  | v e => exact plain _ e
  | atSite e =>
    obtain ⟨_,w,k⟩ := kept _ _ e
    rw [sub,w,closedSub]
    exact .atSite k
  | lost h => exact .lost (headSub h kept)
  | ap _ _ l r => exact .ap (l plain kept) (r plain kept)
  | abs _ ih =>
    apply Match.abs
    apply ih
    · intro a e
      cases a with
      | none => exact .v rfl
      | some x => exact rename (plain x e) some (fun _ => rfl)
    · intro a X e
      cases a with
      | none => cases e
      | some x =>
        obtain ⟨b,w,k⟩ := kept x X e
        exact ⟨some b,by rw [up,w]; rfl,k⟩

theorem contract {a b : T (Option A)} (h : Match (lift s) a b) (k : Match s m n) :
    Match s (sub (plug m) a) (sub (plug n) b) := by
  apply subst h
  · intro x e
    cases x with
    | none => exact k
    | some => exact .v e
  · intro x X e
    cases x with
    | none => cases e
    | some x => exact ⟨x,rfl,e⟩

def advance (s : A → Option Closed) (a : A) := (s a).map dev
theorem under (s : A → Option Closed) : advance (lift s) = lift (advance s) := by
  funext a
  cases a <;> rfl

theorem headDev (h : Headed s m) : Headed (advance s) (dev m) := by
  induction m with
  | var x =>
    obtain ⟨_,p⟩ := h
    simp [Headed,advance,dev,p]
  | app a _ ih _ =>
    have e := ih h
    cases a with
    | var => exact e
    | app => exact e
    | lam => exact False.elim h
  | lam => exact False.elim h

theorem shield (h : Headed s m) (p q : T A) :
    Match (advance s) (dev (app m p)) q := by
  have d := headDev h
  cases m with
  | var => exact .lost d
  | app => exact .lost d
  | lam => exact False.elim h

theorem synchronize (h : Match s m n) : Match (advance s) (dev m) (dev n) := by
  induction h with
  | v g => exact .v (by simp [advance,g])
  | atSite g =>
    rw [closedIn,devRen]
    exact .atSite (by simp [advance,g])
  | lost h => exact shield h _ _
  | abs _ ih =>
    rw [under] at ih
    exact .abs ih
  | ap l _ ih jh =>
    cases l with
    | v => exact .ap ih jh
    | atSite g => exact shield (by exact ⟨_,g⟩) _ _
    | @lost _ _ l r w h => exact shield (m := app l r) h _ _
    | ap => exact .ap ih jh
    | abs =>
      cases ih with
      | abs k => exact contract k jh

def fill (s : A → Option Closed) (x : A) : T A :=
  match s x with
  | none => var x
  | some X => closedIn X

theorem upFill (s : A → Option Closed) : up (fill s) = fill (lift s) := by
  funext a
  cases a with
  | none => rfl
  | some x =>
    rw [up,fill,fill,lift]
    cases s x with
    | none => rfl
    | some u => exact renClosed u _

theorem noSpine (c : Passive.Clear s (app m n)) (h : Headed s m) : False := by
  induction m with
  | var x =>
    obtain ⟨u,k⟩ := h
    rw [Passive.Clear] at c
    rw [c.1 _ rfl] at k
    cases k
  | app _ _ ih _ => rw [Passive.Clear] at c; exact ih c.2.1 h
  | lam => exact h

theorem recover (h : Match s m n) (c : Passive.Clear s m) : n = sub (fill s) m := by
  induction h with
  | v g => simp [sub,fill,g]
  | atSite g => simp [sub,fill,g]
  | lost h => exact (noSpine c h).elim
  | ap _ _ ih jh =>
    rw [Passive.Clear] at c
    rw [sub,ih c.2.1,jh c.2.2]
  | abs _ ih => rw [sub,upFill,ih c]

theorem initial (m : T A) : Match s m (sub (fill s) m) := by
  induction m with
  | var x =>
    rw [sub,fill]
    cases e : s x with
    | none => exact .v e
    | some u => exact .atSite e
  | lam _ ih =>
    rw [sub,upFill]
    exact .abs ih
  | app _ _ ih jh => exact .ap ih jh

def iter {V : Type _} (f : V → V) : Nat → V → V
  | 0, x => x
  | i+1, x => f (iter f i x)

theorem histories (m : T A) (s : A → Option Closed) (i : Nat) :
    Match (iter advance i s) (iter dev i m) (iter dev i (sub (fill s) m)) := by
  induction i with
  | zero => exact initial m
  | succ _ ih => exact synchronize ih

-- Only the final open development is required to be clear.
theorem exactAfter (m : T A) (s : A → Option Closed) (i : Nat)
    (c : Passive.Clear (iter advance i s) (iter dev i m)) :
    iter dev i (sub (fill s) m) = sub (fill (iter advance i s)) (iter dev i m) :=
  recover (histories m s i) c

#print axioms synchronize
#print axioms recover
#print axioms histories
#print axioms exactAfter
end Exceptions
""")
