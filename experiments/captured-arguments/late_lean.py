"""Lean stdin tests for delayed powers, literal restart and one-source recoloring."""
print(r"""import FrontierResearch.Probes
import FrontierResearch.Recurrence
open FrontierResearch FrontierResearch.T
set_option autoImplicit false
namespace Late
local infixl:70 " ·ₗ " => T.app
variable {A B : Type} {m n i : Nat} {a b v w : T A}

-- A one-variable template, instantiated without leaving a redex.
abbrev Template := T Unit
def put (p : Template) (x : T A) : T A := sub (fun _ => x) p

theorem putSub (p : Template) (x : T A) (s : A → T B) :
    sub s (put p x) = put p (sub s x) :=
  subSub _ _ _

def times (g : T A → T A) : Nat → T A → T A
  | 0, x => x
  | n+1, x => g (times g n x)

theorem move (g : T A → T A) (n : Nat) (x : T A) :
    times g n (g x) = times g (n+1) x := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg g ih

-- P j is T_j(q) Q in the note. S is the literal successor body.
variable (P : Nat → Template) (S : Template)
def line (q : T A) (i : Nat) : Nat → T A → T A
  | 0, a => a
  | n+1, a => put (P i) q ·ₗ line q (i+1) n a

def D (a : T A) : T A :=
  lam (put (P 0) (var none) ·ₗ (ren some a ·ₗ put S (var none)))

def C (n : Nat) (a : T A) : T A :=
  lam (line P (var none) 0 n (ren some a))

theorem expose (q a : T A) :
    Red (D P S a ·ₗ q) (put (P 0) q ·ₗ (a ·ₗ put S q)) := by
  refine .step (.root (.refl _) (.refl _)) ?_
  simp only [sub,putSub,cancel,plug]
  exact .refl

theorem subLine (s : A → T B) (q a : T A) (i n : Nat) :
    sub s (line P q i n a) = line P (sub s q) i n (sub s a) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp only [line,sub,putSub,ih]

theorem runC (q a : T A) (n : Nat) : Red (C P n a ·ₗ q) (line P q 0 n a) := by
  refine .step (.root (.refl _) (.refl _)) ?_
  rw [subLine,cancel]
  exact .refl

theorem inside (q : T A) (i n : Nat) (h : Red a b) :
    Red (line P q i n a) (line P q i n b) := by
  induction n generalizing i with
  | zero => exact h
  | succ n ih => exact .app .refl (ih (i+1))

-- Local test equations. All later uses are on literal terms.
def Step (m : Nat) (q : T A) :=
  ∀ i, i < m → Red (put (P i) (put S q)) (put (P (i+1)) q)
def Finish (m : Nat) (q z : T A) :=
  ∀ r, Red (put (P m) (put S q) ·ₗ r) z
def EmptyTest (n : Nat) (q : T A) :=
  ∀ i, i < n → ∀ r, Red (put (P i) q ·ₗ r) r

theorem shiftLine (q a : T A) (s : Step P S m q) (k : i+n ≤ m) :
    Red (line P (put S q) i n a) (line P q (i+1) n a) := by
  induction n generalizing i with
  | zero => exact .refl
  | succ n ih => exact .app (s i (by omega)) (ih (by omega))

theorem dropTail (q a z : T A) (s : Step P S m q) (u : Finish P S m q z)
    (k : i+n = m) :
    Red (line P (put S q) i (n+1) a) (line P q (i+1) n z) := by
  induction n generalizing i with
  | zero =>
    have : i = m := k
    subst i
    exact u a
  | succ n ih => exact .app (s i (by omega)) (ih (by omega))

theorem emptyLine (q a : T A) (u : EmptyTest P m q) (k : i+n ≤ m) :
    Red (line P q i n a) a := by
  induction n generalizing i with
  | zero => exact .refl
  | succ n ih => exact (u i (by omega) _).trans (ih (by omega))

theorem initialValue (q a : T A) (u : EmptyTest P n q) :
    Red (C P n a ·ₗ q) a :=
  (runC P _ _ _).trans (emptyLine P _ _ u (by omega))

theorem recreate (a z : T A) (s : Step P S m (var (none : Option A)))
    (u : Finish P S m (var none) (ren some z)) :
    Red (D P S (C P (m+1) a)) (C P (m+1) z) := by
  apply Red.lam
  apply Red.app Red.refl
  have h : ren some (C P (m+1) a) = C P (m+1) (ren some a) := by
    unfold C
    rw [ren]
    have e : ∀ {A B : Type} (f : A → B) (n i : Nat) (q a : T A),
        ren f (line P q i n a) = line P (ren f q) i n (ren f a) := by
      intro A B f n
      induction n with
      | zero => intros; rfl
      | succ n ih =>
        intro i q a
        simp only [line,ren,put,renSub,ih]
    rw [e,renRen,renRen]
    rfl
  rw [h]
  exact (runC P _ _ _).trans (dropTail P S _ _ _ s u (Nat.zero_add m))

theorem readAll (q a : T A) (s : ∀ t : T A, Step P S m t) (k : n ≤ m+1) :
    Red (times (D P S) n a ·ₗ q) (line P q 0 n (a ·ₗ times (put S) n q)) := by
  induction n generalizing q with
  | zero => exact .refl
  | succ n ih =>
    apply (expose P S _ _).trans
    apply Red.app .refl
    apply (ih (put S q) (by omega)).trans
    rw [move]
    exact shiftLine P S q _ (s q) (by omega)

theorem index (q a : T A) (s : ∀ t : T A, Step P S m t)
    (u : EmptyTest P (m+1) q) (k : n ≤ m+1) :
    Red (times (D P S) n a ·ₗ q) (a ·ₗ times (put S) n q) := by
  exact (readAll P S _ _ s k).trans (emptyLine P _ _ u (by omega))

theorem renD (f : A → B) (a : T A) :
    ren f (D P S a) = D P S (ren f a) := by
  simp only [D,ren,put,renSub,renRen]
  rfl

theorem renTimes (f : A → B) (n : Nat) (a : T A) :
    ren f (times (D P S) n a) = times (D P S) n (ren f a) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [times,renD,ih,times]

theorem prefixPath (a : T A) (s : ∀ t : T (Option A), Step P S m t) (k : n ≤ m) :
    Red (times (D P S) (n+1) a)
        (lam (line P (var none) 0 (n+1) (ren some a ·ₗ times (put S) (n+1) (var none)))) := by
  rw [times,D,renTimes]
  apply Red.lam
  apply Red.app Red.refl
  apply (readAll P S _ _ s (by omega)).trans
  rw [move]
  exact shiftLine P S _ _ (s _) (by omega)

theorem cutoff (a z : T A) (s : ∀ t : T (Option A), Step P S m t)
    (u : Finish P S m (var none) (ren some z)) :
    Red (times (D P S) (m+2) a) (C P (m+1) z) := by
  rw [times,D,renTimes]
  apply Red.lam
  apply Red.app Red.refl
  apply (readAll P S _ _ s (by omega)).trans
  exact dropTail P S _ _ _ (s _) u (by omega)

def N (zero x : T A) : T A :=
  lam ((var none ·ₗ ren some zero) ·ₗ (ren some x ·ₗ D P S (var none)))

def nest (a : T A) (t : T A) : Nat → T A → T A
  | 0, x => x
  | n+1, x => (a ·ₗ t) ·ₗ nest a (put S t) n x

theorem subD (r : A → T B) (a : T A) :
    sub r (D P S a) = D P S (sub r a) := by
  simp only [D,sub,putSub,subRen,renSub]
  rfl

theorem exposeN (z x a : T A) :
    Red (N P S z x ·ₗ a) ((a ·ₗ z) ·ₗ (x ·ₗ D P S a)) := by
  refine .step (.root (.refl _) (.refl _)) ?_
  simp only [sub,subD,cancel,plug]
  exact .refl

theorem renameN (f : A → B) (z x : T A) (n : Nat) :
    ren f (times (N P S z) n x) = times (N P S (ren f z)) n (ren f x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [times,times,N,N]
    simp only [ren,renD,renRen]
    rw [← ih,renRen]
    rfl

theorem offset (z x a : T A) (s : ∀ t : T A, Step P S m t)
    (u : EmptyTest P (m+1) z) (k : i+n ≤ m+2) :
    Red (times (N P S z) n x ·ₗ times (D P S) i a)
        (nest S a (times (put S) i z) n (x ·ₗ times (D P S) (i+n) a)) := by
  induction n generalizing i with
  | zero => exact .refl
  | succ n ih =>
    apply (exposeN P S _ _ _).trans
    apply Red.app (index P S _ _ s u (by omega))
    have h := ih (i:=i+1) (by omega)
    rw [show i+1+n=i+(n+1) by omega] at h
    exact h

theorem underBinder (z x : T A) (s : ∀ t : T (Option A), Step P S m t)
    (u : EmptyTest P (m+1) (ren some z)) (k : n ≤ m+1) :
    Red (times (N P S z) (n+1) x)
        (lam (nest S (var none) (ren some z) (n+1)
          (ren some x ·ₗ times (D P S) (n+1) (var none)))) := by
  rw [times,N,renameN]
  apply Red.lam
  apply Red.app Red.refl
  have h := offset P S (i:=1) (n:=n) (ren some z) (ren some x) (var none) s u (by omega)
  rw [Nat.add_comm 1] at h
  exact h

theorem changeEnd (q t : T A) (n : Nat) (h : Red a b) :
    Red (nest S q t n a) (nest S q t n b) := by
  induction n generalizing t with
  | zero => exact h
  | succ n ih => exact .app .refl (ih _)

theorem lastStage (z x g : T A) (s : ∀ t : T (Option A), Step P S m t)
    (ss : ∀ t : T (Option (Option A)), Step P S m t)
    (u : EmptyTest P (m+1) (ren some z)) (f : Finish P S m (var none) (ren some (ren some g))) :
    Red (times (N P S z) (m+2) x)
        (lam (nest S (var none) (ren some z) (m+2)
          (ren some x ·ₗ C P (m+1) (ren some g)))) := by
  apply (underBinder P S z x s u (Nat.le_refl _)).trans
  exact .lam (changeEnd S _ _ _ (.app .refl (cutoff P S _ _ ss f)))

theorem restart (z x h g : T A)
    (s : Step P S m (var (none : Option A))) (u : EmptyTest P (m+1) z)
    (f : Finish P S m (var none) (ren some g)) :
    Red (N P S z x ·ₗ C P (m+1) h) (h ·ₗ (x ·ₗ C P (m+1) g)) :=
  (exposeN P S _ _ _).trans (.app (initialValue P z h u)
    (.app .refl (recreate P S h g s f)))

-- Recoloring a normal endpoint. We only need the endpoint's linearity,
-- given the actual path obtained from the two cuts.
variable {J V U : Type}

theorem both {u v x y : T A} (h : u = v) (e : x = y) : app u x = app v y := by
  rw [h,e]

def upCost (w : A → Nat) : Option A → Nat
  | none => 0
  | some x => w x

def weight {A : Type} (w : A → Nat) : T A → Nat
  | var x => w x
  | app l r => weight w l + weight w r
  | lam b => weight (upCost w) b

theorem freeLift {s : A → T U} {t : B → T U} {r : A → B} {w : B → Nat}
    (a : ∀ j, w (r j) = 0 → s j = t (r j)) :
    ∀ j, upCost w (Option.map r j) = 0 → up s j = up t (Option.map r j) := by
  rintro (_|x) h
  · rfl
  · exact congrArg (ren some) (a x h)

theorem noneUsed (a : T A) (r : A → B) (w : B → Nat) (h : weight w (ren r a) = 0)
    (s : A → T U) (t : B → T U) (e : ∀ j, w (r j) = 0 → s j = t (r j)) :
    sub s a = sub t (ren r a) := by
  induction a generalizing B U with
  | var => exact e _ h
  | lam _ ih => exact congrArg T.lam (ih _ _ h _ _ (freeLift e))
  | app l r f g =>
    rw [ren,weight] at h
    exact both (f _ _ (by omega) _ _ e) (g _ _ (by omega) _ _ e)

theorem single (a : T A) (r : A → B) (w : B → Nat) (h : weight w (ren r a) = 1) :
    ∃ i, w (r i) = 1 ∧ ∀ {U : Type} (s : A → T U) (t : B → T U),
      (∀ j, w (r j) = 0 → s j = t (r j)) → s i = t (r i) → sub s a = sub t (ren r a) := by
  induction a generalizing B with
  | var x => exact ⟨x,h,fun _ _ _ k => k⟩
  | lam _ ih =>
    obtain ⟨i,v,d⟩ := ih (Option.map r) (upCost w) h
    cases i with
    | none => cases v
    | some i =>
      refine ⟨i,v,?_⟩
      intro U s t e u
      exact congrArg T.lam (d _ _ (freeLift e) (congrArg (ren some) u))
  | app l u f g =>
    rw [ren,weight] at h
    by_cases d : weight w (ren r l) = 0
    · obtain ⟨i,v,a⟩ := g r w (by omega)
      refine ⟨i,v,?_⟩
      intro U s t e j
      exact both (noneUsed _ _ _ d _ _ e) (a _ _ e j)
    · obtain ⟨i,v,a⟩ := f r w (by omega)
      refine ⟨i,v,?_⟩
      intro U s t e j
      exact both (a _ _ e j) (noneUsed _ r w (by omega) _ _ e)

def fold : Sum A J → Option J
  | .inl _ => none
  | .inr j => some j

def cost : Option J → Nat
  | none => 1
  | some _ => 0

theorem oneSource {M : T (Sum A J)} {L : Template}
    (path : Red (ren fold M) (ren (fun _ => none) L))
    (lin : weight (cost (J:=J)) (ren (fun _ => none) L) = 1) :
    ∃ i : A, ∀ {U : Type} (s : Sum A J → T U),
      Red (sub s M) (put L (s (.inl i))) := by
  obtain ⟨k,p,h⟩ := Recurrence.unrename M path
  rw [h] at lin
  obtain ⟨i,v,b⟩ := single k _ cost lin
  cases i with
  | inr => cases v
  | inl i =>
    refine ⟨i,?_⟩
    intro U s
    let t : Option J → T U
      | none => s (.inl i)
      | some j => s (.inr j)
    have e : ∀ j, cost (fold j) = 0 → s j = t (fold j) := by
      rintro (x|j) h
      · cases h
      · rfl
    have m := b s t e rfl
    rw [← h,subRen] at m
    apply (Probes.subRed s p).trans
    rw [m]
    exact .refl

theorem fixedPower (f a : T A) (p : Nat) (h : Beta (f ·ₗ a) a) :
    Beta (times (app f) p a) a := by
  induction p with
  | zero => exact .refl
  | succ p ih => exact (Beta.app .refl ih).trans h

theorem stabilizes {M : T (Sum A J)} {L : Template} (s : Sum A J → T V)
    (f y : T V) (p d : Nat)
    (path : Red (ren fold M) (ren (fun _ => none) L))
    (lin : weight (cost (J:=J)) (ren (fun _ => none) L) = 1)
    (left : ∀ b, Beta (put L b) (times (app f) p b))
    (right : Beta (times (app f) d y) (sub s M))
    (fixed : ∀ i, Beta (f ·ₗ s (.inl i)) (s (.inl i))) :
    Beta (times (app f) (d+1) y) (times (app f) d y) := by
  obtain ⟨i,h⟩ := oneSource path lin
  have u := ((right.trans (h s).sound).trans (left _)).trans (fixedPower f _ p (fixed i))
  exact ((Beta.app .refl u).trans (fixed i)).trans u.symm

#print axioms putSub
#print axioms move
#print axioms expose
#print axioms subLine
#print axioms runC
#print axioms inside
#print axioms shiftLine
#print axioms dropTail
#print axioms emptyLine
#print axioms initialValue
#print axioms recreate
#print axioms readAll
#print axioms index
#print axioms renD
#print axioms renTimes
#print axioms prefixPath
#print axioms cutoff
#print axioms subD
#print axioms exposeN
#print axioms renameN
#print axioms offset
#print axioms underBinder
#print axioms changeEnd
#print axioms lastStage
#print axioms restart
#print axioms both
#print axioms freeLift
#print axioms noneUsed
#print axioms single
#print axioms oneSource
#print axioms fixedPower
#print axioms stabilizes
end Late
""")
