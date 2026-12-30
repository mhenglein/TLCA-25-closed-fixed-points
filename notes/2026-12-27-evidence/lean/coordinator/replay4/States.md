# States.lean

Historical Lean input for coordinator/replay4. See [scope and replay](../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
import FrontierResearch

/- C0, 27 December 2026. Can the two steps of parameter §19.3
use the indicated speed-zero halves under an arbitrary list binder?
We check the repair on those halves, no statement about exposure or
a bound on the number of fixed classes of a row. -/
namespace FrontierResearch.Repair
open T
variable {A B : Type}
local infixl:77 " •ₐ " => app

def snoc (s : B → T A) (a : T A) : Option B → T A
  | none => a
  | some i => s i
theorem takeLast {s : B → T A} {m : T (Option B)} {f : T A}
    (h : Beta f (sub s (lam m))) (a : T A) :
    Beta (f •ₐ a) (sub (snoc s a) m) := by
  refine (h.app .refl).trans ?_
  rw [sub]
  refine Beta.root.trans ?_
  rw [subSub]
  have e : (fun i => sub (plug a) (up s i)) = snoc s a := by
    funext x
    cases x with
    | none => rfl
    | some i => exact (subRen (s i) some (plug a)).trans (subId _)
  rw [e]
  exact .refl

def K (p q l e s d b i : T A) := q •ₐ p •ₐ q •ₐ l •ₐ e •ₐ s •ₐ d •ₐ b •ₐ i
def H (p q l e s d b i x t : T A) :=
  p •ₐ p •ₐ q •ₐ l •ₐ e •ₐ s •ₐ d •ₐ b •ₐ i •ₐ x •ₐ t
def Bn (p q l e s d b i x : T A) :=
  H p q l e s d b i x (K p q l e s d b i)
def rb (p q l e s d b i x t : T A) :=
  H p q l e s d b i (b •ₐ (e •ₐ i)) (Bn p q l e s d b (s •ₐ i) x •ₐ t)
def qb (p q l e s d b i : T A) :=
  Bn p q l e s d b (s •ₐ i) (b •ₐ (e •ₐ (d •ₐ i))) •ₐ K p q l e s d b i

def Rbody : T Empty :=
  lam (lam (lam (lam (lam (lam (lam (lam (lam (lam (rb (var (some (some (some (some (some (some (some (some (some (none))))))))))) (var (some (some (some (some (some (some (some (some (none)))))))))) (var (some (some (some (some (some (some (some (none))))))))) (var (some (some (some (some (some (some (none)))))))) (var (some (some (some (some (some (none))))))) (var (some (some (some (some (none)))))) (var (some (some (some (none))))) (var (some (some (none)))) (var (some (none))) (var (none))))))))))))
def R : T A := sub Empty.elim Rbody
theorem fireR (p q l e s d b i x t : T A) :
    Beta (R •ₐ p •ₐ q •ₐ l •ₐ e •ₐ s •ₐ d •ₐ b •ₐ i •ₐ x •ₐ t) (rb p q l e s d b i x t) := by
  have h0 : Beta (R : T A) (sub Empty.elim Rbody) := .refl
  unfold Rbody at h0
  have h1 := takeLast h0 p
  have h2 := takeLast h1 q
  have h3 := takeLast h2 l
  have h4 := takeLast h3 e
  have h5 := takeLast h4 s
  have h6 := takeLast h5 d
  have h7 := takeLast h6 b
  have h8 := takeLast h7 i
  have h9 := takeLast h8 x
  have h10 := takeLast h9 t
  exact h10

def Qbody : T Empty :=
  lam (lam (lam (lam (lam (lam (lam (lam (qb (var (some (some (some (some (some (some (some (none))))))))) (var (some (some (some (some (some (some (none)))))))) (var (some (some (some (some (some (none))))))) (var (some (some (some (some (none)))))) (var (some (some (some (none))))) (var (some (some (none)))) (var (some (none))) (var (none))))))))))
def Q : T A := sub Empty.elim Qbody
theorem fireQ (p q l e s d b i : T A) :
    Beta (Q •ₐ p •ₐ q •ₐ l •ₐ e •ₐ s •ₐ d •ₐ b •ₐ i) (qb p q l e s d b i) := by
  have h0 : Beta (Q : T A) (sub Empty.elim Qbody) := .refl
  unfold Qbody at h0
  have h1 := takeLast h0 p
  have h2 := takeLast h1 q
  have h3 := takeLast h2 l
  have h4 := takeLast h3 e
  have h5 := takeLast h4 s
  have h6 := takeLast h5 d
  have h7 := takeLast h6 b
  have h8 := takeLast h7 i
  exact h8

structure Controls (A : Type) where
  e : T A
  s : T A
  d : T A
  b : T A
  n : Nat → T A
  step : ∀ i, Beta (s •ₐ n i) (n (i+1))
def I : T A := lam (var none)
def g (c : Controls A) (i : Nat) := K R Q I c.e c.s c.d c.b (c.n i)
def f (c : Controls A) (i : Nat) (x t : T A) :=
  H R Q I c.e c.s c.d c.b (c.n i) (c.b •ₐ x) t
def one (c : Controls A) (i : Nat) (x : T A) := f c i x (g c i)
def push (c : Controls A) (i : Nat) (x t : T A) := one c (i+1) x •ₐ t
variable {c : Controls A} {o x y a : T A} {i : Nat}
theorem replace (c : Controls A) (i : Nat)
    {t u : T A} (h : Beta x y) (j : Beta t u) : Beta (f c i x t) (f c i y u) :=
  .app (.app .refl (.app .refl h)) j
theorem child (c : Controls A) (i : Nat) (h : Beta x y) :
    Beta (Bn R Q I c.e c.s c.d c.b (c.s •ₐ c.n i) (c.b •ₐ x))
      (one c (i+1) y) :=
  .app (.app (.app .refl (c.step i)) (.app .refl h)) (.app .refl (c.step i))
theorem front (d : Beta (c.e •ₐ c.n i) o) (x t : T A) :
    Beta (f c i x t) (f c i o (push c i x t)) :=
  (fireR R Q I c.e c.s c.d c.b (c.n i) (c.b •ₐ x) t).trans
    (replace c i d ((child c i .refl).app .refl))
theorem back (h : Beta (c.e •ₐ (c.d •ₐ c.n i)) o) :
    Beta (g c i) (push c i o (g c i)) :=
  (fireQ R Q I c.e c.s c.d c.b (c.n i)).trans
    (.app (child c i h) .refl)

inductive Forest (A : Type) where
  | nil
  | cons (x : T A) (children siblings : Forest A)
open Forest
def row (c : Controls A) (i : Nat) : Forest A → T A → T A
  | nil, t => t
  | cons x r v, t =>
    f c (i+1) x (row c (i+1) r (g c (i+1))) •ₐ row c i v t
def window (c : Controls A) (i : Nat) (x : T A) (w : Forest A) (t : T A) :=
  f c i x (row c i w t)
def Blank (o : T A) : Forest A → Prop
  | nil => True
  | cons x r v => Beta x o ∧ Blank o r ∧ Blank o v
theorem clear (ends : ∀ j, Beta (c.e •ₐ c.n j) o)
    (w : Forest A) (z : Blank o w) (i : Nat) (t : T A) :
    Beta (window c i o w t) (f c i o t) := by
  induction w generalizing i t with
  | nil => exact .refl
  | cons a r v ar av =>
    obtain ⟨eq, br, bv⟩ := z
    have ch := (replace c (i+1) eq
      (Beta.refl (m := row c (i+1) r (g c (i+1))))).trans
        (ar br (i+1) (g c (i+1)))
    have pq := (front (ends i) o (row c i v t)).symm
    exact (replace c i (Beta.refl (m := o)) (ch.app .refl)).trans
      (pq.trans (av bv i t))

theorem openAxis (ends : ∀ j, Beta (c.e •ₐ c.n j) o)
    (w : Forest A) (z : Blank o w) (h : Beta x o) (a : T A) :
    Beta (window c 0 x w (push c 0 a (g c 0))) (one c 0 a) :=
  (replace c 0 h .refl).trans
    ((clear ends w z 0 _).trans (front (ends 0) a _).symm)
theorem rowTail (c : Controls A) (i : Nat) (w : Forest A)
    {t u : T A} (h : Beta t u) : Beta (row c i w t) (row c i w u) := by
  induction w with
  | nil => exact h
  | cons a r s _ ih => exact .app .refl ih
theorem closedAxis (h : Beta (c.e •ₐ (c.d •ₐ c.n i)) o) (w : Forest A) (x : T A) :
    Beta (window c i x w (push c i o (g c i))) (window c i x w (g c i)) :=
  replace c i .refl (rowTail c i w (back h).symm)
#print axioms openAxis
#print axioms closedAxis
end FrontierResearch.Repair


```
