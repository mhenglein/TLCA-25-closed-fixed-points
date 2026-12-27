# Transfer.lean

Historical Lean input for hourly/20261227-0220/central. See [scope and replay](../../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
namespace Transfer
open Origin
-- hot is true only for the fresh letter directly at this word's top
-- level. trace keeps only top-level R brackets with the charge of
-- their contents and the direct hot-bit of those contents.
structure Lab where
  hot : Bool
  trace : W

def glue (a b : Lab) : Lab := ⟨a.hot || b.hot, a.trace ++ b.trace⟩
def emit (a : Lab) (n : Nat) : Lab := ⟨false,[(n,a.hot)]⟩
-- An A prefix has no projected R token and encloses all its own letters.

inductive Tree where
  | v (w : Lab) (i : Nat)
  | lam (w : Lab) (body : Tree)
  | app (w : Lab) (fn arg : Tree)
open Tree

def put (a : Lab) : Tree → Tree
  | v w i => v (glue a w) i
  | lam w t => lam (glue a w) t
  | app w f t => app (glue a w) f t

def lift (n d : Nat) : Tree → Tree
  | v w i => v w (if i < d then i else i+n)
  | lam w t => lam w (lift n (d+1) t)
  | app w f t => app w (lift n d f) (lift n d t)

def sub (x : Tree) (d : Nat) : Tree → Tree
  | v w i => if i=d then put w (lift d 0 x) else v w (if i < d then i else i-1)
  | lam w t => lam w (sub x (d+1) t)
  | app w f t => app w (sub x d f) (sub x d t)

-- Allow arbitrary charges on newly created tokens.
inductive Red : Tree → Tree → Prop
 | beta (a b : Lab) (f x : Tree) (n : Nat) :
    Red (app a (lam b f) x) (put (glue a (emit b n)) (sub x 0 f))
 | under {f g : Tree} (a : Lab) : Red f g → Red (lam a f) (lam a g)
 | left {f g : Tree} (a : Lab) (x : Tree) : Red f g → Red (app a f x) (app a g x)
 | right {f g : Tree} (a : Lab) (x : Tree) : Red f g → Red (app a x f) (app a x g)
inductive Star : Tree → Tree → Prop
 | refl (a : Tree) : Star a a
 | snoc {a b c : Tree} : Star a b → Red b c → Star a c

variable {H : List (List Nat)}
def Valid (H : List (List Nat)) (w : Lab) := w.hot=false ∧ Generated H w.trace
def OK (H : List (List Nat)) : Tree → Prop
 | v w _ => Valid H w
 | lam w t => Valid H w ∧ OK H t
 | app w f x => Valid H w ∧ OK H f ∧ OK H x

theorem merge {a b : Lab} (ha : Valid H a) (hb : Valid H b) : Valid H (glue a b) :=
  ⟨by simp [glue,ha.1,hb.1], .cat ha.2 hb.2⟩

theorem cleanR {a : Lab} (ha : Valid H a) (n : Nat) : Valid H (emit a n) :=
  ⟨rfl, .blank _ (by simp [emit,ha.1])⟩

theorem pref {a : Lab} (ha : Valid H a) {t : Tree} (h : OK H t) : OK H (put a t) := by
  cases t with
  | v => exact merge ha h
  | lam => exact ⟨merge ha h.1,h.2⟩
  | app => exact ⟨merge ha h.1,h.2⟩

theorem raiseAll (n d : Nat) {t : Tree} (h : OK H t) : OK H (lift n d t) := by
  induction t generalizing d with
  | v => exact h
  | lam _ _ ih => exact ⟨h.1,ih _ h.2⟩
  | app _ _ _ a b => exact ⟨h.1,a _ h.2.1,b _ h.2.2⟩

theorem insert {x : Tree} (hx : OK H x) (d : Nat) {t : Tree} (h : OK H t) :
    OK H (sub x d t) := by
  induction t generalizing d with
  | v w i =>
    simp only [sub]; split
    · exact pref h (raiseAll _ _ hx)
    · exact h
  | lam _ _ ih => exact ⟨h.1,ih _ h.2⟩
  | app _ _ _ a b => exact ⟨h.1,a _ h.2.1,b _ h.2.2⟩

theorem advance {x y : Tree} (s : Red x y) (h : OK H x) : OK H y := by
  induction s with
  | beta a b f x n =>
    exact pref (merge h.1 (cleanR h.2.1.1 n)) (insert h.2.2 0 h.2.1.2)
  | under _ _ ih => exact ⟨h.1,ih h.2⟩
  | left _ _ _ ih => exact ⟨h.1,ih h.2.1,h.2.2⟩
  | right _ _ _ ih => exact ⟨h.1,h.2.1,ih h.2.2⟩

theorem transfer {x y : Tree} (s : Star x y) (h : OK H x) : OK H y := by
  induction s with
  | refl => exact h
  | snoc _ r ih => exact advance r ih
#print axioms transfer

inductive Has (w : Lab) : Tree → Prop
 | token (i : Nat) : Has w (v w i)
 | binder (t : Tree) : Has w (lam w t)
 | application (u v : Tree) : Has w (app w u v)
 | deeper {t : Tree} (u : Lab) : Has w t → Has w (lam u t)
 | lhs {t : Tree} (u : Lab) (x : Tree) : Has w t → Has w (app u t x)
 | rhs {t : Tree} (u : Lab) (x : Tree) : Has w t → Has w (app u x t)

theorem readAt {w : Lab} {t : Tree} (a : Has w t) (h : OK H t) : Valid H w := by
  induction a with
  | token => exact h
  | binder => exact h.1
  | application => exact h.1
  | deeper _ _ ih => exact ih h.2
  | lhs _ _ _ ih => exact ih h.2.1
  | rhs _ _ _ ih => exact ih h.2.2

-- Separate replays, same underlying list of word costs. No common-origin
-- injectivity premise and no common length bound for the continuations.
theorem hostBound (k b : Nat) (f : Nat → Nat)
    (strict : ∀ i j, i < j → j < k → f i < f j)
    (high : ∀ i, i < k → b < f i)
    (paid : ∀ i, i < k → ∃ (x y : Tree) (w : Lab) (l r : W),
      OK H x ∧ Star x y ∧ Has w y ∧ w.trace = l ++ (f i,true)::r ∧
      (∀ z ∈ costs r, z ≤ b)) : k ≤ H.length := by
  apply Origin.count k b f H strict high
  intro i hi
  obtain ⟨x,y,w,l,r,init,steps,atY,eq,low⟩ := paid i hi
  have g := (readAt atY (transfer steps init)).2
  rw [eq] at g
  exact ⟨l,r,g,low⟩
#print axioms hostBound
end Transfer

```
