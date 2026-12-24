"""Generate the finite path, projection, cut and lambda row tests for Lean stdin."""
print(r"""import FrontierResearch
open FrontierResearch FrontierResearch.T
set_option autoImplicit false
namespace Critical
variable {V U : Type}
abbrev Edge (V : Type) := V → Nat → V → Prop

-- A number identifies an edge kind and, when wanted, its use index.
inductive Walk (E : Edge V) : V → List Nat → V → Prop
  | nil (x : V) : Walk E x [] x
  | next {x y z : V} {i : Nat} {w : List Nat} :
      E x i y → Walk E y w z → Walk E x (i::w) z

structure Projection (E : Edge V) (G : Edge U) where
  kept : V → Prop
  image : V → U
  -- Derived in the note from non-adjacency, even for a deleted source.
  recipient : ∀ {x y i}, E x i y → kept y
  edge : ∀ {x y i}, kept x → E x i y → G (image x) i (image y)

variable {E : Edge V} {G : Edge U} {x y : V} {w : List Nat}

theorem allEdges (p : Projection E G) (W : Walk E x w y) (h : p.kept x) :
    Walk G (p.image x) w (p.image y) := by
  induction W with
  | nil => exact .nil _
  | next e _ ih => exact .next (p.edge h e) (ih (p.recipient e))

theorem firstOnly (p : Projection E G) (W : Walk E x w y) (h : p.kept y) :
    ∃ z k, k ≤ 1 ∧ k ≤ w.length ∧ p.kept z ∧ Walk G (p.image z) (w.drop k) (p.image y) := by
  cases W with
  | nil => exact ⟨_,0,by decide,Nat.zero_le _,h,.nil _⟩
  | next e later =>
    exact ⟨_,1,by decide,by simp,p.recipient e,allEdges p later (p.recipient e)⟩

-- A path from a terminal carried upward through blocks. At the last
-- deletion block the region supplies a visit under a retained frame.
-- In the no-loss case the original start itself is such a visit.
inductive Blocks (a d : Nat) (hit : Nat → Nat → Prop) : Nat → Nat → Prop
  | retained {K L : Nat} : hit K L → Blocks a d hit K L
  | lastLoss {K L t : Nat} : L ≤ t+a → hit K t → Blocks a d hit K L
  | earlier {K L t : Nat} : L ≤ t+a → Blocks a d hit (K+d) t → Blocks a d hit K L

variable {a d r N L P R C D : Nat} {hit : Nat → Nat → Prop}

theorem paid (up : a ≤ r*d) (obs : ∀ K t, hit K t → t + r*K ≤ R + C + r*P)
    (b : Blocks a d hit N L) : L + r*N ≤ R + C + r*P + a := by
  induction b with
  | retained h => exact Nat.le_trans (obs _ _ h) (Nat.le_add_right _ a)
  | lastLoss h t => have := obs _ _ t; omega
  | earlier h _ ih =>
    rw [Nat.mul_add] at ih
    omega

def Maximum (paths : Nat → Prop) (n : Nat) := paths n ∧ ∀ m, paths m → m ≤ n

-- Forward and reverse transport are needed only for an exterior start.
-- The length statements have no hidden assumption of identical maxima.
theorem exactRank {old new common : Nat → Prop} {S : Nat}
    (ho : Maximum old R) (hn : Maximum new S)
    (oldWay : ∀ m, old m → common m ∨ m+r*N ≤ R+C+r*P)
    (newWay : ∀ m, new m → common m ∨ Blocks a d hit N m)
    (both : ∀ m, common m → old m ∧ new m)
    (up : a ≤ r*d) (obs : ∀ K t, hit K t → t+r*K ≤ R+C+r*P)
    (margin : C+a+D+r*P < r*N) :
    S = R ∧ ∀ m, R ≤ m+D → (old m ↔ new m) := by
  have same : ∀ m, R ≤ m+D → (old m ↔ new m) := by
    intro m near
    constructor
    · intro p
      rcases oldWay m p with co|low
      · exact (both m co).2
      · omega
    · intro p
      rcases newWay m p with co|blocks
      · exact (both m co).1
      · have := paid up obs blocks
        omega
  have a1 := hn.2 R ((same R (by omega)).mp ho.1)
  have a2 := ho.2 S ((same S (by omega)).mpr hn.1)
  exact ⟨by omega, same⟩

-- L is extended by a longest prefix to its start.
theorem subpath (r0 r1 r2 n m : Nat)
    (a1 : r0+n ≤ r1) (a2 : r1+m ≤ r2) (defect : r2 ≤ r0+(n+m)+D) :
    r1 ≤ r0+n+D ∧ r2 ≤ r1+m+D := by omega

-- Actual row bodies in pure lambda syntax, with free variables permitted.
def dummy (A : Type) : T A := lam (var none)
def skip {A : Type} : Nat → T A → T A
  | 0, t => t
  | n+1, t => const (skip n t)

def fill {A : Type} : Nat → T A → T A
  | 0, t => t
  | n+1, t => fill n (app t (dummy A))

variable {A B : Type} {t t' : T A}

theorem root (m : T (Option A)) (n : T A) : Red (app (lam m) n) (sub (plug n) m) :=
  .step (.root (.refl _) (.refl _)) .refl

theorem ignore (m n : T A) : Red (app (const m) n) m := by
  simpa only [const, cancel] using root (ren some m) n

theorem transport (j : Nat) (s : Red t t') : Red (fill j t) (fill j t') := by
  induction j generalizing t t' with
  | zero => exact s
  | succ j ih => exact ih (s.app .refl)

theorem clear (j : Nat) (m : T A) : Red (fill j (skip j m)) m := by
  induction j with
  | zero => exact .refl
  | succ j ih => exact (transport j (ignore (skip j m) (dummy A))).trans ih

theorem move (n : Nat) (m : T A) (s : A → T B) :
    sub s (skip n m) = skip n (sub s m) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [skip, const, sub, subRen, renSub, up, ← ih]

def onArgs (xs : List (T A)) (f : T A) := xs.foldl app f
def call (xs : List (T A)) : T (Option A) := onArgs (xs.map (ren some)) (var none)

theorem pushList (xs : List (T A)) (x : T A) (f : T (Option A)) :
    sub (plug x) (onArgs (xs.map (ren some)) f) = onArgs xs (sub (plug x) f) := by
  induction xs generalizing f with
  | nil => rfl
  | cons a l ih =>
    have a1 := ih (app f (ren some a))
    simp only [sub,cancel] at a1
    exact a1

def binder (before after : Nat) (xs : List (T A)) :=
  skip before (lam (skip after (call xs)))

def row (before after : Nat) (b x : T A) :=
  fill after (app (fill before b) x)

theorem handover (before after : Nat) (xs : List (T A)) (x : T A) :
    Red (row before after (binder before after xs) x) (onArgs xs x) := by
  have h := ((clear before (lam (skip after (call xs)))).app (Red.refl (m := x))).trans
    (root _ _)
  rw [move] at h
  have eq : sub (plug x) (call xs) = onArgs xs x := pushList xs x (var none)
  rw [eq] at h
  exact (transport after h).trans (clear after _)

theorem finish (before after : Nat) (p m : T A) :
    Red (row before after (skip before (const (skip after m))) p) m := by
  have h := ((clear before (const (skip after m))).app (Red.refl (m := p))).trans (ignore _ _)
  exact (transport after h).trans (clear after _)

#print axioms allEdges
#print axioms firstOnly
#print axioms paid
#print axioms exactRank
#print axioms subpath
#print axioms handover
#print axioms finish
end Critical""")
