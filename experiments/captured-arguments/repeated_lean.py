"""Lean stdin checks for directed release costs and two tree arguments."""
print(r"""import FrontierResearch.Directed.Project
import FrontierResearch.Directed.Delay
open FrontierResearch FrontierResearch.T
open FrontierResearch.Directed.Budget
set_option autoImplicit false
namespace Repeated
local infixl:70 " ·ₗ " => T.app

-- A whole family of printed tags has a single post-binder budget.
def put (p : T Unit) (x : Closed) := sub (fun _ => x) p

theorem uniform {p q : T Unit} (e : Red p q) :
    ∃ b, ∀ x : Closed, Rounds b (put p x) (put q x) := by
  obtain ⟨i,r⟩ := count e
  exact ⟨i,fun x => FrontierResearch.Directed.Budget.map _
    (fun h => Par.subst h (fun _ => .refl _)) r⟩

theorem sync {i : Nat} {p q : T Unit} {x y : Closed}
    (h : Rounds i p q) (r : Rounds i x y) : Rounds i (put p x) (put q y) := by
  induction h generalizing x with
  | done => cases r; exact .done
  | more e _ ih =>
    cases r with
    | more a t => exact .more (e.subst (fun _ => a)) (ih t)

def tower (p : T Unit) : Nat → Closed → Closed
  | 0, x => x
  | k+1, x => put p (tower p k x)

theorem towers {p q : T Unit} (e : Red p q) :
    ∃ b, ∀ n x, Rounds b (tower p n x) (tower q n x) := by
  obtain ⟨b,u⟩ := count e
  refine ⟨b,?_⟩
  intro n x
  induction n with
  | zero => exact pad (.done) (Nat.zero_le b)
  | succ n ih => exact sync u ih

-- Opponents of a named packet. Pay only on the named side.
-- A single print wins > B. In an old match the right field is arbitrary.
structure Charges (B : Nat) (F : Closed → Closed) (N : Closed → Prop)
    (bad : Closed → Closed → Prop) : Prop where
  fromLayer : ∀ {x y h}, N x → Compare h x (F y) →
    ∃ x' z h', N x' ∧ Compare h' x' z ∧ h' + B < h ∧ (bad x' z ∨ z = y)

-- Existing packets, or a literal run of r-1 outer layers and one paid step.
-- bad may include other colours of the same infinite palette.
variable {B : Nat} {F : Closed → Closed} {N : Closed → Prop}
  {bad : Closed → Closed → Prop}

def returns (F : Closed → Closed) : Nat → Closed → Closed
  | 0, v => v
  | n+1, v => F (returns F n v)

def Stable (N : Closed → Prop) (bad : Closed → Closed → Prop) (Y : Closed) :=
  ∀ x, N x → bad x Y

def BadCost (N : Closed → Prop) (bad : Closed → Closed → Prop) (h : Nat) :=
  ∃ x y, N x ∧ bad x y ∧ Compare h x y

theorem strip (c : Charges B F N bad) {x y : Closed} {h : Nat} (n : Nat)
    (nx : N x) (p : Compare h x (returns F n y)) :
    (∃ d, BadCost N bad d ∧ d < h) ∨
    ∃ u d, N u ∧ Compare d u y ∧ d + n * B ≤ h := by
  induction n generalizing x h with
  | zero => exact .inr ⟨_,_,nx,p,by simp⟩
  | succ n ih =>
    obtain ⟨w,z,j,a,b,l,t|rfl⟩ := c.fromLayer nx p
    · exact .inl ⟨j,⟨_,_,a,t,b⟩,by omega⟩
    rcases ih a b with ⟨d,dv,dl⟩ | ⟨u,d,e,g,r⟩
    · exact .inl ⟨_,dv,by omega⟩
    · rw [Nat.succ_mul]
      exact .inr ⟨_,_,e,g,by omega⟩

def Release (B : Nat) (F : Closed → Closed) (N : Closed → Prop)
    (bad : Closed → Closed → Prop) (S : Closed) :=
  Stable N bad S ∧ ∃ n q i, S = returns F n q ∧
    Compare i q (F S) ∧ i < (n+1)*B

theorem releaseStep (c : Charges B F N bad) {x S : Closed} {h : Nat}
    (rel : Release B F N bad S) (nx : N x) (p : Compare h x S) :
    ∃ d, BadCost N bad d ∧ d < h := by
  obtain ⟨st,n,q,i,es,price,m⟩ := rel
  rw [es] at p
  rcases strip c n nx p with result | ⟨u,d,e,g,r⟩
  · exact result
  obtain ⟨w,z,j,a,b,l,t⟩ := c.fromLayer e (g.right price)
  have hz : bad w z := t.elim id (fun eq => eq.symm ▸ st w a)
  rw [Nat.succ_mul] at m
  exact ⟨j,⟨_,_,a,hz,b⟩,by omega⟩

def Origin (B : Nat) (F : Closed → Closed) (N : Closed → Prop)
    (bad : Closed → Closed → Prop) :=
  ∀ {x y h}, N x → bad x y → Compare h x y →
   Release B F N bad y ∨
    ∃ x' y' d, N x' ∧ bad x' y' ∧ Compare d x' y' ∧ d + B < h

theorem separate (c : Charges B F N bad) (o : Origin B F N bad)
    {x y : Closed} (p : N x) (q : bad x y) : ¬ Beta x y := by
  intro eq
  obtain ⟨h,e⟩ := compareIff.mp eq
  suffices ∀ n, ¬ BadCost N bad n from this h ⟨_,_,p,q,e⟩
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rintro ⟨a,b,r,s,t⟩
    rcases o r s t with rel|⟨u,v,d,nu,dp,cp,l⟩
    · obtain ⟨d,g,lt⟩ := releaseStep c rel r t
      exact ih d lt g
    · exact ih d (by omega) ⟨_,_,nu,dp,cp⟩

-- Q is the closed quotient. At h Y records a node in the one fixed tree,
-- with at most h waves left. Offer.read may close local names arbitrarily
-- where its open test fails. All successes certify the open equations.
section Tree
variable {Q : Type} {U : Q → Q} {A Z : Q → Prop} {t : Q}
def Visits (U : Q → Q) : Nat → Q → Prop
  | 0, _ => True
  | n+1, y => ∃ x, U x = y ∧ Visits U n x

structure Offer (Q : Type) where
  test : Q → Prop
  read : Q → Q

structure Facts (U : Q → Q) (A : Q → Prop) (B : Nat)
    (At : Nat → (Q → Q) → Prop) (Y : Q → Q) (h n : Nat) (t : Q)
    (o : Offer Q) : Prop where
  one : ∀ x, o.test x → U (o.read x) = Y x
  rest : ∀ x, o.test x → Visits U n (o.read x)
  child : (∀ x, o.test x) → A (o.read t) →
    ∃ d, At d o.read ∧ d + B ≤ h

def Varies (Y : Q → Q) := ∃ u v, Y u ≠ Y v
def Outside (A : Q → Prop) (Y : Q → Q) := ∃ u, ¬ A (Y u)
def Hits (A : Q → Prop) (t : Q) (Y : Q → Q) := A (Y t)

-- A single predicate for a possibly infinite palette.
-- The second alternative runs through single output exceptions, including p.
def Selects (Z A : Q → Prop) (Y : Q → Q) (E : List Q) (os : List (Offer Q)) :=
  (∀ x, Z x → A (Y x) ∨ Y x ∈ E ∨ ∃ o ∈ os, o.test x) →
    (∀ x, A (Y x)) ∨ (∃ e ∈ E, ∀ x, Y x = e) ∨ ∃ o ∈ os, ∀ x, o.test x

def Passes (U : Q → Q) (Z : Q → Prop) (Y : Q → Q) (n : Nat) (E : List Q) :=
  ∀ x, Z x → Y x ∈ E ∨ Visits U n (Y x)

structure PacketTree (U : Q → Q) (Z A : Q → Prop) (p t : Q)
    (B : Nat) (At : Nat → (Q → Q) → Prop) : Prop where
  pre : ∀ x, A (U x) → A x
  post : ∀ x, A x → A (U x)
  inspect : ∀ {h Y}, At h Y → ∀ n (E : List Q),
    ∃ os, Selects Z A Y (p :: E) os ∧
    (∀ o ∈ os, Facts U A B At Y h n t o) ∧
    (∀ x, Z x → Visits U (n+1) (Y x) → ¬ A (Y x) → Y x ≠ p →
      ∃ o ∈ os, o.test x)

variable {At : Nat → (Q → Q) → Prop} {p : Q} {n h : Nat} {Y : Q → Q}
  {E : List Q}

theorem selectChild (s : PacketTree U Z A p t B At) (a : At h Y)
    (hit : Hits A t Y) (off : Outside A Y) (v : Varies Y)
    (r : Passes U Z Y (n+1) E) :
    ∃ d V, d + B ≤ h ∧ At d V ∧ Hits A t V ∧ Outside A V ∧ Varies V ∧
      ∀ x, U (V x) = Y x ∧ Visits U n (V x) := by
  classical
  obtain ⟨os,pick,ok,scan⟩ := s.inspect a n E
  have covered : ∀ x, Z x → A (Y x) ∨ Y x ∈ p :: E ∨ ∃ o ∈ os, o.test x := by
    intro x z
    by_cases ax : A (Y x)
    · exact .inl ax
    by_cases eq : Y x = p
    · exact .inr (.inl (List.mem_cons.mpr (.inl eq)))
    rcases r x z with skip | valid
    · exact .inr (.inl (List.mem_cons.mpr (.inr skip)))
    · exact .inr (.inr (scan x z valid ax eq))
  obtain ⟨k,l,hv⟩ := v
  obtain ⟨u,hu⟩ := off
  rcases pick covered with all | ⟨e,_,he⟩ | ⟨o,mem,g⟩
  · exact False.elim (hu (all u))
  · exact False.elim (hv ((he k).trans (he l).symm))
  obtain ⟨one,rest,child⟩ := ok o mem
  have eq (x : Q) := one x (g x)
  have ha : A (o.read t) := s.pre _ (by rw [eq]; exact hit)
  obtain ⟨d,j,oB⟩ := child g ha
  refine ⟨d,o.read,oB,j,ha,⟨u,?_⟩,⟨k,l,?_⟩,fun x => ⟨eq x,rest x (g x)⟩⟩
  · intro f
    apply hu
    rw [← eq u]
    exact s.post _ f
  · intro f
    exact hv ((eq k).symm.trans ((congrArg U f).trans (eq l)))

theorem depth (s : PacketTree U Z A p t B At) (a : At h Y)
    (hit : Hits A t Y) (off : Outside A Y) (v : Varies Y)
    (r : Passes U Z Y n E) : n * B ≤ h := by
  induction n generalizing h Y E with
  | zero => simp
  | succ n ih =>
    obtain ⟨d,V,l,b,w,k,f,q⟩ := selectChild s a hit off v r
    have u : Passes U Z V n [] := fun x _ => .inr (q x).2
    have j := ih b w k f u
    rw [Nat.succ_mul]
    omega

theorem escape (s : PacketTree U Z A p t B At) (a : At h Y)
    (hit : Hits A t Y) (v : Varies Y)
    (dark : (∀ x, A (Y x)) → ¬ Varies Y) (lt : h < n * B) (ex : List Q) :
    ∃ x, Z x ∧ ¬ (Y x ∈ ex ∨ Visits U n (Y x)) := by
  classical
  apply Classical.byContradiction
  intro miss
  have off : Outside A Y := by
    apply Classical.byContradiction
    intro no
    apply dark _ v
    intro x
    apply Classical.byContradiction
    intro ne
    exact no ⟨x,ne⟩
  apply Nat.not_le.mpr lt
  apply depth (E := ex) s a hit off v
  intro x z
  apply Classical.byContradiction
  intro u
  exact miss ⟨x,z,u⟩
end Tree

section Pointwise
-- Common occurrences are counted with multiplicity. The old literal packet
-- on the right has colour true iff its field has the target class.
variable {Q : Type} {U : Q → Q} {At : Nat → Q → Prop} {A : Q → Prop}
  {n h : Nat} {y : Q}

def Complete (U : Q → Q) (y : Q) := ∀ n, Visits U n y

structure Pairing (U : Q → Q) (A : Q → Prop) (B : Nat)
    (At : Nat → Q → Prop) : Prop where
  preserve : ∀ x, A x → A (U x)
  compare : ∀ h w, At h (U w) → ¬ A w →
    ∃ (l : List Nat) (left right : Nat → Bool),
      l.countP left = l.countP right + 1 ∧
      ∀ j ∈ l, left j = true → right j = true ∨
        ∃ d v, d + B ≤ h ∧ At d v ∧ (v = w ∨ Complete U v) ∧ (A v → right j = true)

theorem pointwise (p : Pairing U A B At) (mem : At h y) (q : Visits U n y)
    (price : h < n * B) : A y := by
  induction n generalizing h y with
  | zero => simp at price
  | succ n ih =>
    obtain ⟨w,rfl,e⟩ := q
    apply p.preserve
    apply Classical.byContradiction
    intro ne
    obtain ⟨l,left,right,counted,follow⟩ := p.compare h w mem ne
    rw [Nat.succ_mul] at price
    have le : l.countP left ≤ l.countP right := by
      apply List.countP_mono_left
      intro j jl jl'
      rcases follow j jl jl' with ok|⟨d,v,r,g,next,keep⟩
      · exact ok
      · have u : Visits U n v := by
          rcases next with eq | all
          · exact eq.symm ▸ e
          · exact all n
        exact keep (ih g u (by omega))
    omega

theorem atAll (p : Pairing U A B At) (b : 0 < B) (mem : At h y)
    (q : Complete U y) : A y := by
  have u : h+1 ≤ (h+1)*B := by
    simpa using Nat.mul_le_mul_left (h+1) b
  exact pointwise p mem (q (h+1)) (by omega)
end Pointwise

#print axioms uniform
#print axioms sync
#print axioms towers
#print axioms strip
#print axioms releaseStep
#print axioms separate
#print axioms selectChild
#print axioms depth
#print axioms escape
#print axioms pointwise
#print axioms atAll
end Repeated
""")
