# Permanent wait test · Lean input

28 December 2026 · [Reproduction](row-replay.md)

After [Rounds](Rounds.md). The four-step path is supplied as a hypothesis. See [comparison](four-step.md).

SHA-256 `038285f47d27e034ced3bd8f35bc17de7018f87d987a8dd6cc2ad3a75e01cd2d`

```lean
namespace FrontierResearch.J28Arms
open T Injective
open J28Swap (rounds Diagonal diagN onRow)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false

/- A tolerance on beta classes, presented on syntax. -/
structure Tol where
  rel : Closed → Closed → Prop
  idem : ∀ x, rel x x
  rev : ∀ {x y}, rel x y → rel y x
  act : ∀ {x y p q}, rel x y → rel p q → rel (x ·ₗ p) (y ·ₗ q)
  conv : ∀ {x y p q}, Beta x p → Beta y q → rel x y → rel p q

variable {T0 : Tol} {a b c d e x y z u v t D V L R B : Closed}

def two (T0 : Tol) (x y : Closed) := ∃ z, T0.rel x z ∧ T0.rel z y
def level (T0 : Tol) (a b x : Closed) := two T0 a x ∧ two T0 x b
def apart (T0 : Tol) (a b : Closed) :=
  ∀ c d, T0.rel a c → T0.rel c d → T0.rel d b → False

theorem twoStay (T0 : Tol) (x : Closed) : two T0 x x :=
  ⟨x, T0.idem _, T0.idem _⟩

theorem twoFlip (h : two T0 x y) : two T0 y x := by
  obtain ⟨m,left,right⟩ := h
  exact ⟨m,T0.rev right,T0.rev left⟩

theorem twoAct (h : two T0 x y) (k : two T0 u v) : two T0 (x ·ₗ u) (y ·ₗ v) := by
  obtain ⟨m,l,r⟩ := h
  obtain ⟨n,s,t⟩ := k
  exact ⟨m ·ₗ n,T0.act l s,T0.act r t⟩

theorem twoConv (h : two T0 x y) (s : Beta x u) (t : Beta y v) : two T0 u v := by
  obtain ⟨m,l,r⟩ := h
  exact ⟨m,T0.conv s .refl l,T0.conv .refl t r⟩

theorem diagonalStay (h : Diagonal V D) (f : Fixed D a) (hit : Beta (V ·ₗ a ·ₗ b) b)
    (mid : level T0 a b x) : level T0 a b (D ·ₗ x) := by
  exact ⟨twoConv (twoAct (twoStay _ D) mid.1) f .refl,
    twoConv (twoAct (twoAct (twoStay _ V) (twoFlip mid.1)) mid.2) (h _) hit⟩

theorem far (h : apart T0 a b) (near : two T0 x b) : ¬ T0.rel a x := by
  obtain ⟨m,l,r⟩ := near
  exact fun q => h x m q l r

theorem powers (rel : Diagonal V D) (f : Fixed D a)
    {r : Nat} (cycle : Beta (it (V ·ₗ a) (r+1) b) b) (sep : apart T0 a b)
    (mid : level T0 a b x) (n : Nat) : ¬ T0.rel a (it D n x) := by
  intro small
  let m := (r+1)*n
  have up : ∀ k, T0.rel a (it D (n+k) x) := by
    intro k
    induction k with
    | zero => exact small
    | succ k ih =>
      rw [Nat.add_succ,it]
      exact T0.conv f .refl (T0.act (T0.idem D) ih)
  have miss : T0.rel a (it D m x) := by
    rw [show m = n+r*n from by
          unfold m
          rw [Nat.add_mul,Nat.one_mul,Nat.add_comm]]
    exact up _
  have g : Beta (rounds V m ·ₗ a ·ₗ b) b :=
    (onRow rel f _ _).trans (times cycle n)
  have near : two T0 (it D m x) b :=
    twoConv (twoAct (twoAct (twoStay _ _) (twoFlip mid.1)) mid.2)
      (diagN rel m x) g
  exact far sep near miss

theorem keepConst (p : T0.rel x y) : T0.rel (const x) (const y) :=
  T0.conv .root .root (T0.act (T0.idem Factor.K) p)

theorem noComparison (ac : T0.rel a c) (cd : T0.rel c d)
    (miss : ¬ T0.rel (L ·ₗ a) (R ·ₗ d)) (reply : Beta t (const c))
    (l : ∀ w, Beta (B ·ₗ w ·ₗ t) (L ·ₗ (w ·ₗ u)))
    (r : ∀ w, Beta (B ·ₗ t ·ₗ w) (R ·ₗ (w ·ₗ v))) : False := by
  have lt0 := (l (const a)).trans (Beta.app .refl (constApply _ _))
  have rt0 := (r (const d)).trans (Beta.app .refl (constApply _ _))
  have first : T0.rel (const a) t := T0.conv .refl reply.symm (keepConst ac)
  have last : T0.rel t (const d) := T0.conv reply.symm .refl (keepConst cd)
  exact miss (T0.conv lt0 rt0 (T0.act (T0.act (T0.idem B) first) last))

theorem powerTests (rel : Diagonal V D) (f : Fixed D a)
    {r : Nat} (cycle : Beta (it (V ·ₗ a) (r+1) b) b) (sep : apart T0 a b)
    (ac : T0.rel a c) (cd : T0.rel c d) (db : two T0 d b)
    (la : Fixed L a) (n : Nat) (rd : Beta (R ·ₗ d) (it D n d))
    (reply : Beta t (const c))
    (l : ∀ w, Beta (B ·ₗ w ·ₗ t) (L ·ₗ (w ·ₗ u)))
    (r' : ∀ w, Beta (B ·ₗ t ·ₗ w) (R ·ₗ (w ·ₗ v))) : False :=
  noComparison ac cd (fun near =>
    powers rel f cycle sep ⟨⟨c,ac,cd⟩,db⟩ n (T0.conv la rd near))
    reply l r'

#print axioms diagonalStay
#print axioms powers
#print axioms noComparison
#print axioms powerTests
end FrontierResearch.J28Arms
```
