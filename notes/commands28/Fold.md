# Transport of a four-step path · Lean input

28 December 2026 · [Reproduction](row-replay.md)

After [DistanceTest](DistanceTest.md). See [the projection construction](row-images.md). This checks propagation of the path, not the recursion theorem or classifier installation.

SHA-256 `894381a57f75b84253e4932cdaf16da4dbaedbbcbb4c3ff5d4b7f582b5d8b20d`

```lean
namespace FrontierResearch.J28Arms
open T Injective
open J28Swap (Diagonal)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {T0 : Tol} {a b c d e D V : Closed}

def walk (T0 : Tol) (a c d e b : Closed) :=
  T0.rel a c ∧ T0.rel c d ∧ T0.rel d e ∧ T0.rel e b

theorem fold (h : Diagonal V D) (f : Fixed D a) (w : walk T0 a c d e b) :
    walk T0 a (D ·ₗ c) (D ·ₗ d) (V ·ₗ c ·ₗ e) (V ·ₗ a ·ₗ b) := by
  obtain ⟨ac,cd,de,eb⟩ := w
  exact ⟨T0.conv f .refl (T0.act (T0.idem D) ac),T0.act (T0.idem D) cd,
    T0.conv (h _) .refl (T0.act (T0.act (T0.idem V) (T0.rev cd)) de),
    T0.act (T0.act (T0.idem V) (T0.rev ac)) eb⟩

theorem historyWalk (h : Diagonal V D) (f : Fixed D a) (w : walk T0 a c d e b)
    (n : Nat) :
    ∃ z, walk T0 a (it D n c) (it D n d) z (it (V ·ₗ a) n b) := by
  induction n with
  | zero => exact ⟨e,w⟩
  | succ n ih =>
    obtain ⟨z,t⟩ := ih
    exact ⟨_,fold h f t⟩

theorem scaled (T0 : Tol) (G : Closed) (n : Nat) {x y : Closed} (e : T0.rel x y) :
    T0.rel (it G n x) (it G n y) := by
  induction n with
  | zero => exact e
  | succ n ih => exact T0.act (T0.idem G) ih

theorem noShortcut {R : Closed} (h : apart T0 a b) (f : Fixed R a)
    {r : Nat} (cycle : Beta (it R (r+1) b) b) (n : Nat) : apart T0 a (it R n b) := by
  intro u v l m k
  let s := r*n
  have p : Beta (it R s a) a := by
    induction s with
    | zero => exact .refl
    | succ i ih => exact (Beta.app .refl ih).trans f
  have q : Beta (it R s (it R n b)) b := by
    rw [← itAdd,show n + s = (r+1)*n by
        unfold s
        rw [Nat.add_mul,Nat.one_mul,Nat.add_comm]]
    exact times cycle n
  exact h _ _ (T0.conv p .refl (scaled T0 R s l)) (scaled T0 R s m)
    (T0.conv .refl q (scaled T0 R s k))

#print axioms fold
#print axioms historyWalk
#print axioms noShortcut
end FrontierResearch.J28Arms
```
