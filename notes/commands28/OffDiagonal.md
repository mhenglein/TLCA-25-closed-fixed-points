# A fixed row point that never returns under the diagonal · Lean input

28 December 2026 · [Reproduction](row-replay.md)

After [TripleCount](TripleCount.md). See the [control](triple.md#a-genuine-control-on-the-two-different-notions-of-return).

SHA-256 `a03fb147b001d5ab62749f5cf4c59eb8cfc96b3cdfbde9a03710e583f9f7f460`

```lean
namespace FrontierResearch.OwnBuild
open T Injective
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false

theorem ksub {X Y : Type} (s : X → T Y) (u : T X) :
    sub s (const u) = const (sub s u) := by
  rw [const,sub,BohmSeed.shift]
  rfl

def splitRow : Closed :=
  lam (lam (box (const (const (const (var (some none))))) (var none)))

def dup : Closed :=
  lam (ren some splitRow ·ₗ var none ·ₗ var none)

theorem splitRowAt (x y : Closed) :
    Beta (splitRow ·ₗ x ·ₗ y) (triple x y) := by
  apply Beta.trans (Beta.app .root .refl)
  apply Beta.trans .root
  simp only [sub,subBox,ksub,up,plug,cancel]
  exact .refl

theorem diagonalAt (x : Closed) : Beta (dup ·ₗ x) (triple x x) := by
  apply Beta.trans .root
  simp only [sub,cancel,plug]
  exact splitRowAt x x

theorem cancelStep (x : Closed) : Beta (snd (dup ·ₗ x)) x :=
  (Beta.app (diagonalAt _) .refl).trans (sndBox _ _)

theorem noPeriod {a b : Closed} (f : Fixed (splitRow ·ₗ a) b)
    (ne : ¬ Beta b a) (n : Nat) : ¬ Beta (it dup (n+1) b) b := by
  have r := (splitRowAt _ _).symm.trans f
  have rb : Beta (snd b) b := (Beta.app r.symm .refl).trans (sndBox _ _)
  induction n with
  | zero =>
    intro h
    have d : Beta (triple b b) b := (diagonalAt b).symm.trans h
    have e : Beta (triple b b ·ₗ b) (triple a b ·ₗ b) :=
      Beta.app (d.trans r.symm) .refl
    have get (t : Closed) : Beta (triple t b ·ₗ b) t :=
      (Beta.app .refl r.symm).trans (cross _ _ _ _)
    exact ne ((get _).symm.trans (e.trans (get _)))
  | succ n ih =>
    intro h
    exact ih ((cancelStep _).symm.trans ((Beta.app h .refl).trans rb))

theorem extra (a : Closed) :
    ∃ b, Fixed (splitRow ·ₗ a) b ∧ ¬ Beta b a ∧
      ∀ n : Nat, ¬ Beta (it dup (n+1) b) b := by
  obtain ⟨x,h,inj⟩ := many a
  have f (i : Nat) : Fixed (splitRow ·ₗ a) (x i) :=
    (splitRowAt _ _).trans (forward (h i))
  by_cases e : Beta (x 0) a
  · have ne : ¬ Beta (x 1) a := by
      intro g
      cases inj 1 0 (g.trans e.symm)
    exact ⟨_,f 1,ne,noPeriod (f 1) ne⟩
  · exact ⟨_,f 0,e,noPeriod (f 0) e⟩

theorem actual :
    ∃ V D a b : Closed, (∀ x, Beta (V ·ₗ x ·ₗ x) (D ·ₗ x)) ∧
      Fixed D a ∧ Fixed (V ·ₗ a) b ∧ ¬ Beta b a ∧
      ∀ n : Nat, ¬ Beta (it D (n+1) b) b := by
  obtain ⟨b,h⟩ := extra (point dup)
  exact ⟨splitRow,dup,point dup,b,fun x => (splitRowAt x x).trans (diagonalAt x).symm,
    pointFixed _,h⟩

#print axioms noPeriod
#print axioms actual
end FrontierResearch.OwnBuild
```
