import FrontierResearch.Head
import FrontierResearch.Address

/- A test on 16 explicitly named size-15 closed normal operators.
   The table correspondence is checked separately in experiments/size15-transfer/check.py.
   No classification of all operators of size 15 or of the general spectrum follows.
   The Lean conclusions concern all closed untyped solutions, modulo beta. -/
namespace FrontierResearch.Size15Audit.Single
open T
local infixl:70 " ⬝ " => T.app
set_option autoImplicit false
set_option maxHeartbeats 1000000
def comp (f a : Closed) : Closed :=
  lam (ren some f ⬝ (ren some a ⬝ var none))
theorem compApply (f a t : Closed) : Beta (comp f a ⬝ t) (f ⬝ (a ⬝ t)) := by
  apply Beta.trans Beta.root
  simp only [sub, cancel, plug]
  exact .refl

theorem transport {f a g b : Closed} (inf : Infinite g)
    (commute : Beta (comp f a) (comp a g))
    (recover : Beta (comp b a) g ∨ Beta (comp b a) (comp g g)) :
    Infinite f := by
  obtain ⟨u, fixed, sep⟩ := inf
  have read (i : Nat) : Beta (b ⬝ (a ⬝ u i)) (u i) := by
    refine (compApply b a (u i)).symm.trans ?_
    rcases recover with h | h
    · exact (Beta.app h .refl).trans (fixed i)
    · exact (Beta.app h .refl).trans ((compApply g g (u i)).trans
        ((Beta.app .refl (fixed i)).trans (fixed i)))
  refine ⟨fun i => a ⬝ u i, ?_, ?_⟩
  · intro i
    exact (compApply f a (u i)).symm.trans ((Beta.app commute .refl).trans
      ((compApply a g (u i)).trans (Beta.app .refl (fixed i))))
  · intro i j h
    exact sep i j ((read i).symm.trans ((Beta.app .refl h).trans (read j)))

def d {A : Type} : T A := lam (var none ⬝ var none)
def o {A : Type} : T A := d ⬝ d
theorem inertO {A : Type} : Address.Inert (o : T A) :=
  Address.inertRen Address.omegaInert (Empty.elim : Empty → A)

-- λx y.y (y (λz.y) (x (λz.z z)))  /  LLA0AA0L1A1LA00  /  C002
namespace Row01
def F : Closed := (lam (lam (app (var none) (app (app (var none) (lam (var (some none)))) (app (var (some none)) (lam (app (var none) (var none))))))))
def A : Closed := (lam (lam (app (var none) (app (app (var none) (lam (var (some none)))) (var (some none))))))
def B : Closed := (lam (app (var none) (lam (app (var none) (var none)))))
def G : Closed := (lam (app (app (var none) (var none)) (app (var none) (var none))))
theorem supply : Infinite G := by
  unfold G
  exact Head.firstArgument .refl (.app (.app .base))
theorem result : Infinite F := by
  refine transport (a := A) (b := B) supply ?_ ?_
  · exact (.trans (n := (lam (lam (app (var none) (app (app (var none) (lam (var (some none)))) (app (app (var (some none)) (var (some none))) (app (var (some none)) (var (some none))))))))) (.trans (n := (lam (app (lam (lam (app (var none) (app (app (var none) (lam (var (some none)))) (app (var (some none)) (lam (app (var none) (var none)))))))) (lam (app (var none) (app (app (var none) (lam (var (some none)))) (var (some none)))))))) (.lam (.app .refl .root))
      (.trans (n := (lam (lam (app (var none) (app (app (var none) (lam (var (some none)))) (app (lam (app (var none) (app (app (var none) (lam (var (some none)))) (var (some (some none)))))) (lam (app (var none) (var none))))))))) (.lam .root)
      (.trans (n := (lam (lam (app (var none) (app (app (var none) (lam (var (some none)))) (app (lam (app (var none) (var none))) (app (app (lam (app (var none) (var none))) (lam (lam (app (var none) (var none))))) (var (some none))))))))) (.lam (.lam (.app .refl (.app .refl .root))))
      (.trans (n := (lam (lam (app (var none) (app (app (var none) (lam (var (some none)))) (app (lam (app (var none) (var none))) (app (app (lam (lam (app (var none) (var none)))) (lam (lam (app (var none) (var none))))) (var (some none))))))))) (.lam (.lam (.app .refl (.app .refl (.app .refl (.app .root .refl))))))
      (.trans (n := (lam (lam (app (var none) (app (app (var none) (lam (var (some none)))) (app (lam (app (var none) (var none))) (app (lam (app (var none) (var none))) (var (some none))))))))) (.lam (.lam (.app .refl (.app .refl (.app .refl (.app .root .refl))))))
      (.trans (n := (lam (lam (app (var none) (app (app (var none) (lam (var (some none)))) (app (lam (app (var none) (var none))) (app (var (some none)) (var (some none))))))))) (.lam (.lam (.app .refl (.app .refl (.app .refl .root)))))
      (.lam (.lam (.app .refl (.app .refl .root))))))))))
      (.symm (.trans (n := (lam (app (lam (lam (app (var none) (app (app (var none) (lam (var (some none)))) (var (some none)))))) (app (app (var none) (var none)) (app (var none) (var none)))))) (.lam (.app .refl .root))
      (.lam .root))))
  · exact .inl (.trans (n := (lam (app (lam (app (var none) (lam (app (var none) (var none))))) (lam (app (var none) (app (app (var none) (lam (var (some none)))) (var (some none)))))))) (.lam (.app .refl .root))
      (.trans (n := (lam (app (lam (app (var none) (app (app (var none) (lam (var (some none)))) (var (some none))))) (lam (app (var none) (var none)))))) (.lam .root)
      (.trans (n := (lam (app (lam (app (var none) (var none))) (app (app (lam (app (var none) (var none))) (lam (lam (app (var none) (var none))))) (var none))))) (.lam .root)
      (.trans (n := (lam (app (lam (app (var none) (var none))) (app (app (lam (lam (app (var none) (var none)))) (lam (lam (app (var none) (var none))))) (var none))))) (.lam (.app .refl (.app .root .refl)))
      (.trans (n := (lam (app (lam (app (var none) (var none))) (app (lam (app (var none) (var none))) (var none))))) (.lam (.app .refl (.app .root .refl)))
      (.trans (n := (lam (app (lam (app (var none) (var none))) (app (var none) (var none))))) (.lam (.app .refl .root))
      (.lam .root)))))))
end Row01

-- λx y.y (x (λz.z z) (y (λz.y)))  /  LLA0AA1LA00A0L1  /  C002
namespace Row02
def F : Closed := (lam (lam (app (var none) (app (app (var (some none)) (lam (app (var none) (var none)))) (app (var none) (lam (var (some none))))))))
def A : Closed := (lam (lam (app (var none) (app (var (some none)) (app (var none) (lam (var (some none))))))))
def B : Closed := (lam (app (var none) (lam (app (var none) (var none)))))
def G : Closed := (lam (app (app (var none) (lam (app (var none) (var none)))) (app (var none) (lam (app (var none) (var none))))))
theorem supply : Infinite G := by
  unfold G
  exact Head.firstArgument .refl (.app (.app .base))
theorem result : Infinite F := by
  refine transport (a := A) (b := B) supply ?_ ?_
  · exact (.trans (n := (lam (lam (app (var none) (app (app (app (var (some none)) (lam (app (var none) (var none)))) (app (var (some none)) (lam (app (var none) (var none))))) (app (var none) (lam (var (some none))))))))) (.trans (n := (lam (app (lam (lam (app (var none) (app (app (var (some none)) (lam (app (var none) (var none)))) (app (var none) (lam (var (some none)))))))) (lam (app (var none) (app (var (some none)) (app (var none) (lam (var (some none)))))))))) (.lam (.app .refl .root))
      (.trans (n := (lam (lam (app (var none) (app (app (lam (app (var none) (app (var (some (some none))) (app (var none) (lam (var (some none))))))) (lam (app (var none) (var none)))) (app (var none) (lam (var (some none))))))))) (.lam .root)
      (.trans (n := (lam (lam (app (var none) (app (app (lam (app (var none) (var none))) (app (var (some none)) (app (lam (app (var none) (var none))) (lam (lam (app (var none) (var none))))))) (app (var none) (lam (var (some none))))))))) (.lam (.lam (.app .refl (.app .root .refl))))
      (.trans (n := (lam (lam (app (var none) (app (app (lam (app (var none) (var none))) (app (var (some none)) (app (lam (lam (app (var none) (var none)))) (lam (lam (app (var none) (var none))))))) (app (var none) (lam (var (some none))))))))) (.lam (.lam (.app .refl (.app (.app .refl (.app .refl .root)) .refl))))
      (.trans (n := (lam (lam (app (var none) (app (app (lam (app (var none) (var none))) (app (var (some none)) (lam (app (var none) (var none))))) (app (var none) (lam (var (some none))))))))) (.lam (.lam (.app .refl (.app (.app .refl (.app .refl .root)) .refl))))
      (.lam (.lam (.app .refl (.app .root .refl)))))))))
      (.symm (.trans (n := (lam (app (lam (lam (app (var none) (app (var (some none)) (app (var none) (lam (var (some none)))))))) (app (app (var none) (lam (app (var none) (var none)))) (app (var none) (lam (app (var none) (var none)))))))) (.lam (.app .refl .root))
      (.lam .root))))
  · exact .inl (.trans (n := (lam (app (lam (app (var none) (lam (app (var none) (var none))))) (lam (app (var none) (app (var (some none)) (app (var none) (lam (var (some none)))))))))) (.lam (.app .refl .root))
      (.trans (n := (lam (app (lam (app (var none) (app (var (some none)) (app (var none) (lam (var (some none))))))) (lam (app (var none) (var none)))))) (.lam .root)
      (.trans (n := (lam (app (lam (app (var none) (var none))) (app (var none) (app (lam (app (var none) (var none))) (lam (lam (app (var none) (var none))))))))) (.lam .root)
      (.trans (n := (lam (app (lam (app (var none) (var none))) (app (var none) (app (lam (lam (app (var none) (var none)))) (lam (lam (app (var none) (var none))))))))) (.lam (.app .refl (.app .refl .root)))
      (.trans (n := (lam (app (lam (app (var none) (var none))) (app (var none) (lam (app (var none) (var none))))))) (.lam (.app .refl (.app .refl .root)))
      (.lam .root))))))
end Row02

-- λx y.y (x (λz.z z) (λz.y y))  /  LLA0AA1LA00LA11  /  C002
namespace Row03
def F : Closed := (lam (lam (app (var none) (app (app (var (some none)) (lam (app (var none) (var none)))) (lam (app (var (some none)) (var (some none))))))))
def A : Closed := (lam (lam (app (var none) (app (var (some none)) (lam (app (var (some none)) (var (some none))))))))
def B : Closed := (lam (app (var none) (lam (app (var none) (var none)))))
def G : Closed := (lam (app (app (var none) (lam (app (lam (app (var none) (var none))) (lam (app (var none) (var none)))))) (app (var none) (lam (app (lam (app (var none) (var none))) (lam (app (var none) (var none))))))))
theorem supply : Infinite G := by
  unfold G
  exact Head.firstArgument .refl (.app (.app .base))
theorem result : Infinite F := by
  refine transport (a := A) (b := B) supply ?_ ?_
  · exact (.trans (n := (lam (lam (app (var none) (app (app (app (var (some none)) (lam (app (lam (app (var none) (var none))) (lam (app (var none) (var none)))))) (app (var (some none)) (lam (app (lam (app (var none) (var none))) (lam (app (var none) (var none))))))) (lam (app (var (some none)) (var (some none))))))))) (.trans (n := (lam (app (lam (lam (app (var none) (app (app (var (some none)) (lam (app (var none) (var none)))) (lam (app (var (some none)) (var (some none)))))))) (lam (app (var none) (app (var (some none)) (lam (app (var (some none)) (var (some none)))))))))) (.lam (.app .refl .root))
      (.trans (n := (lam (lam (app (var none) (app (app (lam (app (var none) (app (var (some (some none))) (lam (app (var (some none)) (var (some none))))))) (lam (app (var none) (var none)))) (lam (app (var (some none)) (var (some none))))))))) (.lam .root)
      (.trans (n := (lam (lam (app (var none) (app (app (lam (app (var none) (var none))) (app (var (some none)) (lam (app (lam (app (var none) (var none))) (lam (app (var none) (var none))))))) (lam (app (var (some none)) (var (some none))))))))) (.lam (.lam (.app .refl (.app .root .refl))))
      (.lam (.lam (.app .refl (.app .root .refl)))))))
      (.symm (.trans (n := (lam (app (lam (lam (app (var none) (app (var (some none)) (lam (app (var (some none)) (var (some none)))))))) (app (app (var none) (lam (app (lam (app (var none) (var none))) (lam (app (var none) (var none)))))) (app (var none) (lam (app (lam (app (var none) (var none))) (lam (app (var none) (var none)))))))))) (.lam (.app .refl .root))
      (.lam .root))))
  · exact .inl (.trans (n := (lam (app (lam (app (var none) (lam (app (var none) (var none))))) (lam (app (var none) (app (var (some none)) (lam (app (var (some none)) (var (some none)))))))))) (.lam (.app .refl .root))
      (.trans (n := (lam (app (lam (app (var none) (app (var (some none)) (lam (app (var (some none)) (var (some none))))))) (lam (app (var none) (var none)))))) (.lam .root)
      (.trans (n := (lam (app (lam (app (var none) (var none))) (app (var none) (lam (app (lam (app (var none) (var none))) (lam (app (var none) (var none))))))))) (.lam .root)
      (.lam .root))))
end Row03

-- λx y.y y (x (λz.z (y (λu.z))))  /  LLAA00A1LA0A1L1  /  C009
namespace Row04
def F : Closed := (lam (lam (app (app (var none) (var none)) (app (var (some none)) (lam (app (var none) (app (var (some none)) (lam (var (some none))))))))))
def A : Closed := (lam (lam (app (app (var none) (var none)) (app (app (lam (app (var none) (app (var (some none)) (lam (var (some none)))))) (lam (app (var none) (app (var (some none)) (lam (var (some none))))))) (var (some none))))))
def B : Closed := (lam (app (var none) (lam (app (var none) (var none)))))
def G : Closed := (lam (app (app (lam (app (var none) (var none))) (lam (app (var none) (var none)))) (var none)))
theorem supply : Infinite G := by
  unfold G
  apply Address.infinite (p := [.right]) _ .refl
  intro A x
  exact (.right inertO .here)
theorem result : Infinite F := by
  refine transport (a := A) (b := B) supply ?_ ?_
  · exact (.trans (n := (lam (lam (app (app (var none) (var none)) (app (app (app (var none) (lam (lam (app (var none) (app (var (some (some none))) (lam (var (some none)))))))) (app (var none) (lam (app (var (some none)) (lam (lam (app (var none) (app (var (some (some (some none)))) (lam (var (some none))))))))))) (app (app (lam (app (var none) (var none))) (lam (app (var none) (var none)))) (var (some none)))))))) (.trans (n := (lam (app (lam (lam (app (app (var none) (var none)) (app (var (some none)) (lam (app (var none) (app (var (some none)) (lam (var (some none)))))))))) (app (lam (lam (app (app (var none) (var none)) (app (app (lam (app (var none) (app (var (some none)) (lam (var (some none)))))) (app (var none) (lam (lam (app (var none) (app (var (some (some none))) (lam (var (some none))))))))) (var (some none)))))) (var none))))) (.lam (.app .refl (.app (.lam (.lam (.app .refl (.app .root .refl)))) .refl)))
      (.trans (n := (lam (app (lam (lam (app (app (var none) (var none)) (app (var (some none)) (lam (app (var none) (app (var (some none)) (lam (var (some none)))))))))) (app (lam (lam (app (app (var none) (var none)) (app (app (app (var none) (lam (lam (app (var none) (app (var (some (some none))) (lam (var (some none)))))))) (app (var none) (lam (app (var (some none)) (lam (lam (app (var none) (app (var (some (some (some none)))) (lam (var (some none))))))))))) (var (some none)))))) (var none))))) (.lam (.app .refl (.app (.lam (.lam (.app .refl (.app .root .refl)))) .refl)))
      (.trans (n := (lam (app (lam (lam (app (app (var none) (var none)) (app (var (some none)) (lam (app (var none) (app (var (some none)) (lam (var (some none)))))))))) (lam (app (app (var none) (var none)) (app (app (app (var none) (lam (lam (app (var none) (app (var (some (some none))) (lam (var (some none)))))))) (app (var none) (lam (app (var (some none)) (lam (lam (app (var none) (app (var (some (some (some none)))) (lam (var (some none))))))))))) (var (some none)))))))) (.lam (.app .refl .root))
      (.trans (n := (lam (lam (app (app (var none) (var none)) (app (lam (app (app (var none) (var none)) (app (app (app (var none) (lam (lam (app (var none) (app (var (some (some none))) (lam (var (some none)))))))) (app (var none) (lam (app (var (some none)) (lam (lam (app (var none) (app (var (some (some (some none)))) (lam (var (some none))))))))))) (var (some (some none)))))) (lam (app (var none) (app (var (some none)) (lam (var (some none))))))))))) (.lam .root)
      (.trans (n := (lam (lam (app (app (var none) (var none)) (app (app (lam (app (var none) (app (var (some none)) (lam (var (some none)))))) (lam (app (var none) (app (var (some none)) (lam (var (some none))))))) (app (app (app (lam (app (var none) (app (var (some none)) (lam (var (some none)))))) (lam (lam (app (var none) (app (lam (app (var none) (app (var (some (some (some none)))) (lam (var (some none)))))) (lam (var (some none)))))))) (app (lam (app (var none) (app (var (some none)) (lam (var (some none)))))) (lam (app (lam (app (var none) (app (var (some (some none))) (lam (var (some none)))))) (lam (lam (app (var none) (app (lam (app (var none) (app (var (some (some (some (some none))))) (lam (var (some none)))))) (lam (var (some none))))))))))) (var (some none)))))))) (.lam (.lam (.app .refl .root)))
      (.trans (n := (lam (lam (app (app (var none) (var none)) (app (app (lam (app (var none) (app (var (some none)) (lam (var (some none)))))) (app (var none) (lam (lam (app (var none) (app (var (some (some none))) (lam (var (some none))))))))) (app (app (app (lam (app (var none) (app (var (some none)) (lam (var (some none)))))) (lam (lam (app (var none) (app (lam (app (var none) (app (var (some (some (some none)))) (lam (var (some none)))))) (lam (var (some none)))))))) (app (lam (app (var none) (app (var (some none)) (lam (var (some none)))))) (lam (app (lam (app (var none) (app (var (some (some none))) (lam (var (some none)))))) (lam (lam (app (var none) (app (lam (app (var none) (app (var (some (some (some (some none))))) (lam (var (some none)))))) (lam (var (some none))))))))))) (var (some none)))))))) (.lam (.lam (.app .refl (.app .root .refl))))
      (.trans (n := (lam (lam (app (app (var none) (var none)) (app (app (app (var none) (lam (lam (app (var none) (app (var (some (some none))) (lam (var (some none)))))))) (app (var none) (lam (app (var (some none)) (lam (lam (app (var none) (app (var (some (some (some none)))) (lam (var (some none))))))))))) (app (app (app (lam (app (var none) (app (var (some none)) (lam (var (some none)))))) (lam (lam (app (var none) (app (lam (app (var none) (app (var (some (some (some none)))) (lam (var (some none)))))) (lam (var (some none)))))))) (app (lam (app (var none) (app (var (some none)) (lam (var (some none)))))) (lam (app (lam (app (var none) (app (var (some (some none))) (lam (var (some none)))))) (lam (lam (app (var none) (app (lam (app (var none) (app (var (some (some (some (some none))))) (lam (var (some none)))))) (lam (var (some none))))))))))) (var (some none)))))))) (.lam (.lam (.app .refl (.app .root .refl))))
      (.trans (n := (lam (lam (app (app (var none) (var none)) (app (app (app (var none) (lam (lam (app (var none) (app (var (some (some none))) (lam (var (some none)))))))) (app (var none) (lam (app (var (some none)) (lam (lam (app (var none) (app (var (some (some (some none)))) (lam (var (some none))))))))))) (app (app (app (lam (app (var none) (app (var (some none)) (lam (var (some none)))))) (lam (lam (app (var none) (app (lam (var (some none))) (app (var (some (some none))) (lam (lam (var (some (some none))))))))))) (app (lam (app (var none) (app (var (some none)) (lam (var (some none)))))) (lam (app (lam (app (var none) (app (var (some (some none))) (lam (var (some none)))))) (lam (lam (app (var none) (app (lam (app (var none) (app (var (some (some (some (some none))))) (lam (var (some none)))))) (lam (var (some none))))))))))) (var (some none)))))))) (.lam (.lam (.app .refl (.app .refl (.app (.app (.app .refl (.lam (.lam (.app .refl .root)))) .refl) .refl)))))
      (.trans (n := (lam (lam (app (app (var none) (var none)) (app (app (app (var none) (lam (lam (app (var none) (app (var (some (some none))) (lam (var (some none)))))))) (app (var none) (lam (app (var (some none)) (lam (lam (app (var none) (app (var (some (some (some none)))) (lam (var (some none))))))))))) (app (app (app (lam (app (var none) (app (var (some none)) (lam (var (some none)))))) (lam (lam (app (var none) (var none))))) (app (lam (app (var none) (app (var (some none)) (lam (var (some none)))))) (lam (app (lam (app (var none) (app (var (some (some none))) (lam (var (some none)))))) (lam (lam (app (var none) (app (lam (app (var none) (app (var (some (some (some (some none))))) (lam (var (some none)))))) (lam (var (some none))))))))))) (var (some none)))))))) (.lam (.lam (.app .refl (.app .refl (.app (.app (.app .refl (.lam (.lam (.app .refl .root)))) .refl) .refl)))))
      (.trans (n := (lam (lam (app (app (var none) (var none)) (app (app (app (var none) (lam (lam (app (var none) (app (var (some (some none))) (lam (var (some none)))))))) (app (var none) (lam (app (var (some none)) (lam (lam (app (var none) (app (var (some (some (some none)))) (lam (var (some none))))))))))) (app (app (app (lam (lam (app (var none) (var none)))) (app (var none) (lam (lam (lam (app (var none) (var none))))))) (app (lam (app (var none) (app (var (some none)) (lam (var (some none)))))) (lam (app (lam (app (var none) (app (var (some (some none))) (lam (var (some none)))))) (lam (lam (app (var none) (app (lam (app (var none) (app (var (some (some (some (some none))))) (lam (var (some none)))))) (lam (var (some none))))))))))) (var (some none)))))))) (.lam (.lam (.app .refl (.app .refl (.app (.app .root .refl) .refl)))))
      (.trans (n := (lam (lam (app (app (var none) (var none)) (app (app (app (var none) (lam (lam (app (var none) (app (var (some (some none))) (lam (var (some none)))))))) (app (var none) (lam (app (var (some none)) (lam (lam (app (var none) (app (var (some (some (some none)))) (lam (var (some none))))))))))) (app (app (lam (app (var none) (var none))) (app (lam (app (var none) (app (var (some none)) (lam (var (some none)))))) (lam (app (lam (app (var none) (app (var (some (some none))) (lam (var (some none)))))) (lam (lam (app (var none) (app (lam (app (var none) (app (var (some (some (some (some none))))) (lam (var (some none)))))) (lam (var (some none))))))))))) (var (some none)))))))) (.lam (.lam (.app .refl (.app .refl (.app (.app .root .refl) .refl)))))
      (.trans (n := (lam (lam (app (app (var none) (var none)) (app (app (app (var none) (lam (lam (app (var none) (app (var (some (some none))) (lam (var (some none)))))))) (app (var none) (lam (app (var (some none)) (lam (lam (app (var none) (app (var (some (some (some none)))) (lam (var (some none))))))))))) (app (app (lam (app (var none) (var none))) (app (lam (app (var none) (app (var (some none)) (lam (var (some none)))))) (lam (app (lam (app (var none) (app (var (some (some none))) (lam (var (some none)))))) (lam (lam (app (var none) (app (lam (var (some none))) (app (var (some (some (some none)))) (lam (lam (var (some (some none)))))))))))))) (var (some none)))))))) (.lam (.lam (.app .refl (.app .refl (.app (.app .refl (.app .refl (.lam (.app .refl (.lam (.lam (.app .refl .root))))))) .refl)))))
      (.trans (n := (lam (lam (app (app (var none) (var none)) (app (app (app (var none) (lam (lam (app (var none) (app (var (some (some none))) (lam (var (some none)))))))) (app (var none) (lam (app (var (some none)) (lam (lam (app (var none) (app (var (some (some (some none)))) (lam (var (some none))))))))))) (app (app (lam (app (var none) (var none))) (app (lam (app (var none) (app (var (some none)) (lam (var (some none)))))) (lam (app (lam (app (var none) (app (var (some (some none))) (lam (var (some none)))))) (lam (lam (app (var none) (var none)))))))) (var (some none)))))))) (.lam (.lam (.app .refl (.app .refl (.app (.app .refl (.app .refl (.lam (.app .refl (.lam (.lam (.app .refl .root))))))) .refl)))))
      (.trans (n := (lam (lam (app (app (var none) (var none)) (app (app (app (var none) (lam (lam (app (var none) (app (var (some (some none))) (lam (var (some none)))))))) (app (var none) (lam (app (var (some none)) (lam (lam (app (var none) (app (var (some (some (some none)))) (lam (var (some none))))))))))) (app (app (lam (app (var none) (var none))) (app (lam (app (var none) (app (var (some none)) (lam (var (some none)))))) (lam (app (lam (lam (app (var none) (var none)))) (app (var (some none)) (lam (lam (lam (app (var none) (var none)))))))))) (var (some none)))))))) (.lam (.lam (.app .refl (.app .refl (.app (.app .refl (.app .refl (.lam .root))) .refl)))))
      (.trans (n := (lam (lam (app (app (var none) (var none)) (app (app (app (var none) (lam (lam (app (var none) (app (var (some (some none))) (lam (var (some none)))))))) (app (var none) (lam (app (var (some none)) (lam (lam (app (var none) (app (var (some (some (some none)))) (lam (var (some none))))))))))) (app (app (lam (app (var none) (var none))) (app (lam (app (var none) (app (var (some none)) (lam (var (some none)))))) (lam (lam (app (var none) (var none)))))) (var (some none)))))))) (.lam (.lam (.app .refl (.app .refl (.app (.app .refl (.app .refl (.lam .root))) .refl)))))
      (.trans (n := (lam (lam (app (app (var none) (var none)) (app (app (app (var none) (lam (lam (app (var none) (app (var (some (some none))) (lam (var (some none)))))))) (app (var none) (lam (app (var (some none)) (lam (lam (app (var none) (app (var (some (some (some none)))) (lam (var (some none))))))))))) (app (app (lam (app (var none) (var none))) (app (lam (lam (app (var none) (var none)))) (app (var none) (lam (lam (lam (app (var none) (var none)))))))) (var (some none)))))))) (.lam (.lam (.app .refl (.app .refl (.app (.app .refl .root) .refl)))))
      (.lam (.lam (.app .refl (.app .refl (.app (.app .refl .root) .refl)))))))))))))))))))))
      (.symm (.trans (n := (lam (app (lam (lam (app (app (var none) (var none)) (app (app (lam (app (var none) (app (var (some none)) (lam (var (some none)))))) (app (var none) (lam (lam (app (var none) (app (var (some (some none))) (lam (var (some none))))))))) (var (some none)))))) (app (lam (app (app (lam (app (var none) (var none))) (lam (app (var none) (var none)))) (var none))) (var none))))) (.lam (.app (.lam (.lam (.app .refl (.app .root .refl)))) .refl))
      (.trans (n := (lam (app (lam (lam (app (app (var none) (var none)) (app (app (app (var none) (lam (lam (app (var none) (app (var (some (some none))) (lam (var (some none)))))))) (app (var none) (lam (app (var (some none)) (lam (lam (app (var none) (app (var (some (some (some none)))) (lam (var (some none))))))))))) (var (some none)))))) (app (lam (app (app (lam (app (var none) (var none))) (lam (app (var none) (var none)))) (var none))) (var none))))) (.lam (.app (.lam (.lam (.app .refl (.app .root .refl)))) .refl))
      (.trans (n := (lam (app (lam (lam (app (app (var none) (var none)) (app (app (app (var none) (lam (lam (app (var none) (app (var (some (some none))) (lam (var (some none)))))))) (app (var none) (lam (app (var (some none)) (lam (lam (app (var none) (app (var (some (some (some none)))) (lam (var (some none))))))))))) (var (some none)))))) (app (app (lam (app (var none) (var none))) (lam (app (var none) (var none)))) (var none))))) (.lam (.app .refl .root))
      (.lam .root))))))
  · exact .inr (.trans (n := (lam (app (app (lam (app (var none) (var none))) (lam (app (var none) (var none)))) (app (app (lam (app (var none) (var none))) (lam (app (var none) (var none)))) (var none))))) (.trans (n := (lam (app (lam (app (var none) (lam (app (var none) (var none))))) (app (lam (lam (app (app (var none) (var none)) (app (app (lam (app (var none) (app (var (some none)) (lam (var (some none)))))) (app (var none) (lam (lam (app (var none) (app (var (some (some none))) (lam (var (some none))))))))) (var (some none)))))) (var none))))) (.lam (.app .refl (.app (.lam (.lam (.app .refl (.app .root .refl)))) .refl)))
      (.trans (n := (lam (app (lam (app (var none) (lam (app (var none) (var none))))) (app (lam (lam (app (app (var none) (var none)) (app (app (app (var none) (lam (lam (app (var none) (app (var (some (some none))) (lam (var (some none)))))))) (app (var none) (lam (app (var (some none)) (lam (lam (app (var none) (app (var (some (some (some none)))) (lam (var (some none))))))))))) (var (some none)))))) (var none))))) (.lam (.app .refl (.app (.lam (.lam (.app .refl (.app .root .refl)))) .refl)))
      (.trans (n := (lam (app (lam (app (var none) (lam (app (var none) (var none))))) (lam (app (app (var none) (var none)) (app (app (app (var none) (lam (lam (app (var none) (app (var (some (some none))) (lam (var (some none)))))))) (app (var none) (lam (app (var (some none)) (lam (lam (app (var none) (app (var (some (some (some none)))) (lam (var (some none))))))))))) (var (some none)))))))) (.lam (.app .refl .root))
      (.trans (n := (lam (app (lam (app (app (var none) (var none)) (app (app (app (var none) (lam (lam (app (var none) (app (var (some (some none))) (lam (var (some none)))))))) (app (var none) (lam (app (var (some none)) (lam (lam (app (var none) (app (var (some (some (some none)))) (lam (var (some none))))))))))) (var (some none))))) (lam (app (var none) (var none)))))) (.lam .root)
      (.trans (n := (lam (app (app (lam (app (var none) (var none))) (lam (app (var none) (var none)))) (app (app (app (lam (app (var none) (var none))) (lam (lam (app (var none) (app (lam (app (var none) (var none))) (lam (var (some none)))))))) (app (lam (app (var none) (var none))) (lam (app (lam (app (var none) (var none))) (lam (lam (app (var none) (app (lam (app (var none) (var none))) (lam (var (some none))))))))))) (var none))))) (.lam .root)
      (.trans (n := (lam (app (app (lam (app (var none) (var none))) (lam (app (var none) (var none)))) (app (app (app (lam (app (var none) (var none))) (lam (lam (app (var none) (app (lam (var (some none))) (lam (var (some none)))))))) (app (lam (app (var none) (var none))) (lam (app (lam (app (var none) (var none))) (lam (lam (app (var none) (app (lam (app (var none) (var none))) (lam (var (some none))))))))))) (var none))))) (.lam (.app .refl (.app (.app (.app .refl (.lam (.lam (.app .refl .root)))) .refl) .refl)))
      (.trans (n := (lam (app (app (lam (app (var none) (var none))) (lam (app (var none) (var none)))) (app (app (app (lam (app (var none) (var none))) (lam (lam (app (var none) (var none))))) (app (lam (app (var none) (var none))) (lam (app (lam (app (var none) (var none))) (lam (lam (app (var none) (app (lam (app (var none) (var none))) (lam (var (some none))))))))))) (var none))))) (.lam (.app .refl (.app (.app (.app .refl (.lam (.lam (.app .refl .root)))) .refl) .refl)))
      (.trans (n := (lam (app (app (lam (app (var none) (var none))) (lam (app (var none) (var none)))) (app (app (app (lam (lam (app (var none) (var none)))) (lam (lam (app (var none) (var none))))) (app (lam (app (var none) (var none))) (lam (app (lam (app (var none) (var none))) (lam (lam (app (var none) (app (lam (app (var none) (var none))) (lam (var (some none))))))))))) (var none))))) (.lam (.app .refl (.app (.app .root .refl) .refl)))
      (.trans (n := (lam (app (app (lam (app (var none) (var none))) (lam (app (var none) (var none)))) (app (app (lam (app (var none) (var none))) (app (lam (app (var none) (var none))) (lam (app (lam (app (var none) (var none))) (lam (lam (app (var none) (app (lam (app (var none) (var none))) (lam (var (some none))))))))))) (var none))))) (.lam (.app .refl (.app (.app .root .refl) .refl)))
      (.trans (n := (lam (app (app (lam (app (var none) (var none))) (lam (app (var none) (var none)))) (app (app (lam (app (var none) (var none))) (app (lam (app (var none) (var none))) (lam (app (lam (app (var none) (var none))) (lam (lam (app (var none) (app (lam (var (some none))) (lam (var (some none))))))))))) (var none))))) (.lam (.app .refl (.app (.app .refl (.app .refl (.lam (.app .refl (.lam (.lam (.app .refl .root))))))) .refl)))
      (.trans (n := (lam (app (app (lam (app (var none) (var none))) (lam (app (var none) (var none)))) (app (app (lam (app (var none) (var none))) (app (lam (app (var none) (var none))) (lam (app (lam (app (var none) (var none))) (lam (lam (app (var none) (var none)))))))) (var none))))) (.lam (.app .refl (.app (.app .refl (.app .refl (.lam (.app .refl (.lam (.lam (.app .refl .root))))))) .refl)))
      (.trans (n := (lam (app (app (lam (app (var none) (var none))) (lam (app (var none) (var none)))) (app (app (lam (app (var none) (var none))) (app (lam (app (var none) (var none))) (lam (app (lam (lam (app (var none) (var none)))) (lam (lam (app (var none) (var none)))))))) (var none))))) (.lam (.app .refl (.app (.app .refl (.app .refl (.lam .root))) .refl)))
      (.trans (n := (lam (app (app (lam (app (var none) (var none))) (lam (app (var none) (var none)))) (app (app (lam (app (var none) (var none))) (app (lam (app (var none) (var none))) (lam (lam (app (var none) (var none)))))) (var none))))) (.lam (.app .refl (.app (.app .refl (.app .refl (.lam .root))) .refl)))
      (.trans (n := (lam (app (app (lam (app (var none) (var none))) (lam (app (var none) (var none)))) (app (app (lam (app (var none) (var none))) (app (lam (lam (app (var none) (var none)))) (lam (lam (app (var none) (var none)))))) (var none))))) (.lam (.app .refl (.app (.app .refl .root) .refl)))
      (.lam (.app .refl (.app (.app .refl .root) .refl)))))))))))))))))
      (.symm (.trans (n := (lam (app (lam (app (app (lam (app (var none) (var none))) (lam (app (var none) (var none)))) (var none))) (app (app (lam (app (var none) (var none))) (lam (app (var none) (var none)))) (var none))))) (.lam (.app .refl .root))
      (.lam .root))))
end Row04

-- λx y.y y (x (λz.z z) (λz.y))  /  LLAA00AA1LA00L1  /  C009
namespace Row05
def F : Closed := (lam (lam (app (app (var none) (var none)) (app (app (var (some none)) (lam (app (var none) (var none)))) (lam (var (some none)))))))
def A : Closed := (lam (lam (app (app (var none) (var none)) (app (app (app (lam (app (var none) (var none))) (lam (app (var none) (var none)))) (var (some none))) (lam (var (some none)))))))
def B : Closed := (lam (app (app (var none) (lam (app (var none) (var none)))) (lam (lam (app (var none) (var none))))))
def G : Closed := (lam (app (app (app (lam (app (var none) (var none))) (lam (app (var none) (var none)))) (var none)) (lam (lam (app (var none) (var none))))))
theorem supply : Infinite G := by
  unfold G
  apply Address.infinite (p := [.left, .right]) _ .refl
  intro A x
  exact (.left (Address.inertApp inertO _) (.right inertO .here))
theorem result : Infinite F := by
  refine transport (a := A) (b := B) supply ?_ ?_
  · exact (.trans (n := (lam (lam (app (app (var none) (var none)) (app (app (app (lam (app (var none) (var none))) (lam (app (var none) (var none)))) (app (app (app (lam (app (var none) (var none))) (lam (app (var none) (var none)))) (var (some none))) (lam (lam (app (var none) (var none)))))) (lam (var (some none)))))))) (.trans (n := (lam (app (lam (lam (app (app (var none) (var none)) (app (app (var (some none)) (lam (app (var none) (var none)))) (lam (var (some none))))))) (lam (app (app (var none) (var none)) (app (app (app (lam (app (var none) (var none))) (lam (app (var none) (var none)))) (var (some none))) (lam (var (some none))))))))) (.lam (.app .refl .root))
      (.trans (n := (lam (lam (app (app (var none) (var none)) (app (app (lam (app (app (var none) (var none)) (app (app (app (lam (app (var none) (var none))) (lam (app (var none) (var none)))) (var (some (some none)))) (lam (var (some none)))))) (lam (app (var none) (var none)))) (lam (var (some none)))))))) (.lam .root)
      (.lam (.lam (.app .refl (.app .root .refl))))))
      (.symm (.trans (n := (lam (app (lam (lam (app (app (var none) (var none)) (app (app (app (lam (app (var none) (var none))) (lam (app (var none) (var none)))) (var (some none))) (lam (var (some none))))))) (app (app (app (lam (app (var none) (var none))) (lam (app (var none) (var none)))) (var none)) (lam (lam (app (var none) (var none)))))))) (.lam (.app .refl .root))
      (.lam .root))))
  · exact .inr (.trans (n := (lam (app (app (app (lam (app (var none) (var none))) (lam (app (var none) (var none)))) (app (app (app (lam (app (var none) (var none))) (lam (app (var none) (var none)))) (var none)) (lam (lam (app (var none) (var none)))))) (lam (lam (app (var none) (var none))))))) (.trans (n := (lam (app (lam (app (app (var none) (lam (app (var none) (var none)))) (lam (lam (app (var none) (var none)))))) (lam (app (app (var none) (var none)) (app (app (app (lam (app (var none) (var none))) (lam (app (var none) (var none)))) (var (some none))) (lam (var (some none))))))))) (.lam (.app .refl .root))
      (.trans (n := (lam (app (app (lam (app (app (var none) (var none)) (app (app (app (lam (app (var none) (var none))) (lam (app (var none) (var none)))) (var (some none))) (lam (var (some none)))))) (lam (app (var none) (var none)))) (lam (lam (app (var none) (var none))))))) (.lam .root)
      (.lam (.app .root .refl))))
      (.symm (.trans (n := (lam (app (lam (app (app (app (lam (app (var none) (var none))) (lam (app (var none) (var none)))) (var none)) (lam (lam (app (var none) (var none)))))) (app (app (app (lam (app (var none) (var none))) (lam (app (var none) (var none)))) (var none)) (lam (lam (app (var none) (var none)))))))) (.lam (.app .refl .root))
      (.lam .root))))
end Row05

-- λx y.y (y (λz.y)) (x (λz.z z))  /  LLAA0A0L1A1LA00  /  C009
namespace Row06
def F : Closed := (lam (lam (app (app (var none) (app (var none) (lam (var (some none))))) (app (var (some none)) (lam (app (var none) (var none)))))))
def A : Closed := (lam (lam (app (app (var none) (app (var none) (lam (var (some none))))) (var (some none)))))
def B : Closed := (lam (app (var none) (lam (app (var none) (var none)))))
def G : Closed := (lam (app (app (lam (app (var none) (var none))) (lam (app (var none) (var none)))) (var none)))
theorem supply : Infinite G := by
  unfold G
  apply Address.infinite (p := [.right]) _ .refl
  intro A x
  exact (.right inertO .here)
theorem result : Infinite F := by
  refine transport (a := A) (b := B) supply ?_ ?_
  · exact (.trans (n := (lam (lam (app (app (var none) (app (var none) (lam (var (some none))))) (app (app (lam (app (var none) (var none))) (lam (app (var none) (var none)))) (var (some none))))))) (.trans (n := (lam (app (lam (lam (app (app (var none) (app (var none) (lam (var (some none))))) (app (var (some none)) (lam (app (var none) (var none))))))) (lam (app (app (var none) (app (var none) (lam (var (some none))))) (var (some none))))))) (.lam (.app .refl .root))
      (.trans (n := (lam (lam (app (app (var none) (app (var none) (lam (var (some none))))) (app (lam (app (app (var none) (app (var none) (lam (var (some none))))) (var (some (some none))))) (lam (app (var none) (var none)))))))) (.lam .root)
      (.trans (n := (lam (lam (app (app (var none) (app (var none) (lam (var (some none))))) (app (app (lam (app (var none) (var none))) (app (lam (app (var none) (var none))) (lam (lam (app (var none) (var none)))))) (var (some none))))))) (.lam (.lam (.app .refl .root)))
      (.trans (n := (lam (lam (app (app (var none) (app (var none) (lam (var (some none))))) (app (app (lam (app (var none) (var none))) (app (lam (lam (app (var none) (var none)))) (lam (lam (app (var none) (var none)))))) (var (some none))))))) (.lam (.lam (.app .refl (.app (.app .refl .root) .refl))))
      (.lam (.lam (.app .refl (.app (.app .refl .root) .refl))))))))
      (.symm (.trans (n := (lam (app (lam (lam (app (app (var none) (app (var none) (lam (var (some none))))) (var (some none))))) (app (app (lam (app (var none) (var none))) (lam (app (var none) (var none)))) (var none))))) (.lam (.app .refl .root))
      (.lam .root))))
  · exact .inl (.trans (n := (lam (app (lam (app (var none) (lam (app (var none) (var none))))) (lam (app (app (var none) (app (var none) (lam (var (some none))))) (var (some none))))))) (.lam (.app .refl .root))
      (.trans (n := (lam (app (lam (app (app (var none) (app (var none) (lam (var (some none))))) (var (some none)))) (lam (app (var none) (var none)))))) (.lam .root)
      (.trans (n := (lam (app (app (lam (app (var none) (var none))) (app (lam (app (var none) (var none))) (lam (lam (app (var none) (var none)))))) (var none)))) (.lam .root)
      (.trans (n := (lam (app (app (lam (app (var none) (var none))) (app (lam (lam (app (var none) (var none)))) (lam (lam (app (var none) (var none)))))) (var none)))) (.lam (.app (.app .refl .root) .refl))
      (.lam (.app (.app .refl .root) .refl))))))
end Row06

-- λx y.y (x (λz.z z)) (y (λz.y))  /  LLAA0A1LA00A0L1  /  C002
namespace Row07
def F : Closed := (lam (lam (app (app (var none) (app (var (some none)) (lam (app (var none) (var none))))) (app (var none) (lam (var (some none)))))))
def A : Closed := (lam (lam (app (app (var none) (var (some none))) (app (var none) (lam (var (some none)))))))
def B : Closed := (lam (app (var none) (lam (app (var none) (var none)))))
def G : Closed := (lam (app (app (var none) (var none)) (lam (app (var none) (var none)))))
theorem supply : Infinite G := by
  unfold G
  exact Head.firstArgument .refl (.app (.app .base))
theorem result : Infinite F := by
  refine transport (a := A) (b := B) supply ?_ ?_
  · exact (.trans (n := (lam (lam (app (app (var none) (app (app (var (some none)) (var (some none))) (lam (app (var none) (var none))))) (app (var none) (lam (var (some none)))))))) (.trans (n := (lam (app (lam (lam (app (app (var none) (app (var (some none)) (lam (app (var none) (var none))))) (app (var none) (lam (var (some none))))))) (lam (app (app (var none) (var (some none))) (app (var none) (lam (var (some none))))))))) (.lam (.app .refl .root))
      (.trans (n := (lam (lam (app (app (var none) (app (lam (app (app (var none) (var (some (some none)))) (app (var none) (lam (var (some none)))))) (lam (app (var none) (var none))))) (app (var none) (lam (var (some none)))))))) (.lam .root)
      (.trans (n := (lam (lam (app (app (var none) (app (app (lam (app (var none) (var none))) (var (some none))) (app (lam (app (var none) (var none))) (lam (lam (app (var none) (var none))))))) (app (var none) (lam (var (some none)))))))) (.lam (.lam (.app (.app .refl .root) .refl)))
      (.trans (n := (lam (lam (app (app (var none) (app (app (var (some none)) (var (some none))) (app (lam (app (var none) (var none))) (lam (lam (app (var none) (var none))))))) (app (var none) (lam (var (some none)))))))) (.lam (.lam (.app (.app .refl (.app .root .refl)) .refl)))
      (.trans (n := (lam (lam (app (app (var none) (app (app (var (some none)) (var (some none))) (app (lam (lam (app (var none) (var none)))) (lam (lam (app (var none) (var none))))))) (app (var none) (lam (var (some none)))))))) (.lam (.lam (.app (.app .refl (.app .refl .root)) .refl)))
      (.lam (.lam (.app (.app .refl (.app .refl .root)) .refl))))))))
      (.symm (.trans (n := (lam (app (lam (lam (app (app (var none) (var (some none))) (app (var none) (lam (var (some none))))))) (app (app (var none) (var none)) (lam (app (var none) (var none))))))) (.lam (.app .refl .root))
      (.lam .root))))
  · exact .inl (.trans (n := (lam (app (lam (app (var none) (lam (app (var none) (var none))))) (lam (app (app (var none) (var (some none))) (app (var none) (lam (var (some none))))))))) (.lam (.app .refl .root))
      (.trans (n := (lam (app (lam (app (app (var none) (var (some none))) (app (var none) (lam (var (some none)))))) (lam (app (var none) (var none)))))) (.lam .root)
      (.trans (n := (lam (app (app (lam (app (var none) (var none))) (var none)) (app (lam (app (var none) (var none))) (lam (lam (app (var none) (var none)))))))) (.lam .root)
      (.trans (n := (lam (app (app (var none) (var none)) (app (lam (app (var none) (var none))) (lam (lam (app (var none) (var none)))))))) (.lam (.app .root .refl))
      (.trans (n := (lam (app (app (var none) (var none)) (app (lam (lam (app (var none) (var none)))) (lam (lam (app (var none) (var none)))))))) (.lam (.app .refl .root))
      (.lam (.app .refl .root)))))))
end Row07

-- λx y.y (x (λz.z z)) (λz.y y)  /  LLAA0A1LA00LA11  /  C002
namespace Row08
def F : Closed := (lam (lam (app (app (var none) (app (var (some none)) (lam (app (var none) (var none))))) (lam (app (var (some none)) (var (some none)))))))
def A : Closed := (lam (lam (app (app (var none) (var (some none))) (lam (app (var (some none)) (var (some none)))))))
def B : Closed := (lam (app (var none) (lam (app (var none) (var none)))))
def G : Closed := (lam (app (app (var none) (var none)) (lam (app (lam (app (var none) (var none))) (lam (app (var none) (var none)))))))
theorem supply : Infinite G := by
  unfold G
  exact Head.firstArgument .refl (.app (.app .base))
theorem result : Infinite F := by
  refine transport (a := A) (b := B) supply ?_ ?_
  · exact (.trans (n := (lam (lam (app (app (var none) (app (app (var (some none)) (var (some none))) (lam (app (lam (app (var none) (var none))) (lam (app (var none) (var none))))))) (lam (app (var (some none)) (var (some none)))))))) (.trans (n := (lam (app (lam (lam (app (app (var none) (app (var (some none)) (lam (app (var none) (var none))))) (lam (app (var (some none)) (var (some none))))))) (lam (app (app (var none) (var (some none))) (lam (app (var (some none)) (var (some none))))))))) (.lam (.app .refl .root))
      (.trans (n := (lam (lam (app (app (var none) (app (lam (app (app (var none) (var (some (some none)))) (lam (app (var (some none)) (var (some none)))))) (lam (app (var none) (var none))))) (lam (app (var (some none)) (var (some none)))))))) (.lam .root)
      (.trans (n := (lam (lam (app (app (var none) (app (app (lam (app (var none) (var none))) (var (some none))) (lam (app (lam (app (var none) (var none))) (lam (app (var none) (var none))))))) (lam (app (var (some none)) (var (some none)))))))) (.lam (.lam (.app (.app .refl .root) .refl)))
      (.lam (.lam (.app (.app .refl (.app .root .refl)) .refl))))))
      (.symm (.trans (n := (lam (app (lam (lam (app (app (var none) (var (some none))) (lam (app (var (some none)) (var (some none))))))) (app (app (var none) (var none)) (lam (app (lam (app (var none) (var none))) (lam (app (var none) (var none))))))))) (.lam (.app .refl .root))
      (.lam .root))))
  · exact .inl (.trans (n := (lam (app (lam (app (var none) (lam (app (var none) (var none))))) (lam (app (app (var none) (var (some none))) (lam (app (var (some none)) (var (some none))))))))) (.lam (.app .refl .root))
      (.trans (n := (lam (app (lam (app (app (var none) (var (some none))) (lam (app (var (some none)) (var (some none)))))) (lam (app (var none) (var none)))))) (.lam .root)
      (.trans (n := (lam (app (app (lam (app (var none) (var none))) (var none)) (lam (app (lam (app (var none) (var none))) (lam (app (var none) (var none)))))))) (.lam .root)
      (.lam (.app .root .refl)))))
end Row08

-- λx y.y (λz.y) (y (x (λz.z z)))  /  LLAA0L1A0A1LA00  /  C002
namespace Row09
def F : Closed := (lam (lam (app (app (var none) (lam (var (some none)))) (app (var none) (app (var (some none)) (lam (app (var none) (var none))))))))
def A : Closed := (lam (lam (app (app (var none) (lam (var (some none)))) (app (var none) (var (some none))))))
def B : Closed := (lam (app (var none) (lam (app (var none) (var none)))))
def G : Closed := (lam (app (app (var none) (var none)) (app (var none) (var none))))
theorem supply : Infinite G := by
  unfold G
  exact Head.firstArgument .refl (.app (.app .base))
theorem result : Infinite F := by
  refine transport (a := A) (b := B) supply ?_ ?_
  · exact (.trans (n := (lam (lam (app (app (var none) (lam (var (some none)))) (app (var none) (app (app (var (some none)) (var (some none))) (app (var (some none)) (var (some none))))))))) (.trans (n := (lam (app (lam (lam (app (app (var none) (lam (var (some none)))) (app (var none) (app (var (some none)) (lam (app (var none) (var none)))))))) (lam (app (app (var none) (lam (var (some none)))) (app (var none) (var (some none)))))))) (.lam (.app .refl .root))
      (.trans (n := (lam (lam (app (app (var none) (lam (var (some none)))) (app (var none) (app (lam (app (app (var none) (lam (var (some none)))) (app (var none) (var (some (some none)))))) (lam (app (var none) (var none))))))))) (.lam .root)
      (.trans (n := (lam (lam (app (app (var none) (lam (var (some none)))) (app (var none) (app (app (lam (app (var none) (var none))) (lam (lam (app (var none) (var none))))) (app (lam (app (var none) (var none))) (var (some none))))))))) (.lam (.lam (.app .refl (.app .refl .root))))
      (.trans (n := (lam (lam (app (app (var none) (lam (var (some none)))) (app (var none) (app (app (lam (lam (app (var none) (var none)))) (lam (lam (app (var none) (var none))))) (app (lam (app (var none) (var none))) (var (some none))))))))) (.lam (.lam (.app .refl (.app .refl (.app .root .refl)))))
      (.trans (n := (lam (lam (app (app (var none) (lam (var (some none)))) (app (var none) (app (lam (app (var none) (var none))) (app (lam (app (var none) (var none))) (var (some none))))))))) (.lam (.lam (.app .refl (.app .refl (.app .root .refl)))))
      (.trans (n := (lam (lam (app (app (var none) (lam (var (some none)))) (app (var none) (app (lam (app (var none) (var none))) (app (var (some none)) (var (some none))))))))) (.lam (.lam (.app .refl (.app .refl (.app .refl .root)))))
      (.lam (.lam (.app .refl (.app .refl .root))))))))))
      (.symm (.trans (n := (lam (app (lam (lam (app (app (var none) (lam (var (some none)))) (app (var none) (var (some none)))))) (app (app (var none) (var none)) (app (var none) (var none)))))) (.lam (.app .refl .root))
      (.lam .root))))
  · exact .inl (.trans (n := (lam (app (lam (app (var none) (lam (app (var none) (var none))))) (lam (app (app (var none) (lam (var (some none)))) (app (var none) (var (some none)))))))) (.lam (.app .refl .root))
      (.trans (n := (lam (app (lam (app (app (var none) (lam (var (some none)))) (app (var none) (var (some none))))) (lam (app (var none) (var none)))))) (.lam .root)
      (.trans (n := (lam (app (app (lam (app (var none) (var none))) (lam (lam (app (var none) (var none))))) (app (lam (app (var none) (var none))) (var none))))) (.lam .root)
      (.trans (n := (lam (app (app (lam (lam (app (var none) (var none)))) (lam (lam (app (var none) (var none))))) (app (lam (app (var none) (var none))) (var none))))) (.lam (.app .root .refl))
      (.trans (n := (lam (app (lam (app (var none) (var none))) (app (lam (app (var none) (var none))) (var none))))) (.lam (.app .root .refl))
      (.trans (n := (lam (app (lam (app (var none) (var none))) (app (var none) (var none))))) (.lam (.app .refl .root))
      (.lam .root)))))))
end Row09

-- λx y.y (λz.y) (x (λz.z z) y)  /  LLAA0L1AA1LA000  /  C002
namespace Row10
def F : Closed := (lam (lam (app (app (var none) (lam (var (some none)))) (app (app (var (some none)) (lam (app (var none) (var none)))) (var none)))))
def A : Closed := (lam (lam (app (app (var none) (lam (var (some none)))) (app (var (some none)) (var none)))))
def B : Closed := (lam (app (var none) (lam (app (var none) (var none)))))
def G : Closed := (lam (app (app (var none) (lam (app (var none) (var none)))) (app (var none) (lam (app (var none) (var none))))))
theorem supply : Infinite G := by
  unfold G
  exact Head.firstArgument .refl (.app (.app .base))
theorem result : Infinite F := by
  refine transport (a := A) (b := B) supply ?_ ?_
  · exact (.trans (n := (lam (lam (app (app (var none) (lam (var (some none)))) (app (app (app (var (some none)) (lam (app (var none) (var none)))) (app (var (some none)) (lam (app (var none) (var none))))) (var none)))))) (.trans (n := (lam (app (lam (lam (app (app (var none) (lam (var (some none)))) (app (app (var (some none)) (lam (app (var none) (var none)))) (var none))))) (lam (app (app (var none) (lam (var (some none)))) (app (var (some none)) (var none))))))) (.lam (.app .refl .root))
      (.trans (n := (lam (lam (app (app (var none) (lam (var (some none)))) (app (app (lam (app (app (var none) (lam (var (some none)))) (app (var (some (some none))) (var none)))) (lam (app (var none) (var none)))) (var none)))))) (.lam .root)
      (.trans (n := (lam (lam (app (app (var none) (lam (var (some none)))) (app (app (app (lam (app (var none) (var none))) (lam (lam (app (var none) (var none))))) (app (var (some none)) (lam (app (var none) (var none))))) (var none)))))) (.lam (.lam (.app .refl (.app .root .refl))))
      (.trans (n := (lam (lam (app (app (var none) (lam (var (some none)))) (app (app (app (lam (lam (app (var none) (var none)))) (lam (lam (app (var none) (var none))))) (app (var (some none)) (lam (app (var none) (var none))))) (var none)))))) (.lam (.lam (.app .refl (.app (.app .root .refl) .refl))))
      (.trans (n := (lam (lam (app (app (var none) (lam (var (some none)))) (app (app (lam (app (var none) (var none))) (app (var (some none)) (lam (app (var none) (var none))))) (var none)))))) (.lam (.lam (.app .refl (.app (.app .root .refl) .refl))))
      (.lam (.lam (.app .refl (.app .root .refl)))))))))
      (.symm (.trans (n := (lam (app (lam (lam (app (app (var none) (lam (var (some none)))) (app (var (some none)) (var none))))) (app (app (var none) (lam (app (var none) (var none)))) (app (var none) (lam (app (var none) (var none)))))))) (.lam (.app .refl .root))
      (.lam .root))))
  · exact .inl (.trans (n := (lam (app (lam (app (var none) (lam (app (var none) (var none))))) (lam (app (app (var none) (lam (var (some none)))) (app (var (some none)) (var none))))))) (.lam (.app .refl .root))
      (.trans (n := (lam (app (lam (app (app (var none) (lam (var (some none)))) (app (var (some none)) (var none)))) (lam (app (var none) (var none)))))) (.lam .root)
      (.trans (n := (lam (app (app (lam (app (var none) (var none))) (lam (lam (app (var none) (var none))))) (app (var none) (lam (app (var none) (var none))))))) (.lam .root)
      (.trans (n := (lam (app (app (lam (lam (app (var none) (var none)))) (lam (lam (app (var none) (var none))))) (app (var none) (lam (app (var none) (var none))))))) (.lam (.app .root .refl))
      (.trans (n := (lam (app (lam (app (var none) (var none))) (app (var none) (lam (app (var none) (var none))))))) (.lam (.app .root .refl))
      (.lam .root))))))
end Row10

-- λx y.y (λz.y y) (x (λz.z z))  /  LLAA0LA11A1LA00  /  C009
namespace Row11
def F : Closed := (lam (lam (app (app (var none) (lam (app (var (some none)) (var (some none))))) (app (var (some none)) (lam (app (var none) (var none)))))))
def A : Closed := (lam (lam (app (app (var none) (lam (app (var (some none)) (var (some none))))) (var (some none)))))
def B : Closed := (lam (app (var none) (lam (app (var none) (var none)))))
def G : Closed := (lam (app (app (lam (app (var none) (var none))) (lam (app (var none) (var none)))) (var none)))
theorem supply : Infinite G := by
  unfold G
  apply Address.infinite (p := [.right]) _ .refl
  intro A x
  exact (.right inertO .here)
theorem result : Infinite F := by
  refine transport (a := A) (b := B) supply ?_ ?_
  · exact (.trans (n := (lam (lam (app (app (var none) (lam (app (var (some none)) (var (some none))))) (app (app (lam (app (var none) (var none))) (lam (app (var none) (var none)))) (var (some none))))))) (.trans (n := (lam (app (lam (lam (app (app (var none) (lam (app (var (some none)) (var (some none))))) (app (var (some none)) (lam (app (var none) (var none))))))) (lam (app (app (var none) (lam (app (var (some none)) (var (some none))))) (var (some none))))))) (.lam (.app .refl .root))
      (.trans (n := (lam (lam (app (app (var none) (lam (app (var (some none)) (var (some none))))) (app (lam (app (app (var none) (lam (app (var (some none)) (var (some none))))) (var (some (some none))))) (lam (app (var none) (var none)))))))) (.lam .root)
      (.trans (n := (lam (lam (app (app (var none) (lam (app (var (some none)) (var (some none))))) (app (app (lam (app (var none) (var none))) (lam (app (lam (app (var none) (var none))) (lam (app (var none) (var none)))))) (var (some none))))))) (.lam (.lam (.app .refl .root)))
      (.trans (n := (lam (lam (app (app (var none) (lam (app (var (some none)) (var (some none))))) (app (app (lam (app (lam (app (var none) (var none))) (lam (app (var none) (var none))))) (lam (app (lam (app (var none) (var none))) (lam (app (var none) (var none)))))) (var (some none))))))) (.lam (.lam (.app .refl (.app .root .refl))))
      (.lam (.lam (.app .refl (.app .root .refl))))))))
      (.symm (.trans (n := (lam (app (lam (lam (app (app (var none) (lam (app (var (some none)) (var (some none))))) (var (some none))))) (app (app (lam (app (var none) (var none))) (lam (app (var none) (var none)))) (var none))))) (.lam (.app .refl .root))
      (.lam .root))))
  · exact .inl (.trans (n := (lam (app (lam (app (var none) (lam (app (var none) (var none))))) (lam (app (app (var none) (lam (app (var (some none)) (var (some none))))) (var (some none))))))) (.lam (.app .refl .root))
      (.trans (n := (lam (app (lam (app (app (var none) (lam (app (var (some none)) (var (some none))))) (var (some none)))) (lam (app (var none) (var none)))))) (.lam .root)
      (.trans (n := (lam (app (app (lam (app (var none) (var none))) (lam (app (lam (app (var none) (var none))) (lam (app (var none) (var none)))))) (var none)))) (.lam .root)
      (.trans (n := (lam (app (app (lam (app (lam (app (var none) (var none))) (lam (app (var none) (var none))))) (lam (app (lam (app (var none) (var none))) (lam (app (var none) (var none)))))) (var none)))) (.lam (.app .root .refl))
      (.lam (.app .root .refl))))))
end Row11

-- λx y.y y y (x (λz u.u u))  /  LLAAA000A1LLA00  /  C002
namespace Row12
def F : Closed := (lam (lam (app (app (app (var none) (var none)) (var none)) (app (var (some none)) (lam (lam (app (var none) (var none))))))))
def A : Closed := (lam (lam (app (app (app (var none) (var none)) (var none)) (var (some none)))))
def B : Closed := (lam (app (var none) (lam (lam (app (var none) (var none))))))
def G : Closed := (lam (app (var none) (var none)))
theorem supply : Infinite G := by
  unfold G
  exact Head.firstArgument .refl (.app .base)
theorem result : Infinite F := by
  refine transport (a := A) (b := B) supply ?_ ?_
  · exact (.trans (n := (lam (lam (app (app (app (var none) (var none)) (var none)) (app (var (some none)) (var (some none))))))) (.trans (n := (lam (app (lam (lam (app (app (app (var none) (var none)) (var none)) (app (var (some none)) (lam (lam (app (var none) (var none)))))))) (lam (app (app (app (var none) (var none)) (var none)) (var (some none))))))) (.lam (.app .refl .root))
      (.trans (n := (lam (lam (app (app (app (var none) (var none)) (var none)) (app (lam (app (app (app (var none) (var none)) (var none)) (var (some (some none))))) (lam (lam (app (var none) (var none))))))))) (.lam .root)
      (.trans (n := (lam (lam (app (app (app (var none) (var none)) (var none)) (app (app (app (lam (lam (app (var none) (var none)))) (lam (lam (app (var none) (var none))))) (lam (lam (app (var none) (var none))))) (var (some none))))))) (.lam (.lam (.app .refl .root)))
      (.trans (n := (lam (lam (app (app (app (var none) (var none)) (var none)) (app (app (lam (app (var none) (var none))) (lam (lam (app (var none) (var none))))) (var (some none))))))) (.lam (.lam (.app .refl (.app (.app .root .refl) .refl))))
      (.trans (n := (lam (lam (app (app (app (var none) (var none)) (var none)) (app (app (lam (lam (app (var none) (var none)))) (lam (lam (app (var none) (var none))))) (var (some none))))))) (.lam (.lam (.app .refl (.app .root .refl))))
      (.trans (n := (lam (lam (app (app (app (var none) (var none)) (var none)) (app (lam (app (var none) (var none))) (var (some none))))))) (.lam (.lam (.app .refl (.app .root .refl))))
      (.lam (.lam (.app .refl .root)))))))))
      (.symm (.trans (n := (lam (app (lam (lam (app (app (app (var none) (var none)) (var none)) (var (some none))))) (app (var none) (var none))))) (.lam (.app .refl .root))
      (.lam .root))))
  · exact .inl (.trans (n := (lam (app (lam (app (var none) (lam (lam (app (var none) (var none)))))) (lam (app (app (app (var none) (var none)) (var none)) (var (some none))))))) (.lam (.app .refl .root))
      (.trans (n := (lam (app (lam (app (app (app (var none) (var none)) (var none)) (var (some none)))) (lam (lam (app (var none) (var none))))))) (.lam .root)
      (.trans (n := (lam (app (app (app (lam (lam (app (var none) (var none)))) (lam (lam (app (var none) (var none))))) (lam (lam (app (var none) (var none))))) (var none)))) (.lam .root)
      (.trans (n := (lam (app (app (lam (app (var none) (var none))) (lam (lam (app (var none) (var none))))) (var none)))) (.lam (.app (.app .root .refl) .refl))
      (.trans (n := (lam (app (app (lam (lam (app (var none) (var none)))) (lam (lam (app (var none) (var none))))) (var none)))) (.lam (.app .root .refl))
      (.trans (n := (lam (app (lam (app (var none) (var none))) (var none)))) (.lam (.app .root .refl))
      (.lam .root)))))))
end Row12

-- λx y.y y (x (λz.z z)) (λz.y)  /  LLAAA00A1LA00L1  /  C009
namespace Row13
def F : Closed := (lam (lam (app (app (app (var none) (var none)) (app (var (some none)) (lam (app (var none) (var none))))) (lam (var (some none))))))
def A : Closed := (lam (lam (app (app (app (var none) (var none)) (var (some none))) (lam (var (some none))))))
def B : Closed := (lam (app (var none) (lam (app (var none) (var none)))))
def G : Closed := (lam (app (app (app (lam (app (var none) (var none))) (lam (app (var none) (var none)))) (var none)) (lam (lam (app (var none) (var none))))))
theorem supply : Infinite G := by
  unfold G
  apply Address.infinite (p := [.left, .right]) _ .refl
  intro A x
  exact (.left (Address.inertApp inertO _) (.right inertO .here))
theorem result : Infinite F := by
  refine transport (a := A) (b := B) supply ?_ ?_
  · exact (.trans (n := (lam (lam (app (app (app (var none) (var none)) (app (app (app (lam (app (var none) (var none))) (lam (app (var none) (var none)))) (var (some none))) (lam (lam (app (var none) (var none)))))) (lam (var (some none))))))) (.trans (n := (lam (app (lam (lam (app (app (app (var none) (var none)) (app (var (some none)) (lam (app (var none) (var none))))) (lam (var (some none)))))) (lam (app (app (app (var none) (var none)) (var (some none))) (lam (var (some none)))))))) (.lam (.app .refl .root))
      (.trans (n := (lam (lam (app (app (app (var none) (var none)) (app (lam (app (app (app (var none) (var none)) (var (some (some none)))) (lam (var (some none))))) (lam (app (var none) (var none))))) (lam (var (some none))))))) (.lam .root)
      (.lam (.lam (.app (.app .refl .root) .refl)))))
      (.symm (.trans (n := (lam (app (lam (lam (app (app (app (var none) (var none)) (var (some none))) (lam (var (some none)))))) (app (app (app (lam (app (var none) (var none))) (lam (app (var none) (var none)))) (var none)) (lam (lam (app (var none) (var none)))))))) (.lam (.app .refl .root))
      (.lam .root))))
  · exact .inl (.trans (n := (lam (app (lam (app (var none) (lam (app (var none) (var none))))) (lam (app (app (app (var none) (var none)) (var (some none))) (lam (var (some none)))))))) (.lam (.app .refl .root))
      (.trans (n := (lam (app (lam (app (app (app (var none) (var none)) (var (some none))) (lam (var (some none))))) (lam (app (var none) (var none)))))) (.lam .root)
      (.lam .root)))
end Row13

-- λx y.y y (λz.y) (x (λz.z z))  /  LLAAA00L1A1LA00  /  C009
namespace Row14
def F : Closed := (lam (lam (app (app (app (var none) (var none)) (lam (var (some none)))) (app (var (some none)) (lam (app (var none) (var none)))))))
def A : Closed := (lam (lam (app (app (app (var none) (var none)) (lam (var (some none)))) (var (some none)))))
def B : Closed := (lam (app (var none) (lam (app (var none) (var none)))))
def G : Closed := (lam (app (app (app (lam (app (var none) (var none))) (lam (app (var none) (var none)))) (lam (lam (app (var none) (var none))))) (var none)))
theorem supply : Infinite G := by
  unfold G
  apply Address.infinite (p := [.right]) _ .refl
  intro A x
  exact (.right (Address.inertApp inertO _) .here)
theorem result : Infinite F := by
  refine transport (a := A) (b := B) supply ?_ ?_
  · exact (.trans (n := (lam (lam (app (app (app (var none) (var none)) (lam (var (some none)))) (app (app (app (lam (app (var none) (var none))) (lam (app (var none) (var none)))) (lam (lam (app (var none) (var none))))) (var (some none))))))) (.trans (n := (lam (app (lam (lam (app (app (app (var none) (var none)) (lam (var (some none)))) (app (var (some none)) (lam (app (var none) (var none))))))) (lam (app (app (app (var none) (var none)) (lam (var (some none)))) (var (some none))))))) (.lam (.app .refl .root))
      (.trans (n := (lam (lam (app (app (app (var none) (var none)) (lam (var (some none)))) (app (lam (app (app (app (var none) (var none)) (lam (var (some none)))) (var (some (some none))))) (lam (app (var none) (var none)))))))) (.lam .root)
      (.lam (.lam (.app .refl .root)))))
      (.symm (.trans (n := (lam (app (lam (lam (app (app (app (var none) (var none)) (lam (var (some none)))) (var (some none))))) (app (app (app (lam (app (var none) (var none))) (lam (app (var none) (var none)))) (lam (lam (app (var none) (var none))))) (var none))))) (.lam (.app .refl .root))
      (.lam .root))))
  · exact .inl (.trans (n := (lam (app (lam (app (var none) (lam (app (var none) (var none))))) (lam (app (app (app (var none) (var none)) (lam (var (some none)))) (var (some none))))))) (.lam (.app .refl .root))
      (.trans (n := (lam (app (lam (app (app (app (var none) (var none)) (lam (var (some none)))) (var (some none)))) (lam (app (var none) (var none)))))) (.lam .root)
      (.lam .root)))
end Row14

-- λx y.y (λz.y) y (x (λz.z z))  /  LLAAA0L10A1LA00  /  C009
namespace Row15
def F : Closed := (lam (lam (app (app (app (var none) (lam (var (some none)))) (var none)) (app (var (some none)) (lam (app (var none) (var none)))))))
def A : Closed := (lam (lam (app (app (app (var none) (lam (var (some none)))) (var none)) (var (some none)))))
def B : Closed := (lam (app (var none) (lam (app (var none) (var none)))))
def G : Closed := (lam (app (app (lam (app (var none) (var none))) (lam (app (var none) (var none)))) (var none)))
theorem supply : Infinite G := by
  unfold G
  apply Address.infinite (p := [.right]) _ .refl
  intro A x
  exact (.right inertO .here)
theorem result : Infinite F := by
  refine transport (a := A) (b := B) supply ?_ ?_
  · exact (.trans (n := (lam (lam (app (app (app (var none) (lam (var (some none)))) (var none)) (app (app (lam (app (var none) (var none))) (lam (app (var none) (var none)))) (var (some none))))))) (.trans (n := (lam (app (lam (lam (app (app (app (var none) (lam (var (some none)))) (var none)) (app (var (some none)) (lam (app (var none) (var none))))))) (lam (app (app (app (var none) (lam (var (some none)))) (var none)) (var (some none))))))) (.lam (.app .refl .root))
      (.trans (n := (lam (lam (app (app (app (var none) (lam (var (some none)))) (var none)) (app (lam (app (app (app (var none) (lam (var (some none)))) (var none)) (var (some (some none))))) (lam (app (var none) (var none)))))))) (.lam .root)
      (.trans (n := (lam (lam (app (app (app (var none) (lam (var (some none)))) (var none)) (app (app (app (lam (app (var none) (var none))) (lam (lam (app (var none) (var none))))) (lam (app (var none) (var none)))) (var (some none))))))) (.lam (.lam (.app .refl .root)))
      (.trans (n := (lam (lam (app (app (app (var none) (lam (var (some none)))) (var none)) (app (app (app (lam (lam (app (var none) (var none)))) (lam (lam (app (var none) (var none))))) (lam (app (var none) (var none)))) (var (some none))))))) (.lam (.lam (.app .refl (.app (.app .root .refl) .refl))))
      (.lam (.lam (.app .refl (.app (.app .root .refl) .refl))))))))
      (.symm (.trans (n := (lam (app (lam (lam (app (app (app (var none) (lam (var (some none)))) (var none)) (var (some none))))) (app (app (lam (app (var none) (var none))) (lam (app (var none) (var none)))) (var none))))) (.lam (.app .refl .root))
      (.lam .root))))
  · exact .inl (.trans (n := (lam (app (lam (app (var none) (lam (app (var none) (var none))))) (lam (app (app (app (var none) (lam (var (some none)))) (var none)) (var (some none))))))) (.lam (.app .refl .root))
      (.trans (n := (lam (app (lam (app (app (app (var none) (lam (var (some none)))) (var none)) (var (some none)))) (lam (app (var none) (var none)))))) (.lam .root)
      (.trans (n := (lam (app (app (app (lam (app (var none) (var none))) (lam (lam (app (var none) (var none))))) (lam (app (var none) (var none)))) (var none)))) (.lam .root)
      (.trans (n := (lam (app (app (app (lam (lam (app (var none) (var none)))) (lam (lam (app (var none) (var none))))) (lam (app (var none) (var none)))) (var none)))) (.lam (.app (.app .root .refl) .refl))
      (.lam (.app (.app .root .refl) .refl))))))
end Row15

-- λx y.y (λz.y) (x (λz.z z)) y  /  LLAAA0L1A1LA000  /  C002
namespace Row16
def F : Closed := (lam (lam (app (app (app (var none) (lam (var (some none)))) (app (var (some none)) (lam (app (var none) (var none))))) (var none))))
def A : Closed := (lam (lam (app (app (app (var none) (lam (var (some none)))) (var (some none))) (var none))))
def B : Closed := (lam (app (var none) (lam (app (var none) (var none)))))
def G : Closed := (lam (app (app (var none) (var none)) (lam (app (var none) (var none)))))
theorem supply : Infinite G := by
  unfold G
  exact Head.firstArgument .refl (.app (.app .base))
theorem result : Infinite F := by
  refine transport (a := A) (b := B) supply ?_ ?_
  · exact (.trans (n := (lam (lam (app (app (app (var none) (lam (var (some none)))) (app (app (var (some none)) (var (some none))) (lam (app (var none) (var none))))) (var none))))) (.trans (n := (lam (app (lam (lam (app (app (app (var none) (lam (var (some none)))) (app (var (some none)) (lam (app (var none) (var none))))) (var none)))) (lam (app (app (app (var none) (lam (var (some none)))) (var (some none))) (var none)))))) (.lam (.app .refl .root))
      (.trans (n := (lam (lam (app (app (app (var none) (lam (var (some none)))) (app (lam (app (app (app (var none) (lam (var (some none)))) (var (some (some none)))) (var none))) (lam (app (var none) (var none))))) (var none))))) (.lam .root)
      (.trans (n := (lam (lam (app (app (app (var none) (lam (var (some none)))) (app (app (app (lam (app (var none) (var none))) (lam (lam (app (var none) (var none))))) (var (some none))) (lam (app (var none) (var none))))) (var none))))) (.lam (.lam (.app (.app .refl .root) .refl)))
      (.trans (n := (lam (lam (app (app (app (var none) (lam (var (some none)))) (app (app (app (lam (lam (app (var none) (var none)))) (lam (lam (app (var none) (var none))))) (var (some none))) (lam (app (var none) (var none))))) (var none))))) (.lam (.lam (.app (.app .refl (.app (.app .root .refl) .refl)) .refl)))
      (.trans (n := (lam (lam (app (app (app (var none) (lam (var (some none)))) (app (app (lam (app (var none) (var none))) (var (some none))) (lam (app (var none) (var none))))) (var none))))) (.lam (.lam (.app (.app .refl (.app (.app .root .refl) .refl)) .refl)))
      (.lam (.lam (.app (.app .refl (.app .root .refl)) .refl))))))))
      (.symm (.trans (n := (lam (app (lam (lam (app (app (app (var none) (lam (var (some none)))) (var (some none))) (var none)))) (app (app (var none) (var none)) (lam (app (var none) (var none))))))) (.lam (.app .refl .root))
      (.lam .root))))
  · exact .inl (.trans (n := (lam (app (lam (app (var none) (lam (app (var none) (var none))))) (lam (app (app (app (var none) (lam (var (some none)))) (var (some none))) (var none)))))) (.lam (.app .refl .root))
      (.trans (n := (lam (app (lam (app (app (app (var none) (lam (var (some none)))) (var (some none))) (var none))) (lam (app (var none) (var none)))))) (.lam .root)
      (.trans (n := (lam (app (app (app (lam (app (var none) (var none))) (lam (lam (app (var none) (var none))))) (var none)) (lam (app (var none) (var none)))))) (.lam .root)
      (.trans (n := (lam (app (app (app (lam (lam (app (var none) (var none)))) (lam (lam (app (var none) (var none))))) (var none)) (lam (app (var none) (var none)))))) (.lam (.app (.app .root .refl) .refl))
      (.trans (n := (lam (app (app (lam (app (var none) (var none))) (var none)) (lam (app (var none) (var none)))))) (.lam (.app (.app .root .refl) .refl))
      (.lam (.app .root .refl)))))))
end Row16
end FrontierResearch.Size15Audit.Single
