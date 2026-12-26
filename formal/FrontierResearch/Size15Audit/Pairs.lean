import FrontierResearch.Size13Audit.Cycles
import FrontierResearch.Head

/- Of the 50 terms with two unary calls in two-calls.tsv, these 24 admit
   explicit rotations. The search checks only a sufficient condition.
   The remaining rows and the general fixed point count stay open. -/
namespace FrontierResearch.Size15Audit.Pairs
open T Size13Audit FastestPoint.Development
set_option autoImplicit false
set_option maxHeartbeats 1500000

def run (f : Closed) : Nat → Closed
  | 0 => f
  | n+1 => dev (run f n)

theorem reduces (f : Closed) (n : Nat) : Beta f (run f n) := by
  induction n with
  | zero => exact .refl
  | succ n ih => exact ih.trans (all _).sound

theorem transfer {f g : Closed} (e : Beta f g) (h : Infinite g) : Infinite f := by
  obtain ⟨x, fixed, sep⟩ := h
  exact ⟨x, fun i => (Beta.app e .refl).trans (fixed i), sep⟩

theorem rotate (a b : Cycles.Body) (m n : Nat) {F G : Closed}
    (f : run (Cycles.comp a b) m = F) (g : run (Cycles.comp b a) n = G)
    (inf : Infinite G) : Infinite F := by
  subst F
  subst G
  exact transfer (reduces _ _).symm (Cycles.liftInf a b (transfer (reduces _ _) inf))

-- Checked rows follow.

-- λx y.y (y (x (x (λz u.u u))))  /  LLA0A0A1A1LLA00
namespace Row01
def F : Closed := (lam (lam (app (var none) (app (var none) (app (var (some none)) (app (var (some none)) (lam (lam (app (var none) (var none))))))))))
def A : Cycles.Body := (lam (app (var none) (app (var none) (var (some none)))))
def B : Cycles.Body := (app (var none) (app (var none) (lam (lam (app (var none) (var none))))))
def G : Closed := (lam (app (app (var none) (var none)) (app (var none) (var none))))
theorem supply : Infinite G := by
  unfold G
  exact Head.firstArgument .refl (.app (.app .base))
theorem result : Infinite F := by
  exact rotate A B 0 3 (F := F) (G := G) rfl rfl supply
end Row01

-- λx y.y (x (y (x (λz u.u u))))  /  LLA0A1A0A1LLA00
namespace Row02
def F : Closed := (lam (lam (app (var none) (app (var (some none)) (app (var none) (app (var (some none)) (lam (lam (app (var none) (var none))))))))))
def A : Cycles.Body := (lam (app (var none) (app (var (some none)) (var none))))
def B : Cycles.Body := (lam (app (var (some none)) (app (var none) (app (var (some none)) (lam (lam (app (var none) (var none))))))))
def G : Closed := (lam (lam (app (app (var none) (lam (app (var none) (var none)))) (app (var (some none)) (app (var none) (lam (app (var none) (var none))))))))
theorem supply : Infinite G := by
  unfold G
  apply Guard.infinite <;> simp [Guard.Safe, Relevant.Uses]
theorem result : Infinite F := by
  exact rotate A B 1 2 (F := F) (G := G) rfl rfl supply
end Row02

-- λx y.y (x (x (λz u v.u (λw.v))))  /  LLA0A1A1LLLA1L1
namespace Row03
def F : Closed := (lam (lam (app (var none) (app (var (some none)) (app (var (some none)) (lam (lam (lam (app (var (some none)) (lam (var (some none))))))))))))
def A : Cycles.Body := (lam (app (var none) (var (some none))))
def B : Cycles.Body := (app (var none) (app (var none) (lam (lam (lam (app (var (some none)) (lam (var (some none)))))))))
def G : Closed := (lam (lam (app (var (some none)) (lam (var (some none))))))
theorem supply : Infinite G := by
  unfold G
  exact Head.firstArgument .refl (.lam (.app .base))
theorem result : Infinite F := by
  exact rotate A B 0 3 (F := F) (G := G) rfl rfl supply
end Row03

-- λx y.y (x (x (λz u v w.u w)))  /  LLA0A1A1LLLLA20
namespace Row04
def F : Closed := (lam (lam (app (var none) (app (var (some none)) (app (var (some none)) (lam (lam (lam (lam (app (var (some (some none))) (var none)))))))))))
def A : Cycles.Body := (lam (app (var none) (var (some none))))
def B : Cycles.Body := (app (var none) (app (var none) (lam (lam (lam (lam (app (var (some (some none))) (var none))))))))
def G : Closed := (lam (lam (lam (app (var (some (some none))) (var none)))))
theorem supply : Infinite G := by
  unfold G
  exact Head.firstArgument .refl (.lam (.lam (.app .base)))
theorem result : Infinite F := by
  exact rotate A B 0 3 (F := F) (G := G) rfl rfl supply
end Row04

-- λx y.y (x (λz.y y (x (λu.z))))  /  LLA0A1LAA11A2L1
namespace Row05
def F : Closed := (lam (lam (app (var none) (app (var (some none)) (lam (app (app (var (some none)) (var (some none))) (app (var (some (some none))) (lam (var (some none))))))))))
def A : Cycles.Body := (lam (app (var none) (app (var (some none)) (var none))))
def B : Cycles.Body := (lam (app (var (some none)) (lam (app (app (var (some none)) (var (some none))) (app (var (some (some none))) (lam (var (some none))))))))
def G : Closed := (lam (lam (app (app (var none) (var none)) (app (var (some none)) (lam (app (app (var (some none)) (var (some none))) (var none)))))))
theorem supply : Infinite G := by
  unfold G
  apply Guard.infinite <;> simp [Guard.Safe, Relevant.Uses]
theorem result : Infinite F := by
  exact rotate A B 1 2 (F := F) (G := G) rfl rfl supply
end Row05

-- λx y.y (y y (x (λz.x (λu.z))))  /  LLA0AA00A1LA2L1
namespace Row07
def F : Closed := (lam (lam (app (var none) (app (app (var none) (var none)) (app (var (some none)) (lam (app (var (some (some none))) (lam (var (some none))))))))))
def A : Cycles.Body := (lam (app (var none) (app (app (var none) (var none)) (var (some none)))))
def B : Cycles.Body := (app (var none) (lam (app (var (some none)) (lam (var (some none))))))
def G : Closed := (lam (var none))
theorem supply : Infinite G := by
  unfold G
  exact Head.firstArgument .refl .base
theorem result : Infinite F := by
  exact rotate A B 0 3 (F := F) (G := G) rfl rfl supply
end Row07

-- λx y.y (y (λz.y) (x (λz.x z)))  /  LLA0AA0L1A1LA20
namespace Row08
def F : Closed := (lam (lam (app (var none) (app (app (var none) (lam (var (some none)))) (app (var (some none)) (lam (app (var (some (some none))) (var none))))))))
def A : Cycles.Body := (lam (app (var none) (app (app (var none) (lam (var (some none)))) (var (some none)))))
def B : Cycles.Body := (app (var none) (lam (app (var (some none)) (var none))))
def G : Closed := (lam (app (app (var none) (app (app (var none) (lam (var (some none)))) (var none))) (app (app (app (var none) (app (app (var none) (lam (var (some none)))) (var none))) (lam (app (var (some none)) (app (app (var (some none)) (lam (var (some (some none))))) (var (some none)))))) (var none))))
theorem supply : Infinite G := by
  unfold G
  exact Head.firstArgument .refl (.app (.app .base))
theorem result : Infinite F := by
  exact rotate A B 0 4 (F := F) (G := G) rfl rfl supply
end Row08

-- λx y.y y (y (x (λz.x (λu.z))))  /  LLAA00A0A1LA2L1
namespace Row09
def F : Closed := (lam (lam (app (app (var none) (var none)) (app (var none) (app (var (some none)) (lam (app (var (some (some none))) (lam (var (some none))))))))))
def A : Cycles.Body := (lam (app (app (var none) (var none)) (app (var none) (var (some none)))))
def B : Cycles.Body := (app (var none) (lam (app (var (some none)) (lam (var (some none))))))
def G : Closed := (lam (app (app (lam (app (var none) (var none))) (lam (app (var none) (var none)))) (app (var none) (var none))))
theorem supply : Infinite G := by
  unfold G
  apply Guard.infinite <;> simp [Guard.Safe, Relevant.Uses]
theorem result : Infinite F := by
  exact rotate A B 0 2 (F := F) (G := G) rfl rfl supply
end Row09

-- λx y.y y (x (λz.z (x (λu.z))))  /  LLAA00A1LA0A2L1
namespace Row10
def F : Closed := (lam (lam (app (app (var none) (var none)) (app (var (some none)) (lam (app (var none) (app (var (some (some none))) (lam (var (some none))))))))))
def A : Cycles.Body := (lam (app (app (var none) (var none)) (var (some none))))
def B : Cycles.Body := (app (var none) (lam (app (var none) (app (var (some none)) (lam (var (some none)))))))
def G : Closed := (lam (app (app (app (var none) (app (var none) (var none))) (app (app (var none) (app (var none) (var none))) (var none))) (var none)))
theorem supply : Infinite G := by
  unfold G
  exact Head.firstArgument .refl (.app (.app (.app .base)))
theorem result : Infinite F := by
  exact rotate A B 0 3 (F := F) (G := G) rfl rfl supply
end Row10

-- λx y.y (y y) (x (λz.x (λu.z)))  /  LLAA0A00A1LA2L1
namespace Row13
def F : Closed := (lam (lam (app (app (var none) (app (var none) (var none))) (app (var (some none)) (lam (app (var (some (some none))) (lam (var (some none)))))))))
def A : Cycles.Body := (lam (app (app (var none) (app (var none) (var none))) (var (some none))))
def B : Cycles.Body := (app (var none) (lam (app (var (some none)) (lam (var (some none))))))
def G : Closed := (lam (app (app (app (var none) (var none)) (var none)) (var none)))
theorem supply : Infinite G := by
  unfold G
  exact Head.firstArgument .refl (.app (.app (.app .base)))
theorem result : Infinite F := by
  exact rotate A B 0 3 (F := F) (G := G) rfl rfl supply
end Row13

-- λx y.y (y (λz.y)) (x (λz.x z))  /  LLAA0A0L1A1LA20
namespace Row14
def F : Closed := (lam (lam (app (app (var none) (app (var none) (lam (var (some none))))) (app (var (some none)) (lam (app (var (some (some none))) (var none)))))))
def A : Cycles.Body := (lam (app (app (var none) (app (var none) (lam (var (some none))))) (var (some none))))
def B : Cycles.Body := (app (var none) (lam (app (var (some none)) (var none))))
def G : Closed := (lam (app (app (app (app (app (var none) (app (var none) (lam (var (some none))))) (var none)) (app (app (app (var none) (app (var none) (lam (var (some none))))) (var none)) (lam (app (app (var (some none)) (app (var (some none)) (lam (var (some (some none)))))) (var (some none)))))) (var none)) (var none)))
theorem supply : Infinite G := by
  unfold G
  exact Head.firstArgument .refl (.app (.app (.app (.app (.app .base)))))
theorem result : Infinite F := by
  exact rotate A B 0 4 (F := F) (G := G) rfl rfl supply
end Row14

-- λx y.y (x (x (λz u.u u))) y  /  LLAA0A1A1LLA000
namespace Row15
def F : Closed := (lam (lam (app (app (var none) (app (var (some none)) (app (var (some none)) (lam (lam (app (var none) (var none))))))) (var none))))
def A : Cycles.Body := (lam (app (app (var none) (var (some none))) (var none)))
def B : Cycles.Body := (app (var none) (app (var none) (lam (lam (app (var none) (var none))))))
def G : Closed := (lam (app (app (var none) (var none)) (lam (app (var none) (var none)))))
theorem supply : Infinite G := by
  unfold G
  exact Head.firstArgument .refl (.app (.app .base))
theorem result : Infinite F := by
  exact rotate A B 0 5 (F := F) (G := G) rfl rfl supply
end Row15

-- λx y.y (x (λz.x z)) (y (λz.y))  /  LLAA0A1LA20A0L1
namespace Row18
def F : Closed := (lam (lam (app (app (var none) (app (var (some none)) (lam (app (var (some (some none))) (var none))))) (app (var none) (lam (var (some none)))))))
def A : Cycles.Body := (lam (app (app (var none) (var (some none))) (app (var none) (lam (var (some none))))))
def B : Cycles.Body := (app (var none) (lam (app (var (some none)) (var none))))
def G : Closed := (lam (app (app (app (var none) (var none)) (app (var none) (lam (var (some none))))) (app (lam (app (app (var none) (var (some none))) (app (var none) (lam (var (some none)))))) (lam (app (app (var none) (var (some none))) (app (var none) (lam (var (some none)))))))))
theorem supply : Infinite G := by
  unfold G
  exact Head.firstArgument .refl (.app (.app (.app .base)))
theorem result : Infinite F := by
  exact rotate A B 0 3 (F := F) (G := G) rfl rfl supply
end Row18

-- λx y.y (x (λz.x (λu.z))) (y y)  /  LLAA0A1LA2L1A00
namespace Row19
def F : Closed := (lam (lam (app (app (var none) (app (var (some none)) (lam (app (var (some (some none))) (lam (var (some none))))))) (app (var none) (var none)))))
def A : Cycles.Body := (lam (app (app (var none) (var (some none))) (app (var none) (var none))))
def B : Cycles.Body := (app (var none) (lam (app (var (some none)) (lam (var (some none))))))
def G : Closed := (lam (app (app (var none) (var none)) (app (lam (app (var none) (var none))) (lam (app (var none) (var none))))))
theorem supply : Infinite G := by
  unfold G
  exact Head.firstArgument .refl (.app (.app .base))
theorem result : Infinite F := by
  exact rotate A B 0 2 (F := F) (G := G) rfl rfl supply
end Row19

-- λx y.y (λz.y) (x (x (λz.z z)))  /  LLAA0L1A1A1LA00
namespace Row21
def F : Closed := (lam (lam (app (app (var none) (lam (var (some none)))) (app (var (some none)) (app (var (some none)) (lam (app (var none) (var none))))))))
def A : Cycles.Body := (lam (app (app (var none) (lam (var (some none)))) (var (some none))))
def B : Cycles.Body := (app (var none) (app (var none) (lam (app (var none) (var none)))))
def G : Closed := (lam (app (app (app (var none) (var none)) (lam (app (var (some none)) (var (some none))))) (var none)))
theorem supply : Infinite G := by
  unfold G
  exact Head.firstArgument .refl (.app (.app (.app .base)))
theorem result : Infinite F := by
  exact rotate A B 0 4 (F := F) (G := G) rfl rfl supply
end Row21

-- λx y.y (λz.y) (x (λz.z (x z)))  /  LLAA0L1A1LA0A20
namespace Row22
def F : Closed := (lam (lam (app (app (var none) (lam (var (some none)))) (app (var (some none)) (lam (app (var none) (app (var (some (some none))) (var none))))))))
def A : Cycles.Body := (lam (app (app (var none) (lam (var (some none)))) (var (some none))))
def B : Cycles.Body := (app (var none) (lam (app (var none) (app (var (some none)) (var none)))))
def G : Closed := (lam (app (var none) (app (app (var none) (lam (var (some none)))) (var none))))
theorem supply : Infinite G := by
  unfold G
  exact Head.firstArgument .refl (.app .base)
theorem result : Infinite F := by
  exact rotate A B 0 4 (F := F) (G := G) rfl rfl supply
end Row22

-- λx y.y (λz u.y) (x (λz.x (λu.z)))  /  LLAA0LL2A1LA2L1
namespace Row24
def F : Closed := (lam (lam (app (app (var none) (lam (lam (var (some (some none)))))) (app (var (some none)) (lam (app (var (some (some none))) (lam (var (some none)))))))))
def A : Cycles.Body := (lam (app (app (var none) (lam (lam (var (some (some none)))))) (var (some none))))
def B : Cycles.Body := (app (var none) (lam (app (var (some none)) (lam (var (some none))))))
def G : Closed := (lam (lam (app (var none) (var (some none)))))
theorem supply : Infinite G := by
  unfold G
  apply Guard.infinite <;> simp [Guard.Safe, Relevant.Uses]
theorem result : Infinite F := by
  exact rotate A B 0 4 (F := F) (G := G) rfl rfl supply
end Row24

-- λx y.y y y (x (λz.x (λu.z)))  /  LLAAA000A1LA2L1
namespace Row26
def F : Closed := (lam (lam (app (app (app (var none) (var none)) (var none)) (app (var (some none)) (lam (app (var (some (some none))) (lam (var (some none)))))))))
def A : Cycles.Body := (lam (app (app (app (var none) (var none)) (var none)) (var (some none))))
def B : Cycles.Body := (app (var none) (lam (app (var (some none)) (lam (var (some none))))))
def G : Closed := (lam (app (app (app (app (app (var none) (lam (var (some none)))) (var none)) (var none)) (lam (app (app (var none) (lam (var (some none)))) (var (some none))))) (var none)))
theorem supply : Infinite G := by
  unfold G
  exact Head.firstArgument .refl (.app (.app (.app (.app (.app .base)))))
theorem result : Infinite F := by
  exact rotate A B 0 5 (F := F) (G := G) rfl rfl supply
end Row26

-- λx y.y (λz.y) (x (λz.x z)) y  /  LLAAA0L1A1LA200
namespace Row28
def F : Closed := (lam (lam (app (app (app (var none) (lam (var (some none)))) (app (var (some none)) (lam (app (var (some (some none))) (var none))))) (var none))))
def A : Cycles.Body := (lam (app (app (app (var none) (lam (var (some none)))) (var (some none))) (var none)))
def B : Cycles.Body := (app (var none) (lam (app (var (some none)) (var none))))
def G : Closed := (lam (app (app (app (app (app (app (var none) (lam (var (some none)))) (var none)) (var none)) (lam (lam (app (app (app (var none) (lam (var (some none)))) (var (some (some none)))) (var none))))) (var none)) (lam (app (app (app (var none) (lam (var (some none)))) (var (some none))) (var none)))))
theorem supply : Infinite G := by
  unfold G
  exact Head.firstArgument .refl (.app (.app (.app (.app (.app (.app .base))))))
theorem result : Infinite F := by
  exact rotate A B 0 4 (F := F) (G := G) rfl rfl supply
end Row28

-- λx y z.z (y (y (x (x (λu.z)))))  /  LLLA0A1A1A2A2L1
namespace Row29
def F : Closed := (lam (lam (lam (app (var none) (app (var (some none)) (app (var (some none)) (app (var (some (some none))) (app (var (some (some none))) (lam (var (some none)))))))))))
def A : Cycles.Body := (lam (lam (app (var none) (app (var (some none)) (app (var (some none)) (app (var (some (some none))) (var none)))))))
def B : Cycles.Body := (lam (app (var (some none)) (app (var (some none)) (lam (var (some none))))))
def G : Closed := (lam (lam (lam (app (var none) (app (app (app (var (some (some none))) (var none)) (var (some none))) (var (some none)))))))
theorem supply : Infinite G := by
  unfold G
  apply Guard.infinite <;> simp [Guard.Safe, Relevant.Uses]
theorem result : Infinite F := by
  exact rotate A B 1 2 (F := F) (G := G) rfl rfl supply
end Row29

-- λx y z.z (y y (x (x (λu.z))))  /  LLLA0AA11A2A2L1
namespace Row32
def F : Closed := (lam (lam (lam (app (var none) (app (app (var (some none)) (var (some none))) (app (var (some (some none))) (app (var (some (some none))) (lam (var (some none))))))))))
def A : Cycles.Body := (lam (lam (app (var none) (app (app (var (some none)) (var (some none))) (app (var (some (some none))) (var none))))))
def B : Cycles.Body := (lam (app (var (some none)) (app (var (some none)) (lam (var (some none))))))
def G : Closed := (lam (lam (lam (app (var none) (app (app (lam (app (var none) (app (var (some (some none))) (app (var (some (some (some none)))) (var none))))) (app (var (some none)) (app (var (some (some none))) (lam (app (var none) (app (var (some (some none))) (app (var (some (some (some none)))) (var none)))))))) (app (var (some (some none))) (var none)))))))
theorem supply : Infinite G := by
  unfold G
  apply Guard.infinite <;> simp [Guard.Safe, Relevant.Uses]
theorem result : Infinite F := by
  exact rotate A B 1 2 (F := F) (G := G) rfl rfl supply
end Row32

-- λx y z.y y (z (x (x (λu.z))))  /  LLLAA11A0A2A2L1
namespace Row38
def F : Closed := (lam (lam (lam (app (app (var (some none)) (var (some none))) (app (var none) (app (var (some (some none))) (app (var (some (some none))) (lam (var (some none))))))))))
def A : Cycles.Body := (lam (lam (app (app (var (some none)) (var (some none))) (app (var (some (some none))) (var none)))))
def B : Cycles.Body := (lam (app (var none) (app (var (some none)) (app (var (some none)) (lam (var (some none)))))))
def G : Closed := (lam (lam (app (var none) (lam (app (app (var (some none)) (app (var (some (some none))) (lam (app (var (some (some none))) (app (var (some (some (some none)))) (var none)))))) (app (var (some (some none))) (var none)))))))
theorem supply : Infinite G := by
  unfold G
  apply Guard.infinite <;> simp [Guard.Safe, Relevant.Uses]
theorem result : Infinite F := by
  exact rotate A B 1 2 (F := F) (G := G) rfl rfl supply
end Row38

-- λx y z.y (y (x (x (λu.z)))) z  /  LLLAA1A1A2A2L10
namespace Row39
def F : Closed := (lam (lam (lam (app (app (var (some none)) (app (var (some none)) (app (var (some (some none))) (app (var (some (some none))) (lam (var (some none))))))) (var none)))))
def A : Cycles.Body := (lam (lam (app (app (var (some none)) (app (var (some none)) (app (var (some (some none))) (var none)))) (var none))))
def B : Cycles.Body := (lam (app (var (some none)) (app (var (some none)) (lam (var (some none))))))
def G : Closed := (lam (lam (lam (app (app (var (some none)) (app (var (some none)) (app (var (some (some none))) (var none)))) (var none)))))
theorem supply : Infinite G := by
  unfold G
  apply Guard.infinite <;> simp [Guard.Safe, Relevant.Uses]
theorem result : Infinite F := by
  exact rotate A B 1 2 (F := F) (G := G) rfl rfl supply
end Row39

-- λx y z.y (x (x (λu v w.v))) z  /  LLLAA1A2A2LLL10
namespace Row47
def F : Closed := (lam (lam (lam (app (app (var (some none)) (app (var (some (some none))) (app (var (some (some none))) (lam (lam (lam (var (some none)))))))) (var none)))))
def A : Cycles.Body := (lam (lam (app (app (var (some none)) (var (some (some none)))) (var none))))
def B : Cycles.Body := (app (var none) (app (var none) (lam (lam (lam (var (some none)))))))
def G : Closed := (lam (lam (var (some none))))
theorem supply : Infinite G := by
  unfold G
  exact Head.firstArgument .refl (.lam .base)
theorem result : Infinite F := by
  exact rotate A B 0 4 (F := F) (G := G) rfl rfl supply
end Row47
end FrontierResearch.Size15Audit.Pairs
