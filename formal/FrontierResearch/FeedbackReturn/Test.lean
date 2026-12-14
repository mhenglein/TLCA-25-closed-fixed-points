import FrontierResearch.FeedbackReturn.Checks
import FrontierResearch.ZeroReturn.Search

/-! One zero test before seeing any proposed map. Four positive
    equations and one data hit suffice to program a contradiction. -/
namespace FrontierResearch.FeedbackReturn.Test
open T Factor Slots Projection SwapLabels
local infixl:70 " ·ₗ " => T.app

open Data D Histories
open OpenLabels.Wait (Zero)
variable {C X Y F G K A B Q : Closed}

/-- To avoid any negative condition the target equalities are tested
    directly on a tuple of raw syntax and three interpreted terms. -/
def tuple (x y : Closed) (d : D) := p (p (syntaxOf x) (syntaxOf y)) d
def cert (S : Closed → Closed → D → Prop) :=
  ∃ check : D → D → D, Build (pack2 check) ∧
    ∀ x y d, S x y d ↔ ∃ w, check (tuple x y d) w = z

def made (f : Closed → Closed → D → Closed) :=
  ∃ code : D → D, Build code ∧ ∀ x y d, code (tuple x y d) = syntaxOf (f x y d)

variable {S R : Closed → Closed → D → Prop} {f g : Closed → Closed → D → Closed}

theorem made.left : made (fun x _ _ => x) := ⟨_,.left (.left .input),fun _ _ _ => rfl⟩
theorem made.right : made (fun _ y _ => y) := ⟨_,.right (.left .input),fun _ _ _ => rfl⟩
theorem made.fixed (t : Closed) : made (fun _ _ _ => t) := ⟨_,.fixed _,fun _ _ _ => rfl⟩
theorem made.term {a} (b : Build a) : made (fun _ _ d => Interpret.term (a d)) :=
  ⟨_,Interpret.codeBuild.after (b.after (.right .input)),fun _ _ _ => rfl⟩

theorem made.ap (k : made f) (t : made g) : made (fun x y d => f x y d ·ₗ g x y d) := by
  obtain ⟨_,i,u⟩ := k
  obtain ⟨_,j,v⟩ := t
  exact ⟨_,i.pair j,fun x y d => congr (congrArg p (u x y d)) (v x y d)⟩

theorem made.eq (k : made f) (t : made g) : cert (fun x y d => Beta (f x y d) (g x y d)) := by
  obtain ⟨m,i,u⟩ := k
  obtain ⟨n,j,v⟩ := t
  refine ⟨fun x w => comparison.verify (p (p (m x) (n x)) w),
    comparison.build.after (.pair ((i.pair j).after (.left .input)) (.right .input)),?_⟩
  intro x y d
  dsimp only
  rw [u,v]
  exact comparison.correct _ _

theorem cert.both (s : cert S) (t : cert R) : cert (fun x y d => S x y d ∧ R x y d) := by
  obtain ⟨a,h,u⟩ := s
  obtain ⟨b,k,v⟩ := t
  refine ⟨fun x d => pick (a x (l d)) (b x (r d)) (p z z),
    .casesD (h.two (.left .input) (.left (.right .input)))
      (k.two (.left .input) (.right (.right .input))) (.fixed _),?_⟩
  intro x y d
  dsimp only
  rw [u,v]
  constructor
  · rintro ⟨⟨i,r₁⟩,j,r₂⟩
    exact ⟨p i j,by simp only [l,r,r₁,r₂,pick]⟩
  · rintro ⟨i,e⟩
    cases h : a (tuple x y d) (l i) with
    | z => rw [h] at e; exact ⟨⟨_,h⟩,_,e⟩
    | p => rw [h] at e; cases e

theorem oneTest (s : cert S) (n : ∀ x y d, Beta x y → ¬ S x y d) :
    ∃ X, Zero X ∧ ∀ y d, ¬ S X (Interpret.term y) d := by
  obtain ⟨c,h,u⟩ := s
  have a : ZeroReturn.Search.Avoid (fun x => ∃ y d, S x (Interpret.term y) d) := by
    let check := fun x w => c (p x (l w)) (r w)
    refine ⟨fun w => ∃ d, check (syntaxOf w) d = z,⟨check,
      h.two (.pair (.left .input) (.left (.right .input))) (.right (.right .input)),
      fun _ => Iff.rfl⟩,?_,?_⟩
    · rintro x y e ⟨w,t⟩
      exact n x y (l w) e ((u _ _ _).mpr ⟨r w,t⟩)
    · rintro x ⟨y,d,t⟩
      obtain ⟨w,k⟩ := (u _ _ _).mp t
      exact ⟨y,p d w,k⟩
  obtain ⟨x,t,e⟩ := ZeroReturn.Search.zeroMiss a
  exact ⟨x,t,fun y d f => e ⟨y,d,f⟩⟩

def request (A B Q C X Y G K W : Closed) :=
  Beta (G ·ₗ X) (P C ·ₗ W) ∧ Beta Y (K ·ₗ Q) ∧
  Beta (G ·ₗ (K ·ₗ A)) A ∧ Beta (G ·ₗ (K ·ₗ B)) B ∧ Fixed L (G ·ₗ Y)

def checks (A B Q C X Y : Closed) (d : D) :=
  request A B Q C X Y (Interpret.term (l d)) (Interpret.term (l (r d))) (Interpret.term (r (r d)))

theorem tested (A B Q C : Closed) : cert (checks A B Q C) := by
  have t := made.term (.left .input)
  have k := made.term (.left (.right .input))
  have w := made.term (.right (.right .input))
  exact ((t.ap made.left).eq ((made.fixed (P C)).ap w)).both
    ((made.right.eq (k.ap (.fixed Q))).both
      (((t.ap (k.ap (.fixed A))).eq (.fixed A)).both
        (((t.ap (k.ap (.fixed B))).eq (.fixed B)).both
          (((made.fixed L).ap (t.ap made.right)).eq (t.ap made.right)))))

theorem ask (n : ∀ x y g k w, Beta x y → ¬ request A B Q C x y g k w) :
    ∃ X, Zero X ∧ ∀ G K, InRange C (G ·ₗ X) →
      Beta (G ·ₗ (K ·ₗ A)) A → Beta (G ·ₗ (K ·ₗ B)) B →
      ¬ Fixed L (G ·ₗ (K ·ₗ Q)) := by
  obtain ⟨x,o,a⟩ := oneTest (tested A B Q C) (fun _ _ _ => n _ _ _ _ _)
  refine ⟨x,o,?_⟩
  rintro G K ⟨W,e⟩ t b f
  obtain ⟨i,u⟩ := Interpret.covers G
  obtain ⟨j,v⟩ := Interpret.covers K
  obtain ⟨p₁,q⟩ := Interpret.covers W
  obtain ⟨d,r₁⟩ := Interpret.covers (K ·ₗ Q)
  have s := Beta.app u r₁
  exact a d (p i (p j p₁)) ⟨(Beta.app u .refl).trans (e.trans (.app .refl q.symm)),
    r₁.trans (.app v.symm .refl),(Beta.app u (.app v .refl)).trans t,
    (Beta.app u (.app v .refl)).trans b,(Beta.app .refl s).trans (f.trans s.symm)⟩

end FrontierResearch.FeedbackReturn.Test
