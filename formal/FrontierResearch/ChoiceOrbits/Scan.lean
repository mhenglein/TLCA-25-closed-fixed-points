import FrontierResearch.TailAssignments

/-! A list of requests. A certificate specifies a closed observer,
    a desired output and a finite check. No coherence between depths. -/
namespace FrontierResearch.ChoiceOrbits.Scan
open T Histories Equations RawChange.Ground TailAssignments Data D
open Injective (it itCongr box fst snd fstBox sndBox subBox boxCongr Periodic periodicCongr)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {F G A B X Y a b x y u v : Closed} {P : TailAssignments.Test} {s : Nat → Closed}

structure Requests where
  check : D → D
  op : D → Closed
  target : D → Closed
  testBuild : Build check
  opBuild : Build (fun d => syntaxOf (op d))
  targetBuild : Build (fun d => syntaxOf (target d))

variable (L : Requests)

def Deep (G : Closed) :=
  ∀ d, L.check d = z → ∀ n, ∃ b : Closed, Beta (L.op d ·ₗ it G n b) (L.target d)

def Later (P : Test) (u x y : Closed) :=
  ∃ d, L.check d = z ∧ Fails P (box (L.op d ·ₗ u) x) (box (L.target d) y)

def make (u x : D) := p (p (syntaxOf ctor) u) x

theorem makeBuild {u x : D → D} (j : Build u) (k : Build x) :
    Build (fun d => make (u d) (x d)) := .pair (.pair (.fixed _) j) k

def check (f : D → D → D) (a b c d : D) :=
  pick (L.check (l d))
    (f (p (make (p (syntaxOf (L.op (l d))) a) b) (make (syntaxOf (L.target (l d))) c))
      (r d)) (p z z)

theorem checkBuild {a b c : D → D} {f : D → D → D} (m : Build (pack2 f))
    (h : Build a) (g : Build b) (k : Build c) :
    Build (pack2 (fun x d => check L f (a x) (b x) (c x) d)) :=
  .casesD (L.testBuild.after (.left (.right .input)))
    (m.two (.pair (makeBuild (.pair (L.opBuild.after (.left (.right .input)))
      (h.after (.left .input))) (g.after (.left .input)))
      (makeBuild (L.targetBuild.after (.left (.right .input))) (k.after (.left .input))))
      (.right (.right .input))) (.fixed _)

theorem scanner (P : Test) : ∃ f, Build (pack2 f) ∧ ∀ u x y,
    Later L P u x y ↔ ∃ d, check L f (syntaxOf u) (syntaxOf x) (syntaxOf y) d = z := by
  obtain ⟨f,k,e⟩ := scanFailure P
  refine ⟨f,k,fun u x y => ⟨?_,?_⟩⟩
  · rintro ⟨i,w,a,b,v,h⟩
    obtain ⟨s,c⟩ := (e _ _).mp ⟨a,b,move (packEq _ _).symm (packEq _ _).symm v,h⟩
    refine ⟨p i s,?_⟩
    change pick (L.check i) _ _ = z
    rw [w]
    exact c
  rintro ⟨d,h⟩
  unfold check at h
  cases w : L.check (l d) with
  | p _ _ => rw [w] at h; cases h
  | z =>
    rw [w] at h
    obtain ⟨a,b,v,t⟩ := (e (ctor ·ₗ (L.op (l d) ·ₗ u) ·ₗ x) (ctor ·ₗ L.target (l d) ·ₗ y)).mpr
      ⟨r d,h⟩
    exact ⟨l d,w,a,b,move (packEq _ _) (packEq _ _) v,t⟩

theorem allCases (P : Test) :
    Search (fun u => Later L P u ident ident) ∧
      ∀ u, ∃ B, Search B ∧ ∀ x y, B (x ·ₗ y) ↔ Later L P u x y := by
  obtain ⟨f,b,t⟩ := scanner L P
  refine ⟨⟨_,checkBuild L b .input (.fixed _) (.fixed _),fun x => t x ident ident⟩,?_⟩
  intro u
  let g := fun w d => check L f (syntaxOf u) (l w) (r w) d
  exact ⟨fun x => ∃ d, g (syntaxOf x) d = z,
    ⟨g,checkBuild L b (.fixed _) (.left .input) (.right .input),fun _ => Iff.rfl⟩,
    fun x y => (t u x y).symm⟩

end FrontierResearch.ChoiceOrbits.Scan
