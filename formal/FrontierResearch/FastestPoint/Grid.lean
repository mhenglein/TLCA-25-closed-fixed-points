import FrontierResearch.FastestPoint.Disjoint

/-! If two disjoint changes both enable a view in p rounds,
    the original term already admits the view within p rounds. -/
namespace FrontierResearch.FastestPoint.Grid
open T BohmView BohmSeed Bohm Directed.Budget VisibleRecursion VisibleRecursion.Time Development Disjoint
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {A B C D : Type} {m n l r t u : T A}

variable {f : B → A} {w : View B}

theorem redex {o : T (Option A)} (h : See none f (lam o ·ₗ t) w) : w = .hole := by
  cases h with
  | skip => rfl
  | ap a l _ =>
    obtain ⟨_,p⟩ := l.headed a
    cases p

theorem now (h : Fork m l r) (a : See none f l w) (b : See none f r w) :
    See none f m w := by
  induction h generalizing B with
  | sym => exact a
  | abs _ ih =>
    cases a with
    | skip => exact .skip
    | abs p =>
      cases b with
      | abs q => exact .abs (ih p q)
  | ap _ _ i j =>
    cases a with
    | skip => exact .skip
    | ap e x y =>
      cases b with
      | ap _ u v => exact .ap e (i x u) (j y v)
  | left => cases redex b; exact .skip
  | right => cases redex a; exact .skip

variable {p : Nat} {X X' Y Y' Z : Closed} {v : View Empty} {e : T Bool}

theorem advanceTime (d : Within (p+1) X v) : Within p (dev X) v := by
  obtain ⟨_,s,t⟩ := d
  cases s with
  | more r h => exact faster ⟨_,h,t⟩ (.step (finish r) .refl)

theorem bothTimes (h : Fork X Y Z) (a : Within p Y v) (b : Within p Z v) :
    Within p X v := by
  induction p generalizing X Y Z with
  | zero =>
    obtain ⟨_,d,f⟩ := a
    obtain ⟨_,g,r⟩ := b
    cases d; cases g
    exact ⟨_,.done,now h f r⟩
  | succ _ ih =>
    obtain ⟨_,d,f⟩ := ih (preserve h) (advanceTime a) (advanceTime b)
    exact ⟨_,.more (Development.all X) d,f⟩

theorem cell (l : Par X X') (r : Par Y Y') (e : T Bool) :
    Fork (sub (fill X Y) e) (sub (fill X' Y) e) (sub (fill X Y') e) := by
  apply forkSub (separate (.refl e))
  intro i
  cases i with
  | false => exact separate l
  | true => exact swap (separate r)

theorem row (l : Par X X') (r : Red Y Y')
    (a : Within p (sub (fill X' Y) e) v) (b : Within p (sub (fill X Y') e) v) :
    Within p (sub (fill X Y) e) v := by
  induction r with
  | refl => exact b
  | step s _ ih =>
    apply bothTimes (cell l s e) a
    apply ih _ b
    exact faster a (.step (first (swap (cell (.refl _) s e))) .refl)

theorem grid (l : Red X X') (r : Red Y Y')
    (a : Within p (sub (fill X' Y) e) v) (b : Within p (sub (fill X Y') e) v) :
    Within p (sub (fill X Y) e) v := by
  induction l with
  | refl => exact a
  | step s _ ih =>
    apply row s r _ b
    apply ih a
    exact faster b (.step (first (cell s (.refl _) e)) .refl)

end FrontierResearch.FastestPoint.Grid
