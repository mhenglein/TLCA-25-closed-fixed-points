import FrontierResearch.DuplicationGroups.Selection

/-! Change a group at a paired endpoint. A selected seed either sits inside
a hidden body or faces the same seed up to β on the other side. -/
namespace FrontierResearch.DuplicationGroups.Redirect
open T BohmView BohmSeed Bohm AllPoints Generator Factor FiniteIterates Families
open FixedDescent.Bridge (Change)
open FrontierResearch.Canonical (outer data)
local infixl:70 " ·ₗ " => T.app
variable {A B : Type} {p q v : T A} {X Y G Z P Q : Closed}
variable {c : Stages.Data} {i : Nat} {allowed : Closed → Prop}

theorem readHead {x : A} (d : Head x p) : ∃ u, Exposed u ∧ See none id p u := by
  induction d with
  | var => exact ⟨_,.sym _,.sym⟩
  | app _ ih =>
    obtain ⟨_,h,w⟩ := ih
    exact ⟨_,.ap h,.ap h w .skip⟩

theorem stillDark (d : Views.Dark p) (e : Views.Agree p q) : Views.Dark q := by
  intro B s u h
  have g := Views.same (Views.subst e s)
  constructor
  · rintro b rfl
    obtain ⟨_,r,a⟩ := (g _).mpr ⟨_,h,.abs .skip⟩
    cases a with | abs => exact (d s r).1 _ rfl
  · intro x k
    obtain ⟨_,f,w⟩ := readHead k
    obtain ⟨_,r,a⟩ := (g _).mpr ⟨_,h,w⟩
    obtain ⟨_,t⟩ := a.headed f
    exact (d s r).2 _ t

theorem forget (h : Together.Pair True c X Y p q) : Views.Pair p q := by
  induction h with
  | site _ l r => exact .hide (Reader.dark l) (Reader.dark r)
  | var => exact .var _
  | app _ _ l r => exact .app l r
  | lam _ d => exact .lam d

theorem atSeed (h : Together.Pair True c X Y (seed (compile (pad G U)) i) q) :
    Beta q (closedIn (Width.paint (candidate G i))) := by
  have e : Beta q (seed (compile (pad G U)) i) := by
    have d := Views.flip (forget h)
    unfold seed at d
    cases d with
    | hide _ k =>
      exact ((Views.current (Views.darker k (.step (.root (.refl _) (.refl _)) .refl))).1 _ rfl).elim
    | app l r =>
      exact .app (Views.normal (.pair l) (halfNormal _ _))
        (Views.normal (.pair r) (halfNormal _ _))
  have a := Factor.weaken (Width.original G i).symm (Empty.elim : Empty → A)
  unfold Width.token at a
  rw [seedRen] at a
  exact e.trans a

theorem renamed {f : A → B} (d : Linked c none (some allowed) p q) :
    Linked c none (some allowed) (ren f p) (ren f q) := by
  obtain ⟨_,_,l,r,t⟩ := d
  exact ⟨_,_,weaken l _,weaken r _,Families.rename t _⟩

theorem paint (d : Linked c none (some allowed) X Y) :
    Linked c none (some allowed) (closedIn (Width.paint X) : T A)
      (closedIn (Width.paint Y)) := by
  exact renamed (lamLink (renamed (lamLink (appLink (same _) (renamed d)))))

theorem inside (h : Views.Agree (candidate G i) Z)
    (l : Reader.Atom c X p) (r : Reader.Atom c Y q) (a : allowed Y)
    (d : Change (pad G U) i Z p v) : Linked c none (some allowed) v q := by
  obtain ⟨_,k⟩ := Exclusion.changed h d
  refine ⟨_,_,.refl,.refl,?_⟩
  apply Pair.site
  · exact stillDark (Reader.dark l) (Jump.agrees k)
  · exact ⟨_,a,r⟩

theorem overlay (h : Views.Agree (candidate G i) Z) (a : allowed Y)
    (link : Linked c none (some allowed) Z (candidate G i))
    (d : Change (pad G U) i Z p v) (f : Together.Pair True c X Y p q) :
    Linked c none (some allowed) v q := by
  induction d with
  | site => exact change (paint link) .refl (atSeed f)
  | sym =>
    cases f with
    | site _ l r => exact inside h l r a (.sym _)
    | var => exact same _
  | abs d ih =>
    cases f with
    | site _ l r => exact inside h l r a (.abs d)
    | lam t => exact lamLink (ih t)
  | ap d e ih jh =>
    cases f with
    | site _ l r => exact inside h l r a (.ap d e)
    | app t u => exact appLink (ih t) (jh u)

end FrontierResearch.DuplicationGroups.Redirect
