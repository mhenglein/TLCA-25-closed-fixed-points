import FrontierResearch.VisibleRecursion.Time

/-! A marked seed advances at most one generation in a parallel round.
    The proof keeps the bound through arbitrary duplication and deletion. -/
namespace FrontierResearch.VisibleRecursion.Generation
open T BohmView BohmSeed Bohm Directed.Budget Time Factor
open Injective (it itSub itAdd itCongr box fst snd subBox boxCongr fstBox sndBox)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {F G S X Y Z H : Closed} {v : View Empty} {i j k n p h : Nat}

variable {A B : Type} {m n' l r : T A} {e : Program}

/-- Each marked copy stands for a cut with at least p layers remaining.
    Copies may have different remaining depths and different base terms. -/
inductive Cut (e : Program) (i p : Nat) : {A : Type} → T A → T A → Prop where
  | mark {A : Type} {k : Nat} (z : T A) : p ≤ k →
      Cut e i p (seed e i) (nest e i z k)
  | sym {A : Type} (x : A) : Cut e i p (var x) (var x)
  | ap {A : Type} {a b c d : T A} :
      Cut e i p a c → Cut e i p b d → Cut e i p (a ·ₗ b) (c ·ₗ d)
  | abs {A : Type} {a b : T (Option A)} :
      Cut e i p a b → Cut e i p (lam a) (lam b)

theorem plain (m : T A) : Cut e i p m m := by
  induction m with
  | var => exact .sym _
  | lam _ ih => exact .abs ih
  | app _ _ a b => exact .ap a b

theorem rename (u : Cut e i p m l) (f : A → B) :
    Cut e i p (ren f m) (ren f l) := by
  induction u generalizing B with
  | mark z a =>
    rw [seedRen,renAsSub f (nest ..),nestSub]
    exact .mark _ a
  | sym => exact .sym _
  | ap _ _ a b => exact .ap (a f) (b f)
  | abs _ a => exact .abs (a _)

theorem substitute (u : Cut e i p m l) {s t : A → T B}
    (w : ∀ x, Cut e i p (s x) (t x)) : Cut e i p (sub s m) (sub t l) := by
  induction u generalizing B with
  | mark z a => rw [seedSub,nestSub]; exact .mark _ a
  | sym => exact w _
  | ap _ _ a b => exact .ap (a w) (b w)
  | abs _ a =>
    apply Cut.abs
    apply a
    intro x
    cases x with
    | none => exact .sym _
    | some x => exact rename (w x) some

theorem layerCut (a : Cut e i p m l) : Cut e i p (layer e i m) (layer e i l) :=
  .abs (rename (.abs (.ap (.sym none) (rename
    (.ap (.ap (.ap a (plain _)) (plain _)) (plain _)) some))) some)

theorem advance (u : Cut e i (p+1) m l) (d : Par m n') :
    ∃ r, Par l r ∧ Cut e i p n' r := by
  induction u with
  | @mark A k z a =>
    have hn := halfNormal (A := A) e i
    cases d with
    | app b c =>
      rw [normalRigid hn b,normalRigid hn c]
      exact ⟨_,.refl _,.mark z (by omega)⟩
    | root b c =>
      have body : normal (layer e i (var (none : Option A) ·ₗ var none)) = true := hn
      rw [normalRigid hn c,normalRigid body b,layerSub]
      cases k with
      | zero => omega
      | succ k =>
        rw [nest]
        exact ⟨_,.refl _,layerCut (.mark z (by omega))⟩
  | sym => cases d; exact ⟨_,.var _,.sym _⟩
  | abs _ ih =>
    cases d with
    | lam b =>
      obtain ⟨_,w,v⟩ := ih b
      exact ⟨_,.lam w,.abs v⟩
  | ap left _ il ir =>
    cases d with
    | app b c =>
      obtain ⟨_,w,v⟩ := il b
      obtain ⟨_,q,s⟩ := ir c
      exact ⟨_,.app w q,.ap v s⟩
    | root b c =>
      cases left with
      | abs _ =>
        obtain ⟨_,w,v⟩ := il (.lam b)
        obtain ⟨_,q,s⟩ := ir c
        cases w with
        | lam w =>
          cases v with
          | abs v =>
            refine ⟨_,.root w q,substitute v ?_⟩
            intro x
            cases x with
            | none => exact s
            | some => exact .sym _

theorem see {w : View A} (u : Cut e i p m l) (d : See none id m w) :
    See none id l w := by
  induction u with
  | mark => rw [seedHidden d]; exact .skip
  | sym => exact d
  | ap _ _ a b =>
    cases d with
    | skip => exact .skip
    | ap q s t => exact .ap q (a s) (b t)
  | @abs A _ _ _ a =>
    cases d with
    | skip => exact .skip
    | abs b =>
      have eq : Option.map (@id A) = id := by funext x; cases x <;> rfl
      rw [eq] at b
      exact .abs (eq.symm ▸ a b)

theorem carry (u : Cut e i p X Y) (a : Within p X v) : Within p Y v := by
  obtain ⟨q,d,b⟩ := a
  induction d generalizing Y with
  | done => exact ⟨_,.done,see u b⟩
  | more h _ ih =>
    obtain ⟨_,w,s⟩ := advance u h
    obtain ⟨_,d,t⟩ := ih s b
    exact ⟨_,.more w d,t⟩

theorem decode (F X : Closed) (i k : Nat) :
    Red (nest (compile F) i (pack X) k ·ₗ tag i) (pack (it F k X)) := by
  induction k with
  | zero =>
    apply Red.trans Generator.fire
    rw [cancel]
    exact .refl
  | succ k ih =>
    apply Red.trans Generator.fire
    rw [cancel]
    exact Red.lam (.app .refl (Generator.renameRed
      ((Red.app (.app ih .refl) .refl).trans (Generator.readPackRed F _)) some))

/-- Any arbitrary base X suffices after k+1 iterations. The time budget
    is preserved, independently of the observer and the chosen view. -/
theorem approximate (i : Nat) (a : Within p (H ·ₗ Probes.sol F i) v) (d : p ≤ k)
    (X : Closed) : Within p (H ·ₗ it F (k+1) X) v := by
  have h : Cut (compile F) i p (H ·ₗ Probes.sol F i)
      (H ·ₗ Factor.read (compile F) (nest (compile F) i (pack X) k ·ₗ tag i)) :=
    .ap (plain _) (.ap (.ap (.ap (.mark _ d) (plain _)) (plain _)) (plain _))
  apply faster (carry h a)
  exact .app .refl ((Red.app (.app (decode _ _ _ _) .refl) .refl).trans
    (Generator.readPackRed F _))

end FrontierResearch.VisibleRecursion.Generation
