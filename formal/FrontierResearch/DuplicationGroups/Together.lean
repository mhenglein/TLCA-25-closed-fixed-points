import FrontierResearch.DuplicationGroups.Reader
import FrontierResearch.Directed.Separate

/-! Run a context on two fixed inputs. The only places where the
    two terms need not have the same shape are reducts of the paired
    hidden bodies. No bound is needed on reductions within them. -/
namespace FrontierResearch.DuplicationGroups.Together
open T Stages Reader Directed.Budget
open FrontierResearch.Canonical (box inner outer)
local infixl:70 " ·ₗ " => T.app
variable {A B : Type} {m n p q : T A} {i j : Nat}
variable {c : Stages.Data} {X Y : Closed} {b : Prop}

/-- With b false this is equality. With b true allow the indicated
    hidden parts, even with unrelated substitutions on the two sides. -/
inductive Pair (b : Prop) (c : Stages.Data) (X Y : Closed) :
    {A : Type} → T A → T A → Prop where
  | site {A : Type} {m n : T A} : b → Atom c X m → Atom c Y n → Pair b c X Y m n
  | var {A : Type} (x : A) : Pair b c X Y (var x) (var x)
  | app {A : Type} {m n p q : T A} : Pair b c X Y m n → Pair b c X Y p q →
      Pair b c X Y (app m p) (app n q)
  | lam {A : Type} {m n : T (Option A)} : Pair b c X Y m n → Pair b c X Y (lam m) (lam n)

theorem self (m : T A) : Pair b c X Y m m := by
  induction m with
  | var => exact .var _
  | app _ _ l r => exact .app l r
  | lam _ r => exact .lam r

theorem plain (d : Pair False c X Y m n) : m = n := by
  induction d with
  | site k => contradiction
  | var => rfl
  | app _ _ l r => rw [l,r]
  | lam _ k => rw [k]

theorem flip (d : Pair b c X Y m n) : Pair b c Y X n m := by
  induction d with
  | site k l r => exact .site k r l
  | var => exact .var _
  | app _ _ l r => exact .app l r
  | lam _ k => exact .lam k

theorem rename (d : Pair b c X Y m n) (f : A → B) :
    Pair b c X Y (ren f m) (ren f n) := by
  induction d generalizing B with
  | site k l r => rw [BohmSeed.renAsSub,BohmSeed.renAsSub]; exact .site k (applyAtom l _) (applyAtom r _)
  | var => exact .var _
  | app _ _ l r => exact .app (l _) (r _)
  | lam _ k => exact .lam (k _)

theorem subst (d : Pair b c X Y m n) {s t : A → T B} (h : ∀ x, Pair b c X Y (s x) (t x)) :
    Pair b c X Y (sub s m) (sub t n) := by
  induction d generalizing B with
  | site k l r => exact .site k (applyAtom l _) (applyAtom r _)
  | var => exact h _
  | app _ _ l r => exact .app (l h) (r h)
  | lam _ k =>
    apply Pair.lam
    apply k
    rintro (_|x)
    · exact .var _
    · exact rename (h x) some

theorem next (d : Atom c X m) (r : Par m p) : Atom c X p := by
  obtain ⟨f,h⟩ := d
  exact ⟨f,h.trans (.step r .refl)⟩

theorem play (r : Par m p) (d : Pair b c X Y m n) : ∃ q, Par n q ∧ Pair b c X Y p q := by
  induction r with
  | var =>
    cases d with
    | site _ l => exact ((Views.current (dark l)).2 _ .var).elim
    | var => exact ⟨_,.var _,.var _⟩
  | lam _ ih =>
    cases d with
    | site _ l => exact ((Views.current (dark l)).1 _ rfl).elim
    | lam u =>
      obtain ⟨_,r,g⟩ := ih u
      exact ⟨_,.lam r,.lam g⟩
  | app l r ih jh =>
    cases d with
    | site k u v => exact ⟨_,.refl _,.site k (next u (.app l r)) v⟩
    | app u v =>
      obtain ⟨_,a,p⟩ := ih u
      obtain ⟨_,t,q⟩ := jh v
      exact ⟨_,.app a t,.app p q⟩
  | root l r ih jh =>
    cases d with
    | site k u v => exact ⟨_,.refl _,.site k (next u (.root l r)) v⟩
    | app u v =>
      cases u with
      | site _ a => exact ((Views.current (dark a)).1 _ rfl).elim
      | lam z =>
        obtain ⟨_,a,p⟩ := ih z
        obtain ⟨_,t,q⟩ := jh v
        refine ⟨_,.root a t,subst p ?_⟩
        rintro (_|x)
        · exact q
        · exact .var _

theorem move (r : Rounds i m p) (d : Pair b c X Y m n) :
    ∃ q, Rounds i n q ∧ Pair b c X Y p q := by
  induction r generalizing n with
  | done => exact ⟨_,.done,d⟩
  | more h _ ih =>
    obtain ⟨_,a,t⟩ := play h d
    obtain ⟨_,l,u⟩ := ih t
    exact ⟨_,.more a l,u⟩

def Meet (b : Prop) (c : Stages.Data) (X Y : Closed) (i : Nat) (m n : T A) :=
  ∃ p q, Rounds i m p ∧ Red n q ∧ Pair b c X Y p q

theorem onLeft (h : Meet b c X Y i m n) (r : Red m p) : Meet b c X Y i p n := by
  obtain ⟨_,_,l,t,d⟩ := h
  obtain ⟨_,a,k⟩ := rectangle l r
  obtain ⟨_,g⟩ := Directed.Budget.count k
  obtain ⟨_,f,u⟩ := move g d
  exact ⟨_,_,a,t.trans (erase f),u⟩

theorem onRight (h : Meet b c X Y i m n) (r : Compare j n q) :
    Meet b c X Y (i+j) m q := by
  obtain ⟨_,_,l,t,d⟩ := h
  obtain ⟨_,a,k⟩ := r
  obtain ⟨_,u,v⟩ := rectangle a t
  obtain ⟨_,f,w⟩ := move u (flip d)
  exact ⟨_,_,append l f,k.trans v,flip w⟩

theorem start (K : Closed) (x : Fixed (outer c) X) (y : Fixed (outer c) Y)
    {L R : Closed} (l : Beta (K ·ₗ X) L) (r : Beta (K ·ₗ Y) R) :
    ∃ i, Meet True c X Y i L R := by
  have p : Pair True c X Y (box (inner c X)) (box (inner c Y)) := by
    simp only [inner,outBody]
    have h (Z : Closed) : Atom c Z (item c 0 Z) := ⟨var,by rw [subId]; exact .refl⟩
    exact .lam (.app (.var _) (rename (.lam (.site trivial (h X) (h Y))) some))
  have a := (FrontierResearch.Canonical.expose c X).par.sound.symm.trans x
  have t := (FrontierResearch.Canonical.expose c Y).par.sound.symm.trans y
  obtain ⟨_,f,g⟩ := churchRosser.mp ((Beta.app .refl a).trans l)
  obtain ⟨_,s,w⟩ := churchRosser.mp ((Beta.app .refl t).trans r)
  obtain ⟨_,f'⟩ := Directed.Budget.count f
  obtain ⟨_,e,j⟩ := move f' (.app (self K) p)
  obtain ⟨_,h,u⟩ := (erase e).confluent s
  obtain ⟨_,h'⟩ := Directed.Budget.count h
  obtain ⟨_,d,o⟩ := move h' (flip j)
  obtain ⟨_,m⟩ := Directed.Budget.count (g.trans (erase d))
  exact ⟨_,_,_,m,w.trans u,flip o⟩

theorem abs {a : T (Option A)} (h : Pair b c X Y (lam a) m) :
    ∃ d, m = lam d ∧ Pair b c X Y a d := by
  cases h with
  | site _ l => exact ((Views.current (dark l)).1 _ rfl).elim
  | lam d => exact ⟨_,rfl,d⟩

theorem inert {p : T (Option A)} (h : Pair b c X Y m n) (s : Red n (lam p)) :
    ∃ d, Red m (lam d) := by
  obtain ⟨_,k⟩ := Directed.Budget.count s
  obtain ⟨_,a,u⟩ := move k (flip h)
  obtain ⟨_,rfl,_⟩ := abs u
  exact ⟨_,erase a⟩

end FrontierResearch.DuplicationGroups.Together
