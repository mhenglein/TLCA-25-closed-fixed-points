# Shield.lean

Historical Lean input for coordinator/actual-charge. See [scope and replay](../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
import FrontierResearch

/- Can one restrict every left source operand to one of two kinds of
   erasing application, preserve all positive round counts, and do so
   even for the actual open body of a fixed-point question? -/
namespace Shield
open FrontierResearch FrontierResearch.T
set_option autoImplicit false

variable {A B : Type} {m n p q x y : T A} {d : Closed} {i j : Nat}

def tag (d : Closed) : T A :=
  app (const (ren Empty.elim d)) (lam (var none))

theorem tagRen (d : Closed) (r : A → B) : ren r (tag d) = tag d := by
  simp only [tag, const, ren, renRen]
  congr 3
  all_goals first | rfl | (funext x; exact Empty.elim x)

theorem tagSub (d : Closed) (s : A → T B) : sub s (tag d) = tag d := by
  simp only [tag, const, sub, subRen, renRen]
  have no (s : Empty → T (Option B)) : sub s d = ren (fun z => some (Empty.elim z)) d := by
    have e : s = fun z => var (some (Empty.elim z)) := by funext z; exact Empty.elim z
    rw [e, ← subRen d (fun z => some (Empty.elim z)) var, subId]
  rw [no]
  rfl

def wrap (d : Closed) (u : T A) := app (const u) (tag d)

theorem wrRen (u : T A) (d : Closed) (r : A → B) :
    ren r (wrap d u) = wrap d (ren r u) := by
  change app (ren r (const u)) (ren r (tag d)) = _
  rw [tagRen]
  simp only [wrap, const, ren, renRen]
  rfl

theorem wrSub (u : T A) (d : Closed) (s : A → T B) :
    sub s (wrap d u) = wrap d (sub s u) := by
  change app (sub s (const u)) (sub s (tag d)) = _
  rw [tagSub]
  simp only [wrap, const, sub, subRen, renSub, up]

def hat (d : Closed) : {A : Type} → T A → T A
  | _, var z => var z
  | _, lam a => lam (hat d a)
  | _, app a b => app (hat d a) (wrap d (hat d b))

theorem hatRen (u : T A) (d : Closed) (r : A → B) :
    ren r (hat d u) = hat d (ren r u) := by
  induction u generalizing B with
  | var => rfl
  | lam _ l => simp only [hat,ren,l]
  | app _ _ l g => simp only [hat,ren,wrRen,l,g]

theorem hatSub (u : T A) (d : Closed) (s : A → T B) :
    hat d (sub s u) = sub (fun z => hat d (s z)) (hat d u) := by
  induction u generalizing B with
  | var => rfl
  | lam _ l =>
    rw [sub,hat,hat,sub,l]
    congr 2
    funext z
    cases z with
    | none => rfl
    | some => simp only [up,hatRen]
  | app _ _ l g => simp only [hat,sub,wrSub,l,g]

theorem hatPlug (u : T (Option A)) (d : Closed) (b : T A) :
    hat d (sub (plug b) u) = sub (plug (hat d b)) (hat d u) := by
  rw [hatSub]
  congr 1
  funext z
  cases z <;> rfl

def Allowed (d : Closed) (n : T A) := n = tag d ∨ ∃ u, n = wrap d u

/-- Only sources are tested in the parallel version. -/
inductive Round (d : Closed) : {A : Type} → T A → T A → Prop where
  | var {A : Type} (z : A) : Round d (var z) (var z)
  | lam {A : Type} {a b : T (Option A)} : Round d a b → Round d (lam a) (lam b)
  | app {A : Type} {a b c e : T A} :
      Round d a c → Round d b e → Round d (app a b) (app c e)
  | root {A : Type} {a b : T (Option A)} {c e : T A} :
      Allowed d c → Round d a b → Round d c e → Round d (app (lam a) c) (sub (plug e) b)

theorem Round.ordinary (h : Round d m n) : Par m n := by
  induction h with
  | var => exact .var _
  | lam _ l => exact .lam l
  | app _ _ l g => exact .app l g
  | root _ _ _ l g => exact .root l g

theorem Round.idle (m : T A) (d : Closed) : Round d m m := by
  induction m with
  | var => exact .var _
  | lam _ l => exact .lam l
  | app _ _ l g => exact .app l g

theorem Round.rename (h : Round d m n) (r : A → B) :
    Round d (ren r m) (ren r n) := by
  induction h generalizing B with
  | var => exact .var _
  | lam _ l => exact .lam (l _)
  | app _ _ l g => exact .app (l _) (g _)
  | root e _ _ l g =>
    rw [contractRen]
    refine .root ?_ (l _) (g _)
    rcases e with rfl|⟨a,rfl⟩
    · exact .inl (tagRen d r)
    · exact .inr ⟨_,wrRen a d r⟩

theorem Round.keep (h : Round d m n) : Round d (wrap d m) (wrap d n) :=
  .app (.lam (h.rename some)) (.idle _ _)

theorem Round.drop (h : Round d m n) : Round d (wrap d m) n := by
  have a : Round d (wrap d m) (sub (plug (tag d)) (ren some n)) :=
    .root (.inl rfl) (h.rename some) (.idle _ _)
  rw [cancel] at a
  exact a

theorem liftRound (d : Closed) (h : Par m n) : Round d (hat d m) (hat d n) := by
  induction h with
  | var => exact .var _
  | lam _ l => exact .lam l
  | app _ _ l g => exact .app l g.keep
  | root _ _ l g =>
    rw [hatPlug]
    exact .root (.inr ⟨_,rfl⟩) l g.drop

theorem lastRound (d : Closed) (h : Par m n) : Round d (hat d m) n := by
  induction h with
  | var => exact .var _
  | lam _ l => exact .lam l
  | app _ _ l g => exact .app l g.drop
  | root _ _ l g => exact .root (.inr ⟨_,rfl⟩) l g.drop

/-- Relation allowing a guard at any subset of operand positions. -/
inductive Cover (d : Closed) : {A : Type} → T A → T A → Prop where
  | var {A : Type} (z : A) : Cover d (var z) (var z)
  | lam {A : Type} {a b : T (Option A)} : Cover d a b → Cover d (lam a) (lam b)
  | app {A : Type} {a b c e : T A} :
      Cover d a c → Cover d b e → Cover d (app a b) (app c e)
  | pad {A : Type} {a b c e : T A} :
      Cover d a c → Cover d b e → Cover d (app a b) (app c (wrap d e))

theorem filled (m : T A) (d : Closed) : Cover d m (hat d m) := by
  induction m with
  | var => exact .var _
  | lam _ l => exact .lam l
  | app _ _ l g => exact .pad l g

theorem Cover.rename (h : Cover d m n) (r : A → B) : Cover d (ren r m) (ren r n) := by
  induction h generalizing B with
  | var => exact .var _
  | lam _ l => exact .lam (l _)
  | app _ _ l g => exact .app (l _) (g _)
  | pad _ _ l g =>
    rw [ren,ren,wrRen]
    exact .pad (l _) (g _)

theorem under {s t : A → T B} (h : ∀ z, Cover d (s z) (t z)) (u : T A) :
    Cover d (sub s u) (sub t u) := by
  induction u generalizing B with
  | var => exact h _
  | app _ _ l g => exact .app (l h) (g h)
  | lam _ l =>
    refine .lam (l ?_)
    intro z
    cases z with
    | none => exact .var _
    | some => exact (h _).rename some

theorem newArm (d : Closed) (x : T A) (u : T (Option A)) :
    Cover d (sub (plug x) u) (sub (plug (hat d x)) u) := by
  apply under
  intro z
  cases z with
  | none => exact filled _ _
  | some => exact .var _

theorem dropPar (d : Closed) (h : Par m n) : Par (wrap d m) n := by
  have a : Par (wrap d m) (sub (plug (tag d)) (ren some n)) :=
    .root (h.rename some) (.refl _)
  rw [cancel] at a
  exact a

theorem Cover.first (h : Cover d m n) (g : Par m p) : Par n p := by
  induction g with
  | var => cases h; exact .var _
  | lam _ l => cases h with | lam a => exact .lam (l a)
  | app _ _ l r =>
    cases h with
    | app a b => exact .app (l a) (r b)
    | pad a b => exact .app (l a) (dropPar d (r b))
  | root _ _ l r =>
    cases h with
    | app a b => cases a with | lam u => exact .root (l u) (r b)
    | pad a b => cases a with | lam u => exact .root (l u) (dropPar d (r b))

inductive Steps (R : T A → T A → Prop) : Nat → T A → T A → Prop where
  | nil {x : T A} : Steps R 0 x x
  | cons {x y p : T A} {i : Nat} : R x y → Steps R i y p → Steps R (i+1) x p

theorem Steps.erase (a : Steps Par i m n) : Red m n := by
  induction a with
  | nil => exact .refl
  | cons p _ l => exact .step p l

theorem Steps.base (a : Steps (Round d) i m n) : Steps Par i m n := by
  induction a with
  | nil => exact .nil
  | cons p _ l => exact .cons p.ordinary l

theorem nonzero (h : Red m n) : ∃ k, Steps Par (k+1) m n := by
  induction h with
  | refl => exact ⟨0,.cons (.refl _) .nil⟩
  | step a _ ih =>
    obtain ⟨k,u⟩ := ih
    exact ⟨k+1,.cons a u⟩

theorem leftArm (d : Closed) (a : Steps Par (i+1) m n) :
    Steps (Round d) (i+1) (hat d m) n := by
  induction i generalizing m with
  | zero =>
    cases a with
    | cons h t =>
      cases t
      exact .cons (lastRound d h) .nil
  | succ i ih =>
    cases a with
    | cons h t => exact .cons (liftRound d h) (ih t)

/-- Both positive arm lengths, the common endpoint and the input
    class are preserved for any literal body with a free parameter. -/
theorem exactJoin (d : Closed) (u : T (Option A)) (a : Steps Par (i+1) m p)
    (b : Steps Par (j+1) (sub (plug m) u) p) :
    Beta (hat d m) m ∧ Steps (Round d) (i+1) (hat d m) p ∧
      Steps Par (j+1) (sub (plug (hat d m)) u) p := by
  refine ⟨(lastRound d (Par.refl m)).ordinary.sound, leftArm d a, ?_⟩
  cases b with
  | cons h t => exact .cons ((newArm d m u).first h) t

/-- An installation which equates every such joined term with B
    has at most one class, for the equation defined by this body. -/
theorem collapsed (d : Closed) (u : T (Option Empty)) (B : Closed)
    (rule : ∀ {i j : Nat} {m p : Closed}, Steps (Round d) (i+1) m p →
      Steps Par (j+1) (sub (plug m) u) p → Beta m B)
    {m : Closed} (e : Beta (sub (plug m) u) m) : Beta m B := by
  obtain ⟨_,a,b⟩ := churchRosser.mp e.symm
  obtain ⟨_,l⟩ := nonzero a
  obtain ⟨_,r⟩ := nonzero b
  obtain ⟨eq,h,k⟩ := exactJoin d u l r
  exact eq.symm.trans (rule h k)

#print axioms exactJoin
#print axioms collapsed

/-- Sequentially, test each operand at the moment of contraction. -/
inductive Script (d : Closed) : {A : Type} → T A → T A → Prop where
  | refl {A : Type} (x : T A) : Script d x x
  | trans {A : Type} {x y z : T A} : Script d x y → Script d y z → Script d x z
  | lam {A : Type} {a b : T (Option A)} : Script d a b → Script d (lam a) (lam b)
  | app {A : Type} {a b c e : T A} :
      Script d a c → Script d b e → Script d (app a b) (app c e)
  | root {A : Type} {a : T (Option A)} {c : T A} :
      Allowed d c → Script d (app (lam a) c) (sub (plug c) a)

theorem Script.red (h : Script d x y) : Red x y := by
  induction h with
  | refl => exact .refl
  | trans _ _ l g => exact l.trans g
  | lam _ l => exact .lam l
  | app _ _ l g => exact .app l g
  | root => exact .step (.root (.refl _) (.refl _)) .refl

theorem Script.rename (h : Script d x y) (r : A → B) :
    Script d (ren r x) (ren r y) := by
  induction h generalizing B with
  | refl => exact .refl _
  | trans _ _ l g => exact .trans (l _) (g _)
  | lam _ l => exact .lam (l _)
  | app _ _ l g => exact .app (l _) (g _)
  | root e =>
    rw [contractRen]
    refine .root ?_
    rcases e with rfl|⟨a,rfl⟩
    · exact .inl (tagRen d r)
    · exact .inr ⟨_,wrRen a d r⟩

theorem Script.keep (h : Script d m n) : Script d (wrap d m) (wrap d n) :=
  .app (.lam (h.rename some)) (.refl _)

theorem strip (d : Closed) (m : T A) : Script d (wrap d m) m := by
  have a : Script d (wrap d m) (sub (plug (tag d)) (ren some m)) :=
    .root (.inl rfl)
  rw [cancel] at a
  exact a

theorem copies {s t : A → T B} (h : ∀ z, Script d (s z) (t z)) (u : T A) :
    Script d (sub s u) (sub t u) := by
  induction u generalizing B with
  | var => exact h _
  | app _ _ l g => exact .app (l h) (g h)
  | lam _ l =>
    refine .lam (l ?_)
    intro z
    cases z with
    | none => exact .refl _
    | some => exact (h _).rename some

theorem one (d : Closed) (m : T (Option A)) (n : T A) :
    Script d (app (lam m) (wrap d n)) (sub (plug n) m) := by
  refine .trans (.root (.inr ⟨_,rfl⟩)) (copies ?_ _)
  intro z
  cases z with
  | none => exact strip _ _
  | some => exact .refl _

theorem simulate (d : Closed) (a : Par m n) : Script d (hat d m) (hat d n) := by
  induction a with
  | var => exact .refl _
  | lam _ l => exact .lam l
  | app _ _ l g => exact .app l g.keep
  | root _ _ l g =>
    rw [hatPlug]
    exact .trans (.app (.lam l) g.keep) (one _ _ _)

theorem clear (d : Closed) (x : T A) : Script d (hat d x) x := by
  induction x with
  | var => exact .refl _
  | lam _ l => exact .lam l
  | app _ _ l g => exact .app l (g.keep.trans (strip _ _))

theorem shield (d : Closed) (h : Red m p) : Script d (hat d m) p := by
  induction h with
  | refl => exact clear _ _
  | step a _ ih => exact .trans (simulate d a) ih

theorem sequential (d : Closed) (u : T (Option Empty)) (B : Closed)
    (rule : ∀ {m p : Closed}, Script d m p →
      Red (sub (plug m) u) p → Beta m B)
    {m : Closed} (e : Beta (sub (plug m) u) m) : Beta m B := by
  obtain ⟨p,a,b⟩ := churchRosser.mp e.symm
  have r := (newArm d m u).first (.refl _)
  exact (clear d m).red.sound.symm.trans (rule (shield d a) (.step r b))

theorem operand (e : Allowed d x) : ∃ a b, x = app (const a) b := by
  rcases e with rfl|⟨a,rfl⟩
  · exact ⟨_,_,rfl⟩
  · exact ⟨_,_,rfl⟩

#print axioms sequential
#print axioms operand
end Shield

```
