import FrontierResearch.SlotEvaluation.Change
import FrontierResearch.PairedReturn.Read

/-! Change one chosen input slot to an arbitrary open slot. The new side
always uses a whole slot, including after an application has consumed a layer. -/
namespace FrontierResearch.SlotEvaluation.Replace
open T Factor BohmSeed Bohm Recurrence Probes Slots
set_option autoImplicit false
variable {A : Type} {i j k n : Nat} {C E F G H Q R U V W X Y Z u v x y : Closed} {q : Nat → Closed}
local infixl:70 " ·ₗ " => T.app

variable {B : Type} {a b c d m n t f g : T A}

inductive Link : {A : Type} → T A → T A → T A → T A → Prop where
  | v {A : Type} {x y : T A} (i : A) : Link x y (var i) (var i)
  | tag {A : Type} {x y a b m : T A} : Shape a b m → Link x y m (enc x y)
  | flipped {A : Type} {x y a b m : T A} : Shape a b m → Link x y m (enc y x)
  | ap {A : Type} {x y a b c d : T A} :
      Link x y a c → Link x y b d → Link x y (a ·ₗ b) (c ·ₗ d)
  | bind {A : Type} {x y : T A} {a b : T (Option A)} :
      Link (ren some x) (ren some y) a b → Link x y (lam a) (lam b)

theorem Link.refl (f g m : T A) : Link f g m m := by
  induction m with
  | var i => exact .v i
  | app _ _ l r => exact .ap (l _ _) (r _ _)
  | lam _ ih => exact .bind (ih _ _)

theorem Link.rename (e : Link f g m n) (r : A → B) :
    Link (ren r f) (ren r g) (ren r m) (ren r n) := by
  induction e generalizing B with
  | v => exact .v _
  | tag j => simp only [renAsSub,encSub]; exact .tag (j.subst _)
  | flipped j => simp only [renAsSub,encSub]; exact .flipped (j.subst _)
  | ap _ _ l u => exact .ap (l _) (u _)
  | bind _ ih =>
    apply Link.bind
    have d := ih (Option.map r)
    simp only [renRen] at d ⊢
    exact d

theorem Link.assign (e : Link f g m n) {s t : A → T B}
    (p : ∀ i, Link (sub t f) (sub t g) (s i) (t i)) :
    Link (sub t f) (sub t g) (sub s m) (sub t n) := by
  induction e generalizing B with
  | v => exact p _
  | tag j => exact .tag (j.subst _)
  | flipped j => exact .flipped (j.subst _)
  | ap _ _ l r => exact .ap (l p) (r p)
  | bind _ ih =>
    apply Link.bind
    rw [← shift,← shift]
    apply ih
    rintro (_|x)
    · exact .v _
    rw [shift,shift]; exact (p x).rename some

theorem Link.contract {l r : T (Option A)} (e : Link (ren some f) (ren some g) l r)
    (h : Link f g a b) : Link f g (sub (plug a) l) (sub (plug b) r) := by
  have v := e.assign (s := plug a) (t := plug b) (by
    rintro (_|x)
    · rw [cancel,cancel]; exact h
    exact .v _)
  rw [cancel,cancel] at v
  exact v



theorem enter {u z : T (Option A)} (s : Shape a b (lam u)) (r : Par u z)
    (d : T A) : ∃ c e v, sub (plug d) z = d ·ₗ v ∧ Shape c e v := by
  obtain ⟨_,_,_,_,v⟩ := s.move (.lam r)
  cases v with
  | layer j =>
    rw [sub,sub,plug,cancel]
    exact ⟨_,_,_,rfl,j⟩

theorem push (f g d : T A) : Red (enc f g ·ₗ d) (d ·ₗ enc g f) := by
  apply (Red.app (unroll f g) .refl).trans
  apply Red.trans Generator.fire
  rw [sub,sub,plug,cancel]; exact .refl

theorem stay (s : Shape a b m) (r : Par m t) : ∃ c d, Shape c d t := by
  obtain ⟨_,_,_,_,v⟩ := s.move r
  exact ⟨_,_,v⟩

theorem Link.par (e : Link f g m n) (r : Par m t) : ∃ u, Red n u ∧ Link f g t u := by
  induction r with
  | var =>
    cases e with
    | v => exact ⟨_,.refl,.v _⟩
    | tag h | flipped h => cases h
  | lam a ih =>
    cases e with
    | bind h =>
      obtain ⟨_,v,w⟩ := ih h
      exact ⟨_,v.lam,.bind w⟩
    | tag h =>
      obtain ⟨_,_,w⟩ := stay h (.lam a)
      exact ⟨_,.refl,.tag w⟩
    | flipped h =>
      obtain ⟨_,_,w⟩ := stay h (.lam a)
      exact ⟨_,.refl,.flipped w⟩
  | app a b ih jh =>
    cases e with
    | ap l s =>
      obtain ⟨_,v,w⟩ := ih l
      obtain ⟨_,i,j⟩ := jh s
      exact ⟨_,.app v i,.ap w j⟩
    | tag h =>
      obtain ⟨_,_,w⟩ := stay h (.app a b)
      exact ⟨_,.refl,.tag w⟩
    | flipped h =>
      obtain ⟨_,_,w⟩ := stay h (.app a b)
      exact ⟨_,.refl,.flipped w⟩
  | root a b ih jh =>
    cases e with
    | tag h =>
      obtain ⟨_,_,w⟩ := stay h (.root a b)
      exact ⟨_,.refl,.tag w⟩
    | flipped h =>
      obtain ⟨_,_,w⟩ := stay h (.root a b)
      exact ⟨_,.refl,.flipped w⟩
    | ap l s =>
      obtain ⟨_,i,j⟩ := jh s
      cases l with
      | bind h =>
        obtain ⟨_,v,w⟩ := ih h
        exact ⟨_,(Red.app v.lam i).trans Generator.fire,w.contract j⟩
      | tag h =>
        obtain ⟨_,_,_,d,k⟩ := enter h a _
        rw [d]
        exact ⟨_,(Red.app .refl i).trans (push _ _ _),.ap j (.flipped k)⟩
      | flipped h =>
        obtain ⟨_,_,_,d,k⟩ := enter h a _
        rw [d]
        exact ⟨_,(Red.app .refl i).trans (push _ _ _),.ap j (.tag k)⟩

theorem Link.along (e : Link f g m n) (r : Red m t) : ∃ u, Red n u ∧ Link f g t u := by
  induction r generalizing n with
  | refl => exact ⟨_,.refl,e⟩
  | step p _ ih =>
    obtain ⟨_,v,h⟩ := e.par p
    obtain ⟨_,j,k⟩ := ih h
    exact ⟨_,v.trans j,k⟩

end FrontierResearch.SlotEvaluation.Replace
