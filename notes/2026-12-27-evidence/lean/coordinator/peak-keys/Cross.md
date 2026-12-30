# Cross.lean

Historical Lean input for coordinator/peak-keys. See [scope and replay](../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
import FrontierResearch.BohmSeed
import FrontierResearch.Shorten
/- Question. Can one term reach the two crossing contractions at a variable?
   The basic head lemmas are reused from the scalar peak check. -/
namespace Currency
open FrontierResearch FrontierResearch.T FrontierResearch.WeakHead
open FrontierResearch.BohmSeed (normalRen)
open FrontierResearch.Recurrence FrontierResearch.Factor
set_option autoImplicit false
variable {A B : Type} {x y z u v : T A}
local infixl:70 " ◇ " => T.app

theorem fixedNF (n : normal y = true) (h : Beta x y) : Red x y := by
  obtain ⟨_,p,q⟩ := churchRosser.mp h
  cases Rigid.eq (normalRigid n) q
  exact p

theorem sr (h : Red x y) (f : A → T B) : Red (sub f x) (sub f y) :=
  h.map (fun k => k.subst (fun _ => .refl _))

def Can (x : T A) := ∃ c, Red x (lam c)
theorem zeroApp (d : ¬ Can x) (e : Red (x ◇ y) z) :
    ∃ f t, z = f ◇ t ∧ Red x f ∧ Red y t := by
  generalize he : x ◇ y = h at e
  induction e generalizing x y with
  | refl => exact ⟨_,_,he.symm,.refl,.refl⟩
  | step p _ f =>
    cases he
    cases p with
    | root => exact False.elim (d ⟨_,.refl⟩)
    | app a b =>
      have k : ¬ Can _ := fun ⟨c,l⟩ => d ⟨c,.step a l⟩
      obtain ⟨_,_,rfl,r,s⟩ := f k rfl
      exact ⟨_,_,rfl,.step a r,.step b s⟩


theorem canLeft (h : Can (x ◇ y)) : Can x := by
  by_cases k : Can x
  · exact k
  obtain ⟨_,f⟩ := h
  obtain ⟨_,_,e,_⟩ := zeroApp k f
  cases e
inductive Row (i : A) : T A → Prop where
  | start : Row i (var i)
  | next {m n} : Row i m → Row i (m ◇ n)

theorem rowNo {i : A} (h : Row i x) : ¬Can x := by
  induction h with
  | start =>
    rintro ⟨_,q⟩
    have d := Rigid.eq (m := var i) (normalRigid rfl) q
    cases d
  | next _ l => exact fun d => l (canLeft d)

theorem rowHead {i : A} (h : Row i x) (q : Head x y) : False := by
  induction h generalizing y with
  | start => cases q
  | next h ih =>
    cases q with
    | root => cases h
    | left f => exact ih f

theorem rowSub {i : A} {j : B} (h : Row i x) {f : A → T B} (d : f i = var j) :
    Row j (sub f x) := by
  induction h with
  | start => rw [sub,d]; exact .start
  | next _ l => exact .next l

theorem rowBack {i : A} (h : Row i y) (q : Below x y) : Row i x := by
  induction h generalizing x with
  | start => cases q; exact .start
  | next _ l => cases q with | app a _ => exact .next (l a)

theorem casesHead (x : T A) :
    (∃ i, Row i x) ∨ (∃ b, x = lam b) ∨ (∃ v, Head x v) := by
  induction x with
  | var i => exact .inl ⟨i,.start⟩
  | lam => exact .inr (.inl ⟨_,rfl⟩)
  | app _ _ f _ =>
    rcases f with ⟨i,e⟩|⟨b,rfl⟩|⟨t,k⟩
    · exact .inl ⟨i,.next e⟩
    · exact .inr (.inr ⟨_,.root⟩)
    · exact .inr (.inr ⟨_,.left k⟩)

theorem hs (h : Head x y) (s : A → T B) : Head (sub s x) (sub s y) := by
  induction h with
  | root => rw [contractSub]; exact .root
  | left _ l => exact .left l

theorem ps (h : Path x y) (s : A → T B) : Path (sub s x) (sub s y) := by
  induction h with
  | refl => exact .refl
  | step a _ l => exact .step (hs a s) l

theorem expose {f : A → T B} {w : T B} {j : B} (h : Red (sub f x) w) (r : Row j w) :
    ∃ i m, Path x m ∧ Row i m := by
  obtain ⟨_,p,q⟩ := factor h
  have g := rowBack r q
  clear h q r
  generalize e : sub f x = z at p
  induction p generalizing x with
  | refl =>
    rw [←e] at g
    rcases casesHead x with ⟨_,d⟩|⟨_,rfl⟩|⟨_,d⟩
    · exact ⟨_,_,.refl,d⟩
    · cases g
    · exact False.elim (rowHead g (hs d f))
  | step a _ l =>
    rw [←e] at a
    rcases casesHead x with ⟨_,d⟩|⟨_,rfl⟩|⟨_,d⟩
    · exact ⟨_,_,.refl,d⟩
    · cases a
    · cases a.det (hs d f)
      obtain ⟨_,_,k,s⟩ := l g rfl
      exact ⟨_,_,.step d k,s⟩

theorem atRow {i : A} {j : B} {f : A → T B} {m n : T B}
    (h : Row i x) (e : f i = var j) (p : Red (sub f x) (m ◇ n)) :
    ∃ u v, x = u ◇ v ∧ Row i u ∧ Red (sub f u) m ∧ Red (sub f v) n := by
  cases h with
  | start =>
    rw [sub,e] at p
    have k := Rigid.eq (m := var j) (normalRigid rfl) p
    cases k
  | next a =>
    obtain ⟨_,_,g,r,s⟩ := zeroApp (rowNo (rowSub a e)) p
    cases g
    exact ⟨_,_,rfl,a,r,s⟩

theorem startRow {i : A} {j : B} {f : A → T B}
    (h : Row i x) (e : f i = var j) (p : Red (sub f x) (var j)) :
    x = var i := by
  cases h with
  | start => rfl
  | next a =>
    obtain ⟨_,_,g,_⟩ := zeroApp (rowNo (rowSub a e)) p
    cases g

theorem afterNF {f : A → T B} {w : T B} (h : Red (sub f x) w)
    (n : normal w = true) (p : Red x y) : Red (sub f y) w :=
  fixedNF n ((sr p f).sound.symm.trans h.sound)

theorem leftShape {m : T (Option A)} {x y : T A}
    (p : Below x (lam m ◇ y)) :
    ∃ b v, x = lam b ◇ v ∧ Red b m ∧ Red v y := by
  cases p with
  | app e g => cases e with | lam h => exact ⟨_,_,rfl,h,g⟩

theorem ordered (p : Path x y) (q : Path x z) : Path y z ∨ Path z y := by
  induction p with
  | refl => exact .inl q
  | step a h l =>
    cases q with
    | refl => exact .inr (.step a h)
    | step b r =>
      cases a.det b
      exact l r


theorem rowCarry {i : A} (r : Row i x) (q : Red x y) : Row i y := by
  obtain ⟨_,p,h⟩ := factor q
  cases p with
  | step a => exact (rowHead r a).elim
  | refl =>
    clear q
    induction h with
    | var => exact r
    | lam => cases r
    | app _ _ ih => cases r with | next t => exact .next (ih t)

theorem rowSingle {i j : A} (p : Row i x) (r : Row j x) : i = j := by
  induction p with
  | start => cases r; rfl
  | next _ h => cases r with | next a => exact h a

theorem rowHit {i : A} {j k : B} {f : A → T B} {w : T B} (h : Row i x)
    (e : f i = var j) (q : Red (sub f x) w) (r : Row k w) : j = k :=
  rowSingle (rowCarry (rowSub h e) q) r

abbrev Two (A : Type) := T (Option (Option A))
abbrev takeY (c : T (Option A)) := plug c
abbrev takeX (d : T A) := up (plug d)
abbrev r₀ : T (Option A) := var none
abbrev mat (a : A) (s t u : T (Option A)) := var (some a) ◇ s ◇ t ◇ u

theorem matRow (a : A) (s t u : T (Option A)) :
    Row (some a) (mat a s t u) := .next (.next (.next .start))

theorem inheritSlot {t : Two A} {c : T (Option A)} {d : T A} {w : T (Option A)}
    (p : Red (sub (takeY c) t) w) (q : Red (sub (takeX d) t) r₀)
    (nf : normal w = true) (side : (∃ b, w = lam b) ∨ w = r₀)
    (a : ¬Red (ren some d) r₀) : Red c w := by
  obtain ⟨i,m,h,g⟩ := expose q .start
  have p' := afterNF p nf h.red
  have q' := afterNF q rfl h.red
  rcases i with _|(_|i)
  · have eq := startRow g (f := takeX d) (j := none) rfl q'
    subst m
    exact p'
  · rcases side with ⟨b,e⟩|e
    · subst w
      exact False.elim (rowNo (rowSub g (f := takeY c) (j := none) rfl) ⟨b,p'⟩)
    · subst w
      have eq := startRow g (f := takeY c) (j := none) rfl p'
      subst m
      exact False.elim (a q')
  · have eq := rowHit g (f := takeX d) (j := some i) rfl q' .start
    cases eq

theorem pairHit {f g : A → T B} {i : A} {j : B} (h : Row i x)
    (u : f i = var j) (v : g i = var j) {s t l r : T B}
    (p : Red (sub f x) (s ◇ t)) (q : Red (sub g x) (l ◇ r)) :
    ∃ a b, Row i a ∧ Red (sub f a) s ∧ Red (sub g a) l ∧
                         Red (sub f b) t ∧ Red (sub g b) r := by
  obtain ⟨a,b,rfl,h',p₁,p₂⟩ := atRow h u p
  obtain ⟨_,_,e,_,q₁,q₂⟩ := atRow h v q
  cases e
  exact ⟨a,b,h',p₁,q₁,p₂,q₂⟩


abbrev mark (a : A) (b : T A) (s : Bool) :=
  mat a (if s then r₀ else ren some b) r₀ (if s then ren some b else r₀)

abbrev side (a : A) (b : T A) (s : Bool) := lam (mark a b s) ◇ b

theorem markNF (a : A) {b : T A} (n : normal b = true) (s : Bool) :
    normal (mark a b s) = true := by
  cases s <;> simp [r₀,normal,absHead,normalRen,n]

theorem marker {a : A} {b : T A} {s : Bool}
    (m : Two A) (c : T (Option A)) (d : T A)
    (n : normal b = true) (k : ∃ t, b = lam t) (z : Red d b)
    (p : Red (sub (takeY c) m) (mark a b s))
    (q : Red (sub (takeX d) m) (mark a b (!s))) : False := by
  have bn : normal (ren some b) = true := by rw [normalRen,n]
  obtain ⟨t,rfl⟩ := k
  have no : ¬ Red (ren some d) r₀ := by
    intro w
    have e : Red (ren some d) (ren some (lam t)) :=
      z.map (fun p => p.rename some)
    have h := fixedNF (y := r₀) rfl (e.sound.symm.trans w.sound)
    cases Rigid.eq (normalRigid bn) h
  obtain ⟨i,u,h,g⟩ := expose p (matRow _ _ _ _)
  have p' := afterNF p (markNF a n _) h.red
  have q' := afterNF q (markNF a n _) h.red
  rcases i with _|(_|i)
  · have e := rowHit g (f := takeX d) (j := none) rfl q' (matRow _ _ _ _)
    cases e
  · have e := rowHit g (f := takeY c) (j := none) rfl p' (matRow _ _ _ _)
    cases e
  · have f : takeY c (some (some i)) = var (some i) := rfl
    have l : takeX d (some (some i)) = var (some i) := rfl
    obtain ⟨u₁,w₃,h₁,p₁,q₁,m₃,n₃⟩ := pairHit g f l p' q'
    obtain ⟨u₂,w₂,h₂,p₂,q₂,m₂,n₂⟩ := pairHit h₁ f l p₁ q₁
    obtain ⟨_,w₁,_,_,_,m₁,n₁⟩ := pairHit h₂ f l p₂ q₂
    have b1 := inheritSlot (d := d) m₂ n₂ rfl (.inr rfl) no
    have b2 : Red c (ren some (lam t)) := by
      cases s
      · exact inheritSlot (d := d) m₁ n₁ bn (.inl ⟨_,rfl⟩) no
      · exact inheritSlot (d := d) m₃ n₃ bn (.inl ⟨_,rfl⟩) no
    have eq := fixedNF bn (b1.sound.symm.trans b2.sound)
    cases Rigid.eq (m := r₀) (normalRigid rfl) eq


theorem late {a : A} {b : T A} {s : Bool}
    (n : normal b = true) (k : ∃ t, b = lam t)
    {d : T A} (z : Red d b) {l r : T (Option A)}
    (p : Path l r) (g : Below r (mark a b s))
    (q : Red (sub (plug d) l) (side a b (!s))) : False := by
  induction p with
  | refl =>
    have u := rowSub (rowBack (matRow _ _ _ _) g) (f := plug d) (j := a) rfl
    have e := rowCarry u q
    cases e with | next h => cases h
  | step t r ih =>
    rcases Shorten.expose (hs t (plug d)) q with h|h
    · obtain ⟨_,_,e,f,_⟩ := leftShape h
      cases t with
      | root =>
        cases e
        exact marker _ _ d n k z (r.red.trans g.red) f
      | left j =>
        have u := hs j (plug d)
        rw [sub] at e
        have eq := (T.app.inj e).1
        rw [eq] at u
        cases u
    · exact ih g h

theorem early {a : A} {b : T A} {s : Bool}
    (n : normal b = true) (k : ∃ t, b = lam t)
    (j : Below x (side a b s)) (p : Path x y) (l : Below y (side a b (!s))) :
    False := by
  obtain ⟨u,d,rfl,h,t⟩ := leftShape j
  cases p with
  | refl =>
    obtain ⟨_,_,e,f,_⟩ := leftShape l
    cases e
    have w := fixedNF (markNF a n (!s)) (h.sound.symm.trans f.sound)
    have ee := Rigid.eq (normalRigid (markNF a n s)) w
    obtain ⟨r,rfl⟩ := k
    cases s <;> cases ee
  | step i p =>
    cases i with
    | root =>
      obtain ⟨_,r,g⟩ := factor h
      exact late n k t r g (p.red.trans l.red)
    | left u => cases u

theorem cross {a : A} {b : T A}
    (n : normal b = true) (k : ∃ t, b = lam t)
    (l : Red x (side a b true)) (r : Red x (side a b false)) : False := by
  obtain ⟨_,p,h⟩ := factor l
  obtain ⟨_,q,e⟩ := factor r
  rcases ordered p q with d | d
  · exact early n k h d e
  · exact early n k e d h

#print axioms cross
end Currency

```
