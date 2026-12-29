# Returns · Lean input

Two readers, failure of a projection and exact counts under the paired-spectrum hypothesis. See [derivation](construction.md). See the [replay instructions](README.md#replay) and [axioms](../../results/readings27/Returns.txt).

SHA-256 `354f5b65d986c93398734a0d0a3c649527d6438e3ea12c82108035aa2a85e051`

```lean
import FrontierResearch.Spectrum
import FrontierResearch.Guard

/- Test the two-reader operator on all closed inputs. No η rule. -/
namespace FrontierResearch.Readings27
open T Injective
local infixl:70 " ·ₗ " => T.app
variable {P Q X Y Z U V : Closed}

def wrap {A : Type} (p : T A) : T A := lam (ren some p ·ₗ var none)
def body : T (Option Empty) := lam (var none ·ₗ (var (some none) ·ₗ wrap (var none)))
def advance : Closed := lam body

def opened (Y : Closed) : T (Option Empty) := ren some Y ·ₗ wrap (var none)

theorem advanceAt (U : Closed) :
    Beta (advance ·ₗ U) (lam (var none ·ₗ opened U)) := by
  apply Beta.trans Beta.root
  exact .refl

theorem wrapPlug (P : Closed) :
    sub (plug P) (wrap (var none)) = wrap P := rfl

theorem advanceApply (U P : Closed) :
    Beta (advance ·ₗ U ·ₗ P) (P ·ₗ (U ·ₗ wrap P)) := by
  apply Beta.trans (.app (advanceAt U) .refl)
  apply Beta.trans Beta.root
  rw [sub,opened,sub,sub,cancel,wrapPlug]
  exact .refl

def Accepts (P : Closed) := Beta (wrap P) P

theorem accepted (b : T (Option Empty)) : Accepts (lam b) := by
  unfold Accepts wrap
  apply Beta.lam
  apply Beta.trans Beta.root
  rw [subRen]
  suffices q : (fun x => plug (var none) (Option.map some x)) =
      (var : Option Empty → T (Option Empty)) by
    rw [q,subId]
    exact .refl
  funext x
  cases x with
  | none => rfl
  | some v => nomatch v

theorem transport (U : Closed) (p : Accepts P) :
    Beta (advance ·ₗ U ·ₗ P) (P ·ₗ (U ·ₗ P)) :=
  (advanceApply U P).trans (.app .refl (.app .refl p))

theorem test (h : Fixed advance U) (p : Accepts P) : Fixed P (U ·ₗ P) :=
  (transport U p).symm.trans (.app h .refl)

theorem readerMany : Infinite advance := by
  apply Guard.infinite
  · exact ⟨.inl (.inl rfl), True.intro, True.intro,
      .inl (.inr rfl),True.intro,True.intro⟩
  · exact .inr (.inl rfl)

theorem oneReader (h : Fixed advance U) (k : Fixed advance V)
    (e : Beta (opened U) (opened V)) : Beta U V :=
  h.symm.trans ((advanceAt U).trans ((Beta.lam (.app .refl e)).trans
    ((advanceAt V).symm.trans k)))

def turn : Closed := lam (box (ren some advance ·ₗ snd (var none)) (fst (var none)))

theorem turnAt (Z : Closed) :
    Beta (turn ·ₗ Z) (box (advance ·ₗ snd Z) (fst Z)) := by
  apply Beta.trans Beta.root
  rw [subBox,sub,cancel]
  exact .refl

theorem turnBox (U V : Closed) :
    Beta (turn ·ₗ box U V) (box (advance ·ₗ V) U) :=
  (turnAt _).trans (boxCongr (.app .refl (sndBox _ _)) (fstBox _ _))

theorem fixedIff (Z : Closed) :
    Fixed turn Z ↔ ∃ U : Closed, Fixed advance U ∧ Beta Z (box U U) := by
  constructor
  · intro h
    have e := h.symm.trans (turnAt Z)
    have a : Beta (fst Z) (advance ·ₗ snd Z) :=
      (Beta.app e .refl).trans (fstBox _ _)
    have b : Beta (snd Z) (fst Z) := (Beta.app e .refl).trans (sndBox _ _)
    exact ⟨fst Z,(Beta.app .refl b.symm).trans a.symm,e.trans (boxCongr a.symm .refl)⟩
  · rintro ⟨U,h,e⟩
    exact (Beta.app .refl e).trans ((turnBox U U).trans ((boxCongr h .refl).trans e.symm))

theorem stateMany : Infinite turn := by
  obtain ⟨u,h,s⟩ := readerMany
  exact ⟨fun i => box (u i) (u i), fun i => (fixedIff _).2 ⟨u i,h i,.refl⟩,
    fun i j e => s i j (project e).1⟩

def observe (P Q Z : Closed) := box (fst Z ·ₗ P) (snd Z ·ₗ Q)
def joint (P Q Z : Closed) := ∃ Y : Closed, Beta Z (box (Y ·ₗ P) (Y ·ₗ Q))

theorem observePair (P Q U V : Closed) :
    Beta (observe P Q (box U V)) (box (U ·ₗ P) (V ·ₗ Q)) :=
  boxCongr (.app (fstBox U V) .refl) (.app (sndBox U V) .refl)

theorem observeCongr (P Q : Closed) (e : Beta U V) :
    Beta (observe P Q U) (observe P Q V) :=
  boxCongr (.app (.app e .refl) .refl) (.app (.app e .refl) .refl)

theorem forced (h : Fixed turn Z) (p : Accepts P) (q : Accepts Q) :
    ∃ U : Closed, Fixed advance U ∧ Beta (observe P Q Z) (box (U ·ₗ P) (U ·ₗ Q)) ∧
      Fixed P (U ·ₗ P) ∧ Fixed Q (U ·ₗ Q) := by
  obtain ⟨u,k,e⟩ := (fixedIff _).mp h
  exact ⟨u,k,(observeCongr P Q e).trans (observePair _ _ _ _),test k p,test k q⟩

theorem swap (u : Fixed advance U) (v : Fixed advance V) :
    Beta (turn ·ₗ box U V) (box V U) ∧
    Beta (turn ·ₗ box V U) (box U V) :=
  ⟨(turnBox U V).trans (boxCongr v .refl), (turnBox V U).trans (boxCongr u .refl)⟩

theorem allDepths (u : Fixed advance U) (v : Fixed advance V) (n : Nat) :
    ∃ X : Closed, Beta (it turn n X) (box U V) := by
  induction n generalizing U V with
  | zero => exact ⟨_, .refl⟩
  | succ n ih =>
    obtain ⟨t,e⟩ := ih v u
    exact ⟨t,(Beta.app .refl e).trans (swap u v).2⟩

def Same (P Q X Y : Closed) := Beta (observe P Q X) (observe P Q Y)

def separates (P : Closed) := ∀ U V : Closed, Beta (P ·ₗ U) (P ·ₗ V) → Beta U V

theorem advancePow (p : Accepts P) (U : Closed) (n : Nat) :
    Beta (it advance n U ·ₗ P) (it P n (U ·ₗ P)) := by
  induction n with
  | zero => exact .refl
  | succ n ih => exact (transport _ p).trans (.app .refl ih)

theorem even (U V : Closed) (n : Nat) :
    Beta (it turn (2*n) (box U V)) (box (it advance n U) (it advance n V)) := by
  induction n with
  | zero => exact .refl
  | succ n ih =>
    rw [Nat.mul_succ, itAdd]
    exact (itCongr .refl 2 ih).trans ((Beta.app .refl (turnBox _ _)).trans (turnBox _ _))

theorem odd (U V : Closed) (n : Nat) :
    Beta (it turn (2*n+1) (box U V)) (box (it advance (n+1) V) (it advance n U)) :=
  (Beta.app .refl (even U V n)).trans (turnBox _ _)

theorem cancelIter (p : separates P) (n : Nat) (u v : Closed)
    (e : Beta (it P n u) (it P n v)) : Beta u v := by
  induction n with
  | zero => exact e
  | succ _ ih => exact ih (p _ _ e)

theorem blind (p : Accepts P) (sep : separates P) (ne : ¬ Beta P Q) (n : Nat) :
    ∃ x y, Same P Q x y ∧ ¬ Same P Q (it turn (2*n+1) x) (it turn (2*n+1) y) := by
  refine ⟨box ident ident, box ident (const Q), ?_, ?_⟩
  · have eq : Beta (ident ·ₗ Q) (const Q ·ₗ Q) :=
      Beta.root.trans (constApply Q Q).symm
    exact (observePair _ _ _ _).trans ((boxCongr .refl eq).trans (observePair _ _ _ _).symm)
  · intro h
    have read (U : Closed) := (observeCongr P Q (odd ident U n)).trans (observePair _ _ _ _)
    have e := (project ((read ident).symm.trans (h.trans (read (const Q))))).1
    have d := (advancePow p ident (n+1)).symm.trans (e.trans (advancePow p (const Q) (n+1)))
    have eq := cancelIter sep (n+1) _ _ d
    exact ne ((show Beta (ident ·ₗ P) P from .root).symm.trans (eq.trans (constApply _ _)))

def synced (P Q U V : Closed) :=
  Beta (U ·ₗ P) (V ·ₗ P) ∧ Beta (U ·ₗ Q) (V ·ₗ Q)

-- Hypotheses about the chosen paired spectrum, supplied by ordinary mathematics.
structure Table (P Q A B : Closed) : Prop where
  p : Accepts P
  q : Accepts Q
  a : Fixed advance A
  b : Fixed advance B
  diffP : ¬ Beta (A ·ₗ P) (B ·ₗ P)
  diffQ : ¬ Beta (A ·ₗ Q) (B ·ₗ Q)
  classify : ∀ U, Periodic P (U ·ₗ P) → Periodic Q (U ·ₗ Q) →
    (Beta (opened U) (opened A) ∧ synced P Q U A) ∨ synced P Q U B

variable {A B : Closed}

theorem exceptional (w : Table P Q A B) (h : Fixed turn Z) :
    Beta Z (box A A) ∨ Beta (observe P Q Z) (box (B ·ₗ P) (B ·ₗ Q)) := by
  obtain ⟨u,k,e⟩ := (fixedIff _).mp h
  rcases w.classify u ⟨0,test k w.p⟩ ⟨0,test k w.q⟩ with ⟨m,_⟩|b
  · have r := oneReader k w.a m
    exact .inl (e.trans (boxCongr r r))
  · exact .inr ((observeCongr P Q e).trans
      ((observePair P Q u u).trans (boxCongr b.1 b.2)))

theorem crossed (w : Table P Q A B) : ¬ joint P Q (observe P Q (box A B)) := by
  rintro ⟨y,d⟩
  obtain ⟨l,r⟩ := project (d.symm.trans (observePair _ _ _ _))
  have a := (Spectrum.fixedCongr .refl l.symm).mp (test w.a w.p)
  have b := (Spectrum.fixedCongr .refl r.symm).mp (test w.b w.q)
  rcases w.classify y ⟨0,a⟩ ⟨0,b⟩ with ⟨_,m⟩|m
  · exact w.diffQ (m.2.symm.trans r)
  · exact w.diffP (l.symm.trans m.1)

theorem escapes (w : Table P Q A B) (n : Nat) :
    ∃ x, ¬ joint P Q (observe P Q (it turn n x)) := by
  obtain ⟨x,e⟩ := allDepths w.a w.b n
  exact ⟨x, fun ⟨y,h⟩ => crossed w ⟨y,(observeCongr P Q e).symm.trans h⟩⟩

-- Avoid the unique special state, whether it occurs in the enumeration or not.
theorem infiniteDefault (w : Table P Q A B) :
    ∃ z : Nat → Closed, (∀ i, Fixed turn (z i)) ∧
      (∀ i, Beta (observe P Q (z i)) (box (B ·ₗ P) (B ·ₗ Q))) ∧
      ∀ i j, Beta (z i) (z j) → i = j := by
  obtain ⟨u,h,s⟩ := stateMany
  have shift : ∃ k, ∀ n : Nat, ¬ Beta (u (k+n)) (box A A) := by
    by_cases q : ∃ m, Beta (u m) (box A A)
    · obtain ⟨m,e⟩ := q
      refine ⟨m+1, ?_⟩
      intro n a
      have d := s _ _ (a.trans e.symm)
      omega
    · exact ⟨0,fun n e => q ⟨_,e⟩⟩
  obtain ⟨k,d⟩ := shift
  refine ⟨fun n => u (k+n), fun _ => h _, fun i => (exceptional w (h _)).resolve_left (d i), ?_⟩
  intro i j e
  exact Nat.add_left_cancel (s _ _ e)

theorem oneSpecial (w : Table P Q A B) :
    Fixed turn Z ∧ Beta (observe P Q Z) (box (A ·ₗ P) (A ·ₗ Q)) ↔ Beta Z (box A A) := by
  constructor
  · rintro ⟨h,e⟩
    exact (exceptional w h).resolve_right (fun k => w.diffP (project (e.symm.trans k)).1)
  · intro e
    exact ⟨(fixedIff _).2 ⟨A,w.a,e⟩,(observeCongr P Q e).trans (observePair _ _ _ _)⟩

theorem fixedPower (p : Fixed P X) (n : Nat) : Beta (it P n X) X := by
  induction n with
  | zero => exact .refl
  | succ n ih => exact (Beta.app .refl ih).trans p

theorem acceptedPower (h : Beta (it advance (n+1) U) U) (p : Accepts P) :
    Periodic P (U ·ₗ P) :=
  ⟨n,(advancePow p U (n+1)).symm.trans (.app h .refl)⟩

theorem specialRead (w : Table P Q A B) (h : Periodic advance U) :
    synced P Q U A ∨ synced P Q U B := by
  obtain ⟨n,e⟩ := h
  exact (w.classify U (acceptedPower e w.p) (acceptedPower e w.q)).imp And.right id

-- Every input returned at an odd time must show one of the two synchronized pairs.
theorem oddReturn (w : Table P Q A B) (n : Nat) (r : Beta (it turn (2*n+1) Z) Z) :
    Beta (observe P Q Z) (box (A ·ₗ P) (A ·ₗ Q)) ∨
    Beta (observe P Q Z) (box (B ·ₗ P) (B ·ₗ Q)) := by
  have shape : ∃ u v, Beta Z (box u v) :=
    ⟨_,_,r.symm.trans (turnAt _)⟩
  obtain ⟨u,v,e⟩ := shape
  have eq := (itCongr (F:=turn) .refl (2*n+1) e).symm.trans (r.trans e)
  obtain ⟨a,b⟩ := project ((odd u v n).symm.trans eq)
  have cycle : Periodic advance u := by
    refine ⟨n+n,?_⟩
    rw [Nat.add_assoc,itAdd]
    exact (itCongr .refl (n+1) b).trans a
  have move (t : Closed) (f : Fixed advance t) (s : synced P Q u t) :
      Beta (observe P Q Z) (box (t ·ₗ P) (t ·ₗ Q)) := by
    have d := (Beta.app b.symm (Beta.refl (m := Q))).trans (advancePow w.q u n)
    exact (observeCongr P Q e).trans ((observePair P Q u v).trans
      (boxCongr s.1 (d.trans ((itCongr .refl _ s.2).trans (fixedPower (test f w.q) n)))))
  exact (specialRead w cycle).imp (move A w.a) (move B w.b)

#print axioms infiniteDefault
#print axioms oneSpecial
#print axioms oddReturn

#print axioms even
#print axioms blind
#print axioms exceptional
#print axioms crossed
#print axioms escapes

#print axioms accepted
#print axioms test
#print axioms oneReader
#print axioms fixedIff
#print axioms stateMany
#print axioms forced
#print axioms allDepths
end FrontierResearch.Readings27
```
