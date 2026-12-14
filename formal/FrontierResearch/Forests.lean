import FrontierResearch.Spectrum
import FrontierResearch.DuplicationGroups.Width

/-! Counting with a reversed singleton. Only the fixed classes of two
    rows are specified. Operations on other inputs remain unrestricted. -/
namespace FrontierResearch.Forests
open T Factor BohmSeed Bohm Spectrum Projection
open Injective (box boxCongr project fst snd subBox fstBox sndBox)
open DuplicationGroups.Width (Axes collisionAxes)
open FiniteIterates (candidate fixedCandidate)
local infixl:70 " ·ₗ " => T.app
variable {Q A B F G R H U V a b : Closed} {t : T Bool} {m k : Nat}

def Reverse (Q A B : Closed) : Prop :=
  Two (Q ·ₗ A) A B ∧ ∀ x, Fixed (Q ·ₗ B) x ↔ Beta x A

def AllCounts := ∀ n : Nat, ∃ F, Exactly (Fixed F) (n+1)

/-- The state transition depends on the old state and the chosen head. -/
def runAt (t : T Bool) (a x : Closed) : Closed := sub (fill a x) t

def tailAt (t : T Bool) (H a : Closed) : Closed :=
  lam (ren some H ·ₗ sub (fill (ren some a) (var none)) t)

def extend (R : Closed) (t : T Bool) (H : Closed) : Closed := lam (lam
  (box (ren some (ren some R) ·ₗ var (some none) ·ₗ fst (var none))
    (ren some (ren some H) ·ₗ sub (fill (var (some none)) (fst (var none))) t ·ₗ snd (var none))))

theorem tailApply (t : T Bool) (H a x : Closed) :
    Beta (tailAt t H a ·ₗ x) (H ·ₗ runAt t a x) := by
  apply Beta.trans Beta.root
  rw [sub,cancel,subFill,cancel]
  exact .refl

theorem solutions (R : Closed) (t : T Bool) (H a Z : Closed) :
    Fixed (extend R t H ·ₗ a) Z ↔ ∃ x y : Closed,
      Beta Z (box x y) ∧ Fixed (R ·ₗ a) x ∧ Fixed (H ·ₗ runAt t a x) y := by
  have f : Beta (extend R t H ·ₗ a ·ₗ Z)
      (box (R ·ₗ a ·ₗ fst Z) (H ·ₗ runAt t a (fst Z) ·ₗ snd Z)) := by
    apply Beta.trans (Beta.app Beta.root .refl)
    simp only [sub,subBox,subFill,up,plug,shift,cancel,fst,snd]
    apply Beta.trans Beta.root
    simp only [subBox,sub,subFill,plug,cancel]
    exact .refl
  have e : Beta (extend R t H ·ₗ a ·ₗ Z) (Spectrum.step R (tailAt t H a) ·ₗ a ·ₗ Z) :=
    f.trans ((stepApply _ _ _ _).trans (boxCongr .refl (.app (tailApply _ _ _ _) .refl))).symm
  refine Iff.trans (b := Fixed (Spectrum.step R (tailAt t H a) ·ₗ a) Z)
    ⟨fun p => e.symm.trans p,fun p => e.trans p⟩ ?_
  rw [stepIff]
  exact exists_congr fun x => exists_congr fun y =>
    and_congr_right fun _ => and_congr_right fun _ => fixedCongr (tailApply _ _ _ _) .refl

/-- Disjoint union by the first projection, including all β-equivalent pairs. -/
theorem sum {P : Closed → Prop} (ne : ¬ Beta A B)
    (h : ∀ Z, P Z ↔ ∃ y, (Beta Z (box A y) ∧ Fixed F y) ∨
                             (Beta Z (box B y) ∧ Fixed G y))
    (f : Exactly (Fixed F) m) (g : Exactly (Fixed G) k) : Exactly P (m+k) := by
  obtain ⟨u,d,p⟩ := f
  obtain ⟨v,e,q⟩ := g
  let w : Fin (m+k) → Closed := Fin.addCases (motive := fun _ => Closed)
    (fun i => box A (u i)) (fun j => box B (v j))
  have l (i : Fin m) : w (Fin.castAdd k i) = box A (u i) := Fin.addCases_left _
  have r (j : Fin k) : w (Fin.natAdd m j) = box B (v j) := Fin.addCases_right _
  refine ⟨w,?_,?_⟩
  · intro i j z
    cases i using Fin.addCases <;> cases j using Fin.addCases <;> simp only [l,r] at z
    · exact congrArg _ (d _ _ (project z).2)
    · exact False.elim (ne (project z).1)
    · exact False.elim (ne (project z).1.symm)
    · exact congrArg _ (e _ _ (project z).2)
  · intro Z
    rw [h]
    constructor
    · rintro ⟨y,⟨a,b⟩|⟨a,b⟩⟩
      · obtain ⟨i,s⟩ := (p y).mp b
        exact ⟨Fin.castAdd k i,by rw [l]; exact a.trans (boxCongr .refl s)⟩
      · obtain ⟨j,s⟩ := (q y).mp b
        exact ⟨Fin.natAdd m j,by rw [r]; exact a.trans (boxCongr .refl s)⟩
    · rintro ⟨i,z⟩
      cases i using Fin.addCases with
      | left i => rw [l] at z; exact ⟨_,.inl ⟨z,(p _).mpr ⟨i,.refl⟩⟩⟩
      | right j => rw [r] at z; exact ⟨_,.inr ⟨z,(q _).mpr ⟨j,.refl⟩⟩⟩

theorem nextState {x c y : Closed} (e : Beta x c) (b : Beta (runAt t a c) U) :
    Fixed (H ·ₗ runAt t a x) y ↔ Fixed (H ·ₗ U) y :=
  fixedCongr (.app .refl ((betaFill .refl e t).trans b)) .refl

theorem twoChoices (p : Two (R ·ₗ a) A B)
    (u : Beta (runAt t a A) U) (v : Beta (runAt t a B) V)
    (f : Exactly (Fixed (H ·ₗ U)) m) (g : Exactly (Fixed (H ·ₗ V)) k) :
    Exactly (Fixed (extend R t H ·ₗ a)) (m+k) := by
  apply sum p.1 _ f g
  intro Z
  rw [solutions]
  constructor
  · rintro ⟨x,y,s,c,d⟩
    rcases (p.2 x).mp c with e|e
    · exact ⟨_,.inl ⟨s.trans (boxCongr e .refl),(nextState e u).mp d⟩⟩
    · exact ⟨_,.inr ⟨s.trans (boxCongr e .refl),(nextState e v).mp d⟩⟩
  · rintro ⟨y,⟨s,d⟩|⟨s,d⟩⟩
    · exact ⟨A,y,s,(p.2 _).mpr (.inl .refl),(nextState .refl u).mpr d⟩
    · exact ⟨B,y,s,(p.2 _).mpr (.inr .refl),(nextState .refl v).mpr d⟩

theorem oneChoice (p : ∀ x, Fixed (R ·ₗ a) x ↔ Beta x A)
    (u : Beta (runAt t a A) U) (f : Exactly (Fixed (H ·ₗ U)) m) :
    Exactly (Fixed (extend R t H ·ₗ a)) m := by
  obtain ⟨w,d,h⟩ := f
  refine ⟨fun i => box A (w i),fun i j e => d i j (project e).2,?_⟩
  intro Z
  rw [solutions]
  constructor
  · rintro ⟨x,y,s,c,b⟩
    have e := (p x).mp c
    obtain ⟨i,a⟩ := (h _).mp ((nextState e u).mp b)
    exact ⟨i,s.trans (boxCongr e a)⟩
  · rintro ⟨i,z⟩
    exact ⟨A,_,z,(p _).mpr .refl,(nextState .refl u).mpr ((h _).mpr ⟨i,.refl⟩)⟩

def Counts (H A B : Closed) (m k : Nat) :=
  Exactly (Fixed (H ·ₗ A)) m ∧ Exactly (Fixed (H ·ₗ B)) k

theorem initial (Q A B : Closed) : Counts (chain Q 0) A B 1 1 := by
  have e (a : Closed) : Exactly (Fixed (chain Q 0 ·ₗ a)) 1 := by
    refine ⟨fun _ => ident,fun i j _ => Fin.ext (by omega),?_⟩
    intro X
    rw [empty]
    exact ⟨fun h => ⟨0,h⟩,fun ⟨_,h⟩ => h⟩
  exact ⟨e A,e B⟩

/-- A path uses the chosen head as the next parameter. -/
theorem pathStep (r : Reverse Q A B) (h : Counts H A B m k) :
    Counts (extend Q (var true) H) A B (m+k) m :=
  ⟨twoChoices r.1 .refl .refl h.1 h.2, oneChoice r.2 .refl h.1⟩

/-- A unit at A gives a running flag. The case (B,B) is unreachable. -/
theorem flag (r : Reverse Q A B) (u : Axes (Q ·ₗ A) A t) (n : Nat) :
    ∃ H, Counts H A B (n+1) 1 := by
  induction n with
  | zero => exact ⟨_,initial Q A B⟩
  | succ n ih =>
    obtain ⟨H,h⟩ := ih
    have x := u A ((r.1.2 _).mpr (.inl .refl))
    have y := u B ((r.1.2 _).mpr (.inr .refl))
    exact ⟨extend Q t H,twoChoices r.1 x.1 y.2 h.1 h.2,oneChoice r.2 y.1 h.2⟩

/-- Keep the parameter and let only the first count double. -/
theorem low (r : Reverse Q A B) (h : Counts H A B m k) :
    Counts (extend Q (var false) H) A B (m+m) k :=
  ⟨twoChoices r.1 .refl .refl h.1 h.1,oneChoice r.2 .refl h.2⟩

/-- Both choices are free. The transition needs the diagonal as well. -/
theorem high (r : Reverse Q A B) (u : Axes (Q ·ₗ A) B t) (d : Beta (runAt t A A) A)
    (h : Counts H A B m k) :
    Counts (extend (const (Q ·ₗ A)) t H) A B (m+m) (m+k) := by
  have p (a : Closed) : Two (const (Q ·ₗ A) ·ₗ a) A B :=
    ⟨r.1.1,fun x => (fixedCongr (constApply _ _) .refl).trans (r.1.2 x)⟩
  have x := u A ((r.1.2 _).mpr (.inl .refl))
  have y := u B ((r.1.2 _).mpr (.inr .refl))
  exact ⟨twoChoices (p A) d x.1 h.1 h.1,twoChoices (p B) x.2 y.1 h.1 h.2⟩

theorem binary (r : Reverse Q A B) (u : Axes (Q ·ₗ A) B t) (d : Beta (runAt t A A) A)
    (n k : Nat) (pos : 0 < k) (l : k ≤ 2^n) : ∃ H, Counts H A B (2^n) k := by
  induction n generalizing k with
  | zero =>
    rw [Nat.pow_zero] at l ⊢
    have : k = 1 := by omega
    subst k
    exact ⟨_,initial Q A B⟩
  | succ n ih =>
    rw [Nat.pow_succ,Nat.mul_two] at l ⊢
    by_cases b : k ≤ 2^n
    · obtain ⟨H,h⟩ := ih _ pos b
      exact ⟨_,low r h⟩
    · obtain ⟨H,h⟩ := ih (k-2^n) (by omega) (by omega)
      have w := high r u d h
      rw [Nat.add_sub_of_le (by omega : 2^n ≤ k)] at w
      exact ⟨_,w⟩

theorem fromA (r : Reverse Q A B) (u : Axes (Q ·ₗ A) A t) : AllCounts := by
  intro n
  obtain ⟨H,h⟩ := flag r u n
  exact ⟨_,h.1⟩

/-- If the diagonal is B, fixing the second argument at A exchanges A and B. -/
theorem fromB (r : Reverse Q A B) (u : Axes (Q ·ₗ A) B t)
    (d : Fixed (Q ·ₗ A) (runAt t A A)) : AllCounts := by
  rcases (r.1.2 _).mp d with v|v
  · intro n
    obtain ⟨H,h⟩ := binary r u v n (n+1) (by omega) Nat.lt_two_pow_self
    exact ⟨_,h.2⟩
  · let L := lam (sub (fill (var none) (ren some A)) t)
    have act (x : Closed) : Beta (L ·ₗ x) (runAt t x A) := by
      apply Beta.trans Beta.root
      rw [subFill,cancel]
      exact .refl
    have w := otherWay r.1 r.2 ((act A).trans v)
      ((act B).trans (u A ((r.1.2 _).mpr (.inl .refl))).2)
    exact fun n => ⟨_,every w n⟩

/-- A single context preserving the letters can repair the diagonal. -/
theorem observed (r : Reverse Q A B) (u : Axes (Q ·ₗ A) B t)
    (p : Beta (H ·ₗ A) A) (q : Beta (H ·ₗ B) B)
    (d : Fixed (Q ·ₗ A) (H ·ₗ runAt t A A)) : AllCounts := by
  apply fromB (t := closedIn H ·ₗ t) r
  · intro y f
    have g : Beta (H ·ₗ y) y := by
      rcases (r.1.2 _).mp f with e|e
      · exact (Beta.app .refl e).trans (p.trans e.symm)
      · exact (Beta.app .refl e).trans (q.trans e.symm)
    rw [sub,sub,closedSub,closedSub,closedSelf]
    exact ⟨(Beta.app .refl (u _ f).1).trans g,(Beta.app .refl (u _ f).2).trans g⟩
  · rw [runAt,sub,closedSub,closedSelf]
    exact d

theorem move {X Y : Closed} (h : Axes F X t) (e : Beta X Y) : Axes F Y t := by
  intro x a
  exact ⟨(betaFill .refl e.symm t).trans (h _ a).1,(betaFill e.symm .refl t).trans (h _ a).2⟩

/-- Direct three-tag test. No hypothesis about a preferred collision. -/
theorem aUnit (p : Two F A B) : ∃ v, Axes F A v ∨ Axes F B v := by
  have one (i j : Nat) (e : i ≠ j) (h : Beta (candidate F i) (candidate F j)) :
      ∃ v, Axes F A v ∨ Axes F B v := by
    obtain ⟨v,b⟩ := collisionAxes e h
    exact ⟨v,((p.2 _).mp (fixedCandidate F i)).imp (move b) (move b)⟩
  rcases (p.2 _).mp (fixedCandidate F 0) with x|x <;>
    rcases (p.2 _).mp (fixedCandidate F 1) with y|y
  · exact one 0 1 (by decide) (x.trans y.symm)
  · rcases (p.2 _).mp (fixedCandidate F 2) with z|z
    · exact one 0 2 (by decide) (x.trans z.symm)
    · exact one 1 2 (by decide) (y.trans z.symm)
  · rcases (p.2 _).mp (fixedCandidate F 2) with z|z
    · exact one 1 2 (by decide) (y.trans z.symm)
    · exact one 0 2 (by decide) (x.trans z.symm)
  · exact one 0 1 (by decide) (x.trans y.symm)

/-- Failure of the full positive spectrum forces all units to be at B,
    and every resulting off-axis value resists every map fixing both letters. -/
theorem required (r : Reverse Q A B) (h : ¬ AllCounts) :
    (∃ v, Axes (Q ·ₗ A) B v) ∧
    (∀ v, ¬ Axes (Q ·ₗ A) A v) ∧
    ∀ v, Axes (Q ·ₗ A) B v → ∀ H, Beta (H ·ₗ A) A → Beta (H ·ₗ B) B →
      ¬ Fixed (Q ·ₗ A) (H ·ₗ runAt v A A) := by
  refine ⟨?_,fun _ u => h (fromA r u),fun _ u _ p q d => h (observed r u p q d)⟩
  obtain ⟨v,b⟩ := aUnit r.1
  exact ⟨v,b.resolve_left (fun u => h (fromA r u))⟩

/-- A normal term with the intended restricted fixed table. The first
    row actually fixes every closed term. -/
def trial : Closed := lam (var none ·ₗ const (const I) ·ₗ I)

theorem trialFree : Beta (trial ·ₗ const ident) ident :=
  Beta.root.trans ((Beta.app (constApply _ _) .refl).trans Beta.root)

theorem trialForced (x : Closed) : Fixed (trial ·ₗ K) x ↔ Beta x (const ident) := by
  have e : Beta (trial ·ₗ K) (const (const ident)) :=
    Beta.root.trans ((Beta.app Beta.root .refl).trans (constApply _ _))
  have a := (Beta.app e (Beta.refl (m := x))).trans (constApply _ _)
  exact ⟨fun h => h.symm.trans a,fun h => a.trans h.symm⟩

/-- Any transition on this first row admits infinitely many solutions.
    The second row still has exactly one with a constant continuation. -/
theorem control (t : T Bool) (H : Closed) :
    normal trial = true ∧ ¬ Beta (const ident) K ∧
    Exactly (Fixed (extend trial t (chain trial 0) ·ₗ K)) 1 ∧
    Infinite (extend trial t H ·ₗ const ident) := by
  refine ⟨rfl,parameters,oneChoice trialForced .refl
      (initial trial (runAt t K (const ident)) K).1,?_⟩
  let tail (i : Nat) := H ·ₗ runAt t (const ident) (witness i)
  refine ⟨fun i => box (witness i) (point (tail i)),?_,fun i j e => witnessDistinct i j (project e).1⟩
  intro i
  exact (solutions _ _ _ _ _).mpr
    ⟨_,_,.refl,(Beta.app trialFree .refl).trans Beta.root,pointFixed _⟩

end FrontierResearch.Forests
