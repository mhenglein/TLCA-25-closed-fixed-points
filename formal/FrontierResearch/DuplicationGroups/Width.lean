import FrontierResearch.DuplicationGroups.Copies

/-! Multiplicity at a fixed class. Groups are labelled by the variables
    0,...,n, inclusive. Their indices may coincide. -/
namespace FrontierResearch.DuplicationGroups.Width
open T Factor BohmSeed Bohm Generator AllPoints Probes FiniteIterates Copies
local infixl:70 " ·ₗ " => T.app
variable {F X Y H W V : Closed} {i n : Nat} {j : Nat → Nat} {b : T Bool}

/-- The laws are restricted to the two axes. No closure, associativity
    or diagonal law on other pairs is imposed. -/
def Axes (F X : Closed) (b : T Bool) :=
  ∀ Y, Fixed F Y → Beta (sub (fill Y X) b) Y ∧ Beta (sub (fill X Y) b) Y

def token (F : Closed) (i : Nat) : Closed := seed (compile (pad F U)) i
def paint (Y : Closed) := const (pack Y)
def edit (F : Closed) (j : Nat → Nat) (a : Nat) (Y : Closed) (k : Nat) :=
  if k = a then paint Y else token F (j k)

/-- The bare variables are the selected sites. All unmarked syntax stays
    literal. If the observation distinguishes two points, no group is empty. -/
def Groups (F H : Closed) (j : Nat → Nat) (n : Nat) (V : Closed) :=
  ∃ t : T Nat, sub (fun k => token F (j k)) t = V ∧
    ∀ a, a ≤ n → ∀ Y, Fixed F Y → Beta (sub (edit F j a Y) t) (H ·ₗ Y)

theorem persists (p : Groups F H j n W) (r : Red W V) : Groups F H j n V := by
  obtain ⟨t,rfl,g⟩ := p
  have s : Inst (compile (pad F U)) (fun k => some (j k)) (fun k => token F (j k)) :=
    fun _ => .inr ⟨_,rfl,rfl⟩
  obtain ⟨q,u,w⟩ := follow s r
  refine ⟨q,u,?_⟩
  intro a l Z z
  refine (w (edit F j a Z) ?_).symm.trans (g a l Z z)
  intro k i hi
  cases Option.some.inj hi
  unfold edit
  split
  · have h : Fixed (pad F U) Z := (Beta.app (constApply F U) .refl).trans z
    exact fixedLayer (packFixed h) _
  · exact seedUnfold _ _

theorem nonempty (p : Groups F H j n W) (z : Fixed F Y) (d : ¬ Beta W (H ·ₗ Y)) :
    ∃ t : T Nat, sub (fun k => token F (j k)) t = W ∧
      ∀ a, a ≤ n → sub (edit F j a Y) t ≠ W := by
  obtain ⟨t,r,h⟩ := p
  refine ⟨_,r,?_⟩
  intro a l h'
  have u := h a l Y z
  rw [h'] at u
  exact d u

theorem original (F : Closed) (i : Nat) :
    Beta (paint (candidate F i)) (token F i) := seedBack _ _ 0

theorem index (p : Groups F H j n W) {a : Nat} (l : a ≤ n) :
    Beta W (H ·ₗ candidate F (j a)) := by
  obtain ⟨t,rfl,g⟩ := p
  refine (betaSub ?_ t).trans (g a l _ (fixedCandidate _ _))
  intro k
  unfold edit
  split
  · subst k; exact (original _ _).symm
  · exact .refl

/-- Abstract two sets of sites in the very same term, even if both
    contain copies of the same seed. -/
def abstractPair (F : Closed) (j : Nat → Nat) (k : Nat) : T Bool :=
  if k = 0 then const (openPack (var false)) else
  if k = 1 then const (openPack (var true)) else closedIn (token F (j k))

theorem pairValues (F : Closed) (j : Nat → Nat) (X Y : Closed) (k : Nat) :
    sub (fill X Y) (abstractPair F j k) =
      if k = 0 then paint X else if k = 1 then paint Y else token F (j k) := by
  unfold abstractPair
  split
  · simp only [const,openPack,sub,shift,fill]; rfl
  split
  · simp only [const,openPack,sub,shift,fill]; rfl
  rw [closedSub,closedSelf]

theorem extract (p : Groups F ident j 1 W) (x : Beta W X) : ∃ b, Axes F X b := by
  have anchor (k : Nat) (l : k ≤ 1) : Beta (paint X) (token F (j k)) :=
    (constCongr (packCongr (x.symm.trans
      ((index p l).trans (identFixed _))))).trans (original _ _)
  obtain ⟨t,r,g⟩ := p
  refine ⟨sub (abstractPair F j) t,?_⟩
  intro Y y
  constructor
  · rw [subSub]
    refine (betaSub ?_ t).trans ((g 0 (by decide) Y y).trans (identFixed _))
    intro k
    rw [pairValues,edit]
    split
    · exact .refl
    split
    · subst k; exact anchor _ (by decide)
    · exact .refl
  · rw [subSub]
    refine (betaSub ?_ t).trans ((g 1 (by decide) Y y).trans (identFixed _))
    intro k
    rw [pairValues,edit]
    split
    · subst k; exact anchor _ (by decide)
    split <;> exact .refl

def tree (b : T Bool) : Nat → T Nat
  | 0 => var 0
  | n+1 => sub (fill (tree b n) (var (n+1))) b

theorem rest (x : Fixed F X) (h : Axes F X b) {s : Nat → Closed}
    (r : ∀ k, k ≤ n → Beta (s k) X) : Beta (sub s (tree b n)) X := by
  induction n with
  | zero => exact r _ (Nat.le_refl _)
  | succ n ih =>
    rw [tree,subFill]
    exact (betaFill (ih (fun k l => r k (Nat.le_succ_of_le l)))
      (r _ (Nat.le_refl _)) b).trans (h _ x).1

theorem select (x : Fixed F X) (h : Axes F X b) {s : Nat → Closed}
    {a : Nat} (l : a ≤ n) (y : Fixed F Y) (d : Beta (s a) Y)
    (r : ∀ k, k ≤ n → k ≠ a → Beta (s k) X) : Beta (sub s (tree b n)) Y := by
  induction n with
  | zero => cases Nat.eq_zero_of_le_zero l; exact d
  | succ n ih =>
    rw [tree,subFill]
    by_cases q : a = n+1
    · subst a
      have u : Beta (sub s (tree b n)) X :=
        rest x h (fun k k' => r k (by omega) (by omega))
      exact (betaFill u d b).trans (h _ y).2
    · have u := ih (by omega) (fun k k' => r k (by omega))
      exact (betaFill u (r (n+1) (Nat.le_refl _) (Ne.symm q)) b).trans (h _ y).1

def source (F H : Closed) (j : Nat → Nat) (t : T Nat) :=
  H ·ₗ sub (fun k => candidate F (j k)) t

theorem unroll (F : Closed) (i : Nat) (y : Fixed F Y) :
    Beta (Tail.readSeed (pad F U) i (paint Y)) Y := by
  have z : Fixed (pad F U) Y := (Beta.app (constApply F U) .refl).trans y
  exact (Tail.truncClosed _ _ 0 Y).trans z

theorem start (x : Fixed F X) (h : Axes F X b)
    (r : ∀ k, k ≤ n → Beta (candidate F (j k)) X) (H : Closed) :
    Groups F H j n (source F H j (tree b n)) := by
  refine ⟨closedIn H ·ₗ sub (fun k => Tail.readSeed (pad F U) (j k) (var k)) (tree b n),?_,?_⟩
  · simp only [sub,closedSub,closedSelf,subSub,source,Tail.readSeed]
    rfl
  intro a l Y y
  rw [sub,closedSub,closedSelf,subSub]
  apply Beta.app .refl
  apply select x h l y
  · rw [Tail.readSeedSub,sub,edit,if_pos rfl]
    exact unroll F _ y
  intro k k' u
  rw [Tail.readSeedSub,sub,edit,if_neg u]
  simp only [Tail.readSeed,closedSelf]
  exact r k k'

/-- Any finite list of indices from one class, with arbitrary repetitions.
    The common endpoint is chosen before the target or any continuation. -/
theorem many (x : Fixed F X) (h : Axes F X b)
    (r : ∀ k, k ≤ n → Beta (candidate F (j k)) X) (w : Beta W (H ·ₗ X)) :
    ∃ D, Red W D ∧ ∀ V, Red D V → Groups F H j n V := by
  have p : Beta (source F H j (tree b n)) W :=
    (Beta.app .refl (rest x h r)).trans w.symm
  obtain ⟨D,q,u⟩ := churchRosser.mp p
  exact ⟨_,u,fun _ k => persists (start x h r H) (q.trans k)⟩

/-- One group is always attained at the marker's own class. -/
theorem single (F H : Closed) (i : Nat) :
    Groups F H (fun _ => i) 0 (H ·ₗ candidate F i) := by
  refine ⟨closedIn H ·ₗ Tail.readSeed (pad F U) i (var 0),?_,?_⟩
  · simp only [sub,closedSub,closedSelf,Tail.readSeed]
    rfl
  intro a d Y y
  cases Nat.eq_zero_of_le_zero d
  rw [sub,closedSub,closedSelf,Tail.readSeedSub,sub,edit,if_pos rfl]
  exact .app .refl (unroll F i y)

/-- A single occurrence in argument position is copied by one contraction. -/
theorem fromOne (F H : Closed) (i : Nat) (t : T Nat) :
    Red (lam (sub (fun _ => var (none : Option Empty))
        (closedIn H ·ₗ sub (fun k => Tail.readSeed (pad F U) i (var k)) t)) ·ₗ token F i)
      (source F H (fun _ => i) t) := by
  apply Red.trans fire
  simp only [sub,closedSub,closedSelf,subSub,plug,source,Tail.readSeed]
  exact .refl

theorem collisionAxes (d : i ≠ n) (p : Beta (candidate F i) (candidate F n)) :
    ∃ b, Axes F (candidate F i) b := by
  obtain ⟨k,q⟩ := axes (F := pad F U) p d
  obtain ⟨v,r⟩ := q k (Nat.le_refl _)
  refine ⟨v,?_⟩
  intro Y y
  have z : Fixed (pad F U) Y := (Beta.app (constApply F U) .refl).trans y
  exact ⟨(betaFill .refl p v).trans (((r Y).1).trans (Tail.fixedIter z _)),
    ((r Y).2).trans (Tail.fixedIter z _)⟩

theorem twoIff (x : Fixed F X) :
    (∃ W, Beta W X ∧ Groups F ident (fun _ => i) 1 W) ↔
      Beta (candidate F i) X ∧ ∃ b, Axes F X b := by
  constructor
  · rintro ⟨W,w,h⟩
    exact ⟨((index h (a := 0) (by decide)).trans (identFixed _)).symm.trans w,extract h w⟩
  · rintro ⟨q,b,h⟩
    obtain ⟨D,r,k⟩ := many (j := fun _ => i) (n := 1) x h (fun _ _ => q) (identFixed X).symm
    exact ⟨_,r.sound.symm,k D .refl⟩

/-- Identity admits every closed class but never two such groups at
    the same point, even for one tag. -/
theorem identity (X : Closed) (j : Nat → Nat) (p : Groups ident ident j 1 W)
    (w : Beta W X) : False := by
  obtain ⟨b,h⟩ := extract p w
  exact noClosedAxes b X X (fun Z => (h Z (identFixed _)).1) (fun Z => (h Z (identFixed _)).2)

end FrontierResearch.DuplicationGroups.Width
