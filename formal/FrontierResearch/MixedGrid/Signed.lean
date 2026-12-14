import FrontierResearch.MixedGrid.Cross

/-! Two additional cells per unordered pair with one reversed input. -/
namespace FrontierResearch.MixedGrid.Signed
open T Slots Projection SwapLabels
open Sample Graph Cells Cross Grid Support
local infixl:70 " ·ₗ " => T.app

variable {C H : Closed} {p : Nat → Raw} {i j k l : Nat} {s t : Bool}

def tests (C H : Closed) := probes C H ++
  [cross C H false,cross C H true,invert (cross C H false),invert (cross C H true)]

def Recorded (p : Nat → Raw) (C H : Closed) :=
  ∀ f ∈ tests C H, ∀ g ∈ tests C H, Reflects p f g

theorem testsOk (C H : Closed) : ∀ f ∈ tests C H, respects f := by
  intro f m
  rcases List.mem_append.mp m with g | e
  · exact probesOk C H _ g
  simp only [List.mem_cons,List.not_mem_nil,or_false] at e
  rcases e with rfl | rfl | rfl | rfl
  · exact respectsCross _ _ _
  · exact respectsCross _ _ _
  · exact mirror (respectsCross _ _ _)
  · exact mirror (respectsCross _ _ _)

theorem base {f : Obs} (e : f ∈ probes C H) : f ∈ tests C H :=
  List.mem_append.mpr (.inl e)

theorem one (s : Bool) : cross C H s ∈ tests C H := by cases s <;> simp [tests]
theorem two (s : Bool) : invert (cross C H s) ∈ tests C H := by cases s <;> simp [tests]

def extra (C H : Closed) (p : Nat → Raw) (s : Bool) (i j : Nat) :=
  cross C H s (p i) (p j)

def Apart (x y : Closed) := ¬ Beta x y ∧ ¬ Beta x (L ·ₗ y)

theorem fromOriginal (h : OnGraph C H) (a : ¬ Repeats C H) (q : Recorded p C H)
    (lt : i < j) (s : Bool) (k : Nat) :
    Apart (extra C H p s i j) (dataAt C (p k)) := by
  constructor
  · intro e
    have t := q _ (one s) (original C) (base (by simp [probes])) i j k k e
    have b := needed h a lt t
    omega
  · intro e
    have t := q _ (one s) (invert (original C)) (base (by simp [probes])) i j k k e
    have b := needed h a lt t
    omega

theorem fromSquare (h : OnGraph C H) (a : ¬ Repeats C H) (q : Recorded p C H)
    (i j : Nat) (s : Bool) (k l : Nat) : Apart (Grid C H p i j) (extra C H p s k l) := by
  have d := q (result C H) (base (by simp [probes]))
  exact ⟨fun e => (unlike h a s).1 (fun x => d _ (one s) i j k l e (fun _ => x)),
    fun e => (unlike h a s).2 (fun x => d _ (two s) i j k l e (fun _ => x))⟩

theorem same (r : Realizes 1 C) (h : OnGraph C H) (a : ¬ Repeats C H) (q : Recorded p C H)
    (u : i < j) (v : k < l) (e : Beta (extra C H p s i j) (extra C H p t k l)) :
    i = k ∧ j = l ∧ s = t := by
  have f := q _ (one s) _ (one t) i j k l e
  have b := needed h a u f
  exact ⟨by omega,by omega,directOrder r h (fun x => f (fun _ => x))⟩

theorem opposite (r : Realizes 1 C) (h : Corrects C H) (a : ¬ Repeats C H)
    (q : Recorded p C H) (u : i < j) (v : k < l) (s t : Bool) :
    ¬ Beta (extra C H p s i j) (L ·ₗ extra C H p t k l) := by
  intro e
  have f := q _ (one s) _ (two t) i j k l e
  have b := needed (onPairs h) a u f
  have ik : i = k := by omega
  have jl : j = l := by omega
  subst k l
  exact noReverse r h u s t f

theorem off (r : Realizes 1 C) (b : Free C p) (lt : i < j)
    (e : InRange C (enc (name C (p i)) (name C (p j).swap)) ∨
      InRange C (enc (name C (p j).swap) (name C (p i)))) : False := by
  have t : InRange C (enc (name C (p i)) (name C (p j).swap)) := by
    rcases e with e|e
    · exact e
    · exact (involution e).1.transport (swap _ _).symm
  obtain ⟨a,d,v⟩ := rangeIff.mp t
  obtain ⟨x,y⟩ := recover v
  exact (Nat.ne_of_lt lt) (b.1 i j ((encCongr x (SwapLabels.reverse r x)).trans
    (encCongr (SwapLabels.reverse r y) y).symm))

structure Large (C H : Closed) (p : Nat → Raw) : Prop where
  standard : Certificate C H p
  full : Square C H p
  fresh : Separated C H p
  additional : ∀ i j, i < j → ∀ s k, Apart (extra C H p s i j) (dataAt C (p k))
  newCells : ∀ i j s k l, Apart (Grid C H p i j) (extra C H p s k l)
  distinct : ∀ i j k l, i < j → k < l → ∀ s t,
    Beta (extra C H p s i j) (extra C H p t k l) → i = k ∧ j = l ∧ s = t
  disjoint : ∀ i j k l, i < j → k < l → ∀ s t,
    ¬ Beta (extra C H p s i j) (L ·ₗ extra C H p t k l)

/-- With k indices there are k² ordinary and 2·binom(k,2) additional
    disjoint proper cycles, all distinct from the k source cycles. -/
theorem dichotomy (r : Realizes 1 C) (h : Corrects C H) :
    (∃ J, Single C J) ∨ ∃ z, Large C H (atIndex z) := by
  by_cases a : Repeats C H
  · exact .inl (achieves h a)
  obtain ⟨z,q⟩ := Sample.choose _ (testsOk C H)
  have b := readback r h (p := atIndex z) (fun f u g v => q _ (base u) _ (base v))
  rcases b.count with w|w|w
  · exact .inl ⟨_,scalarLeft h w⟩
  · exact .inl ⟨_,scalarRight h w⟩
  exact .inr ⟨z,b,w,b.space a,fun _ _ lt => fromOriginal (onPairs h) a q lt,
    fromSquare (onPairs h) a q,fun _ _ _ _ u v _ _ => same r (onPairs h) a q u v,
    fun _ _ _ _ u v => opposite r h a q u v⟩

end FrontierResearch.MixedGrid.Signed
