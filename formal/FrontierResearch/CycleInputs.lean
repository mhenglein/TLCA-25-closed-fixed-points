import FrontierResearch.EquationStreams
import FrontierResearch.SuffixReturn.First

/-! Choose the same closed mixed inputs before seeing any of the maps.
    All final separations are for ordinary β-conversion. -/
namespace FrontierResearch.CycleInputs
open T Factor Slots SwapLabels Projection RawChange.Ground Equations EquationStreams
open Injective (box fst snd fstBox sndBox)
local infixl:70 " ·ₗ " => T.app
variable {n i j : Nat} {C H K Z X Y t : Closed}

/-- The L-fixed data are the points indexed by Fin (n+1). -/
def Guard (n : Nat) (C Z : Closed) :=
  ∀ a b : Fin (n+1), a ≠ b → Shields Z (pointAt C a) (pointAt C b)

theorem guard (r : Realizes n C) : ∃ Z, Guard n C Z := by
  let ks := List.ofFn (fun k : Fin (n+1) => k)
  have all (k : Fin (n+1)) : k ∈ ks := List.mem_ofFn.mpr ⟨k,rfl⟩
  let ps := ks.flatMap fun a =>
    (ks.filter (fun b => decide (a ≠ b))).map (fun b => (pointAt C a,pointAt C b))
  have diff : ∀ p ∈ ps, ¬ Beta p.1 p.2 := by
    intro p h
    obtain ⟨a,_,q⟩ := List.mem_flatMap.mp h
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp q
    exact fun e => of_decide_eq_true (List.mem_filter.mp hb).2 (pointAtDistinct r a b e)
  obtain ⟨z,s⟩ := shield ps diff
  refine ⟨z,fun a b d => s (pointAt C a,pointAt C b) ?_⟩
  exact List.mem_flatMap.mpr ⟨a,all a,List.mem_map.mpr
    ⟨b,List.mem_filter.mpr ⟨all b,decide_eq_true d⟩,rfl⟩⟩

def testInput (C Z : Closed) (i : Nat) :=
  let u := label C (fst (coord i Z)) (snd (coord i Z))
  enc u u

def datum (C Z : Closed) (i : Nat) :=
  out C (fst (coord i Z)) (snd (coord i Z))

theorem inputFixed (C Z : Closed) (i : Nat) : Fixed L (testInput C Z i) :=
  fixedControl _

def raw (a : Fin (n+1)) := box (witness 0 : Closed) (witness a.val)

/-- One setting of coordinate i suffices, regardless of other settings. -/
def Reaches (C Z : Closed) (i : Nat) (X : Closed) (a : Fin (n+1)) :=
  ∃ b : Fin (n+1), ∀ t, Extend Z t (coord i Z) (raw b) → Extend Z t X (pointAt C a)

theorem settings (r : Realizes n C) (Z : Closed) (i : Nat) (a : Fin (n+1)) :
    Reaches C Z i (testInput C Z i) a ∧ Reaches C Z i (datum C Z i) a := by
  have step (t : Closed) (h : Extend Z t (coord i Z) (raw a)) :
      Extend Z t (testInput C Z i) (pointAt C a) ∧
      Extend Z t (datum C Z i) (pointAt C a) := by
    have l : Extend Z t (fst (coord i Z)) (witness 0) :=
      .chain (.apply h (.base .refl)) (.base (fstBox _ _))
    have d : Extend Z t (snd (coord i Z)) (witness a.val) :=
      .chain (.apply h (.base .refl)) (.base (sndBox _ _))
    have u := labels (C := C) (generated _) l d
    have v := labels (C := C) (generated _) d l
    have s := (r _ _ _ _).mpr (pairRelReverse (pairRelSwapSelf a))
    exact ⟨slots (generated _) u u, slots (generated _) u (.chain v (.base s))⟩
  exact ⟨⟨a,fun t h => (step t h).1⟩,⟨a,fun t h => (step t h).2⟩⟩

/-- The two possible outputs are distinct L-fixed data.
    They need not be the same two for different maps. -/
def Varies (n : Nat) (C H : Closed) :=
  ∃ a b u v : Fin (n+1), a ≠ b ∧
    Beta (H ·ₗ pointAt C u) (pointAt C a) ∧ Beta (H ·ₗ pointAt C v) (pointAt C b)

def Spans (n : Nat) (C Z : Closed) (i : Nat) (X : Closed) :=
  ∃ a b : Fin (n+1), a ≠ b ∧ Reaches C Z i X a ∧ Reaches C Z i X b

theorem send {a b : Fin (n+1)} (h : Reaches C Z i X a)
    (e : Beta (H ·ₗ pointAt C a) (pointAt C b)) : Reaches C Z i (H ·ₗ X) b := by
  obtain ⟨k,d⟩ := h
  exact ⟨k,fun t p => .chain (.apply (.base .refl) (d t p)) (.base e)⟩

theorem mapInput (r : Realizes n C) (v : Varies n C H) (Z : Closed) (i : Nat) :
    Spans n C Z i (H ·ₗ testInput C Z i) := by
  obtain ⟨a,b,u,d,h,e,f⟩ := v
  exact ⟨a,b,h,send (settings r Z i u).1 e,send (settings r Z i d).1 f⟩

theorem reversed (h : Spans n C Z i X) : Spans n C Z i (L ·ₗ X) := by
  obtain ⟨a,b,d,p,q⟩ := h
  exact ⟨a,b,d,send p (fixedControl _),send q (fixedControl _)⟩

theorem except (h : Spans n C Z i X) (k : Fin (n+1)) :
    ∃ a : Fin (n+1), a ≠ k ∧ Reaches C Z i X a := by
  obtain ⟨a,b,d,p,q⟩ := h
  by_cases e : a = k
  · exact ⟨b,fun g => d (e.trans g.symm),q⟩
  · exact ⟨a,e,p⟩

theorem avoids (g : Guard n C Z) (h : Spans n C Z i X) (k : Fin (n+1)) :
    ¬ Beta X (pointAt C k) := by
  intro e
  obtain ⟨a,d,b,u⟩ := except h k
  have p := u _ (prefixEq Z Z (fun _ => raw b) (Nat.lt_succ_self i))
  exact g a k d _ (.chain (.flip p) (.base e))

/-- Use one and the same extra equation for the two coordinates. -/
theorem apart (g : Guard n C Z) (ne : i ≠ j) (h : Spans n C Z i X)
    (k : Spans n C Z j Y) : ¬ Beta X Y := by
  intro e
  obtain ⟨a,_,_,⟨u,p⟩,_⟩ := h
  obtain ⟨b,d,v,q⟩ := except k a
  let w : Nat → Closed := fun m => if m = i then raw u else raw v
  have l := prefixEq Z Z w (Nat.lt_succ_of_le (Nat.le_max_left i j))
  have r := prefixEq Z Z w (Nat.lt_succ_of_le (Nat.le_max_right i j))
  have lx := p _ (by simpa only [w, if_pos rfl] using l :
    Extend Z (fill Z (max i j + 1) w) (coord i Z) (raw u))
  have ry := q _ (by simpa only [w, if_neg (Ne.symm ne)] using r :
    Extend Z (fill Z (max i j + 1) w) (coord j Z) (raw v))
  exact g b a d _ (.chain (.flip ry) (.chain (.base e.symm) lx))

theorem cycle (r : Realizes n C) (g : Guard n C Z) (h : Spans n C Z i X)
    (m : InRange C X) : ¬ Fixed L X ∧ InRange C (L ·ₗ X) ∧ Beta (L ·ₗ (L ·ₗ X)) X := by
  refine ⟨?_,involution m⟩
  intro f
  obtain ⟨a,e⟩ := (restrictedIff r X).mp ⟨m,f⟩
  exact avoids g h a e

/-- At least two anchors are needed for a proper-cycle test. -/
theorem two (h : 0 < n) : ∃ a b : Fin (n+1), a ≠ b :=
  ⟨⟨0, Nat.zero_lt_succ _⟩,⟨1, Nat.succ_lt_succ h⟩,fun e =>
    Nat.zero_ne_one (congrArg Fin.val e)⟩

theorem originals (r : Realizes n C) (h : 0 < n) (Z : Closed) (i : Nat) :
    Spans n C Z i (testInput C Z i) ∧ Spans n C Z i (datum C Z i) := by
  obtain ⟨a,b,d⟩ := two h
  have l := settings r Z i a
  have m := settings r Z i b
  exact ⟨⟨a,b,d,l.1,m.1⟩,⟨a,b,d,l.2,m.2⟩⟩

theorem outside (r : Realizes n C) (h : 0 < n) (g : Guard n C Z) (i : Nat) :
    ¬ InRange C (testInput C Z i) :=
  fun m => (cycle r g (originals r h Z i).1 m).1 (inputFixed C Z i)

theorem dataCycle (r : Realizes n C) (h : 0 < n) (g : Guard n C Z) (i : Nat) :
    InRange C (datum C Z i) ∧ ¬ Fixed L (datum C Z i) :=
  ⟨onRange _ _ _,(cycle r g (originals r h Z i).2 (onRange _ _ _)).1⟩

def turn (b : Bool) (X : Closed) := if b then L ·ₗ X else X

theorem bothWays (s : Spans n C Z i X) (b : Bool) : Spans n C Z i (turn b X) := by
  cases b
  · exact s
  · exact reversed s

/-- The choice comes before the maps, the input indices and the orientations.
    Only the middle conclusion requires a successful return to the data. -/
theorem uniform (r : Realizes n C) (h : 0 < n) :
    ∃ Z, (∀ i, Fixed L (testInput C Z i) ∧ ¬ InRange C (testInput C Z i)) ∧
      (∀ H i, Varies n C H → InRange C (H ·ₗ testInput C Z i) →
        ¬ Fixed L (H ·ₗ testInput C Z i) ∧
        Beta (L ·ₗ (L ·ₗ (H ·ₗ testInput C Z i))) (H ·ₗ testInput C Z i)) ∧
      (∀ H K i j, Varies n C H → Varies n C K → i ≠ j → ∀ b d,
        ¬ Beta (turn b (H ·ₗ testInput C Z i)) (turn d (K ·ₗ testInput C Z j))) := by
  obtain ⟨z,g⟩ := guard r
  refine ⟨z,fun i => ⟨inputFixed _ _ _,outside r h g i⟩,?_,?_⟩
  · intro H i v m
    have p := cycle r g (mapInput r v z i) m
    exact ⟨p.1,p.2.2⟩
  · intro H K i j v w d b e
    exact apart g d (bothWays (mapInput r v z i) b) (bothWays (mapInput r w z j) e)

theorem forRetract (r : Realizes n C) (h : 0 < n) (p : Retracts C H) :
    Varies n C H := by
  obtain ⟨a,b,d⟩ := two h
  have m (k : Fin (n+1)) : InRange C (pointAt C k) :=
    ((restrictedIff r _).mpr ⟨k,.refl⟩).1
  exact ⟨a,b,a,b,d,p.2 _ (m a),p.2 _ (m b)⟩

theorem identityControl (C : Closed) (h : 0 < n) : Varies n C ident := by
  obtain ⟨a,b,d⟩ := two h
  exact ⟨a,b,a,b,d,identFixed _,identFixed _⟩

theorem constantControl (r : Realizes n C) (X : Closed) : ¬ Varies n C (const X) := by
  rintro ⟨a,b,u,v,d,l,f⟩
  exact d (pointAtDistinct r a b (l.symm.trans
    ((constApply _ _).trans ((constApply _ _).symm.trans f))))

theorem zeroControl (C H : Closed) : ¬ Varies 0 C H := by
  rintro ⟨a,b,_,_,d,_⟩
  exact d (Fin.ext (by omega))

/- The hypotheses on the two specific lists are deliberately separate. -/
open Stages LiteralReturn SuffixReturn
variable {c : Data} {f : Rules.Family}

theorem firstMiss (s : Table.ListData c f) (d : Descent.Numbers c)
    (z : Rules.Close c f) (h : Rules.Requests c f) (a : Covers c)
    (g : Guard 1 (op c 0) Z) (i : Nat)
    (l : ∀ x y, Beta (H ·ₗ out (op c 0) x y) (label (op c 0) x y)) (u v : Closed) :
    ¬ Beta (H ·ₗ testInput (op c 0) Z i) (label (op c 0) u v) := by
  intro e
  let x := fst (coord i Z)
  let y := snd (coord i Z)
  have t := Conflict.mixedTest s d z h a (p := (x,y)) (q := (y,x)) (l x y) (l y x) e
  have r := Table.exactKernel s z h a
  exact (dataCycle r (by decide) g i).2
    ((fixedIff (Beta.refl (m := out (op c 0) x y))).mpr ((r x y y x).mpr t))

theorem secondHit (w : First.Wide c) (Z : Closed) (i : Nat) :
    Beta (assemble (op c 1) (op c 2) ·ₗ testInput (op c 0) Z i) (datum (op c 0) Z i) := by
  let x := fst (coord i Z)
  let y := snd (coord i Z)
  have p := First.visible w (x,y) (label (op c 0) x y)
  exact (assembleApply _ _ _).trans (encCongr p.1 p.2)

end FrontierResearch.CycleInputs
