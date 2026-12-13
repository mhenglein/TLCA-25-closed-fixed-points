import FrontierResearch.RawChange.Action

/-! Four available data distinguish any two classes of an equivalence
    preserved by simultaneous reversal. -/
namespace FrontierResearch.RawChange.Colors
open T Slots Projection SwapLabels Ground Action
local infixl:70 " ·ₗ " => T.app

abbrev Pos := Nat × Bool

def rev (p : Pos) : Pos := (p.1, !p.2)

structure Compatible (s : Pos → Pos → Prop) : Prop where
  refl : ∀ p, s p p
  sym : ∀ {p q}, s p q → s q p
  trans : ∀ {p q u}, s p q → s q u → s p u
  mirror : ∀ {p q}, s p q → s (rev p) (rev q)

def a : Bool → Bool → Nat
  | false, true => 2
  | _, _ => 0

def b : Bool → Bool → Nat
  | true, true => 1
  | true, false => 2
  | _, _ => 0

def color (C : Closed) (i j : Bool) := out C (witness (a i j)) (witness (b i j))

def paint (C : Closed) (f : Pos → Bool) (p : Pos) := color C (f p) (f (rev p))

def hue (C : Closed) (i j : Bool) := label C (witness (a i j)) (witness (b i j))

def ApartLabels (C : Closed) (r : Rel) :=
  ∀ i j k l, r (hue C i j) (hue C k l) → i = k

def Apart (C : Closed) (r : Rel) :=
  ∀ i j k l, r (color C i j) (color C k l) → i = k

/-- A condition on W alone. It does not assume that there is a return. -/
def Free (C : Closed) (W : Nat → Closed) :=
  ∀ f : Pos → Bool, ∃ r, Theory r ∧ Apart C r ∧ ApartLabels C r ∧ ∀ i, r (W i) (paint C f (i,false))

variable {C R : Closed} {s : Pos → Pos → Prop} {W : Nat → Closed} {r : Rel}
  {p q : Pos}

theorem twoFlips (p : Pos) : rev (rev p) = p := by
  simp [rev]

theorem swapped (k : Realizes 1 C) (i j : Bool) :
    Beta (L ·ₗ color C i j) (color C j i) := by
  cases i <;> cases j
  · exact leftFixed _
  · exact exchange .refl
  · exact exchange .refl
  · exact rightFixed k

theorem testApart (k : Realizes 1 C) : Apart C Beta := by
  intro i j u v h
  rcases (k _ _ _ _).mp (recover h).1 with d | d | ⟨n,t,y⟩
  · have w := witnessDistinct _ _ d.1
    have z := witnessDistinct _ _ d.2
    cases i <;> cases j <;> cases u <;> cases v <;> simp only [a,b] at w z <;> first | rfl | omega
  · have w := witnessDistinct _ _ d.1
    have z := witnessDistinct _ _ d.2
    cases i <;> cases j <;> cases u <;> cases v <;> simp only [a,b] at w z <;> first | rfl | omega
  · have idx : n.val = 0 := by omega
    have sel (x y : Bool) (t : SwapPair n (witness (a x y)) (witness (b x y))) :
        x = true := by
      rcases t with t | t <;>
        have w := witnessDistinct _ _ t.1 <;> have z := witnessDistinct _ _ t.2 <;>
        cases x <;> cases y <;> simp only [a,b] at w z <;> first | rfl | omega
    exact (sel _ _ t).trans (sel _ _ y).symm

theorem testLabels (k : Realizes 1 C) : ApartLabels C Beta := by
  intro i j u v h
  exact testApart k i j u v (encCongr h (SwapLabels.reverse k h))

theorem specialize (h : Free C W) (i : Nat) :
    ∃ r l, Both C (left C) (right C) (W i) r l := by
  obtain ⟨r,u,v,_,f⟩ := h (fun _ => false)
  obtain ⟨l,d,e,_,g⟩ := h (fun _ => true)
  exact ⟨r,l,u,d,f i,g i,fun k => Bool.false_ne_true (v false false true true k),
    fun k => Bool.false_ne_true (e false false true true k)⟩

def datum (C : Closed) (x y : Nat → Closed) (p : Pos) : Closed :=
  if p.2 then out C (y p.1) (x p.1) else out C (x p.1) (y p.1)

def decoded (C : Closed) (x y : Nat → Closed) (p : Pos) : Closed :=
  if p.2 then label C (y p.1) (x p.1) else label C (x p.1) (y p.1)

variable {x y : Nat → Closed}

theorem decode (d : ∀ a b, Beta (R ·ₗ out C a b) (label C a b)) (p : Pos) :
    Beta (R ·ₗ datum C x y p) (decoded C x y p) := by
  rcases p with ⟨i,_|_⟩ <;> exact d _ _

theorem describe (C : Closed) (x y : Nat → Closed) (p : Pos) :
    datum C x y p = enc (decoded C x y p) (decoded C x y (rev p)) := by
  rcases p with ⟨i,_|_⟩ <;> rfl

theorem reflectColor (k : Realizes 1 C) (d : Retracts C R) (h : Theory r)
    (f : Pos → Bool) (v : ∀ i, r (W i) (paint C f (i,false)))
    (u : ∀ i, Beta (R ·ₗ W i) (out C (x i) (y i))) (p : Pos) :
    r (datum C x y p) (paint C f p) := by
  rcases p with ⟨i,_|_⟩
  · exact along h (context h R (v i)) (u i) (d.2 _ (onRange C _ _))
  · have l := along h (context h R (v i)) (u i) (d.2 _ (onRange C _ _))
    exact along h (context h L l) (exchange .refl)
      (swapped k (f (i,false)) (f (i,true)))

def Links (s : Pos → Pos → Prop) (Z : Pos → Closed) (u v : Closed) : Prop :=
  ∃ p q, s p q ∧ u = Z p ∧ v = Z q

theorem distinguish (m : Compatible s) (n : ¬ s p q) :
    ∃ f : Pos → Bool, (∀ i j, s i j → f i = f j) ∧ f p ≠ f q := by
  classical
  refine ⟨fun i => decide (s p i),?_,?_⟩
  · intro i j e
    have b : s p i ↔ s p j := ⟨fun a => m.trans a e,fun a => m.trans a (m.sym e)⟩
    simp [b]
  · simp [m.refl p,n]

theorem paintTheory (m : Compatible s) (h : Theory r) (f : Pos → Bool)
    (a : ∀ i j, s i j → f i = f j) (D : ∀ i, r (datum C x y i) (paint C f i))
    {l z : Closed} (e : Gen (Links s (datum C x y)) l z) : r l z := by
  refine least h ?_ e
  rintro _ _ ⟨i,j,w,rfl,rfl⟩
  have paintEq : paint C f i = paint C f j := by
    unfold paint
    rw [a i j w,a _ _ (m.mirror w)]
  exact h.chain (D i) (h.flip (paintEq.symm ▸ D j : r _ (paint C f i)))

theorem exactData (k : Realizes 1 C) (d : Retracts C R) (free : Free C W)
    (u : ∀ i, Beta (R ·ₗ W i) (out C (x i) (y i))) (m : Compatible s) :
    Gen (Links s (datum C x y)) (datum C x y p) (datum C x y q) ↔ s p q := by
  constructor
  · intro e
    apply Classical.byContradiction
    intro n
    obtain ⟨f,a,b⟩ := distinguish m n
    obtain ⟨r,h,t,_,v⟩ := free f
    have D := reflectColor k d h f v u
    have col := h.chain (h.flip (D p)) (h.chain (paintTheory m h f a D e) (D q))
    exact b (t _ _ _ _ col)
  · exact fun e => .add ⟨p,q,e,rfl,rfl⟩

end FrontierResearch.RawChange.Colors
