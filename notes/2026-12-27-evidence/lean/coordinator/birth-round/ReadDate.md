# ReadDate.lean

Historical Lean input for coordinator/birth-round. See [scope and replay](../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
import FrontierResearch

/- S26-2040/C0. Can an ordered word with arbitrary extra material
   conceal which of eight different second dates it used? Words
   carry a height on each bracket and a log of its written date.
   Only the date at a recovered predecessor is used. The required
   beta decomposition and transfer are ordinary hypotheses, not
   theorems about lambda reductions in this file. -/
namespace ReadDate
set_option autoImplicit false

inductive Token where
  | source (name : Nat)
  | bracket (kind : Bool) (date height : Nat) (inside : List Token)
abbrev Word := List Token
open Token

def time : Token → Nat
 | source _ => 0
 | bracket _ t _ _ => t
def inner : Token → Word
 | source _ => []
 | bracket _ _ _ l => l
def cost : Token → Nat
 | source _ => 0
 | bracket _ _ h _ => h+1
def ht : Word → Nat
 | [] => 0
 | u::w => max (cost u) (ht w)
def box (k : Bool) (t : Nat) (w : Word) := bracket k t (ht w) w

variable {u v w : Word} {h m t : Nat} {k : Bool}
theorem inLeft (v : Word) : ht u ≤ ht (u++v) := by
  induction u with
  | nil => exact Nat.zero_le _
  | cons _ _ ih =>
    simp only [List.cons_append,ht]
    omega
theorem inRight (u : Word) : ht v ≤ ht (u++v) := by
  induction u with
  | nil => exact Nat.le_refl _
  | cons _ _ ih =>
    simp only [List.cons_append,ht]
    omega
theorem deeper (u : Word) (k : Bool) (t : Nat) (v w : Word) :
    ht v + 1 ≤ ht (u ++ box k t v :: w) := by
  refine Nat.le_trans ?_ (inRight _)
  simp only [ht,box,cost]
  omega

def accepts (k : Bool) (m : Nat) : Token → Bool
  | source _ => false
  | bracket b _ n _ => b == k && decide (m ≤ n)
def seek (k : Bool) (m : Nat) : Word → Nat × Token
  | [] => (0, source 0)
  | x :: r =>
    if accepts k m x then (0,x) else
      let p := seek k m r
      (p.1+1,p.2)
theorem reject {x : Token} (h : cost x ≤ m) : accepts k m x = false := by
  cases x with
  | source => rfl
  | bracket b t n l =>
    simp only [cost] at h
    have q : ¬ m ≤ n := by omega
    simp [accepts,q]
theorem hit (p : ht u ≤ m) (q : m ≤ ht v) (t : Nat) (k : Bool) (w : Word) :
    seek k m (u ++ box k t v :: w) = (u.length, box k t v) := by
  induction u with
  | nil => simp [seek,box,accepts,q]
  | cons x u ih =>
    simp only [ht] at p
    have f : cost x ≤ m := by omega
    have g : ht u ≤ m := by omega
    simp only [List.cons_append,seek,reject f,Bool.false_eq_true,if_false,ih g,List.length_cons]
theorem reverseCost (u : Word) : ht u.reverse = ht u := by
  have aux (a : Word) (x : Token) : ht (a ++ [x]) = max (cost x) (ht a) := by
    induction a with
    | nil => rfl
    | cons t b ih =>
      simp only [List.cons_append,ht,ih]
      omega
  induction u with
  | nil => rfl
  | cons x u ih =>
    rw [List.reverse_cons,aux,ih]
    rfl
def lastR (m : Nat) (w : Word) := (seek false m w.reverse).2
theorem back (p : ht w ≤ m) (q : m ≤ ht v) (t : Nat) (u : Word) :
    lastR m (u ++ box false t v :: w) = box false t v := by
  have a : ht w.reverse ≤ m := by rwa [reverseCost]
  unfold lastR
  rw [List.reverse_append, List.reverse_cons,List.append_assoc,List.singleton_append,hit a q]
def strip (m : Nat) (w : Word) := inner (seek false m w).2

-- Expose the earlier A, including its written creation time.
def predEntry (w : Word) : Token :=
  let s := inner (seek true 15 w).2
  let r := inner (lastR 14 s)
  let j := strip 13 r
  let d := strip 12 j
  let l := strip 11 d
  let i := strip 10 l
  let head := seek true 9 i
  ((inner head.2).drop head.1).headD (source 0)
-- The seven links leading to a successor. Every unexamined portion
-- can be unrelated, including the other copy of the B M operator.
-- The two f's need only the same *length* at top level.
structure Parts where
  stamp : Nat → Nat
  oldF : Word
  f : Word
  a1 : Word
  a2 : Word
  a3 : Word
  a4 : Word
  z : Word
  sEnd : Word
  sBegin : Word
  tailOf : Nat → Word
  agree : oldF.length = f.length
  hi : ht f ≤ 9
  hl : ht a1 ≤ 10
  hd : ht a2 ≤ 11
  hj : ht a3 ≤ 12
  hr : ht a4 ≤ 13
  hs : ht sEnd ≤ 14
  hz : ht z ≤ 15

namespace Parts
variable (p : Parts) (t : Nat) (w : Word)
def op := p.oldF ++ box true t w :: p.tailOf 0
def i := p.f ++ box true (p.stamp 1) (p.op t w) :: p.tailOf 1
def l := p.a1 ++ box false (p.stamp 2) (p.i t w) :: p.tailOf 2
def d := p.a2 ++ box false (p.stamp 3) (p.l t w) :: p.tailOf 3
def j := p.a3 ++ box false (p.stamp 4) (p.d t w) :: p.tailOf 4
def r := p.a4 ++ box false (p.stamp 5) (p.j t w) :: p.tailOf 5
def s := p.sBegin ++ box false (p.stamp 6) (p.r t w) :: p.sEnd
def next := p.z ++ box true (p.stamp 7) (p.s t w) :: p.tailOf 7

theorem decoded (h : 8 ≤ ht w) :
    predEntry (p.next t w) = box true t w ∧ ht w + 8 ≤ ht (p.next t w) := by
  have h0 : ht w + 1 ≤ ht (p.op t w) := deeper ..
  have h1 : ht (p.op t w) + 1 ≤ ht (p.i t w) := deeper ..
  have h2 : ht (p.i t w) + 1 ≤ ht (p.l t w) := deeper ..
  have h3 : ht (p.l t w) + 1 ≤ ht (p.d t w) := deeper ..
  have h4 : ht (p.d t w) + 1 ≤ ht (p.j t w) := deeper ..
  have h5 : ht (p.j t w) + 1 ≤ ht (p.r t w) := deeper ..
  have h6 : ht (p.r t w) + 1 ≤ ht (p.s t w) := deeper ..
  have h7 : ht (p.s t w) + 1 ≤ ht (p.next t w) := deeper ..
  refine ⟨?_,by omega⟩
  have u0 : 9 ≤ ht (p.op t w) := by omega
  have u1 : 10 ≤ ht (p.i t w) := by omega
  have u2 : 11 ≤ ht (p.l t w) := by omega
  have u3 : 12 ≤ ht (p.d t w) := by omega
  have u4 : 13 ≤ ht (p.j t w) := by omega
  have u5 : 14 ≤ ht (p.r t w) := by omega
  have u6 : 15 ≤ ht (p.s t w) := by omega
  have clean (b : Bool) (x : Nat) (c : Word) : inner (box b x c) = c := rfl
  unfold predEntry
  simp only [next,hit p.hz u6,clean]
  simp only [s,back p.hs u5,clean]
  simp only [strip,r,hit p.hr u4,clean]
  simp only [j,hit p.hj u3,clean]
  simp only [d,hit p.hd u2,clean]
  simp only [l,hit p.hl u1,clean]
  simp only [i,hit p.hi u0,clean]
  rw [← p.agree,op,List.drop_left]
  rfl
end Parts

-- Offset 0 is the SECOND opening, offset 1 the third, etc.
inductive Run (a : Nat) : Nat → Nat → Word → Prop where
  | start {w : Word} : 8 ≤ ht w → ht w ≤ 15 → Run a 0 (a+9) w
  | step {n t : Nat} {w : Word} (p : Parts) (date : Nat) :
      Run a n t w → Run a (n+1) date (p.next t w)

variable {a b n j r : Nat}
theorem baseHeight (s : Run a n t w) : 8+8*n ≤ ht w := by
  induction s with
  | start lo _ => exact lo
  | @step n t w p _ _ ih =>
    have := (p.decoded t w (by omega)).2
    omega
theorem agree (s : Run a n t w) (s' : Run b j t w) : a=b ∧ n=j := by
  induction s generalizing j with
  | start _ hi =>
    cases s' with
    | start => exact ⟨by omega,rfl⟩
    | step p _ q =>
      have := baseHeight (Run.step p 0 q)
      omega
  | @step n t w p date q ih =>
    have lo := baseHeight q
    obtain ⟨e,g⟩ := p.decoded t w (by omega)
    generalize h : p.next t w = v at s'
    cases s' with
    | start _ hi => rw [← h] at hi; omega
    | @step j r v z _ hy =>
      have lg := baseHeight hy
      have ez := (z.decoded r v (by omega)).1
      rw [h,ez] at e
      simp only [box,bracket.injEq,true_and] at e
      rcases e with ⟨rfl,_,rfl⟩
      obtain ⟨h0,h1⟩ := ih hy
      exact ⟨h0,congrArg Nat.succ h1⟩

def Host (a n : Nat) (w : Word) : Prop :=
  ∃ (t : Nat) (head binder tail : Word), Run a (n+1) t binder ∧
    w = head ++ box false t binder :: tail ∧ ht tail ≤ 14

theorem readHost (s : Host a n w) : ∃ t c, Run a (n+1) t c ∧
    lastR 16 w = box false t c := by
  obtain ⟨t,u,c,y,q,rfl,h⟩ := s
  have := baseHeight q
  exact ⟨t,c,q,back (by omega) (by omega) t u⟩

theorem disjoint (s : Host a n w) (s' : Host b j w) : a=b ∧ n=j := by
  obtain ⟨t,c,p,h⟩ := readHost s
  obtain ⟨r,d,q,g⟩ := readHost s'
  rw [h] at g
  simp only [box,bracket.injEq,true_and] at g
  rcases g with ⟨rfl,_,rfl⟩
  have := agree p q
  omega

#print axioms Parts.decoded
#print axioms disjoint
end ReadDate

```
