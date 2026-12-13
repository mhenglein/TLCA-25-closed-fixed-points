import FrontierResearch.Data

/-! A small, closed data interpreter.

    The words used below are lists whose tail is the left child and whose
    final bit is the right child.  This makes the recursive tail visible to
    `Build.tree`.  `word` enumerates all such words, and `decode` reads a
    postfix tree code from one of them.
-/
namespace FrontierResearch.EnumData
open Data D

def nz : D := p z z

def bit0 (w : D) : D := p w z
def bit1 (w : D) : D := p w nz

def andD (a b : D) : D := pick a (pick b z nz) nz

def eqD : D → D → D
  | z, b => pick b z nz
  | p _ _, z => nz
  | p a b, p c d => andD (eqD a c) (eqD b d)

def eqG (t : D) : D :=
  pick (r (l t)) nz (andD (l (r t)) (r (r t)))

theorem eqBuild : Build (pack2 eqD) := by
  apply Build.tree _ (fun x => l (r x)) (fun x => r (r x)) eqG
  · exact .casesD .input (.fixed _) (.fixed _)
  · exact .left (.right .input)
  · exact .right (.right .input)
  · exact .casesD (.right (.left .input)) (.fixed _)
      (.casesD (.left (.right .input))
        (.casesD (.right (.right .input)) (.fixed _) (.fixed _)) (.fixed _))
  · intro a b e
    cases e <;> rfl

theorem and_ok (a b : D) : andD a b = z ↔ a = z ∧ b = z := by
  cases a <;> cases b <;>
    simp [andD, FrontierResearch.Data.pick, nz]

theorem eq_ok (a b : D) : eqD a b = z ↔ a = b := by
  induction a generalizing b with
  | z =>
      cases b <;> simp [eqD, FrontierResearch.Data.pick, nz]
  | p a b iha ihb =>
      cases b with
      | z => simp [eqD, nz]
      | p c d =>
          simp [eqD, and_ok, iha, ihb]

/-! Successor on the tail-first binary words.  The recursive parameter of
    `nextH` is ignored; it is present so that `Build.tree` can carry the
    current parameter through both child calls. -/
def nextH : D → D → D
  | z, _ => bit0 z
  | p a b, _ => pick b (bit1 a) (bit0 (nextH a z))

def nextG (t : D) : D :=
  pick (r (l (l t)))
    (bit1 (l (l (l t))))
    (bit0 (l (r t)))

theorem nextPack : Build (pack2 nextH) := by
  apply Build.tree _ (fun _ => z) (fun _ => z) nextG
  · exact .fixed _
  · exact .fixed _
  · exact .fixed _
  · exact .casesD (.right (.left (.left .input)))
      (.pair (.left (.left (.left .input))) (.fixed _))
      (.pair (.left (.right .input)) (.fixed _))
  · intro _ _ _
    rfl

def nextWord (d : D) : D := nextH d z

theorem nextBuild : Build nextWord := by
  change Build (fun d : D => nextH d z)
  exact Build.two nextPack Build.input (Build.fixed z)

def word : Nat → D
  | 0 => z
  | n + 1 => nextWord (word n)

theorem word_pair (n : Nat) :
    word (2 * n + 1) = p (word n) z ∧
    word (2 * n + 2) = p (word n) nz := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    have a : word (2*n+2+1) = p (word (n+1)) z := by
      rw [word, ih.2]
      rfl
    refine ⟨a,?_⟩
    change word (2*n+2+1+1) = _
    rw [word,a]
    rfl

theorem word_odd (n : Nat) : word (2 * n + 1) = p (word n) z :=
  (word_pair n).1

theorem word_even (n : Nat) : word (2 * n + 2) = p (word n) nz :=
  (word_pair n).2

inductive BitWord : D → Prop where
  | empty : BitWord z
  | zero {w : D} : BitWord w → BitWord (p w z)
  | one {w : D} : BitWord w → BitWord (p w nz)

def rank : D → Nat
  | z => 0
  | p w z => 2 * rank w + 1
  | p w (p _ _) => 2 * rank w + 2

theorem word_rank {w : D} (h : BitWord w) : word (rank w) = w := by
  induction h with
  | empty => simp [rank, word]
  | @zero w h ih =>
      calc
        word (rank (p w z)) = word (2 * rank w + 1) := by simp [rank]
        _ = p (word (rank w)) z := word_odd _
        _ = p w z := congrArg (fun x => p x z) ih
  | @one w h ih =>
      calc
        word (rank (p w nz)) = word (2 * rank w + 2) := by simp [rank, nz]
        _ = p (word (rank w)) nz := word_even _
        _ = p w nz := congrArg (fun x => p x nz) ih

def append (w : D) : D → D
  | z => w
  | p t bit => p (append w t) bit

theorem bitWord_append {w v : D} (hw : BitWord w) (hv : BitWord v) :
    BitWord (append w v) := by
  induction hv generalizing w with
  | empty => simpa [append] using hw
  | zero hv ih => simpa [append] using BitWord.zero (ih hw)
  | one hv ih => simpa [append] using BitWord.one (ih hw)

def singleton0 : D := p z z
def singleton1 : D := p z nz

def code : D → D
  | z => singleton0
  | p a b => append (append (code a) (code b)) singleton1

theorem code_word (d : D) : BitWord (code d) := by
  induction d with
  | z => simpa [code, singleton0] using (BitWord.zero BitWord.empty)
  | p a b iha ihb =>
      simpa [code, singleton1] using
        bitWord_append (bitWord_append iha ihb) (BitWord.one BitWord.empty)

def stepD (bit stack : D) : D :=
  pick bit (p z stack)
    (p (p (l (r stack)) (l stack)) (r (r stack)))

def run : D → D → D
  | z, stack => stack
  | p tail bit, stack => stepD bit (run tail stack)

def runG (t : D) : D := stepD (r (l (l t))) (l (r t))

theorem runPack : Build (pack2 run) := by
  apply Build.tree _ r r runG
  · exact .input
  · exact .right .input
  · exact .right .input
  · have top : Build (fun x => l (r x)) := .left (.right .input)
    exact .casesD (.right (.left (.left .input))) (.pair (.fixed _) top)
      (.pair (.pair top.right.left top.left) top.right.right)
  · intro _ _ _
    rfl

theorem runBuild : Build (fun w : D => run w z) := by
  exact Build.two runPack Build.input (Build.fixed z)

def decode (w : D) : D := l (run w z)

theorem decodeBuild : Build decode := by
  change Build (fun w : D => l (run w z))
  exact Build.left runBuild

theorem run_append (w v stack : D) :
    run (append w v) stack = run v (run w stack) := by
  induction v generalizing w stack with
  | z => simp [append, run]
  | p t bit ih =>
      simp [append, run, ih]

theorem run_code (d stack : D) : run (code d) stack = p d stack := by
  induction d generalizing stack with
  | z => simp [code, singleton0, run, stepD, Data.pick]
  | p a b iha ihb =>
      rw [code, run_append, run_append, iha, ihb]
      simp [singleton1, run, stepD, Data.pick, nz, l, r]

theorem decode_code (d : D) : decode (code d) = d := by
  simp [decode, run_code, l]

theorem covers (d : D) : ∃ n, decode (word n) = d := by
  refine ⟨rank (code d), ?_⟩
  rw [word_rank (code_word d)]
  exact decode_code d

end FrontierResearch.EnumData
