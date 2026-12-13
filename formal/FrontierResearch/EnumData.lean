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
termination_by a _ => sizeOf a

def eqG (t : D) : D :=
  pick (r (l t)) nz (andD (l (r t)) (r (r t)))

theorem eqBuild : Build (pack2 eqD) := by
  have bAndR : Build (fun x : D => pick (r (r x)) z nz) := by
    exact Build.casesD (Build.right (Build.right Build.input))
      (Build.fixed z) (Build.fixed nz)
  have bAnd : Build (fun x : D => andD (l (r x)) (r (r x))) := by
    simpa [andD] using
      (Build.casesD (Build.left (Build.right Build.input)) bAndR
        (Build.fixed nz))
  have bG : Build eqG := by
    change Build (fun x : D =>
      pick (r (l x)) nz (andD (l (r x)) (r (r x))))
    simpa [eqG] using
      (Build.casesD (Build.right (Build.left Build.input))
        (Build.fixed nz) bAnd)
  have bU : Build (fun x : D => l (r x)) :=
    Build.left (Build.right Build.input)
  have bV : Build (fun x : D => r (r x)) :=
    Build.right (Build.right Build.input)
  refine Build.tree eqD (fun x => l (r x)) (fun x => r (r x)) eqG ?_ bU
    bV bG ?_
  · rw [show eqD z = (fun b : D => pick b z nz) by
      funext b
      simp [eqD]]
    exact Build.casesD Build.input (Build.fixed z) (Build.fixed nz)
  · intro a b e
    cases e <;> simp [eqD, eqG, andD, pick, l, r]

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
termination_by a _ => sizeOf a

theorem nextH_param (a e : D) : nextH a e = nextH a z := by
  induction a with
  | z => simp [nextH]
  | p a b ih => simp [nextH]

def nextG (t : D) : D :=
  pick (r (l (l t)))
    (bit1 (l (l (l t))))
    (bit0 (l (r t)))

theorem nextPack : Build (pack2 nextH) := by
  have bG : Build nextG := by
    change Build (fun x : D =>
      pick (r (l (l x)))
        (bit1 (l (l (l x))))
        (bit0 (l (r x))))
    have bTail : Build (fun x : D => l (l (l x))) :=
      Build.left (Build.left (Build.left Build.input))
    have bBit : Build (fun x : D => r (l (l x))) :=
      Build.right (Build.left (Build.left Build.input))
    have bRec : Build (fun x : D => bit0 (l (r x))) :=
      Build.pair (Build.left (Build.right Build.input)) (Build.fixed z)
    have bOne : Build (fun x : D => bit1 (l (l (l x)))) := by
      exact Build.pair bTail (Build.fixed nz)
    simpa using (Build.casesD bBit bOne bRec)
  refine Build.tree nextH r r
    nextG (by
      rw [show nextH z = (fun _ : D => bit0 z) by
        funext x
        simp [nextH, bit0]]
      exact Build.fixed (bit0 z))
    (Build.right Build.input)
    (Build.right Build.input) bG ?_
  intro a b e
  cases b with
  | z => simp [nextH, nextG, bit0, bit1, pick, l, r]
  | p c d =>
      simp [nextH, nextG, bit0, bit1, pick, l, r, nextH_param]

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
  | zero =>
      constructor <;> simp [word, nextWord, nextH, bit0, bit1, nz, pick]
  | succ n ih =>
      have hodd : word (2 * (Nat.succ n) + 1) = p (word (Nat.succ n)) z := by
        rw [show 2 * (Nat.succ n) + 1 = (2 * n + 2) + 1 by rfl]
        rw [show word (2 * n + 2 + 1) = nextWord (word (2 * n + 2)) by rfl]
        rw [ih.2]
        simp [word, nextWord, nextH, bit0, nz, pick]
      have heven : word (2 * (Nat.succ n) + 2) = p (word (Nat.succ n)) nz := by
        rw [show 2 * (Nat.succ n) + 2 = (2 * n + 2 + 1) + 1 by rfl]
        rw [show word (2 * n + 2 + 1 + 1) =
          nextWord (word (2 * n + 2 + 1)) by rfl]
        have hodd' : word (2 * n + 2 + 1) = p (word (Nat.succ n)) z := by
          rw [← show 2 * (Nat.succ n) + 1 = 2 * n + 2 + 1 by rfl]
          exact hodd
        rw [hodd']
        simp [word, nextWord, nextH, bit1, nz, pick]
      exact ⟨hodd, heven⟩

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
  | p w (p a b) => 2 * rank w + 2
termination_by w => sizeOf w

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
termination_by d => sizeOf d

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
termination_by w _ => sizeOf w

def runG (t : D) : D := stepD (r (l (l t))) (l (r t))

theorem runPack : Build (pack2 run) := by
  have bBit : Build (fun x : D => r (l (l x))) :=
    Build.right (Build.left (Build.left Build.input))
  have bStack : Build (fun x : D => l (r x)) :=
    Build.left (Build.right Build.input)
  have bTop : Build (fun x : D => l (r (l (r x)))) :=
    Build.left (Build.right bStack)
  have bSecond : Build (fun x : D => l (l (r x))) :=
    Build.left bStack
  have bRest : Build (fun x : D => r (r (l (r x)))) :=
    Build.right (Build.right bStack)
  have bInner : Build (fun x : D => p (l (r (l (r x)))) (l (l (r x)))) :=
    Build.pair bTop bSecond
  have bNonzero : Build (fun x : D =>
      p (p (l (r (l (r x)))) (l (l (r x)))) (r (r (l (r x))))) :=
    Build.pair bInner bRest
  have bZero : Build (fun x : D => p z (l (r x))) :=
    Build.pair (Build.fixed z) bStack
  have bG : Build runG := by
    change Build (fun x : D => stepD (r (l (l x))) (l (r x)))
    simpa [stepD] using Build.casesD bBit bZero bNonzero
  refine Build.tree run r r
    runG (by
      rw [show run z = (fun x : D => x) by
        funext x
        simp [run]]
      exact Build.input)
    (Build.right Build.input) (Build.right Build.input) bG ?_
  intro a b e
  simp [run, runG, stepD, pick, l, r]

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
