import FrontierResearch

/-! Finite binary data. A Build derivation is a small program.
    For structural recursion the current input is p tree parameter.
    Each child receives its own computed parameter. -/
namespace FrontierResearch.Data
open T
inductive D where
  | z
  | p (a b : D)
  deriving Repr, DecidableEq
open D

def l : D → D | z => z | p a _ => a
def r : D → D | z => z | p _ b => b
def pick : D → D → D → D | z, a, _ => a | p _ _, _, b => b
def pack2 (f : D → D → D) (d : D) := f (l d) (r d)

inductive Build : (D → D) → Prop where
  | input : Build (fun x => x)
  | fixed (a : D) : Build (fun _ => a)
  | pair {f g} : Build f → Build g → Build (fun x => p (f x) (g x))
  | left {f} : Build f → Build (fun x => l (f x))
  | right {f} : Build f → Build (fun x => r (f x))
  | casesD {f g h} : Build f → Build g → Build h →
      Build (fun x => pick (f x) (g x) (h x))
  | after {f g} : Build f → Build g → Build (fun x => f (g x))
  | tree (f : D → D → D) (u v g : D → D) :
      Build (f z) → Build u → Build v → Build g →
      (∀ a b e, let s := p (p a b) e
        f (p a b) e = g (p s (p (f a (u s)) (f b (v s))))) →
      Build (pack2 f)

theorem Build.two {f : D → D → D} {a b} (h : Build (pack2 f)) (x : Build a)
    (y : Build b) : Build (fun d => f (a d) (b d)) :=
  h.after (x.pair y)

def ns (d : D) := p z d
def unary : Nat → D | 0 => z | n+1 => ns (unary n)
def liftD {A : Type} (e : A → D) : Option A → D
  | none => z
  | some x => ns (e x)

def enc {A : Type} (e : A → D) : T A → D
  | var x => p (e x) z
  | lam m => p z (enc (liftD e) m)
  | app m n => p (enc e m) (enc e n)

def syntaxOf (m : Closed) := enc Empty.elim m

theorem encNe {A : Type} (e : A → D) (m : T A) : enc e m ≠ z := by
  cases m <;> simp [enc]

theorem pickEnc {A : Type} (e : A → D) (m : T A) (a b : D) :
    pick (enc e m) a b = b := by cases m <;> rfl

end FrontierResearch.Data
