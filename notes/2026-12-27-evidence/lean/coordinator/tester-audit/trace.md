# trace.lean

Historical Lean input for coordinator/tester-audit. See [scope and replay](../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
import FrontierResearch

-- Targeted trace in the first key. Frozen closed terms stand for unvisited syntax.
namespace AuditTrace
abbrev Cost := Nat × Nat
def plus (x y : Cost) : Cost := (x.1 + y.1, x.2 + y.2)
inductive W where
  | atom (x : String) (w : Cost)
  | lam (x : String) (b : W) (w : Cost)
  | ap (l r : W) (w : Cost)
  deriving BEq
open W
def zero : Cost := (0,0)
def v (x : String) := atom x zero
def la (x : String) (b : W) := lam x b zero
def ap0 (f x : W) := ap f x zero
local infixl:70 " $: " => ap0

def inc (u : Cost) : W → W
  | atom x w => atom x (plus u w)
  | lam x b w => lam x b (plus u w)
  | ap l r w => ap l r (plus u w)
def free (x : String) : W → Bool
  | atom y _ => x == y
  | lam y b _ => x != y && free x b
  | ap l r _ => free x l || free x r
-- Only accept steps requiring no freshening. Abort on a possible capture.
def put (x : String) (u : W) : W → Option W
  | atom y w => some (if y == x then inc w u else atom y w)
  | lam y b w => do
    if y == x || !free x b then return lam y b w
    if free y u then failure else return lam y (← put x u b) w
  | ap l r w => do return ap (← put x u l) (← put x u r) w
abbrev Addr := List Nat
def fire : Addr → W → Option W
  | [], ap (lam x b h) u w => do return inc (plus (1,1) (plus h w)) (← put x u b)
  | 0::p, ap l r w => do return ap (← fire p l) r w
  | 1::p, ap l r w => do return ap l (← fire p r) w
  | 2::p, lam x b w => do return lam x (← fire p b) w
  | _, _ => none
def run (t : W) (paths : List Addr) := paths.foldlM (fun u p => fire p u) t
def atPath : Addr → W → Option W
  | [], t => some t
  | 0::p, ap l _ _ => atPath p l
  | 1::p, ap _ r _ => atPath p r
  | 2::p, lam _ b _ => atPath p b
  | _, _ => none
def erase : W → W
  | atom x _ => v x
  | lam x b _ => la x (erase b)
  | ap l r _ => erase l $: erase r
def prices : W → List Cost
  | atom _ _ => []
  | lam x b w => (if x == "third" then [w] else []) ++ prices b
  | ap l r _ => prices l ++ prices r

def I := la "i" (v "i")
def sig := la "a" (la "b" (v "b"))
def L (a : W) := la "unused" a
def S (a : W) := la "k" (v "k" $: I $: a)
def Q := la "z" ((la "f" (sig $: (v "f" $: v "z") $: (v "f" $: v "z"))) $:
                     la "r" (v "r" $: v "z"))
def key (s u : W) := Q $: (s $: s $: S (u $: sig))
def field (d child : W) :=
  v "Omega" $: d $: (v "List" $: la "h" (v "h" $: d $: child)) $: v "P"
def R :=
  let s := v "s"
  let u := atom "u" (43,7)
  la "s" (la "u" (field (key s u) (s $: s $: S (L (u $: sig)))))
def a0 := lam "first" (lam "second" (lam "third" (v "C") (11,19)) (5,8)) (9,3)
def firstKey : Addr := [0,0,1]
-- old child of the rigid pair, List([d,child]) left unopened
def old : Addr := [0,1,1,2,1]
def trace : Option (List (List Cost)) := do
  let base := R $: R $: S a0
  -- In the unsupplied half first contract Q and pass the higher-order f.
  let pre := [0,0,2,2] ++ firstKey
  let half ← run base [pre, pre, pre ++ [0,1]]
  let one ← fire [0] half
  let actual ← fire ([0,2] ++ firstKey ++ [1]) one
  let p ← atPath ([0,2] ++ firstKey) actual
  -- Opposite open arm, perform the two calls in reverse order.
  let other ← run (key R (v "u")) [[], [], [1], [0,1]]
  guard (erase p == erase other)
  let filled ← fire [] actual
  let start ← atPath firstKey filled
  let opposite ← put "u" (S a0) other
  guard (erase start == erase opposite)
  -- σ (Z Z) (Z Z). Lose the entire first pair of copies.
  let drop ← fire [0] start
  let kept ← fire [] drop
  -- Force the first surviving Z in operator position to expose a field.
  let next ← run kept [[0,0],[0]]
  let pending ← atPath ([0] ++ old) next
  -- R R (S (L (S (S a0 σ) σ))). Both removable frames are under L.
  let inner := [1,2,1,2]
  let outer ← run pending [inner,inner ++ [0],inner]
  let final ← run outer [inner,inner ++ [0],inner]
  guard (erase final == erase (R $: R $: S (L a0)))
  let obs ← atPath (inner ++ [2,2]) final
  guard (prices obs == [(11,19)])
  return [prices start, prices drop, prices kept, prices pending, prices final]
#eval trace
#guard trace == some [List.replicate 4 (11,19), List.replicate 2 (11,19),
    List.replicate 2 (11,19), [(11,19)], [(11,19)]]
end AuditTrace

```
