"""Check graph and phase indexing, and emit the separate Lean stdin test."""
from itertools import product
import json
import sys


def check(test):
    if not test:
        raise AssertionError


def selected(s, mode):
    out = set()
    for i in range(len(s)):
        seen, u = [], i
        while u not in seen:
            seen.append(u)
            u = s[u]
        cycle = seen[seen.index(u):]
        choices = [j for j in cycle if mode[j] == mode[s[j]]]
        if not choices:
            return None
        out.add(min(choices))
    return out


def reference(s, mode):
    # Delete outward links at equal modes and propagate to a fixed set.
    reset = {i for i in range(len(s)) if mode[i] == mode[s[i]]}
    while True:
        new = reset | {i for i, j in enumerate(s) if j in reset}
        if new == reset:
            return len(reset) == len(s)
        reset = new


def check_graph(s, m, d):
    # Input X^r is T applied to X^(r-1). Flatten (i,r) to i*d+r.
    n = len(s)
    dest = tuple(j*d + (r-1) % d for j in s for r in range(d))
    mode = tuple(a for a in m for _ in range(d))
    roots = selected(dest, mode)
    check((roots is not None) == reference(s, m))
    if roots is None:
        return 0
    # Symbolic one-step rewrites test that actual controls + actual tail
    # restore the desired coordinate. Equal modes at a single chosen edge
    # instead trigger the reset at that edge and in the whole prefix.
    count = 0
    for start in range(n*d):
        path = [start]
        while path[-1] not in roots:
            check(len(path) <= n*d)
            path.append(dest[path[-1]])
        path.append(dest[path[-1]])
        check(mode[path[-2]] == mode[path[-1]])
        tail = dest[path[-1]]
        for i in reversed(path):
            u, r = divmod(i, d)
            v, phase = divmod(tail, d)
            check(s[u] == v and (phase+1) % d == r)
            tail = i
        check(tail == start)
        count += 1
    return count


def table():
    # Finite operations, NOT a combinatory algebra.
    pts = tuple(product(range(3), repeat=2))
    def j(t, x):
        return {(0, 2): 1, (1, 1): 2}.get((t, x), 0)

    def move(p):
        a, b = (0, 1) if p == (1, 2) else (2, 2)
        x, y = p
        return j(a, y), j(b, x)
    check(all(j(t, j(t, x)) == 0 for t, x in pts))
    fixed = [p for p in pts if p == move(p)]
    check(fixed == [(0, 0), (1, 2)])
    return fixed


def controls():
    trials, coords = 0, 0
    for n in range(1, 5):
        for s in product(range(n), repeat=n):
            for m in product(range(2), repeat=n):
                for d in range(1, 6):
                    coords += check_graph(s, m, d)
                    trials += 1
    return dict(systems_with_period=trials, coordinates=coords, finite_table=table())


LEAN = r"""import FrontierResearch.Data
import FrontierResearch.Stages
namespace FrontierResearch.SwitchTest
open T Data Data.E
local infixl:70 " ·ₗ " => T.app
local infixl:70 " ⬝ " => E.ap

theorem run3 (e : E) (x y z : Closed) :
    Beta (fn2 (bindE e) ·ₗ x ·ₗ y ·ₗ z)
      (value (consEnv z (consEnv y (consEnv x base))) e) :=
  (Beta.app (use2 _ _ _) .refl).trans (bindApply _ _ _)

def root (W a b : Closed) : Closed := fn2 (bindE
  (c W ⬝ c a ⬝ v 2 ⬝ (c W ⬝ v 0 ⬝ v 1 ⬝ c b)))
def sol (W a b t s : Closed) : Closed := Stages.Y ·ₗ (root W a b ·ₗ t ·ₗ s)

theorem roll (W a b t s : Closed) :
    Beta (sol W a b t s)
      (W ·ₗ a ·ₗ t ·ₗ (W ·ₗ sol W a b t s ·ₗ s ·ₗ b)) := by
  exact (Stages.fixedUnroll _).red.sound.trans
    (run3 (c W ⬝ c a ⬝ v 2 ⬝ (c W ⬝ v 0 ⬝ v 1 ⬝ c b)) t s (sol W a b t s))

theorem two (W a b : Closed)
    (l : ∀ t, Beta (W ·ₗ a ·ₗ t ·ₗ t) a)
    (r : ∀ t, Beta (W ·ₗ t ·ₗ t ·ₗ b) b) : Beta a b := by
  let T := fn (c W ⬝ (c Stages.Y ⬝ (c (root W a b) ⬝ v 0 ⬝ c b)) ⬝ c b ⬝ c b)
  let U := fn (c Stages.Y ⬝ (c (root W a b) ⬝ c a ⬝ v 0))
  let t := point T
  let s := point U
  have ht : Beta t (W ·ₗ sol W a b t b ·ₗ b ·ₗ b) :=
    (pointFixed T).symm.trans (use1 _ _)
  have hs : Beta s (sol W a b a s) :=
    (pointFixed U).symm.trans (use1 _ _)
  have p := (roll W a b t b).trans ((Beta.app .refl ht.symm).trans (l t))
  have ta := ht.trans ((Beta.app (.app (.app .refl p) .refl) .refl).trans (l b))
  have rs : Beta (W ·ₗ sol W a b a s ·ₗ s ·ₗ b) b :=
    (Beta.app (.app (.app .refl hs.symm) .refl) .refl).trans (r s)
  have q := (roll W a b a s).trans ((Beta.app .refl rs).trans (r a))
  have sb := hs.trans q
  exact p.symm.trans ((Beta.app .refl (.app (.app .refl ta) sb.symm)).trans q)
#print axioms two

theorem simple (N a b : Closed)
    (diag : ∀ t, Beta (N ·ₗ t ·ₗ t) b)
    (off : Beta (N ·ₗ a ·ₗ b) a) : Beta a b := by
  let u := c N ⬝ (c N ⬝ c a ⬝ (c N ⬝ c a ⬝ v 2))
    ⬝ (c N ⬝ (c N ⬝ c a ⬝ v 0) ⬝ (c N ⬝ c a ⬝ v 1))
  apply two (fn2 (bindE u)) a b
  · intro t
    have ll : Beta (N ·ₗ a ·ₗ (N ·ₗ a ·ₗ a)) a :=
      (Beta.app .refl (diag a)).trans off
    exact (run3 u a t t).trans
      ((Beta.app (.app .refl ll) (diag (N ·ₗ a ·ₗ t))).trans off)
  · intro t
    exact (run3 u t t b).trans ((Beta.app .refl (.app (.app .refl off) .refl)).trans
      (diag (N ·ₗ a ·ₗ (N ·ₗ a ·ₗ t))))

theorem varying (D P Q M a b j : Closed)
    (diag : ∀ x, Beta (D ·ₗ x ·ₗ x) b)
    (off : Beta (D ·ₗ (P ·ₗ a) ·ₗ (Q ·ₗ a)) a)
    (pb : Beta (P ·ₗ b) j) (qb : Beta (Q ·ₗ b) j)
    (l : ∀ x y, Beta (M ·ₗ x ·ₗ y ·ₗ j ·ₗ j) (P ·ₗ (D ·ₗ x ·ₗ y)))
    (r : ∀ x y, Beta (M ·ₗ j ·ₗ j ·ₗ x ·ₗ y) (Q ·ₗ (D ·ₗ x ·ₗ y))) :
    Beta a b := by
  let w := c M ⬝ (c P ⬝ v 1) ⬝ (c Q ⬝ v 1) ⬝ (c P ⬝ v 0) ⬝ (c Q ⬝ v 0)
  let L := fn2 w
  have la : Beta (L ·ₗ a ·ₗ b) (P ·ₗ a) :=
    (use2 w a b).trans ((Beta.app (.app .refl pb) qb).trans
      ((l _ _).trans (.app .refl off)))
  have lb : Beta (L ·ₗ b ·ₗ a) (Q ·ₗ a) :=
    (use2 w b a).trans ((Beta.app (.app (.app (.app .refl pb) qb) .refl) .refl).trans
      ((r _ _).trans (.app .refl off)))
  let n := c D ⬝ (c L ⬝ v 1 ⬝ v 0) ⬝ (c L ⬝ v 0 ⬝ v 1)
  exact simple (fn2 n) a b (fun t => (use2 n t t).trans (diag (L ·ₗ t ·ₗ t)))
    ((use2 n a b).trans ((Beta.app (.app .refl la) lb).trans off))
#print axioms simple
#print axioms varying
end FrontierResearch.SwitchTest"""


if __name__ == "__main__":
    if sys.argv[1:] == ["--stdin"]:
        print(LEAN)
    elif not sys.argv[1:]:
        print(json.dumps(controls(), sort_keys=True))
    else:
        raise SystemExit("expected no arguments or --stdin")
