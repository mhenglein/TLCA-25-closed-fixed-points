"""Replay for notes/invariant-levels.md. No external packages."""
from itertools import combinations_with_replacement, product
import json
from pathlib import Path
import runpy
import sys


core = runpy.run_path(str(Path(__file__).resolve().parents[1] / "fixed-descent/control.py"))
app, lam, run, check = (core[k] for k in ("app", "lam", "run", "check"))
I, K, omega, tag = (core[k] for k in ("I", "K", "omega", "tag"))


def reductions():
    q = lam(3, 0)
    bits = (K, lam(2, 0))
    neg = lam(1, app(0, bits[1], bits[0]))

    def state(j, payload, value):
        return lam(1, app(0, tag(j), payload, value))

    def half(j, payload):
        # d t r are 2,1,0 in the enclosed state.
        return lam(2, app(1, 1, state(j, payload, app(neg, app(1, q))), I))

    calls = 0
    for j, left, right, bit in product(range(5), (I, omega), (I, omega), range(2)):
        e, f = half(j, left), half(j, right)
        start = app(e, f, state(j, right, bits[bit]))
        mid = run(start, (0,), ())
        loc = (0, 1, 0, 1)
        project = loc + (1,)
        end = run(mid, project, project+(0, 0), project+(0,), project,
                  loc, loc+(0,), loc)
        check(end == app(f, f, state(j, left, bits[1-bit]), I))
        calls += 1
    d = lam(2, app(1, 1, 0, I))
    for v in (I, omega, *bits):
        u = app(d, d, v)
        check(run(u, (0,), ()) == app(u, I))
    return calls


# Variables 0 and 1. Old references 2 and 3 are in one orbit
# one unit apart. Reference 4 denotes a different orbit.
old = [(0, 0), (0, 1), (1, 0)]
atoms = [(a, b, weight) for a, b in combinations_with_replacement(range(5), 2)
         for weight in (-1, 0, 1)]


def forest(equations):
    # Work without querying which old names agree.
    group = [{v: 0} for v in range(5)]
    for a, b, weight in equations:
        # value(a) = value(b) + weight.
        left, right = group[a], group[b]
        if left is right or (max(left) >= 2 and max(right) >= 2):
            continue
        off = left[a] - right[b] - weight
        full = dict(left)
        full.update({k: v + off for k, v in right.items()})
        for k in full:
            group[k] = full
    answer = []
    for v in range(2):
        tree = group[v]
        root = max(tree)
        orbit, pos = old[root-2] if root >= 2 else (2+root, 0)
        answer.append((orbit, pos+tree[v]-tree[root]))
    return answer + old


def holds(values, atom):
    i, j, k = atom
    x, y = values[i], values[j]
    return x == (y[0], y[1]+k)


def tables():
    # Independent oracle by assignments in four short intervals. It
    # suffices here to test tables for which the oracle finds a model.
    points = list(product(range(4), range(-4, 5)))
    oracle = [0] * len(atoms)
    for bit, pair in enumerate(product(points, repeat=2)):
        for k, atom in enumerate(atoms):
            if holds(list(pair)+old, atom):
                oracle[k] |= 1 << bit
    ok = negs = 0
    for triple in product(range(len(atoms)), repeat=3):
        i, j, k = triple
        models = oracle[i] & oracle[j] & oracle[k]
        if not models:
            continue
        eq = [atoms[u] for u in triple]
        values = forest(eq)
        check(all(holds(values, atom) for atom in eq))
        ok += 1
        for u, atom in enumerate(atoms):
            if models & ~oracle[u]:
                check(not holds(values, atom))
                negs += 1
    return dict(ordered_triples=len(atoms)**3, witnessed=ok, inequations=negs)


LEAN = r"""import Std
namespace Shortest
variable {X : Type}

inductive Walk (R : X → X → Prop) : Nat → X → X → Prop where
  | nil (x : X) : Walk R 0 x x
  | snoc {n : Nat} {x y z : X} (p : Walk R n x y) (h : R y z) : Walk R (n+1) x z

variable {R : X → X → Prop} {P Z : Nat → X → Prop} {N : Nat}

structure Labels (R : X → X → Prop) (P Z : Nat → X → Prop) (N : Nat) : Prop where
  inside : ∀ {i x}, P i x → Z i x
  distinct : ∀ {i j x}, Z i x → Z j x → i = j
  advance : ∀ {i x y}, Z i x → R x y → Z i y ∨ (i < N ∧ P (i+1) y)

theorem bound (h : Labels R P Z N) {i m : Nat} {x y : X}
    (start : Z i x) (p : Walk R m x y) :
    ∃ j, j ≤ i+m ∧ Z j y ∧ (i+m = j → 0 < m → P j y) := by
  induction p with
  | nil => exact ⟨i, by omega, start, by omega⟩
  | @snoc n x u v _ step ih =>
    obtain ⟨j, bj, zj, _⟩ := ih start
    rcases h.advance zj step with same | ⟨_, nxt⟩
    · exact ⟨j, by omega, same, by omega⟩
    · exact ⟨j+1, by omega, h.inside nxt, fun _ _ => nxt⟩

theorem geodesic (h : Labels R P Z N) {a b x : X} {j k : Nat}
    (ha : Z 0 a) (hb : Z N b) (left : Walk R j a x) (right : Walk R k x b) :
    N ≤ j+k ∧ (j+k = N → 0 < j → P j x) := by
  obtain ⟨i, bi, zi, pin⟩ := bound h ha left
  obtain ⟨t, bt, zt, _⟩ := bound h zi right
  have eq := h.distinct zt hb
  refine ⟨by omega, ?_⟩
  intro e pos
  have ij : i = j := by omega
  subst i
  exact pin (by omega) pos

#print axioms geodesic
end Shortest"""


if __name__ == "__main__":
    if sys.argv[1:] == ["--stdin"]:
        print(LEAN)
    elif not sys.argv[1:]:
        print(json.dumps(dict(calls=reductions(), **tables()), sort_keys=True))
    else:
        raise SystemExit("usage: replay.py [--stdin]")
