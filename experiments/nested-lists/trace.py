"""Finite congruence and substitution controls for nested lists."""
from collections import Counter
from itertools import product, combinations
from functools import reduce
from operator import and_
from pathlib import Path
import json
import runpy
import sys

counts = Counter()


def need(ok, msg):
    if not ok:
        raise AssertionError(msg)


def included(p, q):
    return p & q == p


def diagram(n, theories):
    """Test a finite congruence lattice only once per carrier."""
    top = (1 << (n*n)) - 1
    bit = lambda i, j: 1 << (i*n+j)
    counts["diagrams"] += 1

    def close(m):
        return reduce(and_, (t for t in theories if included(m, t)), top)

    bad_joint = False
    for a, b in combinations(range(n), 2):
        k = bit(a, b)
        p = close(k)
        avoid = [t for t in theories if not t & k]
        maximal = [t for t in avoid if not any(included(t, s) and s != t for s in avoid)]
        m = reduce(and_, maximal, p)
        # Independently compute the same mask directly by adjoining each candidate.
        direct = 0
        for x, y in product(range(n), repeat=2):
            u = bit(x, y)
            if p & u and all(not close(t | u) & k for t in avoid):
                direct |= u
        need(m == direct and m in theories and not m & k, "removal theory")
        need(all(not close(t | m) & k for t in avoid), "failed joint removal")
        counts["pairs"] += 1
        counts["nontrivial"] += int(m != close(0))
        for x, y in product(range(n), repeat=2):
            if m & bit(a, x) and m & bit(b, y):
                counts["transfers"] += 1
                need(close(bit(x, y)) == p, "principal theory changed")
        # Test whether only checking the empty starting theory would suffice.
        weaker = [s for s in avoid if included(s, p)]
        bad_joint |= any(close(s | t) & k for s, t in combinations(weaker, 2))
    counts["joint_failure_if_only_empty_base"] += int(bad_joint)


def partitions(n):
    for labels in product(range(n), repeat=n):
        if any(v > 1 + max(labels[:i], default=-1) for i, v in enumerate(labels)):
            continue
        eqs = [(x, y) for x, y in product(range(n), repeat=2) if labels[x] == labels[y]]
        yield sum(1 << (x*n+y) for x, y in eqs), labels, eqs


def binary(n):
    parts = list(partitions(n))
    seen = set()
    for table in product(range(n), repeat=n*n):
        theories = tuple(mask for mask, l, pairs in parts
                         if all(l[table[x*n+u]] == l[table[y*n+v]]
                                for x, y in pairs for u, v in pairs))
        counts["tables"] += 1
        if theories not in seen:
            diagram(n, theories)
            seen.add(theories)


def unary(n):
    parts = list(partitions(n))
    seen = set()
    maps = list(product(range(n), repeat=n))
    compatible = {f: {mask for mask, l, eqs in parts
                      if all(l[f[x]] == l[f[y]] for x, y in eqs)} for f in maps}
    for f, g in product(maps, repeat=2):
        theories = tuple(sorted(compatible[f] & compatible[g]))
        counts["unary_pairs"] += 1
        if theories not in seen:
            diagram(n, theories)
            seen.add(theories)


base = runpy.run_path(str(Path(__file__).resolve().parents[1] / "regular-separation/probe.py"))
app, lam, one, I, K, omega = (base[k] for k in ("app", "lam", "one", "I", "K", "omega"))
lift = base["old"]["lift"]


def pair(u, v):
    return lam(1, app(0, lift(u, 1), lift(v, 1)))


def traces():
    # Old positions under a literal three-argument tuple instead of a classifier.
    # The term at the recursive call has the final operand z only once.
    succ = lam(3, app(1, app(2, 1, 0)))
    zero = lam(2, 0)
    delta = lam(4, pair(2, pair(1, app(3, 3, app(succ, 2), 1, 0))))
    for key, z in product((I, omega), (K, omega)):
        j = zero
        t = app(delta, delta, j, key, z)
        outer = []
        for _ in range(9):
            for depth in (3, 2, 1, 0):
                t = one(t, (0,)*depth)
                counts["steps"] += 1
            tail = app(delta, delta, app(succ, j), key, z)
            need(t == pair(j, pair(key, tail)), "fixed unfolding")
            outer.append(j)
            displayed = t
            for earlier in reversed(outer[:-1]):
                displayed = pair(earlier, pair(key, displayed))
            need(displayed == unfold(delta, key, z, len(outer)), "whole prefix")
            counts["prefixes"] += 1
            j, t = app(succ, j), tail


def unfold(delta, key, z, n):
    t = app(delta, delta, lam(2, 0), key, z)
    path = ()
    for _ in range(n):
        for depth in (3, 2, 1, 0):
            t = one(t, path + (0,)*depth)
            counts["steps"] += 1
        path += (0, 1, 0, 1)
    return t


def checks():
    for n in (2, 3):
        binary(n)
    unary(4)
    need(counts["joint_failure_if_only_empty_base"], "missing weakened-hypothesis control")
    traces()
    print(json.dumps(counts, sort_keys=True))


STDIN = r"""import FrontierResearch.Equations
namespace FrontierResearch.ParameterTest
open T RawChange.Ground Equations
set_option autoImplicit false
variable {a b u v f : Closed} {R : Rel}

abbrev Plus (R : Rel) (u v : Closed) :=
  Gen (fun x y => R x y ∨ (x = u ∧ y = v))

def Safe (a b u v : Closed) : Prop :=
  Extend a b u v ∧ ∀ R, Theory R → Plus R u v a b → R a b

theorem embed {S : Rel} (h : Theory R) (j : ∀ {x y}, S x y → R x y)
    (e : R u v) {x y} (p : Plus S u v x y) : R x y := by
  refine least h ?_ p
  rintro _ _ (t | ⟨rfl,rfl⟩)
  · exact j t
  · exact e

theorem two {s t p q : Closed} (i : Safe a b u v) (j : Safe a b s t)
    (combine : ∀ r, Theory r → r u v → r s t → r p q) : Safe a b p q := by
  refine ⟨combine _ (generated _) i.1 j.1, ?_⟩
  intro r h k
  apply i.2 r h
  apply j.2 _ (generated _)
  exact embed (generated _) (fun e => .add (.inl (.add (.inl e))))
    (combine _ (generated _) (.add (.inl (.add (.inr ⟨rfl,rfl⟩)))) (.add (.inr ⟨rfl,rfl⟩))) k

theorem safeTheory (a b : Closed) : Theory (Safe a b) where
  base e := ⟨.base e, fun _ h => embed h (fun e => e) (h.base e)⟩
  flip i := two i i (fun _ h e _ => h.flip e)
  chain i j := two i j (fun _ h e t => h.chain e t)
  apply i j := two i j (fun _ h e t => h.apply e t)

theorem transfer (i : Safe a b a u) (j : Safe a b b v) (h : Theory R) :
    R u v ↔ R a b := by
  constructor
  · intro e
    apply i.2 R h
    apply j.2 _ (generated _)
    exact .chain (.add (.inl (.add (.inr ⟨rfl,rfl⟩))))
      (.chain (.add (.inl (.add (.inl e)))) (.flip (.add (.inr ⟨rfl,rfl⟩))))
  · intro e
    have inc {p q} (z : RawChange.Single.Equation a b p q) : R p q := by
      obtain ⟨rfl,rfl⟩ := z
      exact e
    exact h.chain (h.flip (least h inc i.1)) (h.chain e (least h inc j.1))

def Fix (f x : Closed) := Beta (app f x) x

theorem protect (d : ¬ Beta a b)
    (m : ∀ x y, Fix f x → Fix f y → Extend a b x y → Beta x y ∨ Extend x y a b)
    (p : Safe a b u v) (e : Fix f u) (g : Fix f v) : Beta u v := by
  rcases m _ _ e g p.1 with z | z
  · exact z
  apply False.elim
  apply d
  apply p.2 Beta betaTheory
  refine least (generated _) ?_ z
  rintro _ _ ⟨rfl,rfl⟩
  exact .add (.inr ⟨rfl,rfl⟩)

#print axioms safeTheory
#print axioms transfer
#print axioms protect
end FrontierResearch.ParameterTest"""


if __name__ == "__main__":
    if sys.argv[1:] == ["--stdin"]:
        print(STDIN)
    elif not sys.argv[1:]:
        checks()
    else:
        raise SystemExit("usage: trace.py [--stdin]")
