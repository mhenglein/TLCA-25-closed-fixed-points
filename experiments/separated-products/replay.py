"""Focused checks. No proof or refutation of the closed fixed-point count."""
from collections import Counter
from itertools import combinations_with_replacement, product
import json
from pathlib import Path
from runpy import run_path
import sys


LEAN = r"""import FrontierResearch.OpenFixedEquations.Compact
import FrontierResearch.OpenFixedEquations.Generic

namespace FrontierResearch.SeparatedProducts
open T Factor BohmSeed Bohm Recurrence Probes OpenFixedEquations
  OpenFixedEquations.Engine
set_option autoImplicit false
local infixl:70 " ·ₗ " => T.app
variable {I : Type} {F a b g : Closed}
abbrev O := T (Option Empty)

def values (F : Closed) (d : I → Closed) (m : T I) : O :=
  sub (fun i => solve (direct F) (closedIn (d i) ·ₗ var none)) m

theorem atSolution {d : I → Closed} {m : T I} (fa : Fixed F a)
    (e : Beta (Generic.test (direct F) (closedIn g ·ₗ var none : O))
      (Generic.test (direct F) (values F d m))) :
    Beta (g ·ₗ a) (sub (fun i => solve (direct F) (d i ·ₗ a)) m) := by
  have h : Generic.Solution (direct F) a := by
    have f := directWorks F a
    rw [closedSelf] at f
    exact f.trans fa
  have t := Generic.transfer e h Empty.elim
  simp only [values,subSub,sub,closedSub,closedSelf,solveSub,Generic.extend] at t
  exact t

theorem noRecovery (d : I → Closed) (m : T I)
    (finite : ¬ Infinite F) (fa : Fixed F a) (fb : Fixed F b)
    (separate : ¬ Beta (g ·ₗ a) (g ·ₗ b)) :
    ¬ Beta (Generic.test (direct F) (closedIn g ·ₗ var none : O))
      (Generic.test (direct F) (values F d m)) := by
  intro e
  have z := betaSub (s := fun i => solve (direct F) (d i ·ₗ a))
    (t := fun i => solve (direct F) (d i ·ₗ b))
    (fun _ => Compact.same (directWorks F) finite _ _) m
  exact separate ((atSolution fa e).trans (z.trans (atSolution fb e).symm))

#print axioms noRecovery
end FrontierResearch.SeparatedProducts
"""


def controls():
    lib = run_path(str(Path(__file__).resolve().parents[1] / "regular-separation/probe.py"))
    app, lam, head, one, need, I, K, omega = (
        lib[k] for k in "app lam head one need I K omega".split())
    lift = lib["old"]["lift"]
    key = lam(2, app(0, 1))
    d = lam(3, app(1, app(2, 2, 1, app(1, 0))))

    def packet(f, v):
        half = lam(3, app(0, app(2, 2, lift(v, 3), key, f)))
        return app(half, half, v, key, f)

    tags = (0, app(0, omega), app(omega, 0), I, omega)
    programs = (I, K, omega, key, app(omega, I))
    records = Counter()
    for f in programs:
        s = lam(1, packet(f, 0))
        for v in tags:
            u = packet(f, v)
            need(head(app(s, v), 1) == u, "supply tag")
            need(head(u, 5) == app(f, u), "A140 equation")
            q = app(d, d, s, v)
            q1 = app(d, d, s, app(s, v))
            need(head(q, 3) == app(s, q1), "shifted recursion")
            # A step in the last argument before the supply.
            inner = app(I, v)
            raw = app(d, d, s, inner)
            early = head(one(raw, (1,)), 3)
            late = one(head(raw, 3), (1, 1, 1))
            need(early == late == app(s, q1), "supply commutation")
            records["packet_and_shift"] += 1

    for h, e, w in product(programs, repeat=3):
        t = app(omega, omega)
        j = lambda f: lam(1, app(w, app(t, app(f, 0))))
        k = lam(1, app(h, app(e, 0)))
        l = lam(2, app(1, app(e, 0)))
        left = one(head(app(l, j(h)), 1), (0,))
        right = one(j(k), (0, 1, 1))
        need(left == right, "precomposition")
        a = lam(1, w)
        need(one(head(app(l, a), 1), (0,)) == a, "constant anchor")
        records["open_factor"] += 1
    return records


def words():
    # Three raw stream tags, including two with exactly the same finite data.
    streams = ((0, 1, 2, 0), (0, 1, 2, 0), (2, 0, 1, 0))
    cap = 4
    atoms = [(v,) for v in range(3)] + list(product(range(3), repeat=2))
    ws = [w for n in range(3) for w in combinations_with_replacement(atoms, n)]

    def choices(a):
        if len(a) == 1:
            return [(a,)]
        h, i = a
        result = []
        prefix = []
        for j in range(i, cap + 1):
            result.append(tuple(prefix + [(h, j)]))
            if j < cap:
                prefix.append((streams[h][j],))
        return result

    # Independent expansions of each occurrence, with possibly unequal stops.
    def expansions(w):
        for pieces in product(*(choices(a) for a in w)):
            yield Counter(a for piece in pieces for a in piece)

    def simultaneous(w):
        row = Counter()
        for a in w:
            if len(a) == 1:
                row[a] += 1
            else:
                h, i = a
                row.update((v,) for v in streams[h][i:cap])
                row[h, cap] += 1
        return row

    forms = {w: list(expansions(w)) for w in ws}
    last = {w: simultaneous(w) for w in ws}
    count = Counter()
    for u, v in product(ws, repeat=2):
        match = any(a <= b for a in forms[u] for b in forms[v])
        if match != (last[u] <= last[v]):
            raise AssertionError((u, v))
        count["comparisons"] += 1
        count["hits"] += int(match)
        if match and len(u) == len(v) == 1 and len(u[0]) == 2:
            f, i = u[0]
            if len(v[0]) != 2 or v[0][0] != f or v[0][1] > i:
                raise AssertionError("tail comparison")
    # Support plus length forgets an actual multiplicity.
    def observe(xs):
        return set(xs), len(xs)
    if observe("aab") != observe("abb") or observe("ab") == observe("bb"):
        raise AssertionError("noncancellative control")
    return count


if __name__ == "__main__":
    if sys.argv[1:] == ["--stdin"]:
        print(LEAN, end="")
    else:
        print(json.dumps(dict(controls=controls(), words=words()), sort_keys=True))
