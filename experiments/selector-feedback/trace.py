"""Finite score and graph tests for the two-anchor gates. --stdin emits Lean."""
from collections import Counter
from itertools import product
import json
import sys

if __name__ == "__main__" and sys.argv[1:] == ["--stdin"]:
    print("""import FrontierResearch.Injective
namespace FrontierResearch.TableGraph
open T Factor
set_option autoImplicit false
local infixl:70 " ·ₗ " => T.app
variable {C V N : Type}
abbrev Table (C : Type) := C → C → C
abbrev Cell (C V : Type) := Sum C V

inductive Exp (C N : Type) where
  | name : N → Exp C N
  | anchor : C → Exp C N
  | gate : Table C → Exp C N → Exp C N → Exp C N

structure Signature (C : Type) where
  a : C → Closed
  g : Table C → Closed
  onA : ∀ t x y, Beta (g t ·ₗ a x ·ₗ a y) (a (t x y))

structure Pattern (C V N : Type) where
  input : N → Cell C V
  tab : V → Table C
  lhs : V → Cell C V
  rhs : V → Cell C V

variable {s : Signature C} {p : Pattern C V N}

def eval (s : Signature C) (ρ : N → Closed) : Exp C N → Closed
 | .name n => ρ n
 | .anchor i => s.a i
 | .gate t f g => s.g t ·ₗ eval s ρ f ·ₗ eval s ρ g

inductive Has (p : Pattern C V N) : Exp C N → Cell C V → Prop where
 | name n : Has p (.name n) (p.input n)
 | anchor i : Has p (.anchor i) (.inl i)
 | hit {x y i j} (t : Table C) : Has p x (.inl i) → Has p y (.inl j) →
     Has p (.gate t x y) (.inl (t i j))
 | ext {x y} (v : V) : Has p x (p.lhs v) → Has p y (p.rhs v) →
     Has p (.gate (p.tab v) x y) (.inr v)

structure Model (s : Signature C) (p : Pattern C V N) where
  val : Cell C V → Closed → Closed
  a : ∀ i t, val (.inl i) t = s.a i
  row : ∀ i t, Beta (s.g (p.tab i) ·ₗ val (p.lhs i) t ·ₗ val (p.rhs i) t)
    (val (.inr i) t)
  sep : ∀ i j t, Beta (val i t) (val j t) → i = j
  tag : ∀ v t u, Beta (val (.inr v) t) (val (.inr v) u) → Beta t u

variable (m : Model s p)
def read (t : Closed) (n : N) := m.val (p.input n) t

theorem value (t : Closed) {x : Exp C N} {i} (h : Has p x i) :
    Beta (eval s (read m t) x) (m.val i t) := by
  induction h with
  | name => exact .refl
  | anchor j => rw [m.a]; exact .refl
  | @hit x y i j u _ _ hx hy =>
      rw [m.a] at hx hy ⊢
      exact (Beta.app (.app .refl hx) hy).trans (s.onA u i j)
  | ext v _ _ hx hy =>
      exact (Beta.app (.app .refl hx) hy).trans (m.row v t)

theorem compare (t : Closed) {x y : Exp C N} {i j} (a : Has p x i) (b : Has p y j) :
    Beta (eval s (read m t) x) (eval s (read m t) y) ↔ i = j := by
  constructor
  · intro q
    exact m.sep _ _ t (((value m t a).symm.trans q).trans (value m t b))
  · rintro rfl
    exact (value m t a).trans (value m t b).symm

theorem outside {x : Exp C N} {v : V} (a : Has p x (.inr v))
    (live : ∀ i, (∃ w, p.lhs i = .inr w) ∨ ∃ w, p.rhs i = .inr w) :
    ∃ n w, p.input n = .inr w := by
  generalize h : Sum.inr v = z at a
  induction a generalizing v with
  | name n => exact ⟨n,v,h.symm⟩
  | anchor => cases h
  | hit => cases h
  | ext i _ _ hx hy =>
    rcases live i with ⟨w,e⟩ | ⟨w,e⟩
    · exact hx e.symm
    · exact hy e.symm

theorem inject {x : Exp C N} {v : V} (a : Has p x (.inr v))
    (live : ∀ i, (∃ w, p.lhs i = .inr w) ∨ ∃ w, p.rhs i = .inr w) :
    ∃ n, ∀ t u, Beta (read m t n) (read m u n) → Beta t u := by
  obtain ⟨n,w,h⟩ := outside a live
  exact ⟨n,fun t u => by simp only [read,h]; exact m.tag w t u⟩

#print axioms compare
#print axioms inject
end FrontierResearch.TableGraph""")
    raise SystemExit

stats = Counter()
colors = (0, 1)
anchors = list(product(colors, repeat=2))
tables = list(product(colors, repeat=4))


def need(test, why):
    if not test:
        raise AssertionError(why)


def inner(i, j, x, y):
    data = Counter([("box", j), ("test", i, x, y)])
    data[("test", i, *anchors[i])] -= 1
    return tuple(sorted(((k, v) for k, v in data.items() if v), key=repr))


def signatures():
    # P simulates a productive description. Extra tags have two positions each.
    sample = [0, 1, "P", "s0", "s1", "t0", "t1"]
    labels = {i: 0 if i == "P" else i for i in sample}
    inners, outers = {}, {}
    for a, b in product(sample, repeat=2):
        x, y = labels[a], labels[b]
        for i, j in product(range(4), colors):
            score = inner(i, j, x, y)
            if (x, y) == anchors[i]:
                val = ("good", j)
                need(score == ((("box", j), 1),), "failed match")
            else:
                val = ("bad",) if (x, y) in anchors else ("extra", i, j, x, y)
                need(min(v for _, v in score) == -1, "no debt")
            need(inners.setdefault(score, val) == val, "inner conflict")
            stats["inner_readings"] += 1
        for t in tables:
            row = [inners[inner(i, j, x, y)] for i, j in enumerate(t)]
            score = Counter(row)
            score[("bad",)] -= 3
            key = frozenset((k, v) for k, v in score.items() if v)
            if (x, y) in anchors:
                expected = ("good", t[2*x+y])
                need(key == {(expected, 1)}, "wrong finite table")
                stats["table_hits"] += 1
            else:
                need(len(key) == 5 and score[("bad",)] == -3, "outside J")
                expected = (t, x, y)
                stats["outside_rows"] += 1
            need(outers.setdefault(key, expected) == expected, "outer conflict")
    stats["distinct_outer_scores"] = len(outers)


def partitions(n):
    # Anchors at positions 0,1. Variable positions 2,3.
    if n == 2:
        yield (0, 1)
    else:
        for prefix in partitions(n - 1):
            for k in range(max(prefix)+2):
                yield prefix + (k,)


def allows(terms, cells):
    # Conditions in section 7, evaluated on every total partition.
    rows = []
    for out, (t, a, b) in zip(cells[4:], terms):
        x, y = cells[a], cells[b]
        if x < 2 and y < 2:
            if out != t[2*x+y]:
                return False
        else:
            if out < 2:
                return False
            for z, h, l, r in rows:
                if (out == z) != ((t, x, y) == (h, l, r)):
                    return False
            rows.append((out, t, x, y))
    return True


def direct(terms):
    # Construct a partial binary algebra incrementally from an assignment.
    # Every new non-anchor output can be any unused vertex or a new one.
    def grow(v, fn):
        idx = len(v)-4
        if idx == len(terms):
            yield v
            return
        t, a, b = terms[idx]
        x, y = v[a], v[b]
        key = (t, x, y)
        if max(x, y) < 2:
            yield from grow(v+(t[2*x+y],), fn)
        elif key in fn:
            yield from grow(v+(fn[key],), fn)
        else:
            for node in range(2, max(v)+2):
                if node not in fn.values():
                    yield from grow(v+(node,), {**fn, key: node})

    for x in range(3):
        for y in range(max(3, x+2)):
            yield from grow((0, 1, x, y), {})


def graphs():
    candidates = list(partitions(6))
    # Pairs of diagonal equations, two-cycles, same and opposite inputs,
    # and an expression used as the argument of the next.
    for t, u in product(tables, repeat=2):
        for first, second in [((2, 2), (2, 2)), ((2, 2), (3, 3)), ((2, 3), (2, 3)),
                              ((2, 3), (3, 2)), ((2, 3), (4, 3)), ((1, 2), (4, 0))]:
            terms = [(t, *first), (u, *second)]
            result = {v for v in candidates if allows(terms, v)}
            need(result == set(direct(terms)), "partition disagreement")
            stats["partitions"] += len(candidates)
            stats["consistent"] += len(result)
            stats["systems"] += 1
            if first == second == (2, 2):
                common = {v[2] for v in result if v[2] == v[4] == v[5]}
                expected = {i for i in colors if t[3*i] == i == u[3*i]}
                if t == u:
                    expected.add(2)
                need(common == expected, "joint fixed test")
                stats["finite_" + str(len(common)) if t != u else "infinite"] += 1
            if first == (2, 2) and second == (3, 3) and t == u:
                # A strict two-cycle must have an outside realization too.
                need(any(x == q and y == p and x != y and min(x, y) >= 2
                         for _, _, x, y, p, q in result), "forbidden cycle")
                stats["proper_cycles"] += 1


if __name__ == "__main__":
    signatures()
    graphs()
    print(json.dumps(stats, sort_keys=True, indent=2))
