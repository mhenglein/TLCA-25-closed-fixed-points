"""Deterministic finite controls and two Lean checks for delayed names."""
from itertools import combinations, product
import json
from pathlib import Path
from runpy import run_path
import sys

LEAN = r'''import FrontierResearch.Recurrence
namespace FrontierResearch.DelayedNames
open T Factor Recurrence BohmView BohmSeed Bohm
set_option autoImplicit false

theorem openCross (m : T Bool) (X Y W : Closed)
    (a : Beta (sub (fun i => if i then var true else closedIn X) m) (closedIn W))
    (b : Beta (sub (fun i => if i then closedIn Y else var false) m) (closedIn W)) :
    Beta m (closedIn W) := by
  let s : Bool → T Bool := fun i => if i then var true else closedIn X
  let t : Bool → T Bool := fun i => if i then closedIn Y else var false
  have l := Mask.inst false s m (by intro i d; cases i <;> first | contradiction | rfl)
  have r := Mask.inst true t m (by intro i d; cases i <;> first | contradiction | rfl)
  obtain ⟨_,u,_,p⟩ := pullClosed l a
  obtain ⟨_,v,_,q⟩ := pullClosed r b
  obtain ⟨_,d,e⟩ := u.confluent v
  obtain ⟨P,h⟩ := pushClosed p d
  obtain ⟨Q,k⟩ := pushClosed q e
  have eq := fillUnique (s := T.var) (t := s) P Q h k (by decide)
    (fun x => nomatch x) (fun x => nomatch x) (fun x => nomatch x)
  rw [subId] at eq
  have c := (u.trans d).map (f := sub s) (fun z => z.subst (fun _ => .refl _))
  apply (u.trans d).sound.trans
  rw [eq]
  exact c.sound.symm.trans a

variable {D X E : Type} (mul : D → D → D)
local infixl:70 " ⋆ " => mul

theorem fitThree (z : D) (p : E → X → D) (u : X → D) (s : X → Prop)
    (g h : X) (kh : s h)
    (assoc : ∀ a b c, a ⋆ b ⋆ c = a ⋆ (b ⋆ c))
    (comm : ∀ a b, a ⋆ b = b ⋆ a)
    (zero : ∀ a, z ⋆ a = z)
    (cancel : ∀ a b c, a ≠ z → a ⋆ b = a ⋆ c → b = c)
    (safe : ∀ i, p i g ≠ z)
    (indep : ∀ i j, p i g ⋆ p j h = p j g ⋆ p i h → i = j)
    (fit : ∀ x, s x → ∃ a i, u g = a ⋆ p i g ∧ u h = a ⋆ p i h ∧ u x = a ⋆ p i x) :
    ∃ a i, ∀ x, s x → u x = a ⋆ p i x := by
  obtain ⟨a,i,f,k,_⟩ := fit h kh
  refine ⟨a,i,fun x d => ?_⟩
  obtain ⟨b,j,m,n,e⟩ := fit x d
  have c := f.symm.trans m
  have r := k.symm.trans n
  have az : a = z ↔ u g = z := by
    constructor
    · intro eq; rw [f,eq,zero]
    · intro eq
      apply cancel (p i g) _ _ (safe i)
      rw [comm _ a,comm _ z,zero,← f,eq]
  have bz : b = z ↔ u g = z := by
    constructor
    · intro eq; rw [m,eq,zero]
    · intro eq
      apply cancel (p j g) _ _ (safe j)
      rw [comm _ b,comm _ z,zero,← m,eq]
  by_cases eq : u g = z
  · rw [e,az.mpr eq,bz.mpr eq,zero,zero]
  have equal : i = j := by
    apply indep
    apply cancel a _ _ (fun eq' => eq (az.mp eq'))
    calc
      _ = a ⋆ p i g ⋆ p j h := (assoc _ _ _).symm
      _ = b ⋆ p j g ⋆ p j h := by rw [c]
      _ = b ⋆ p j h ⋆ p j g := by rw [assoc,comm (p j g),← assoc]
      _ = a ⋆ p i h ⋆ p j g := by rw [r]
      _ = _ := by rw [assoc,comm (p i h)]
  subst j
  have ab : a = b := by
    apply cancel (p i g) _ _ (safe i)
    rw [comm _ a,comm _ b,c]
  rw [e,ab]

#print axioms openCross
#print axioms fitThree
end FrontierResearch.DelayedNames'''


def need(test):
    if not test:
        raise AssertionError("unexpected finite comparison")


def streams():
    source = Path(__file__).resolve().parents[1] / "fixed-descent" / "control.py"
    d = run_path(str(source))
    app, lam, named, steps = (d[k] for k in ("app", "lam", "named_step", "steps"))
    identity, k, omega = (d[key] for key in ("I", "K", "omega"))
    # F=I, R=K, Q=I. Only closed terms are installed as wing labels.
    def wing(a):
        return lam(7, app(0, app(6, 6, a, *[identity] * 4, k, identity)))

    def seed(a, b):
        return app(wing(a), wing(b))

    def scott(t):
        return lam(2, app(0, d["lift"](t, 2)))

    # A small normal-at-n printer that puts a literal seven-binder seed in a cell.
    pr = app(0, identity, (identity,), wing(identity), wing(identity))
    gen = lam(2, app(omega, pr, app(1, 1, scott(0))))
    stream = app(gen, gen, k)
    ordinary = app(omega, stream, identity)
    twin = app(omega, stream, k)
    mixed = seed(ordinary, twin)
    opened = next(value for p, value in steps(mixed) if not p)
    need(opened == named(mixed, ()) == lam(6, app(0, app(
        seed(twin, twin), ordinary, *[identity] * 4, k, identity))))

    def spine(x):
        args = []
        while isinstance(x, tuple) and len(x) == 2:
            args.append(x[1])
            x = x[0]
        return x, args[::-1]

    def old_slots(x, b, path=()):
        if x == app(gen, gen, b):
            return []
        hd, xs = spine(x)
        if len(xs) == 1 and xs[0] == b and isinstance(hd, tuple) and len(hd) == 1:
            v = hd[0]
            need(isinstance(v, tuple) and len(v) == 2 and v[0][0] == omega)
            return [path+(0, 0, 0, 1)] + old_slots(v[1], scott(0), path+(0, 0, 1))
        need(isinstance(x, tuple) and len(x) == 2 and x[0][0] == omega)
        return [path+(0, 1)] + old_slots(x[1], scott(b), path+(1,))

    def get(x, p):
        for i in p:
            x = x[i]
        return x

    def edit(x, p):
        if not p:
            return 11
        i = p[0]
        return x[:i] + (edit(x[i], p[1:]),) + x[i+1:]

    def binders(x):
        j = 0
        while isinstance(x, tuple) and len(x) == 1:
            j += 1
            x = x[0]
        return j

    # Include arbitrary old cells, one with a fresh variable under a pending binder.
    nested = app(omega, mixed, app(gen, gen, scott(k)))
    need((0, 1) in old_slots(nested, k))
    old_slots(edit(nested, (0, 1)), k)
    initial = {stream, app(omega, seed(k, identity), app(gen, gen, scott(k))),
               app((app(omega, app(0, seed(k, identity)), app(gen, gen, scott(0))),), k)}
    frontier, seen = initial, set()
    nsteps = nedit = pending = 0
    depth = 6
    for _ in range(depth):
        seen |= frontier
        nxt = set()
        for x in frontier:
            slots = old_slots(x, k)
            pending += any(p[-4:] == (0, 0, 0, 1) for p in slots)
            for p, y in steps(x):
                need(named(x, p) == y)
                nsteps += 1
                old_slots(y, k)
                if binders(get(x, p)[0]) == 7:
                    need(any(p[:len(q)] == q for q in slots))
                    old_slots(edit(x, p), k)
                    nedit += 1
                nxt.add(y)
        frontier = nxt - seen
    need(nedit and pending)
    return {"depth": depth, "states_including_last": len(seen | frontier),
            "pending_sources": pending, "contractions": nsteps, "seed_edits": nedit}


def closures():
    # Compare forward saturation to intersection of every admissible partition.
    names = range(3)
    parts = [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (0, 1, 2)]
    ordered = list(product(names, repeat=2))
    rows = list(product(names, repeat=3))
    swaps = [(i, j, i, j) for i, j in ordered] + [(i, j, j, i) for i, j in ordered]
    tests = added = 0
    for l, r in product(rows, repeat=2):
        x, y, u = l
        a, b, v = r
        for bits in product((0, 1), repeat=3):
            edges = [e for e, bit in zip(combinations(names, 2), bits) if bit]
            tab = list(names)
            todo = edges[:]
            while todo:
                f, g = todo.pop()
                if tab[f] != tab[g]:
                    tab = [tab[f] if i == tab[g] else i for i in tab]
                if tab[x] == tab[a] and tab[y] == tab[b] and tab[u] != tab[v]:
                    todo.append((u, v))
            # Congruence can fire even for empty input equalities.
            if tab[x] == tab[a] and tab[y] == tab[b] and tab[u] != tab[v]:
                tab = [tab[u] if i == tab[v] else i for i in tab]
            valid = [p for p in parts if all(p[f] == p[g] for f, g in edges)
                     and (p[x] != p[a] or p[y] != p[b] or p[u] == p[v])]
            for i, j in ordered:
                need((tab[i] == tab[j]) == all(p[i] == p[j] for p in valid))
            for i, j, t, z in swaps:
                need(tab[t] != tab[i] or tab[z] == tab[j])
            added += any(all(p[u] == p[v] for p in valid)
                         and p0[u] != p0[v] for p0 in parts
                         if all(p0[f] == p0[g] for f, g in edges))
            tests += 1
    return {"prefixes": tests, "forced_new_answer_equality": added,
            "swap_comparisons": tests * len(swaps)}


def formulae():
    # Two pairs of disjoint test letters, and a fifth independent factor.
    coeffs = [None] + list(product(range(2), repeat=5))
    degrees = list(product(range(4), repeat=2))
    formulas = list(product(coeffs, degrees))

    def at(f, which):
        c, (i, j) = f
        if c is None:
            return None
        p = (i, j, 0, 0, 0) if which == 0 else (0, 0, i, j, 0)
        return tuple(x+y for x, y in zip(c, p))

    seen, unique = set(), {}
    for f in formulas:
        a, b = at(f, 0), at(f, 1)
        seen.add(a)
        if (a, b) in unique:
            need(f[0] is None and unique[a, b][0] is None)
        unique[a, b] = f
    need(len(seen) < len(unique))
    return {"formulas": len(formulas), "distinct_first_hits": len(seen),
            "distinct_paired_hits": len(unique)}


if __name__ == "__main__":
    if sys.argv[1:] == ["--stdin"]:
        print(LEAN)
    else:
        need(len(sys.argv) == 1)
        print(json.dumps({"stream": streams(), "ground_closure": closures(),
                          "monomial": formulae()}, sort_keys=True, indent=2))
