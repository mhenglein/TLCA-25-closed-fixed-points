"""Literal tests and Lean stdin for the Ω quotient and the failed transfer."""
from collections import Counter
from itertools import product
import json
from pathlib import Path
from runpy import run_path
import sys

LEAN = r'''import FrontierResearch

namespace FrontierResearch.ErasedOperator
open T
set_option autoImplicit false
variable {A : Type}

def i : T A := lam (var none)
def delta : T A := lam (app (var none) (var none))
def om : T A := app delta delta
def b : T A := lam (lam (app om
  (app (app (var none) (app (var (some none)) i)) (var none))))
def c : T A := lam (lam (lam (app om
  (app (app (app (var none) (app (var (some (some none))) i)) i) (var none)))))
def k : T A := lam (lam (lam (lam (app om
  (let d := var none
   let s := var (some none)
   let r := var (some (some none))
   let u := var (some (some (some none)))
   let inner := app (app (app s u) i) s
   let outer := app (app r inner) r
   app (app (app (app d outer) r) s) d)))))
def cellT (v : T A) := app (app b v) b
def cellS (v : T A) := app (app (app c v) i) c
def cellH (v : T A) := app (app (app (app k v) b) c) k

theorem advanceT (v : A) :
    Beta (cellT (var v)) (app om (cellT (app (var v) i))) :=
  .trans (.app .root .refl) .root

theorem advanceS (v : A) :
    Beta (cellS (var v)) (app om (cellS (app (var v) i))) :=
  .trans (.app (.app .root .refl) .refl) (.trans (.app .root .refl) .root)

theorem advanceH (v : A) :
    Beta (cellH (var v)) (app om (cellH (cellT (cellS (var v))))) :=
  .trans (.app (.app (.app .root .refl) .refl) .refl)
    (.trans (.app (.app .root .refl) .refl) (.trans (.app .root .refl) .root))

inductive Bit where | first | second
open Bit

def push : Bit → Bit → Nat → Nat
  | first, first, 0 => 0
  | second, second, 0 => 0
  | _, _, n => n+1

def score : Bit → Nat → Int
  | second, 0 => -1
  | _, n => n

theorem add (v : Bit) (n : Nat) :
    score v (push first v (push second v n)) = score v n + 2 := by
  cases v <;> cases n <;> simp only [push,score] <;> omega

theorem noReturn (v : Bit) (n d m : Nat) (hm : 0 < m) :
    score v n - 2 * (d : Int) ≠ score v n - 2 * ((d : Int) + m) := by
  omega

#print axioms advanceH
#print axioms advanceT
#print axioms advanceS
#print axioms add
#print axioms noReturn
end FrontierResearch.ErasedOperator
'''

root = Path(__file__).resolve().parents[2]
lib = run_path(str(root / "experiments/printed-answers/trace.py"))
app, encode, bind, need, one, redex, I, om = (
    lib[x] for x in ("app", "encode", "bind", "need", "one", "redex", "I", "omega"))
counts = Counter()


def advance(t, length, pos=()):
    for _ in range(length):
        u, p = t, pos
        for i in pos:
            u = u[i]
        while not redex(u):
            need(isinstance(u, tuple) and len(u) == 2, "no head redex")
            u, p = u[0], p+(0,)
        t = one(t, p)
        counts["individual steps checked also with names"] += 1
    return t


def half(args, entries):
    return encode(bind((*args, "d"), app(om, app("d", *entries, "d"))))


def name(k):
    b = half(tuple(range(k)), (I,)*k)
    return app(b, *((I,)*k), b)


b = half(("u",), (app("u", I),))
c = half(("u", "w"), (app("u", I), I))
k = half(("u", "r", "s"),
         (app("r", app("s", "u", I, "s"), "r"), "r", "s"))


def tcell(v):
    return app(b, v, b)


def scell(v):
    return app(c, v, I, c)


def hcell(v):
    return app(k, v, b, c, k)


def updates():
    d = encode(bind(("d", "t"), app(om, app("d", "d", "t"))))
    extra = app(d, d, om)
    need(advance(extra, 2) == app(om, extra), "outside name")
    for j in range(7):
        x = name(j)
        need(advance(x, j+1) == app(om, x), "name")
    for v in [extra, *map(name, range(5)), I, om]:
        for cell, cost, move in ((tcell, 2, lambda x: app(x, I)),
                                 (scell, 3, lambda x: app(x, I)),
                                 (hcell, 4, lambda x: tcell(scell(x)))):
            u, s = cell(v), v
            for j in range(5):
                u = advance(u, cost, (1,)*j)
                s = move(s)
                w = cell(s)
                for _ in range(j+1):
                    w = app(om, w)
                need(w == u, "cell trajectory")
                counts["nested state checks"] += 1


def words():
    for base in "TS":
        def rank(w):
            w = w.rstrip(base)
            return -1 if base == "S" and not w else len(w)

        for n in range(10):
            for letters in product("TS", repeat=n):
                w = "".join(letters)
                need(rank("TS"+w) == rank(w)+2, "score increment")
                need(rank(w+base) == rank(w), "change inside the base")
                counts["words with base"] += 1
    need(len("TS".rstrip("S")) != 2, "naive length control")


def raw():
    # The level-zero front and back with constant I, and a literal guard.
    zero = bind(("u", "v"), "v")
    succ = bind(("u", "v"), app("u", app("t", "u", "v")))
    terminal = lambda t: app("g", "f", "g", t)
    child = lambda arg: app("f", "f", "g", succ, arg, terminal(succ))
    f = bind(("f", "g", "t", "y", "z"),
             app("f", "f", "g", "t", app("a", I), app(child("y"), "z")))
    g = bind(("f", "g", "t"),
             app(child(app("a", I)), terminal("t")))
    root = app(f, f, g, zero, app("a", I), app(g, f, g, zero))
    guard = app(om, I)
    u = encode(app(guard, bind(("a",), root)))
    front = advance(u, 5, (1, 0))
    back = advance(u, 3, (1, 0, 1))
    need(front == back and front != u, "different histories at one forest")
    need(front[0] == guard and redex(front[1][0][1]) is False, "permanent child")
    tail = front[1][0][1]
    need(tail[1] == u[1][0][1] and tail[0][0][1] == app(0, I), "old slot")
    counts["front/back matches with the old slots exchanged"] += 1


def stack(f, n, x):
    for _ in range(n):
        x = app(f, x)
    return x


def erase(t, n):
    # Free index 0 stands for the atom. Collapse exactly n Ω b steps.
    if t == stack(om, n, 0):
        counts["auxiliary atom collapses"] += n
        return 0
    need(isinstance(t, tuple) and len(t) == 2, "missing exit")
    return app(t[0], erase(t[1], n))


def costs():
    # r measures the path to the atom, not the other paths in (2).
    for m, r, p in product(range(1, 7), range(10), range(5)):
        if r < m:
            z = stack(om, r+p, 0)
            left, right = erase(z, p), erase(stack(om, m, z), m+p)
            s = r
        else:
            f = (stack(om, m, 0),)
            z = stack(f, r-m+1, stack(om, p, 0))
            left = advance(erase(z, p), 1)
            right = erase(advance(stack(om, m, z), 1, (1,)*r), m+p)
            s = m*(r-m+1)
            need(advance(z, 1) == stack(om, m, stack(f, r-m, stack(om, p, 0))),
                 "outer restoration")
        need(left == right, "mixed join")
        u = left
        for j in range(max(0, r-m)):
            u = advance(u, 1, (1,)*(m*(j+1)))
        need(u == stack(om, s, 0) and s+p <= m*r+p, "exit inequality")
        counts["mixed exit joins"] += 1


if __name__ == "__main__":
    if sys.argv[1:] == ["--stdin"]:
        print(LEAN)
    elif sys.argv[1:]:
        raise SystemExit("use --stdin or no arguments")
    else:
        updates()
        words()
        raw()
        costs()
        print(json.dumps(dict(counts), sort_keys=True, indent=2))
