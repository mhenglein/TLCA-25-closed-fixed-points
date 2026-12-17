"""Finite risk checks for recursive-receivers.md, plus the Lean stdin test."""
from collections import Counter
import json
from pathlib import Path
import runpy
import sys

root = Path(__file__).resolve().parents[2]
ref = runpy.run_path(str(root / "experiments/open-payloads/trace.py"))
app, lam, need, walk, redex, one, I, K, omega, generators, zero, at = (
    ref[x] for x in ("app", "lam", "need", "walk", "redex", "one", "I", "K",
                     "omega", "generators", "zero", "at"))
probe = ref["probe"]
stats = Counter()


def step(t, path):
    stats["named_and_indexed"] += 1
    return one(t, path)


def spine(t):
    args = []
    while isinstance(t, tuple) and len(t) == 2:
        t, arg = t
        args.append(arg)
    return t, args[::-1]


def advance(t, arity):
    a, args = spine(t)
    need(len(args) == arity and isinstance(a, tuple), "head arity")
    return step(t, (0,) * (arity - 1))


def projected(t, ahead):
    for arity in ahead:
        t = advance(t, arity)
    # One partial block can already contain a contraction under its binders.
    if len(spine(t)[1]) == 4:
        stats["inner_head_already_fired"] += 1
        for arity in (4, 3, 2, 1):
            t = advance(t, arity)
    a, args = spine(t)
    need(len(args) == 5 and isinstance(a, tuple), "no front")
    return args[0]


def parallel(t):
    # All subsets of pre-existing redexes, inside first. Only for small fronts.
    if isinstance(t, int):
        yield t
    elif len(t) == 1:
        for b in parallel(t[0]):
            yield (b,)
    else:
        for left in parallel(t[0]):
            for right in parallel(t[1]):
                yield (left, right)
                if redex(t):
                    yield step((left, right), ())


delta = lam(2, app(0, I, 1, 0))


def build(payload, update):
    # Under e, v, q, r. Alter just the packet passed in the copied front.
    receiver = app(2, 2, 1, 0)
    f, g = generators(receiver)
    b = f
    if update:
        path = (0,) * 5 + (0, 1, 0, 1)
        need(at(f, path) == 5, "packet under five binders")

        def change(t, p):
            if not p:
                return lam(1, app(0, 3, 1, 6))  # λh.h i w r
            i = p[0]
            return t[:i] + (change(t[i], p[1:]),) + t[i+1:]
        b = change(f, path)
    field = app(receiver, probe["delayed"](payload, 3))
    code = lam(4, app(3, f, b, g, zero, field, app(3, g, f, g, zero)))
    need(not any(redex(t) for _, t in walk(code)), "unnormalized program")
    return code



def check_pending(payload, update, packet):
    code = build(payload, update)
    t = call = app(delta, delta, code, packet)
    stops = (3, 2, 4, 3, 2, 1, 6)
    for n, a in enumerate(stops):
        if n < 6:
            need(spine(t)[1][-1] == packet, "last operand")
        t = advance(t, a)
    a, args = spine(t)
    f, g = generators(call)
    need(a == f and args[1] == g and args[2] == zero, "stage exposure")
    need(args[4] == app(I, g, f, g, zero), "back exposure")
    b = args[0]
    inner = at(b, (0,) * 5 + (0, 1, 0))
    last = lam(1, app(0, 3, 1, packet)) if update else packet
    need(inner == app(delta, delta, code, last), "recursive call packet")
    need((b == f) == (not update), "independent activation")
    if not update:
        u = step(t, (1, 0, 0, 0))
        if payload == omega:
            # Remove the I's at each old application before firing any new redex.
            base = (0, 1, 1)
            for p in ((0, 1, 0, 0), (1, 0, 0), (0,)):
                u = step(u, base + p)
        need(u == ref["node"](f, g, zero, app(call, payload)), "fixed equation")
    stats["cases"] += 1
    return t, b


def test_front(t, b):
    possible = set(parallel(b))
    # Include one step anywhere, at each partial stop. Return to arity five
    # by the deterministic trace, crossing at most one new block.
    for n in range(5, 0, -1):
        for p, sub in walk(t):
            if not redex(sub):
                continue
            u = step(t, p)
            k = len(spine(u)[1])
            need(k in (n, n-1, 5), "unexpected arity")
            read = projected(u, range(k, 0, -1) if k < 5 else ())
            need(read in possible, "over budget")
            stats[f"at_arity_{n}"] += 1
        t = advance(t, n)
    need(spine(t)[1][0] == b, "first operand at next stage")


def checks():
    packets = (lam(1, app(0, omega)), lam(1, app(0, K, I)), app(I, K), omega)
    for update in (False, True):
        for p in (I, omega):
            for r in packets:
                t, b = check_pending(p, update, r)
                if p == I and r == app(I, K):
                    test_front(t, b)
    print(json.dumps(stats, sort_keys=True))


STDIN = r"""import FrontierResearch.Directed.Budget
import FrontierResearch.HiddenDemand.Slot
namespace FrontierResearch.Receivers
open T WeakHead Directed.Budget
set_option autoImplicit false

variable {A : Type} {m n p x y : T A} {i : Nat}

theorem acrossOne (h : Head m n) (a : Par m p) :
    ∃ w, Path p w ∧ Par n w := by
  induction h generalizing p with
  | root =>
    cases a with
    | root l r => exact ⟨_,.refl, l.contract r⟩
    | app l r =>
      cases l with
      | lam b => exact ⟨_,.step .root .refl, b.contract r⟩
  | left h ih =>
    cases a with
    | root => cases h
    | @app _ _ _ _ q l r =>
      obtain ⟨w,run,c⟩ := ih l
      have k : ∀ {b d : T A}, Path b d → Path (app b q) (app d q) := by
        intro b d s
        induction s with
        | refl => exact .refl
        | step j _ g => exact .step (.left j) g
      exact ⟨_,k run,.app c r⟩

theorem across (h : Path m n) (a : Par m p) :
    ∃ w, Path p w ∧ Par n w := by
  induction h generalizing p with
  | refl => exact ⟨_,.refl,a⟩
  | step h _ ih =>
    obtain ⟨_,l,r⟩ := acrossOne h a
    obtain ⟨_,b,c⟩ := ih r
    exact ⟨_,l.trans b,c⟩

def reaches (D : T A → T A → Prop) (m x : T A) :=
  ∃ u, Path m u ∧ D u x

variable {D : T A → T A → Prop}
def moves (D : T A → T A → Prop) :=
  ∀ {u v a}, D u a → Par u v → ∃ b, reaches D v b ∧ Par a b

theorem track (h : moves D) (u : reaches D m x) (a : Rounds i m p) :
    ∃ w, reaches D p w ∧ Rounds i x w := by
  induction a generalizing x with
  | done => exact ⟨_,u,.done⟩
  | more k _ ih =>
    obtain ⟨_,j,r⟩ := u
    obtain ⟨_,l,s⟩ := across j k
    obtain ⟨_,⟨_,b,c⟩,d⟩ := h r s
    obtain ⟨_,f,g⟩ := ih ⟨_,l.trans b,c⟩
    exact ⟨_,f,.more d g⟩

theorem project (h : moves D)
    (e : ∀ {a b c d}, D a b → Path a c → D c d → b = d)
    (u : reaches D m x) (v : reaches D n y)
    (w : Compare i m n) : Compare i x y := by
  obtain ⟨_,l,r⟩ := w
  obtain ⟨_,t⟩ := count r
  obtain ⟨j,⟨_,g,p⟩,a⟩ := track h u l
  obtain ⟨k,⟨_,f,q⟩,b⟩ := track h v t
  have eq : j = k := by
    rcases HiddenDemand.Slot.compare g f with s | s
    · exact e p s q
    · exact (e q s p).symm
  cases eq
  exact ⟨_,a,erase b⟩

#print axioms project
end FrontierResearch.Receivers"""


if __name__ == "__main__":
    if sys.argv[1:] == ["--stdin"]:
        print(STDIN)
    elif not sys.argv[1:]:
        checks()
    else:
        raise SystemExit("usage: trace.py [--stdin]")
