"""Exact β fixtures for function-squares.md and the Lean stdin replay."""
from collections import Counter
import json
from pathlib import Path
from runpy import run_path
import sys

# The axes proof adapts reviews/argument-shift.md and delayed-names/trace.py.
LEAN = r'''import FrontierResearch.WeakHead
import FrontierResearch.Recurrence
namespace FrontierResearch.FunctionSquares
open T WeakHead
set_option autoImplicit false
variable {A B : Type}

def hold (y k : T A) := lam (app (ren some k) (app (ren some y) (var none)))
def d (y : T A) := lam (hold (ren some y) (app (var none) (var none)))
def h (y : T A) := app (d y) (d y)
def it (y z : T A) : Nat → T A
  | 0 => z
  | n+1 => app y (it y z n)

theorem holdSub (y k : T A) (s : A → T B) :
    sub s (hold y k) = hold (sub s y) (sub s k) := by
  simp only [hold, sub, up, subRen, renSub]

theorem left (y : T A) : Head (h y) (hold y (h y)) := by
  unfold h
  refine Eq.mp (congrArg (Head (app (d y) (d y))) ?_) Head.root
  rw [holdSub,cancel,sub,sub,plug]

theorem next (y z : T A) : Head (app (hold y (h y)) z) (app (h y) (app y z)) := by
  refine Eq.mp (congrArg (Head (app (hold y (h y)) z)) ?_) Head.root
  simp only [sub,cancel,plug]

def phase (y z t : T A) := ∃ n, t = app (h y) (it y z n) ∨
    t = app (hold y (h y)) (it y z n)

theorem stops (y z : T A) {a b : T A} (p : Path a b) (e : phase y z a) :
    phase y z b := by
  induction p with
  | refl => exact e
  | step m _ ih =>
    apply ih
    rcases e with ⟨n,rfl | rfl⟩
    · exact ⟨n,Or.inr (m.det (.left (left y)))⟩
    · exact ⟨n+1,Or.inl (m.det (next y _))⟩

theorem endpoint (y z : T A) {t : T A} (r : Red (app (h y) z) t) :
    ∃ n l w, t = app l w ∧ Red (it y z n) w := by
  obtain ⟨u,m,k⟩ := WeakHead.factor r
  rcases stops y z m ⟨0,Or.inl rfl⟩ with ⟨n,rfl | rfl⟩ <;>
    cases k with | app _ a => exact ⟨n,_,_,rfl,a⟩

theorem retained (y z : T A) (f : B → A)
    (a : ∀ n (t : T B), ¬Red (it y z n) (ren f t)) (t : T B) :
    ¬Red (app (h y) z) (ren f t) := by
  intro r
  obtain ⟨n,l,w,e,b⟩ := endpoint _ _ r
  cases t with
  | var => cases e
  | lam => cases e
  | app _ u =>
    cases e
    exact a n u b

open Factor Recurrence BohmView BohmSeed Bohm
variable [DecidableEq A]
theorem axes (m : T A) (x y : A) (ne : x ≠ y)
    (s t : A → T A) (fx : ∀ i, i ≠ x → s i = var i)
    (fy : ∀ i, i ≠ y → t i = var i)
    (X : Closed) (hx : Beta (sub s m) (closedIn X))
    (hy : Beta (sub t m) (closedIn X)) :
    Beta m (closedIn X) := by
  obtain ⟨_,r,_,u⟩ := pullClosed (Mask.inst x s m fx) hx
  obtain ⟨_,d,_,w⟩ := pullClosed (Mask.inst y t m fy) hy
  obtain ⟨p,v,z⟩ := r.confluent d
  obtain ⟨P,h⟩ := pushClosed u v
  obtain ⟨Q,k⟩ := pushClosed w z
  have eq := fillUnique (s := T.var) (t := s) P Q h k ne
    (fun i => nomatch i) (fun i => nomatch i) (fun i => nomatch i)
  rw [subId] at eq
  have c := (r.trans v).map (f := sub s) (fun i => i.subst (fun _ => .refl _))
  apply (r.trans v).sound.trans
  rw [eq]
  exact c.sound.symm.trans hx

#print axioms axes
#print axioms endpoint
#print axioms retained
end FrontierResearch.FunctionSquares'''


root = Path(__file__).resolve().parents[2]
lib = run_path(str(root / "experiments/printed-answers/trace.py"))
app, lam, one, need, redex, walk, I, K, omega, encode, bind = (
    lib[k] for k in ("app", "lam", "one", "need", "redex", "walk", "I", "K",
                     "omega", "encode", "bind"))
counts = Counter()
env = ("q", "z", "x", "Y", "d", "e", "B", "A", "p")


def expr(body):
    return encode(body, env)


def choose(t, v, p=()):
    if t == v or t == omega:
        return None
    if redex(t):
        return p
    if isinstance(t, tuple):
        for i, u in enumerate(t):
            same_kind = isinstance(v, tuple) and len(t) == len(v)
            step = choose(u, v[i] if same_kind else None, p+(i,))
            if step is not None:
                return step
    return None


def reach(t, v):
    t, v = expr(t), expr(v)
    for _ in range(300):
        if t == v:
            counts["endpoints"] += 1
            return
        p = choose(t, v)
        need(p is not None, "trace blocked")
        t = one(t, p)
        counts["contractions"] += 1
    raise AssertionError("trace limit")


J = bind(tuple("lqyavrwt"), app("q", I, "y"))
G = bind(("g", "w"), app(omega, "w", app("g", "g", "w")))
# Q I is the literal frozen row A_Y(X) z = (Y (X z)) z.
Q = bind(("i", "y", "u", "w"), app("i", app("i", "y", app("i", "u", "w")), "w"))


def half(d, y):
    return bind(("s",), app("s", J, Q, y, d, app("s", "s")))


def call(d, y):
    return app(half(d, y), half(d, y))


def row(y, u, w):
    return app(y, app(u, w), w)


def stream(w):
    return app(G, G, w)


def orbit(y, w):
    a = bind(("b", "v"), app("b", "b", app(y, "v")))
    return app(a, a, w)


def decode(t, y, u):
    reach(t, app(Q, I, y, u, "z"))
    # Remove decoder guards before using y or firing the successor.
    t = expr(app(Q, I, y, u, "z"))
    for p in [(0, 0, 0), (0, 0), (0,), (), (0,), (0, 1, 0), (0, 0)]:
        t = one(t, p)
        counts["contractions"] += 1
    reach(t, row(y, u, "z"))


def checks():
    # Include unequal halves with independent open fields.
    for t, y in (("d", "Y"), (I, K), (stream("z"), omega)):
        decode(app(half("e", "p"), half(t, y), "z"), y, call(t, y))
        decode(app(half(t, y), J, Q, "p", "e", "x", "z"), y, "x")
        decode(app(call(t, y), "z"), y, call(t, y))
        # The orbit has the same left child after a turn. Force that child.
        first = one(expr(orbit(y, "z")), (0,))
        counts["contractions"] += 1
        reach(first, orbit(y, app(y, "z")))
    b = bind(("y", "w"), app(call(app("p", "w"), "y"), "w"))
    reach(app(b, "Y", "z"), row("Y", call(app("p", "z"), "Y"), "z"))
    reach(row("Y", app(b, "Y"), "z"), row("Y", call(app("p", "z"), "Y"), "z"))
    for length in (1, 2, 4, 8):
        w = orbit("Y", "z")
        t = stream(w)
        for _ in range(length):
            t = app(omega, w, t)
        reach(stream(w), t)
        pending = app(bind(("w",), app(omega, "w", stream("w"))), w)
        reach(pending, t)
        # Contract under the pending binder first.
        step = expr(pending)
        path = next(p for p, u in walk(step) if len(p) and u == expr(app(G, G)))
        step = one(step, path)
        counts["contractions"] += 1
        reach(step, app(omega, w, t))


def has_z(t, k=0):
    if isinstance(t, int):
        return t == k + env.index("z")
    return any(has_z(c, k + (len(t) == 1)) for c in t)


def split(t, k=0):
    if isinstance(t, int):
        return False
    if redex(t) and has_z(t[0], k) and has_z(t[1], k):
        return True
    return any(split(c, k + (len(t) == 1)) for c in t)


def search():
    # The one-layer tree and a nested argument. Enumerate all contractions,
    # including Ω self-loops. Count distinct raw finite reducts at distance ≤7.
    def h(z):
        return app(omega, stream(z), app("q", app("q", z)))

    need(split(expr(app(half("z", I), half("z", I)))), "insensitive predicate")
    need(split(expr(app(bind(("i",), "z"), "z"))), "binder scope")
    for u in (h("z"), h(h("z")), stream(h("z"))):
        frontier = {expr(u)}
        seen = set(frontier)
        for _ in range(7):
            out = set()
            for t in frontier:
                for p, r in walk(t):
                    if redex(r):
                        out.add(one(t, p))
                        counts["contractions"] += 1
            frontier = out - seen
            seen.update(frontier)
        need(all(has_z(t) and not split(t) for t in seen), "tree property")
        counts["bounded reducts by start"].append(len(seen))


def controls():
    # Constant solutions need not agree in the unrestricted frozen syntax.
    f = bind(("a", "w"), app("a", I))
    for a in (I, K, omega):
        c = bind(("v",), a)
        reach(app(f, c), c)
        # Edited orbit may lose z after specializing the open field.
        step = one(expr(orbit(c, "z")), (0,))
        step = one(step, ())
        step = one(step, (1,))
        counts["contractions"] += 3
        need(not has_z(step), "loss after specialization")
        reach(step, orbit(c, a))


if __name__ == "__main__":
    if sys.argv[1:] == ["--stdin"]:
        print(LEAN)
    elif len(sys.argv) == 1:
        counts["bounded reducts by start"] = []
        checks()
        controls()
        search()
        print(json.dumps(dict(counts), sort_keys=True, indent=2))
    else:
        raise SystemExit("expected --stdin or no arguments")
