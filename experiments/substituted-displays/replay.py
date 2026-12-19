"""Masks on a two-pass return. Uses the small body e,x,a ↦ a e (a x).
Use explicit closures to observe weak heads. For recovery specialize a hole
to a closed abstraction and check by both named and index substitution.
No search for unrestricted conversion or enumeration of fixed points.
"""
from collections import Counter
import json
from pathlib import Path
import runpy
import sys

base = Path(__file__).resolve().parents[1]
lib = runpy.run_path(str(base / "meeting-prefix/trace.py"))
D, Q, P, I, K, C, J, app, lam, one, need, walk, get = (
    lib[k] for k in "D Q P I K C J app lam one need walk get".split())
omega = lib["lib"]["omega"]


def replace(t, path, u):
    if not path:
        return u
    i, *r = path
    return t[:i] + (replace(t[i], r, u),) + t[i+1:]


def closed(t, d=0):
    if isinstance(t, int):
        return t < d
    return all(closed(s, d + int(len(t) == 1)) for s in t)


def head(cl):
    t, env = cl
    stack = []
    for _ in range(50000):
        if t == omega or isinstance(t, str):
            return ("bad" if t == omega else t), stack[::-1]
        if isinstance(t, int):
            t, env = env[t]
        elif len(t) == 2:
            stack.append((t[1], env))
            t = t[0]
        elif stack:
            t, env = t[0], (stack.pop(),) + env
        else:
            return "lambda", (t[0], env)
    raise RuntimeError("head above check limit")


def enter(body, name):
    t, env = body
    return t, ((name, ()),) + env


def normal(cl, depth=0):
    h, args = head(cl)
    if h == "lambda":
        return (normal(enter(args, str(depth)), depth + 1),)
    k = h if h == "bad" else depth-1-int(h)
    return app(k, *(normal(x, depth) for x in args))


def inspect(t):
    cl = t, ()
    for i in range(2):
        h, body = head(cl)
        if h == "bad":
            return ("stack" if body else "bare") + str(i)
        need(h == "lambda", "missing binder")
        h, args = head(enter(body, "field"))
        need(h == "field" and len(args) == 2, "missing field")
        if normal(args[0]) != D:
            return "tag" + str(i)
        h, args = head(args[1])
        need(h == "field" and len(args) == 1, "missing wrapper")
        cl, = args
    return "both"


def mask_at(t, site):
    q, d = t, 0
    for i in site:
        d += int(len(q) == 1)
        q = q[i]
    if closed(q):
        d = 0
    binder = lam(d, q)
    need(closed(binder), "open specialization")
    args = tuple(reversed(range(d)))
    v = app(binder, *args)
    for i in reversed(range(d)):
        v = one(v, (0,) * i)
    need(v == q, "failed restoration")
    return app(omega, *args)


def early_halves():
    # Use a small tested selector, and the full six/four-argument stage.
    lib2 = runpy.run_path(str(base / "route-order/replay.py"))
    f, g, t, code, call, stage, tail, layer, default = (
        lib2[k] for k in "f g t0 Q P stage base layer S".split())
    receiver = lam(3, app(0, J, I, I, I, app(0, J, C, K, I, 2, app(2, 2, 0))))
    need(call == app(D, D, code), "different halves")
    for y in (omega, default):
        m = stage(f, g, 1, t, y, tail(f, g, 1, t))
        x = (app((app(1, 0, m),), D),)
        need(one(x, (0,)) == layer(y), "wrong field")
        v = app(x, receiver, code)
        for pos in [(0,), (0, 0, 0, 0), (0, 0, 0)]:
            v = one(v, pos)
        need(v == call, "missed literal return")
        v = app(layer(y), receiver, code)
        for pos in [(0,), (0, 0), (0,), ()]:
            v = one(v, pos)
        need(v == app(code, J, I, I, I, app(code, J, C, K, I, D, call)),
             "wrong return after early exposure")


def trials():
    early_halves()
    need(inspect(P) == "both", "intact test")
    results = Counter()
    for p, _ in walk(P):
        result = inspect(replace(P, p, mask_at(P, p)))
        need(result not in ("bare1", "both"), ("single", p, result))
        need((result == "bare0") == (p == ()), ("whole", p))
        results[result] += 1

    # Two independent masks on opposite halves. The second D must
    # supply the rigid tag even when the first has recursive damage.
    pairs = Counter()
    sites = [(p, mask_at(D, p)) for p, _ in walk(D)]
    for p, s in sites:
        for q, t in sites:
            result = inspect(app(replace(D, p, s), replace(D, q, t), Q))
            need(result in ("stack0", "tag0"), ("pair", p, q, result))
            pairs[result] += 1

    # The repaired argument reads all four operators. After it has
    # been supplied twice, the second copy need not keep every leaf.
    # K I I is the non-R operand of the top application in the code.
    p = (0,) * 4 + (0, 1, 1, 1)
    need(get(Q, p) == 0, "I leaf")

    def after(a):
        return app(Q, J, I, I, I, app(a, J, C, K, I, D, P))
    broken = replace(Q, p, app(omega, 0))
    need(inspect(after(broken)) == "both", "discarded leaf demanded")
    changed = replace(Q, p, app(I, 0))
    need(one(changed, p) == Q, "specialization")
    return {"one": dict(results), "opposite": dict(pairs),
            "separate_second_copy": "two tags survive"}


# The accompanying projection lemma, supplied to Lean only over stdin.
WAVE = r"""import FrontierResearch.WeakHead
namespace FrontierResearch.InsideFirst
open T WeakHead
variable {A B : Type} {m n p q : T A}

inductive Wave : {A : Type} → T A → T A → Prop where
  | var {A : Type} (x : A) : Wave (var x) (var x)
  | lam {A : Type} {m n : T (Option A)} : Wave m n → Wave (lam m) (lam n)
  | app {A : Type} {m n p q : T A} : Wave m p → Wave n q → Wave (app m n) (app p q)
  | head {A : Type} {m n p : T A} : Wave m n → Head n p → Wave m p

theorem renameHead (h : Head m n) (f : A → B) : Head (ren f m) (ren f n) := by
  induction h with
  | root => rw [contractRen]; exact .root
  | left _ ih => exact .left ih

theorem subHead (h : Head m n) (s : A → T B) : Head (sub s m) (sub s n) := by
  induction h with
  | root => rw [contractSub]; exact .root
  | left _ ih => exact .left ih

theorem Wave.rename (h : Wave m n) (f : A → B) : Wave (ren f m) (ren f n) := by
  induction h generalizing B with
  | var => exact .var _
  | lam _ ih => exact .lam (ih _)
  | app _ _ l r => exact .app (l _) (r _)
  | head _ step ih => exact .head (ih _) (renameHead step f)

theorem Wave.subst (h : Wave m n) {s t : A → T B} (k : ∀ x, Wave (s x) (t x)) :
    Wave (sub s m) (sub t n) := by
  induction h generalizing B with
  | var => exact k _
  | lam _ ih =>
    apply Wave.lam
    apply ih
    intro x
    cases x with
    | none => exact .var _
    | some x => exact (k x).rename some
  | app _ _ l r => exact .app (l k) (r k)
  | head _ step ih => exact .head (ih k) (subHead step t)

theorem Wave.contract {a b : T (Option A)} (h : Wave a b) (k : Wave m n) :
    Wave (sub (plug m) a) (sub (plug n) b) := by
  apply h.subst
  intro x
  cases x with
  | none => exact k
  | some => exact .var _

theorem Wave.red (h : Wave m n) : Red m n := by
  induction h with
  | var => exact .refl
  | lam _ b => exact .lam b
  | app _ _ l r => exact .app l r
  | head _ s b => exact b.trans (.step s.par .refl)

theorem lamShape {a : T (Option A)} (h : Wave (lam a) n) :
    ∃ b, n = lam b ∧ Wave a b := by
  generalize e : lam a = m at h
  induction h with
  | var | app => cases e
  | lam h => cases e; exact ⟨_, rfl, h⟩
  | head _ step ih =>
    obtain ⟨_, rfl, _⟩ := ih e
    cases step

theorem projectHead (s : Head m n) (h : Par m p) :
    ∃ q, Par n q ∧ (p = q ∨ Head p q) := by
  induction s generalizing p with
  | root =>
    cases h with
    | root l r => exact ⟨_, l.contract r, .inl rfl⟩
    | app l r =>
      cases l with
      | lam b => exact ⟨_, b.contract r, .inr .root⟩
  | left f ih =>
    cases h with
    | root => cases f
    | app l r =>
      obtain ⟨q, j, e⟩ := ih l
      cases e with
      | inl eq => cases eq; exact ⟨_, .app j r, .inl rfl⟩
      | inr g => exact ⟨_, .app j r, .inr (.left g)⟩

theorem Wave.project (h : Wave m n) (k : Par m p) :
    ∃ q, Par n q ∧ Wave p q := by
  induction h with
  | var => cases k; exact ⟨_, .var _, .var _⟩
  | lam _ ih =>
    cases k with
    | lam u =>
      obtain ⟨_, j, v⟩ := ih u
      exact ⟨_, .lam j, .lam v⟩
  | app l _ il ir =>
    cases k with
    | app u v =>
      obtain ⟨_, a, b⟩ := il u
      obtain ⟨_, c, d⟩ := ir v
      exact ⟨_, .app a c, .app b d⟩
    | root u v =>
      obtain ⟨_, rfl, _⟩ := lamShape l
      obtain ⟨_, j, b⟩ := il (.lam u)
      obtain ⟨_, c, d⟩ := ir v
      cases j with
      | lam a =>
        obtain ⟨_, e, y⟩ := lamShape b
        cases e
        exact ⟨_, .root a c, y.contract d⟩
  | head _ s ih =>
    obtain ⟨_, a, b⟩ := ih k
    obtain ⟨_, j, e⟩ := projectHead s a
    cases e with
    | inl e => cases e; exact ⟨_, j, b⟩
    | inr x => exact ⟨_, j, b.head x⟩

theorem transport (k : Red m p) (h : Wave m n) :
    ∃ q, Red n q ∧ Wave p q := by
  induction k generalizing n with
  | refl => exact ⟨_, .refl, h⟩
  | step a _ ih =>
    obtain ⟨_, e, f⟩ := h.project a
    obtain ⟨_, c, d⟩ := ih f
    exact ⟨_, .step e c, d⟩

#print axioms transport
end FrontierResearch.InsideFirst
"""

if __name__ == "__main__":
    if sys.argv[1:] == ["--stdin"]:
        print(WAVE)
    elif sys.argv[1:]:
        raise SystemExit("use --stdin or no arguments")
    else:
        print(json.dumps(trials(), sort_keys=True))
