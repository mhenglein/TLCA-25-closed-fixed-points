"""Finite argument and controller checks. No conversion search."""
import json
from pathlib import Path
from runpy import run_path
import sys

prev = run_path(str(Path(__file__).resolve().parents[1] / "first-split/trace.py"))
var, lam, app, sub, step, at, get, I, iterate, successor, zero, pair, Z, read, batch, coat, clear, position = (
    prev[key] for key in ("var lam app sub step at get I iterate successor zero "
                           "pair Z read batch coat clear position").split())
arity = prev["beta"]["arity"]
p, q, c, a, n, b, t, v, w, r, x, y, s, i, j, hole = map(
    var, "p q c a n b t v w r x y s i j hole".split())
o = lam("l", app(var("l"), var("l")))
omega = app(o, o)


def field(state, old, f=p, g=q):
    return lam("c", app(f, f, g, c, state, zero, app(c, old), app(g, f, g, c, state, zero)))


def layer(u, f=p, g=q):
    h = app(a, n)
    return lam("n a", field(h, app(u, h), f, g))


def splice(u, state, f=p, g=q, d=10):
    if d == 0:
        return app(u, state)
    name = "m"+str(d)
    h = app(var(name), state)
    return lam(name, field(h, splice(u, h, f, g, d-1), f, g))


def call(f=p, g=q):
    h = app(a, n)
    d = lam("s j n a c", app(j, f, f, g, c, h, zero,
            app(c, app(j, s, s, j, h)), app(j, g, f, g, c, h, zero)))
    return app(d, d, I)


def trial(k, delay):
    # A finite reader, simple terminal and dummy back replace the machines.
    payload = iterate(10, layer, read(Z(layer, call()), k))
    code = lam("i", coat(payload))
    assert code.normal
    V = splice(app(iterate(delay, lambda u: app(u, I), app(t, I)), code, I), b)
    st = successor(t)
    child = app(p, p, q, c, b, st, w, app(q, p, q, c, b, st))
    f = lam("p q c b t w v", app(p, p, q, c, b, t, app(c, V), app(child, v)))
    g = lam("p q c b t", app(app(p, p, q, c, b, st, app(c, I), app(q, p, q, c, b, st)),
                            app(q, p, q, c, b, t)))
    assert f.normal and g.normal and not f.free and not g.free
    A = lambda z: layer(z, f, g)
    P = call(f, g)
    assert clear(step(step(P))) is A(P) and not P.free
    z = Z(A, P)
    W2 = pair(P, pair(A(P), Z(A, A(A(P)))))
    shifts = {z, get(z, "lddrdrl")}
    assert batch(z, shifts) is W2
    h = app(a, n)

    def C(front, u):
        m = successor(zero)
        tail = app(app(f, f, g, c, h, m, app(c, app(u, h)), app(g, f, g, c, h, m)),
                   app(g, f, g, c, h, zero))
        return lam("n a c", app(f, f, g, c, h, zero, app(c, front), tail))

    def Y(u):
        return splice(iterate(10, A, read(u, k)), h, f, g)

    half = lam("r y", C(Y(y), app(r, r, pair(P, pair(P, y)))))
    T = lambda m: app(half, half, m)
    assert step(step(T(z))) is C(Y(z), T(pair(P, pair(P, z))))
    H = [A(hole)]
    loc = "dddlrr" + "ddlrr"*10 + "l"
    rules = [("ddd", step)]*7 + [(loc, step)]*(delay+4) + [(loc, clear)]
    for path, fn in rules:
        H.append(at(H[-1], path, fn))
    assert H[-1] is C(Y(z), hole)

    def stack(fields, last):
        for field in reversed(fields):
            last = sub(field, "hole", last)
        return last

    W = stack(H[1:-1], T(z))
    U = stack(H[2:], T(W2))

    def across(start, source):
        # Independent forward construction from actual positions in the
        # nested term. Each parallel group is internal to its own context.
        slots = []
        current = ""
        for h in range(start, len(rules)):
            path, fn = rules[h]
            action = current+path
            if fn is step:
                while get(source, action).x.op == "app":
                    action += "l"
                assert get(source, action).x.op == "lam"
            else:
                assert "hole" not in get(H[h], path).free
            slots.append((action, fn))
            current += position(H[h])
        assert get(source, current) is T(z)
        source = at(source, current+"r", lambda u: batch(u, shifts))
        for path, fn in reversed(slots):
            if fn is step:
                assert get(source, path).x.op == "lam"
            source = at(source, path, fn)
        return source

    assert not W.free and not U.free
    assert across(0, A(W)) is sub(H[1], "hole", U)
    assert across(1, W) is U
    # Read the actual recorded state and the old payload under fresh names.
    count = 0
    for lev in range(k+3):
        m = 2*max(k-lev, 0)
        for start in (z, W2):
            stream = iterate(2*lev, lambda u: pair(P, u), start)
            for state in (b, app(I, I), omega):
                cur = app(read(stream, k), state)
                dest = app(iterate(m, A, P), state)
                for _ in range(40*k+25):
                    if cur is dest:
                        break
                    cur = step(cur)
                assert cur is dest
                track = state
                for level in range(m):
                    hname = "a"+str(level)
                    term = step(cur)
                    assert term.op == "lam" and term.x == "a"
                    body = sub(term.y, "a", var(hname))
                    track = app(var(hname), track)
                    assert get(body, "dlllr") is track
                    cur = get(body, "dlrr")
                    count += 1
                assert cur is app(P, track)
    return dict(k=k, extra=delay, rounds=len(rules), inspected=count)


def driver(d):
    f, g = lam("b", b), lam("s x", s)
    code = lam("i x", app(i, lam("p q", layer(x)), f, g))
    copies = [I]*d
    half = lam(" ".join(["u"+str(k) for k in range(d)]+["r q t"]),
               app(q, I, app(r, *copies, r, q, t)))
    assert step(omega) is omega and half.normal and code.normal
    root = app(half, *copies, half, code, omega)
    for state in (b, app(I, I), omega):
        cur = app(root, state)
        widths = []
        while cur.op == "app":
            widths.append(arity(cur))
            cur = step(cur)
        assert widths[0] == d+4 and max(widths[1:]) < d+4
        assert cur is step(app(layer(root, f, g), state))
    # A generic context which has a closed terminal only on specialization.
    context = lam("s", app(half, *copies, half, code, s, s))
    assert step(app(context, omega)) is app(root, omega)
    cur = step(app(context, b))
    assert get(cur, "lr") is b
    cur = step(cur)
    while cur.op == "app":
        assert arity(cur) < d+4
        cur = step(cur)
    return widths


def arithmetic():
    total = 0
    for i in range(10, 23):
        for j in range(10, 23):
            for k in range(i+6):
                cut = j-i+k
                for m in {0, max(0, cut-1), max(0, cut), max(0, cut+1), i+6}:
                    if m <= cut:
                        assert m-j <= k-i
                    else:
                        assert m-j > k-i and k-i <= 5
                    if m == i+6 and i == j:
                        assert m > cut
                    total += 1
    return total


LEAN = r"""import FrontierResearch.Directed.Budget
namespace State
open FrontierResearch T Directed.Budget
variable {A B : Type} {a : A} {b : B} {u v m n : T A}

inductive Mark : {A : Type} → A → T A → T A → Prop where
  | var {A : Type} {a x : A} : Mark a (.var x) (.var x)
  | box {A : Type} {a : A} (m : T A) : Mark a (.var a) (.app (.var a) m)
  | app {A : Type} {a : A} {l l' r r' : T A} : Mark a l l' → Mark a r r' →
      Mark a (.app l r) (.app l' r')
  | lam {A : Type} {a : A} {x y : T (Option A)} : Mark (some a) x y →
      Mark a (.lam x) (.lam y)

theorem same (a : A) (m : T A) : Mark a m m := by
  induction m with
  | var => exact .var
  | app _ _ h g => exact .app (h _) (g _)
  | lam _ h => exact .lam (h _)

theorem change (h : Mark a u v) (r : A → B) : Mark (r a) (ren r u) (ren r v) := by
  induction h generalizing B with
  | var => exact .var
  | box => exact .box _
  | app _ _ l g => exact .app (l _) (g _)
  | lam _ l => exact .lam (l (Option.map r))

theorem inst (h : Mark a u v) (s t : A → T B)
    (e : s a = var b) (f : t a = var b) (p : ∀ x, Mark b (s x) (t x)) :
    Mark b (sub s u) (sub t v) := by
  induction h generalizing B with
  | var => exact p _
  | box =>
    simp only [sub,e,f]
    exact .box _
  | app _ _ l r => exact .app (l s t e f p) (r s t e f p)
  | lam _ h =>
    apply Mark.lam
    refine h (up s) (up t) ?_ ?_ ?_
    · rw [up,e]; rfl
    · rw [up,f]; rfl
    · intro x
      cases x with
      | none => exact .var
      | some x => exact change (p x) some

theorem reflect (h : Mark a u v) (p : Par v m) :
    ∃ y, Par u y ∧ Mark a y m := by
  induction h with
  | var => cases p; exact ⟨_,.var _,.var⟩
  | box =>
    cases p with
    | app l r => cases l; exact ⟨_,.var _,.box _⟩
  | lam _ h =>
    cases p with
    | lam e =>
      obtain ⟨_,i,j⟩ := h e
      exact ⟨_,.lam i,.lam j⟩
  | app hl hr l r =>
    cases p with
    | app e g =>
      obtain ⟨_,i,j⟩ := l e
      obtain ⟨_,k,s⟩ := r g
      exact ⟨_,.app i k,.app j s⟩
    | root e g =>
      cases hl with
      | lam w =>
        obtain ⟨z,i,j⟩ := l (.lam e)
        cases i with
        | lam i =>
          cases j with
          | lam j =>
            obtain ⟨_,k,s⟩ := r g
            refine ⟨_,.root i k,inst j _ _ rfl rfl ?_⟩
            intro x
            cases x
            · exact s
            · exact .var

theorem reflectAll {d : Nat} (p : Rounds d v m) (h : Mark a u v) :
    ∃ y, Rounds d u y ∧ Mark a y m := by
  induction p generalizing u with
  | done => exact ⟨_,.done,h⟩
  | more e _ ih =>
    obtain ⟨_,i,j⟩ := reflect h e
    obtain ⟨_,l,r⟩ := ih j
    exact ⟨_,.more i l,r⟩
#print axioms reflectAll
end State
"""


if __name__ == "__main__":
    if sys.argv[1:] == ["--stdin"]:
        print(LEAN, end="")
    else:
        assert __debug__ and not sys.argv[1:]
        print(json.dumps(dict(trials=[trial(k, d) for k, d in [(1, 0), (3, 3), (8, 12), (38, 1)]],
                              arities={d: driver(d) for d in (2, 4, 7, 13)},
                              inequalities=arithmetic()), indent=2))
