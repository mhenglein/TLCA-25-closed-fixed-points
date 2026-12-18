"""Controller substitution and finite observations. Run with --stdin for Lean."""
import json
import sys
from collections import Counter
from functools import cache
from pathlib import Path
from runpy import run_path

base = Path(__file__).resolve().parents[1]
prefix = run_path(str(base / "nested-cuts/trace.py"))["LEAN"].split("def half")[0]
LEAN = prefix + r"""
def repeated (p : Program) : Nat → Program
  | 0 => tested p
  | n+1 => tested (repeated p n)

theorem decoded (F : Closed) (n : Nat) :
    Red (eval (repeated (compile F) n)) F := by
  induction n with
  | zero => exact .trans (.app forceSKI (compileRed F)) fire
  | succ n ih => exact .trans (.app forceSKI ih) fire

def readHalf : T A :=
  let r : T (Option (Option (Option A))) := var (some (some none))
  let q : T (Option (Option (Option A))) := var (some none)
  let k : T (Option (Option (Option A))) := var none
  lam (lam (lam (q ·ₗ J ·ₗ I ·ₗ I ·ₗ I ·ₗ
    (q ·ₗ J ·ₗ S ·ₗ K ·ₗ I ·ₗ k ·ₗ (r ·ₗ r ·ₗ q ·ₗ k)))))

def driver (F k : Closed) (n : Nat) : Closed :=
  readHalf ·ₗ readHalf ·ₗ dataTerm (repeated (compile F) n) ·ₗ k

theorem expose (F k : Closed) (n : Nat) :
    Red (driver F k n) (F ·ₗ k ·ₗ driver F k n) := by
  let p := repeated (compile F) n
  let q : Closed := dataTerm p
  have de : Red (q ·ₗ J ·ₗ S ·ₗ K ·ₗ I) F :=
    .trans (decodeRed p) (decoded F n)
  unfold driver
  apply Red.trans (Red.app (Red.app fire .refl) .refl)
  simp only [sub, plug, up]
  apply Red.trans (Red.app fire .refl)
  simp only [sub, ren, plug, up]
  apply Red.trans fire
  simp only [sub, plug, cancel]
  exact .trans (.app (test p) (.app (.app de .refl) .refl)) fire

-- A closed program independent of its first argument.
theorem closedField (B k : Closed) (n : Nat) :
    Red (driver (const B) k n) (B ·ₗ driver (const B) k n) := by
  apply Red.trans (expose (const B) k n)
  apply Red.app _ .refl
  apply Red.trans fire
  rw [cancel]
  exact .refl

-- N is minimized together with the input display d, not at a raw print.
theorem prices {h N d : Nat}
    (raw : N+d+5 ≤ h)
    (alt : (∃ c, c ≤ N+1 ∧ h ≤ d+c+3) ∨
      ∃ c r M e, c ≤ N+5 ∧ M+c < N+r ∧
        N+d ≤ M+e ∧ (d+c ≤ h → r+e ≤ d+c)) : False := by
  rcases alt with ⟨c, _, _⟩ | ⟨c, r, M, e, _, _, _, _⟩ <;> omega

#print axioms expose
#print axioms closedField
#print axioms prices
end ReturnChecks
"""

if __name__ == "__main__" and sys.argv[1:] == ["--stdin"]:
    print(LEAN, end="")
    sys.exit(0)


# Compare substitution with an independent Krivine machine on the compiled
# small field λa.a k x. The separate link checks use actual list templates.
env = run_path(str(base / "return-components/trace.py"))
(var, lam, app, at, sub, step, get, paths, J, S, K, I, omega) = (
    env[key] for key in "var lam app at sub step get paths J S K I omega".split())
a, z, mark, h, u, r, q, ctl, k, x = map(
    var, "aa zz hole hh uu rr qq tag kk xx".split())
view = var("view")
identity_test = var("probe")


def need(ok, why):
    if not ok:
        raise AssertionError(why)


def spin(t, fuel=2500):
    for _ in range(fuel):
        head = t
        while head.op == "app":
            head = head.x
        if head.op == "var":
            args = []
            while t.op == "app":
                args.append(t.y)
                t = t.x
            return head, args[::-1]
        if t.op == "lam":
            return t, []
        t = step(t)
    raise ValueError("head steps over bound")


def krivine(state, supplied=(), fuel=10000):
    t, scope = state
    stack = list(reversed(supplied))
    for _ in range(fuel):
        if t.op == "var":
            if t.x not in scope:
                return t, stack[::-1]
            t, scope = scope[t.x]
        elif t.op == "app":
            stack.append((t.y, scope))
            t = t.x
        elif stack:
            scope = {**scope, t.x: stack.pop()}
            t = t.y
        else:
            return t, []
    raise ValueError("machine over bound")


def inspect(t, count=4, closed=False):
    wanted = identity_test if closed else z
    extra = [identity_test] if closed else []
    done = []
    for machine in (False, True):
        def observe(state, *operands):
            if machine:
                return krivine(state, [(op, {}) for op in operands])
            return spin(app(state, *operands))
        state, n = ((t, {}) if machine else t), 0
        while n < count:
            head, args = observe(state, view)
            if head is not view or len(args) != 2:
                break
            if observe(args[0], *extra) != (wanted, []):
                break
            state = args[1]
            n += 1
        done.append(n)
    need(done[0] == done[1], "machine/substitution discrepancy")
    return done[0]


def join(f, *args):
    for y in args:
        f = (f, y)
    return f


@cache
def occurs(i, t):
    return (occurs(i, t[0]) or occurs(i, t[1])) if isinstance(t, tuple) else i == t


def abstract(i, t):
    if i == t:
        return "I"
    if not occurs(i, t):
        return "K", t
    return join("S", abstract(i, t[0]), abstract(i, t[1]))


def compile_tree(t):
    if t.op == "var":
        return t.x
    if t.op == "lam":
        return abstract(t.x, compile_tree(t.y))
    return compile_tree(t.x), compile_tree(t.y)


def code(t, n):
    j, s, k1, i = map(var, "jj ss k1 ii".split())

    def fold(v):
        if isinstance(v, str):
            return {"S": s, "K": k1, "I": i}[v]
        return app(j, fold(v[0]), fold(v[1]))

    tree = compile_tree(t)
    for _ in range(n+1):
        tree = (join("S", "I", "I", "I", join("K", "I", "I")), tree)
    ans = lam("jj ss k1 ii", fold(tree))
    need(ans.normal and not ans.free, "tree not closed normal")
    return ans


def half(y):
    return lam("rr qq kk", app(q, J, I, I, I, app(q, J, S, K, I, k, app(r, y, q, k))))


D = half(r)
small = lam("kk xx aa", app(a, k, x))
copied = lam("kk xx aa", app(a, I, x))


def holes(n):
    Q = code(small, n)
    call = app(D, D, Q, z)
    need(inspect(call) == 4, "missing expected levels")
    amounts = Counter()
    for p in paths(call):
        trial = at(call, p, lambda _: mark)
        result = inspect(trial)
        need(result < 4, "cut survived four levels")
        amounts[result] += 1
    altered = app(D, half(app(z, r)), Q, z)
    need(inspect(altered) == 3, "three-level counterexample")
    after = sub(altered, z.x, I)
    need(inspect(after, closed=True) == 4, "after filling")
    need(at(after, "llrdddrrllr", step) is app(D, D, Q, I), "literal repair")
    return sorted(amounts.items())


def external():
    data = code(copied, 0)
    for value in (omega, app(omega, omega), z, app(D, D)):
        e = app(D, D, data, value)
        need(inspect(e) == 0 and inspect(e, closed=True) == 4,
             "wrong controller in rival")
    return 4


def link():
    p, t, w, v, h0 = map(var, "pp tt ww vv h0".split())
    back = lam("l y", var("y"))
    zero = lam("h0", app(h0, I))

    def successor(j):
        return lam("h0", app(j, h0, I))

    def raw(flag, b, controller, f, g):
        result = app(b, I, controller, flag, b, I)
        for _ in range(10):
            result = field(result, f, g)
        return result

    def end(j, f=p, g=q):
        return app(g, f, g, a, j)

    def stage(j, b, rest, f=p, g=q):
        return app(f, f, g, a, j, app(a, b), rest)

    def field(b, f=p, g=q):
        return lam("aa", stage(zero, b, end(zero, f, g), f, g))

    n = successor(t)
    f = lam("pp qq aa tt ww vv", stage(
        t, raw(K, t, z, p, q), app(app(p, p, q, a, n, w, end(n)), v)))
    g = lam("pp qq aa tt", app(
        stage(n, raw(back, t, z, p, q), end(n)), end(t)))
    need(f.normal and g.normal and f.free == g.free == {z.x}, "generators")

    def steps(u, n):
        for _ in range(n):
            u = step(u)
        return u

    visits = []
    for y in (z, I, K, lam("x y", app(var("x"), var("y")))):
        l, b = sub(f, z.x, y), sub(g, z.x, y)
        need(l.normal and b.normal, "installed normality")
        b0 = end(zero, l, b)
        left = stage(zero, raw(K, zero, y, l, b), steps(b0, 4), l, b)
        right = steps(stage(zero, raw(back, zero, y, l, b), b0, l, b), 6)
        need(left is right, "back and front disagree")
        if y is not z:
            need(l is not f, "generator erased controller")
        visits.append((len(l.free), len(b.free)))
    return visits


def slow_calls():
    rows = []
    for n in (2, 5, 12):
        blanks = [I]*n
        delayed = lam(" ".join("pad"+str(i) for i in range(n)),
                      lam("rr qq kk", app(q, J, I, I, I,
                          app(q, J, S, K, I, k, app(r, *blanks, r, q, k)))))
        t = app(delayed, *blanks, delayed, code(copied, 0), omega)
        need(inspect(t) == 0 and inspect(t, closed=True) == 4, "delayed rival")
        for phase in range(n):
            left, width = t, 0
            while left.op == "app":
                width += 1
                left = left.x
            need(width == n+3-phase, "wrong dummy arity")
            t = step(t)
        rows.append(n)
    return rows


if __name__ == "__main__":
    need(not sys.argv[1:], "arguments")
    print(json.dumps(dict(cuts=[holes(i) for i in range(3)],
                          rival_arguments=external(), link=link(), slow=slow_calls()), indent=2))
