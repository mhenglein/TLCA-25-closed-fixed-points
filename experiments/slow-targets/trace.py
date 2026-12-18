"""Pure beta controls for ordered binder histories and the slow driver."""
from collections import Counter
from dataclasses import dataclass
from itertools import count, product
import json
from pathlib import Path
from runpy import run_path
import sys

root = Path(__file__).resolve().parents[1]
lib = run_path(str(root / "protected-evaluations/trace.py"))
LEAN = lib["LEAN"].split("def readHalf")[0] + r"""
def stack (x : T A) : Nat → T A
  | 0 => x
  | n+1 => (stack x n) ·ₗ x

@[simp] theorem subStack (s : A → T B) (x : T A) (n : Nat) :
    sub s (stack x n) = stack (sub s x) n := by
  induction n <;> simp_all [stack, sub]

@[simp] theorem renStack (s : A → B) (x : T A) (n : Nat) :
    ren s (stack x n) = stack (ren s x) n := by
  induction n <;> simp_all [stack, ren]

theorem stackI (n : Nat) : Red (stack I n : T A) I := by
  induction n with
  | zero => exact .refl
  | succ n ih => exact .trans (.app ih .refl) fire

def half (n : Nat) : T A :=
  let r : T (Option (Option (Option (Option A)))) := var (some (some (some none)))
  let s : T (Option (Option (Option (Option A)))) := var (some (some none))
  let q : T (Option (Option (Option (Option A)))) := var (some none)
  let k : T (Option (Option (Option (Option A)))) := var none
  lam (lam (lam (lam (q ·ₗ J ·ₗ I ·ₗ I ·ₗ I ·ₗ
    (q ·ₗ J ·ₗ S ·ₗ K ·ₗ I ·ₗ k ·ₗ (stack s n ·ₗ r ·ₗ r ·ₗ s ·ₗ q ·ₗ k))))))

def rotor (n : Nat) : T A := stack I n ·ₗ half n ·ₗ half n ·ₗ I

-- h+1 identity heads lead to the same body with a restart of n+1 heads.
theorem phase (n h : Nat) (q k : Closed) :
    Red (stack I h ·ₗ half n ·ₗ half n ·ₗ I ·ₗ q ·ₗ k)
        (q ·ₗ J ·ₗ I ·ₗ I ·ₗ I ·ₗ
         (q ·ₗ J ·ₗ S ·ₗ K ·ₗ I ·ₗ k ·ₗ (rotor n ·ₗ q ·ₗ k))) := by
  apply Red.trans (Red.app (Red.app (Red.app (Red.app (.trans (.app (stackI h) .refl) fire) .refl) .refl) .refl) .refl)
  unfold half
  apply Red.trans (Red.app (Red.app (Red.app fire .refl) .refl) .refl)
  simp only [sub, subStack, plug, up]
  apply Red.trans (Red.app (Red.app fire .refl) .refl)
  simp only [sub, subStack, ren, renStack, plug, up]
  apply Red.trans (Red.app fire .refl)
  simp only [sub, subStack, plug, up]
  apply Red.trans fire
  simp only [sub, subStack, plug, cancel]
  exact .refl

theorem restart (B k : Closed) (n : Nat) :
    let q := dataTerm (repeated (compile (const B)) 0)
    Red (rotor n ·ₗ q ·ₗ k) (B ·ₗ (rotor n ·ₗ q ·ₗ k)) := by
  let p := repeated (compile (const B)) 0
  let q : Closed := dataTerm p
  have de : Red (q ·ₗ J ·ₗ S ·ₗ K ·ₗ I) (const B) :=
    .trans (decodeRed p) (decoded (const B) 0)
  apply Red.trans (phase n n q k)
  apply Red.trans (Red.app (test p) (Red.app (Red.app de .refl) .refl))
  apply Red.trans fire
  apply Red.app _ .refl
  apply Red.trans fire
  rw [cancel]
  exact .refl

theorem twoRuns (n before after : Nat) (hp : 1 ≤ n) (hb : before < n)
    (ha : after ≤ n) : before + after ≤ 2*n - 1 := by omega

-- Inputs, payments and powers here are already measured in ticks.
theorem minimum {H m N d : Nat} (hp : 2 ≤ H) (lower : N+d+5*H ≤ m)
    (alt : (∃ c, c ≤ N+H ∧ m ≤ d+c+3*H+H-1) ∨
      ∃ c r M e, c ≤ N+5*H ∧ M+c < N+r ∧
        N+d ≤ M+e ∧ (d+c ≤ m → r+e ≤ d+c)) : False := by
  rcases alt with ⟨c, _, _⟩ | ⟨c, r, M, e, _, _, _, _⟩ <;> omega

#print axioms phase
#print axioms restart
#print axioms twoRuns
#print axioms minimum
end ReturnChecks
"""
if __name__ == "__main__" and sys.argv[1:] == ["--stdin"]:
    print(LEAN, end="")
    sys.exit(0)

(var, lam, app, at, sub, step, get, paths, J, S, K, I, omega, code, copied,
 inspect, need) = [lib[n] for n in (
    "var lam app at sub step get paths J S K I omega code copied inspect need"
).split()]
r, s, q, k, barrier = map(var, ["rr", "ss", "qq", "kk", "barrier"])


def half(h, adorn=lambda _, t: t):
    spine = [adorn(i, s) for i in range(h)] + [
        adorn(h, r), adorn(h+1, r), adorn(h+2, s)]
    seq = spine[0]
    for pos, item in enumerate(spine[1:], start=h+3):
        seq = adorn(pos, app(seq, item))
    return lam("rr ss qq kk",
               app(q, J, I, I, I, app(q, J, S, K, I, k, app(seq, q, k))))


def phase(h, j):
    d = half(h)
    return app(*([I]*(h-j)), d, d, I)


def openings():
    table = []
    for n in [2, 3, 7, 12]:
        h = 2*n
        d = half(h)
        need(d.normal and not d.free, "half")
        key = code(copied, 0)
        for j in range(h+1):
            t = phase(h, j)
            for p in range(j, h):
                need(step(t) is phase(h, p+1), "wrong step")
                t = step(t)
            t = step(t)
            need(t.x.normal and t.y is I, "redex before s")
            t = step(t)
            need(get(t, "ddrrll") is phase(h, 0), "restart under q and k")
            tag = app(phase(h, j), key, omega)
            need(inspect(tag, closed=True) == 4, "field failed")
            need(inspect(tag) == 0, "closed program returned the open controller")
        table.append(dict(n=n, starting_phases=h+1))
    return table


def masks():
    h = 4
    # All one- and two-site blockages, then all subsets of eight recurrence
    # sites from the two halves.  Tag and code lie outside the prefix.
    size = 2*h + 5
    total = 2*size + h + 5

    def one(mask):
        def wrap(i, t):
            return app(barrier, t) if i in mask else t

        a = half(h, wrap)
        b = half(h, lambda i, t: wrap(size+i, t))
        base = 2*size
        ident = wrap(base+h+2, lam("i", wrap(base+h+3, var("i"))))
        term = app(*[wrap(base+j, I) for j in range(h)],
                   wrap(base+h, a), wrap(base+h+1, b), ident)
        term = wrap(base+h+4, term)
        for g in range(6):
            for _ in range(h+2):
                if term.normal:
                    return g
                matches = [p for p in paths(term) if get(term, p).op == "app"
                           and get(term, p).x.op == "lam"]
                need(len(matches) == 1, "nondeterministic prefix")
                term = at(term, matches[0], step)
            if term.op == "app" and term.x is barrier:
                term = term.y
            term = get(term, "ddrrll")
        return 6

    cases = {frozenset((i, j)) for i in range(total) for j in range(i, total)}
    recurrent = [t+p for t in [0, size] for p in (0, h, h+1, h+2)]
    cases.update(frozenset(i for i, bit in zip(recurrent, vector) if bit)
                 for vector in product([0, 1], repeat=8))
    stats = Counter(one(mask) for mask in cases)
    need(set(stats) == {0, 1, 2, 3, 6}, "blockage dates")
    return dict(sorted(stats.items()))


@dataclass(frozen=True)
class L:
    t: object
    w: tuple
    left: object = None
    right: object = None

    def prepend(self, p):
        return L(self.t, p+self.w, self.left, self.right)


def label(term):
    ids = count()

    def run(t):
        w = (next(ids),)
        if t.op == "var":
            return L(t, w)
        return L(t, w, run(t.x) if t.op == "app" else None, run(t.y))
    return run(term)


def rebuild(t, left, right):
    u = (lam(t.t.x, right.t) if t.t.op == "lam" else app(left.t, right.t))
    return L(u, t.w, left, right)


def replace(t, name, arg, abr):
    if name not in t.t.free:
        return t
    if t.t.op == "var":
        return arg.prepend(t.w + (abr,))
    left = None
    if t.t.op == "lam":
        need(t.t.x not in arg.t.free, "capture")
    else:
        left = replace(t.left, name, arg, abr)
    return rebuild(t, left, replace(t.right, name, arg, abr))


class Trace:
    """Hash-cons histories as a DAG. The serial optionally marks a chosen event."""

    def __init__(self, t, fresh=()):
        self.term = label(t)
        self.pool = {}
        self.binders = []
        self.fresh = fresh

    def go(self, p=""):
        old = self.term.t
        end = get(old, p)
        while end.op == "app" and end.x.op != "lam":
            p += "l"
            end = end.x
        need(end.op == "app", "missing redex")

        def descend(t, route):
            if route == "":
                b = t.left
                serial = len(self.binders)
                key = (serial if serial in self.fresh else None, b.w)
                name = self.pool.setdefault(key, len(self.pool))
                self.binders.append((name, b.w))
                body = replace(b.right, b.t.x, t.right, ("A", name))
                return body.prepend(t.w+(("R", name),))
            if route[0] == "l":
                return rebuild(t, descend(t.left, route[1:]), t.right)
            return rebuild(t, t.left, descend(t.right, route[1:]))

        self.term = descend(self.term, p)
        need(self.term.t is at(old, p, step), "disagreement with ordinary substitution")

    def longest(self):
        found = []
        for _, word in self.binders:
            best = 1
            for i, (name, _) in enumerate(self.binders[:len(found)]):
                if doubles(name, word):
                    best = max(best, 1+found[i])
            found.append(best)
        return max(found, default=0)


def doubles(name, word):
    return any(x == ("R", name) and ("A", name) in word[i+2:-1]
               for i, x in enumerate(word) if i > 0)


def delay_pairs():
    table = []
    for h in [4, 8, 24, 100]:
        hit = Trace(phase(h, 0), fresh=range(h+1))
        empty = lam(" ".join("arg"+str(i) for i in range(h)), I)
        miss = Trace(app(empty, *([I]*h), I), fresh=range(h+1))
        for _ in range(h+1):
            hit.go()
            miss.go()
        matched = (hit.longest(), miss.longest())
        need(matched == (h+1, 1), "chain count")
        table.append(dict(steps=h+1, identities=matched[0], dummies=matched[1]))
    return table

def contamination():
    # Use different names for the two future identities to retain provenance.
    i, l, u, v, x, y, z = map(var, "i l u v x y z".split())
    q0 = var("query")
    ident = lam("i", i)
    drop = lam("b", ident)
    pair = var("pair")
    B = lam("y z", app(lam("x", app(y, x)), z))
    A = app(lam("u query", app(u, lam("t", app(u, ident, lam("v", app(q0, v)))),
                                     ident, ident)), B)
    source = app(lam("l pair", app(pair, app(l, ident), app(l, drop))), A)
    need(not source.free, "open source")
    a = Trace(source, fresh={0})
    a.go("rrdd")
    a.go("r")
    for _ in range(6):
        a.go("rd")
    j = get(a.term.t, "rd")
    need(j is app(lam("v", app(q0, v)), ident), "j not the supplied binder")
    a.go("rd")
    need(doubles(a.binders[0][0], a.binders[-1][1]), "first step not visible at j")
    final = lam("pair", app(pair, ident, ident))
    a.go()
    for pref in ("dlr", "dr"):
        a.go(pref)
        a.go(pref)
    need(a.term.t is final, "first endpoint")
    copies = [6, 19, 22, 23]
    d = Trace(source, fresh=[i-1 for i in copies])
    d.go()
    for _ in range(8):
        d.go("dlr")
    d.go("dlr"+ "lld")
    d.go("dlr"+ "lrd")
    for _ in range(4):
        d.go("dr")
    for _ in range(5):
        d.go("dr"+ "lld")
    d.go("dr"+ "lldd")
    identities = app(lam("x", x), lam("v", v), ident)
    dummies = app(lam("x v", ident), ident, ident)
    need(d.term.t is lam("pair", app(pair, identities, dummies)), "displays")
    for pref in ("dlr", "dr"):
        d.go(pref)
    for pref in ("dlr", "dr"):
        d.go(pref)
    need(d.term.t is final, "second endpoint")

    # Compare whole histories including the special symbols for e on each path.
    # Also check both x binders and both v binders separately.
    def read(t, w):
        by_id = {num: key for key, num in t.pool.items()}
        return tuple(i if isinstance(i, int) else
                     (i[0], by_id[i[1]][0] is not None, read(t, by_id[i[1]][1])) for i in w)

    def tree(t, x):
        if x is None:
            return None
        return read(t, x.w), tree(t, x.left), tree(t, x.right)

    need(tree(a, a.term) == tree(d, d.term), "labels disagree")
    for k0, k1 in [(0, -4), (0, -3), (8, -2), (8, -1)]:
        need(read(a, a.binders[k0][1]) == read(d, d.binders[k1][1]),
             "misaligned supplying binder")
    event_word = read(a, a.binders[8][1])
    flags = [token[0] for token in event_word
             if isinstance(token, tuple) and token[1]]
    need(flags == ["R", "R", "A"], "unexpected transmission")
    names = {num: serial+1 for (serial, _), num in d.pool.items() if serial is not None}
    slots = [[op+str(names[num]) for x0 in word if isinstance(x0, tuple)
              for op, num in [x0] if num in names] for _, word in d.binders[-2:]]
    need(slots == [["R6", "R22", "A22"], ["R23", "R19", "A19"]], "wrong copies")
    return dict(a_length=len(a.binders), d_length=len(d.binders)-4,
                e=1, j=9, e_copies=copies, e_at_j=flags, projections=slots,
                same_binder_pairs=2, same_labelled_endpoint=True)

def prices():
    # For a whole path missing the chain, at most n steps before a stop,
    # and fewer than n before a D D that fires. Test both stopping modes.
    checks = 0
    for n in range(2, 50):
        h = 2*n
        worst = 0
        for j in range(h+1):
            for advanced in range(min(n, h-j)+1):
                worst = max(worst, advanced)
                checks += 1
                if advanced < n and j+advanced == h:
                    for further in range(n+1):
                        worst = max(worst, h-j+further)
                        checks += 1
        need(worst == h-1, "phase inequality")
    return checks


if __name__ == "__main__":
    need(not sys.argv[1:], "arguments")
    print(json.dumps(dict(restart=openings(), first_block_or_past_five=masks(),
                          path_histories=delay_pairs(), copies=contamination(),
                          price_cases=prices()), indent=2))
