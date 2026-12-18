"""Finite substitutions, with independent fresh-name and de Bruijn checks."""
from collections import Counter
import json
from pathlib import Path
import runpy
import sys

root = Path(__file__).resolve().parents[1]
old = runpy.run_path(str(root / "release-balance/trace.py"))
app, walk, I, at, redex, need, lam, D, t0, succ, f, g, base, stage = (
    old[k] for k in "app walk I at redex need lam D t0 succ f g base stage".split())
one, sites = (old["gate"][k] for k in ("one", "bound_sites"))
stats = Counter()


def G(a):
    return base(f, g, a, t0)


def L(a, v):
    return app(stage(f, g, a, succ(t0), I, base(f, g, a, succ(t0))), v)


# In R the indices r, y, h, a are 3, 2, 1, 0. Under u, y is 3.
Y0 = (G(app(0, I)),)
Y1 = (L(app(0, I), app(Y0, 0)),)
nxt = (L(app(0, I), app(3, 0)),)
susp = (1,)
R = lam(4, app(0, D, stage(f, g, 0, t0, app(3, 3, nxt, 1), app(2, susp))))
X = app(R, R, Y0, I)


def start(term, mode):
    def price(i, u):
        if mode == "cyclic":
            return 1+i % 7
        if mode == "positive":
            return 1
        if mode == "trial" and u == nxt[0]:
            return 2
        return int(isinstance(u, tuple) and len(u) == 2)
    return term, {p: price(i, u) for i, (p, u) in enumerate(walk(term))}


def step(obj, path, sigma):
    term, w = obj
    result = one(term, path)
    stats["beta"] += 1
    binder = path+(0,)
    body = path+(0, 0)
    positions = list(sites(at(term, body)))
    stats["multiple"] += len(positions) >= 2
    out = {p: v for p, v in w.items() if p[:len(path)] != path}
    # Rebuild the surviving interior and splice argument copies at the leaves.
    for p, u in walk(at(term, body)):
        if p in positions:
            for q, _ in walk(at(term, path+(1,))):
                out[path+p+q] = w[path+(1,)+q]
            out[path+p] += w[body+p] + sigma*w[binder]
        else:
            out[path+p] = w[body+p]
    out[path] += w[path]
    need(out.keys() == {p for p, _ in walk(result)}, "missing sites")
    need(all(out[p] >= 1 for p, u in walk(result)
             if isinstance(u, tuple) and len(u) == 2), "lost application")
    return result, out


def focus(obj, where):
    term, w = obj
    u = at(term, where)
    return u, {p: w[where+p] for p, _ in walk(u)}


def spine(obj, n, sigma, prefix=()):
    for i in reversed(range(n)):
        obj = step(obj, prefix+(0,)*i, sigma)
    return obj


def test_trial():
    # Common selected payload U after either opening X or expanding Y0.
    obj = start(X, "trial")
    need(sum(v == 2 for v in obj[1].values()) == 2, "wrong paid sites")
    field = spine(obj, 3, 0)
    stage0 = focus(field, (0, 1))
    left = focus(stage0, (0, 1, 1))
    need(left[0] == app(R, R, Y1, I), "old slot")
    left = step(left, (0, 1, 0, 1), 0)
    right = spine(obj, 4, 0, (0, 1, 0))
    need(left[0] == right[0], "different U")
    excess = [left[1][p] - v for p, v in right[1].items()]
    need(min(excess) >= 0, "entrywise")
    tail = step(focus(stage0, (1,)), (), 0)
    tail = step(tail, (0, 1), 0)
    need(tail[0] == G(0), "original tail")
    return dict(nodes=len(excess), strict=sum(e > 0 for e in excess),
                left_surplus=sum(excess))


def rows(mode, sigma, n=4, k=8):
    current = start(X, mode)
    M = max(current[1].values())
    readings, apps, tags = [], [], []
    for i in range(n+1):
        field = spine(current, 3, sigma)
        tags.append(field[1][(0, 0, 1, 0, 0, 1, 1, 0, 0)])
        node = focus(field, (0, 1))
        current = focus(node, (0, 1, 1))
        front = spine(node, 6, sigma)
        need(at(front[0], (1, 0, 0, 1, 1)) == current[0], "wrong continuation")
        tail = focus(front, (1, 1))
        need(focus(spine(front, 6, sigma), (1, 1, 1)) == tail, "lost tail")
        row, roots = [], []
        for j in range(1, k+1):
            if redex(tail[0]):
                tail = step(tail, (), sigma)
            if j <= i:
                s = app(susp, I)
                need(tail[0] == L(s, tail[0][1]), "prepared")
                tail = step(tail, (0, 0, 1, 0), sigma)
            else:
                if j == i+1:
                    need(tail[0] == G(app(susp, I)), "delayed tail")
                    tail = step(tail, (0, 1), sigma)
                need(tail[0] == G(0), "fresh")
                tail = spine(tail, 4, sigma)
            head = (0, 0, 1, 0)
            need(at(tail[0], head) == 0, "free field name")
            row.append(tail[1][head])
            roots.append(tail[1][()])
            if j <= i:
                need(row[-1] <= 2*M, "prepared head too expensive")
            elif sigma or mode != "applications":
                need(row[-1] >= j-i, "cheap G")
            tail = focus(tail, (1,))
        readings.append(row)
        apps.append(roots)
    need(max(tags) <= M and len(set(tags[1:])) == 1, "tag")
    if mode == "applications" and sigma == 0:
        need(len(set(readings[0])) == 1, "control grew")
    if mode == "positive" and sigma == 0:
        need(len(set(apps[0][1:])) == 1, "old reading grew")
    return dict(start=mode, sigma=sigma, tags=tags,
                heads=readings, first_row_applications=apps[0])

def ordered_step(obj, path):
    t, w = obj
    out = one(t, path)
    stats["ordered_beta"] += 1
    b = w[path+(0,)]
    arg = path+(1,)
    body = path+(0, 0)
    inserts = [path+p for p in sites(at(t, body))]
    result = {}
    for q, _ in walk(out):
        if q[:len(path)] != path:
            result[q] = w[q]
            continue
        v = next((p for p in inserts if q[:len(p)] == p), None)
        if v is None:
            history = w[body+q[len(path):]]
        else:
            history = w[arg+q[len(v):]]
            if v == q:
                history = w[body+v[len(path):]] + (("A", b),) + history
        if q == path:
            history = w[path] + (("R", b),) + history
        result[q] = history
    return out, result


def ordered_control():
    T = app((app(0, 0),), app(D, D))
    t = T, {p: (i,) for i, (p, _) in enumerate(walk(T))}
    both = ordered_step(t, ())
    need(both[0] == app(app(D, D), app(D, D)), "two copies")

    def compare(obj):
        left = focus(obj, (0,))
        right = focus(obj, (1,))
        need(left[0] == right[0], "shapes")
        need(left[1][()] != right[1][()], "root prefixes")
        interior = [p for p, _ in walk(left[0]) if p]
        need(all(left[1][p] == right[1][p] for p in interior), "interior")
        return len(interior)

    opened = ordered_step(ordered_step(both, (0,)), (1,))
    need(opened == ordered_step(ordered_step(t, (1,)), ()), "residuals")
    return [compare(both), compare(opened)]


def guards():
    count = 0
    for t in (I, D, app(I, I)):
        q = 3
        code = (old["guarded"](t, q),)
        need(not any(redex(u) for _, u in walk(code)), "redex in code")

        def clear(obj, path, ref, sigma):
            for _ in range(q):
                obj = step(obj, path, sigma)
            if not isinstance(ref, int):
                if len(ref) == 2:
                    obj = step(obj, path+(0,), sigma)
                for i, v in enumerate(ref):
                    obj = clear(obj, path+(i,), v, sigma)
            return obj

        for sigma in (0, 1, 3):
            opened = step(start(app(code, I), "applications"), (), sigma)
            out, w = clear(opened, (), t, sigma)
            need(t == out and min(w.values()) >= q, "unpaid guard")
            count += len(w)
    return count


LEAN = r"""inductive Hist where
  | nil
  | atom (p : Nat) (t : Hist)
  | res (b t : Hist)
  | arg (b t : Hist)

def value (s : Nat) : Hist → Nat
  | .nil => 0
  | .atom p t => p + value s t
  | .res _ t => value s t
  | .arg b t => s * value s b + value s t

inductive Delete : Hist → Hist → Prop where
  | nil : Delete .nil .nil
  | atom {t u} (p : Nat) : Delete t u → Delete (.atom p t) (.atom p u)
  | res {b c t u} : Delete b c → Delete t u → Delete (.res b t) (.res c u)
  | arg {b c t u} : Delete b c → Delete t u → Delete (.arg b t) (.arg c u)
  | dropA {t u} (p : Nat) : Delete t u → Delete t (.atom p u)
  | dropR {t u} (b : Hist) : Delete t u → Delete t (.res b u)
  | dropB {t u} (b : Hist) : Delete t u → Delete t (.arg b u)

theorem project {t u} (s : Nat) (d : Delete t u) : value s t ≤ value s u := by
  induction d with
  | nil => exact Nat.le_refl _
  | atom p _ ih => exact Nat.add_le_add_left ih p
  | res _ _ _ ih => exact ih
  | arg _ _ ib it => exact Nat.add_le_add (Nat.mul_le_mul_left s ib) it
  | dropA p _ ih => exact Nat.le_trans ih (Nat.le_add_left _ _)
  | dropR _ _ ih => exact ih
  | dropB _ _ ih => exact Nat.le_trans ih (Nat.le_add_left _ _)

theorem noLanding (W : Nat → Nat → Nat) (i K C : Nat)
    (later : ∀ n k, 0 < k → W n k ≤ W (n+1) k)
    (fresh : ∀ k, K < k → k-K ≤ W 0 k)
    (cheap : ∀ n k, 0 < k → k ≤ i+n → W n k ≤ C) : False := by
  let k := K + C + 1
  have kp : 0 < k := Nat.zero_lt_succ _
  have bound : ∀ n, W 0 k ≤ W n k := by
    intro n
    induction n with
    | zero => exact Nat.le_refl _
    | succ n ih => exact Nat.le_trans ih (later n k kp)
  have bad := Nat.le_trans (fresh k (by omega))
    (Nat.le_trans (bound k) (cheap k k kp (Nat.le_add_left _ _)))
  omega

#print axioms project
#print axioms noLanding"""


if __name__ == "__main__":
    if sys.argv[1:] == ["--stdin"]:
        print(LEAN)
    else:
        need(len(sys.argv) == 1, "unexpected arguments")
        result = dict(equal_interiors=ordered_control(), trial=test_trial(),
                      guard_sites=guards(), readings=[
                          rows("positive", 0), rows("applications", 1),
                          rows("cyclic", 3), rows("applications", 0)])
        print(json.dumps(result, sort_keys=True, ensure_ascii=False))
        print(json.dumps(stats, sort_keys=True))
