"""Independent normal-term generation by entire spines, with de Bruijn levels."""
from collections import Counter
from functools import cache
import sys


def name(n):
    return "xyzuvwrstpqlmabc"[n]


def show(t, depth=0):
    lams, head, args = t
    n = depth + lams
    pre = ("λ" + " ".join(name(i) for i in range(depth, n)) + ".") if lams else ""

    def arg(a):
        s = show(a, n)
        return "(" + s + ")" if a[0] or a[2] else s
    return pre + " ".join([name(head), *map(arg, args)])


@cache
def arguments(size, depth):
    if size == 0:
        return ((),)
    return tuple((t, *rest) for k in range(1, size)
                 for t in normal(k, depth)
                 for rest in arguments(size-1-k, depth))


@cache
def normal(size, depth):
    return tuple((b, h, args) for b in range(size) for h in range(depth+b)
                 for args in arguments(size-1-b, depth+b))


def visit(t):
    yield t
    for a in t[2]:
        yield from visit(a)


def heads(t):
    return {h for _, h, _ in visit(t)}


def safe(t, depth=0):
    n = depth + t[0]
    used = heads(t)
    if 0 not in used and any(i not in used for i in range(depth, n)):
        return False
    return all(safe(u, n) for u in t[2])


def active(t):
    m = t[0] - 1
    needed = {i for _, i, args in visit(t) if 1 <= i <= m and args}
    while True:
        start = set(needed)
        for _, h, args in visit(t):
            if h != 0:
                continue
            for j, (b, a, rest) in enumerate(args, start=1):
                if j in needed:
                    if b or a == 0 and len(rest) < m:
                        return False
                    if 1 <= a <= m:
                        needed.add(a)
        if start == needed:
            return True


def simple(t):
    if 0 not in heads(t):
        return "constant"
    if t[1] == 0:
        return "head"
    if safe(t):
        return "safe"
    if active(t):
        return "arguments"
    return "?"


def as_indices(t, depth=0):
    n, h, a = t
    r = depth+n-1-h
    for p in a:
        r = r, as_indices(p, depth+n)
    for _ in range(n):
        r = r,
    return r


def node(t):
    return 1 + (sum(map(node, t)) if isinstance(t, tuple) else 0)


def shift(t, n, k=0):
    if isinstance(t, int):
        return t + (n if t>=k else 0)
    return tuple(shift(u, n, k+(len(t) == 1)) for u in t)


def inst(t, a, k=0):
    if isinstance(t, int):
        return shift(a, k) if t == k else t - (t > k)
    return tuple(inst(u, a, k+(len(t) == 1)) for u in t)


HEADER = r"""
import FrontierResearch.Head
import FrontierResearch.Guard
import FrontierResearch.FastestPoint.Development

namespace SizeAudit
open FrontierResearch T FastestPoint.Development
local infixl:70 " •ₗ " => T.app
abbrev O := T (Option Empty)
def z : O := var none
def U (f : Closed) : O := ren some f

def times {A : Type} (f : T A) (n : Nat) (x : T A) : T A :=
  Nat.rec (motive:=fun _ => T A) x (fun _ y => f •ₗ y) n

theorem tick (v : O) {m n : O} (e : dev m = v) (q : Beta v n) : Beta m n := by
  rw [←e] at q
  exact (FastestPoint.Development.all _).sound.trans q

theorem join (v : O) {m n : O} (p : Beta m v) (q : Beta n v) : Beta m n :=
  p.trans q.symm

theorem fill {m n : O} (e : Beta m n) (x : Closed) :
    Beta (sub (plug x) m) (sub (plug x) n) := by
  obtain ⟨_,a,b⟩ := churchRosser.mp e
  exact churchRosser.mpr ⟨_,a.map (fun h => h.subst (fun _ => Par.refl _)),
    b.map (fun h => h.subst (fun _ => Par.refl _))⟩

theorem timePlug (f x : Closed) (n : Nat) (v : O) :
    sub (plug x) (times (U f) n v) = times f n (sub (plug x) v) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change sub (plug x) (ren some f •ₗ times (U f) n v) =
      f •ₗ times f n (sub (plug x) v)
    rw [sub, cancel, ih]

theorem erase (f : Closed) (n : Nat)
    (e : Beta (times (U f) n z) (times (U f) n (U ident))) :
    FrontierResearch.Unique f := by
  have eq (t : Closed) (k : Fixed f t) : Beta t (times f n ident) := by
    have h := fill e t
    rw [timePlug,timePlug,U,cancel] at h
    have b (d : Nat) : Beta (times f d t) t := by
      induction d with
      | zero => exact .refl
      | succ d ih => exact (Beta.app .refl ih).trans k
    exact (b n).symm.trans h
  exact ⟨_, pointFixed f, fun u hu =>
    (eq u hu).trans (eq _ (pointFixed f)).symm⟩

theorem rotate (f a b g : Closed)
    (ef : Beta (U f •ₗ z) (U a •ₗ (U b •ₗ z)))
    (eg : Beta (U g •ₗ z) (U b •ₗ (U a •ₗ z)))
    (inf : Infinite g) : Infinite f := by
  obtain ⟨t,good,distinct⟩ := inf
  have inv (i : Nat) : Beta (b •ₗ (a •ₗ t i)) (t i) := by
    have h := fill eg (t i)
    simp only [U,sub,cancel] at h
    exact h.symm.trans (good i)
  refine ⟨fun i => a •ₗ t i, ?_, ?_⟩
  · intro i
    have h := fill ef (a •ₗ t i)
    simp only [U,sub,cancel] at h
    exact h.trans (.app .refl (inv i))
  · intro i j e
    exact distinct i j ((inv i).symm.trans ((Beta.app .refl e).trans (inv j)))

theorem mixed (f g t : Closed)
    (ef : Beta (U f •ₗ (U g •ₗ z)) (U t •ₗ z •ₗ (U g •ₗ z)))
    (eg : Beta (U g •ₗ z) (U t •ₗ z •ₗ z))
    (inf : Infinite g) : Infinite f := by
  obtain ⟨u,good,d⟩ := inf
  refine ⟨u,?_,d⟩
  intro i
  have r := fill ef (u i)
  have s := fill eg (u i)
  simp only [U,sub,cancel] at r s
  have k : Beta (g •ₗ u i) (u i) := good i
  exact (Beta.app .refl k.symm).trans
    (r.trans ((Beta.app .refl k).trans (s.symm.trans k)))

#print axioms erase
#print axioms rotate
#print axioms mixed
"""


def app(f, *args):
    for x in args:
        f = f, x
    return f


def lam(n, t):
    for _ in range(n):
        t = t,
    return t


def dev(t):
    if isinstance(t, int):
        return t
    if len(t) == 1:
        return (dev(t[0]),)
    f, x = t
    if isinstance(f, tuple) and len(f) == 1:
        return inst(dev(f[0]), dev(x))
    return dev(f), dev(x)


def path(t):
    for _ in range(10):
        yield t
        if node(t) > 250:
            break
        u = dev(t)
        if u == t:
            break
        t = u


def meet(m, n):
    a = list(path(m))
    for j, u in enumerate(path(n)):
        if u in a:
            return a.index(u), j


def need(e):
    if not e:
        raise ValueError("missing certificate")


def lean(t):
    if isinstance(t, int):
        v = "none"
        for _ in range(t):
            v = "(some " + v + ")"
        return "(var " + v + ")"
    if len(t) == 1:
        return "(lam " + lean(t[0]) + ")"
    return "(app " + lean(t[0]) + " " + lean(t[1]) + ")"


def wrap(t, k=0):
    if isinstance(t, int):
        need(t == k)
        return ".base"
    if len(t) == 1:
        return "(.lam " + wrap(t[0], k+1) + ")"
    return "(.app " + wrap(t[0], k) + ")"


def witness(m, n):
    a, b = meet(m, n)

    def ticks(v, n):
        if not n:
            return ".refl"
        u = dev(v)
        return f"(tick {lean(u)} rfl {ticks(u, n-1)})"
    return f"(join {lean(list(path(m))[a])} {ticks(m, a)} {ticks(n, b)})"


def rotate(f, a, b):
    g0 = list(path(app(b, app(a, 0))))[-1]
    g = lam(1, g0)
    return ("Infinite", "rotation",
            f"rotate _ {lean(a)} {lean(b)} {lean(g)}\n"
            f"      {witness(app(f, 0), app(a, app(b, 0)))} "
            f"{witness(app(g, 0), app(b, app(a, 0)))}\n"
            f"      (Head.firstArgument .refl {wrap(g0)})")


def mixed(f, g, t):
    return ("Infinite", "mixed",
            f"mixed _ {lean(g)} {lean(t)}\n"
            f"      {witness(app(f, app(g, 0)), app(t, 0, app(g, 0)))} "
            f"{witness(app(g, 0), app(t, 0, 0))}\n"
            f"      (Guard.infinite (by simp [Guard.Safe, Relevant.Uses]) "
            f"(by simp [Relevant.Uses]))")


def certificate(t):
    f = as_indices(t)
    u, v = 0, (0,)
    for n in range(1, 4):
        u, v = (f, u), (f, v)
        steps = meet(u, v)
        if steps:
            return ("FrontierResearch.Unique", "erase"+str(n),
                    f"erase _ {n} {witness(u, v)}")
    # X at a closed constant, ranging over the three sets of extra binders.
    for r, s, k in ((0, 0, 1), (1, 0, 1), (0, 1, 1), (0, 0, 2)):
        arg = lam(1+k, k)
        a = lam(2+r, app(r, lam(s, 1+r+s)))
        b = lam(1, app(0, arg))
        if f == lam(2+r, app(r, lam(s, app(1+r+s, arg)))):
            return rotate(f, a, b)
    # All occurrences in x x. Abstract this whole subterm.
    for b0 in (app(0, (1,), 1), app(0, 1, (1,)), app(0, app(1, (1,)))):
        a, b = lam(2, b0), lam(1, app(0, 0))
        if list(path(app(a, app(b, 0))))[-1] == f[0]:
            return rotate(f, a, b)
    # Mixed identities T(z,Gz), T(z,z).
    call = app(1, (1,))
    cases = [
        (app(0, 1, call), app(0, 1, app(0, 0)), app(0, 1, app(0, 0))),
        (app(0, call, 1), app(0, app(0, 1), 1), app(0, app(0, 2), 1)),
        (app(0, app(call, 1)), app(0, app(0, 1)), app(0, app(0, 1))),
        (app(0, app(1, call)), app(0, app(1, 0)), app(0, app(1, 0))),
    ]
    for body, g, m in cases:
        if lam(2, body) == f:
            return mixed(f, lam(2, g), lam(3, m))
    raise ValueError(f"UNKNOWN at {show(t)}")


@cache
def raw(n, d):
    if n == 1:
        return tuple(range(d))
    return (tuple((a,) for a in raw(n-1, d+1))
            + tuple((u, v) for i in range(1, n-1)
                    for u in raw(i, d) for v in raw(n-i-1, d)))


def raw_check(table, proofs):
    d = lam(1, app(0, 0))
    r = lam(2, app(1, 1))
    omega = app(d, d)
    dr = app(d, r)
    # False means infinitely many. True means unique.
    results = {**table, omega: False, (omega,): True, dr: True}
    if proofs:
        print(f"theorem diverge : Infinite {lean(omega)} := Relevant.omegaExample")
        print(f"theorem constD : FrontierResearch.Unique {lean((omega,))} := singleton {lean(omega)}")
        print(f"theorem constR : FrontierResearch.Unique {lean(dr)} := "
              f"erase _ 1 {witness(app(dr, 0), app(dr, (0,)))}")
        print("#print axioms diverge\n#print axioms constD\n#print axioms constR")
        return
    costs, total = Counter(), Counter()
    for size in range(1, 11):
        ts = raw(size, 0)
        need(len(ts) == len(set(ts)))
        bucket = Counter()
        for t in ts:
            need(node(t) == size)
            for k, v in enumerate(path(t)):
                if v in results:
                    bucket[results[v]] += 1
                    costs[k] += 1
                    break
            else:
                raise ValueError(f"UNKNOWN {t}")
        print(size, len(ts), bucket[True], bucket[False])
        total.update(bucket)
    print("all", sum(total.values()), total[True], total[False],
          "rounds", dict(sorted(costs.items())))


def run(proofs):
    table = {}
    if proofs:
        print(HEADER)
    total = Counter()
    proof_count = 0
    for n in range(1, 11):
        ts = normal(n, 0)
        need(len({as_indices(t) for t in ts}) == len(ts))
        verdicts = Counter()
        for t in ts:
            need(node(as_indices(t)) == n)
            tag = simple(t)
            if tag == "?":
                kind, tag, proof = certificate(t)
                if proofs:
                    print(f"-- {show(t)}")
                    print(f"theorem item{proof_count} : {kind} {lean(as_indices(t))} :=\n    {proof}")
                    print(f"#print axioms item{proof_count}")
                proof_count += 1
            verdicts[tag] += 1
            table[as_indices(t)] = tag in {"constant", "erase1", "erase2", "erase3"}
        total.update(verdicts)
        if not proofs:
            one = sum(verdicts[k] for k in ("constant", "erase1", "erase2", "erase3"))
            print(n, len(ts), one, len(ts)-one, dict(sorted(verdicts.items())))
    if not proofs:
        print(sum(total.values()), dict(sorted(total.items())), "Lean cases", proof_count)
    raw_check(table, proofs)
    if proofs:
        print("end SizeAudit")


if __name__ == "__main__":
    if sys.argv[1:] == ["--frontier"]:
        rows = {show(t): t for t in normal(10, 0)}
        names = [s.split("    normal")[0] for s in sys.stdin.read().splitlines()
                 if s.startswith("λ")]
        need(len(names) == len(set(names)) == 66)
        for group in (names[:59], names[59:]):
            counts = Counter()
            for item in group:
                t = rows[item]
                tag = simple(t)
                if tag == "?":
                    tag = certificate(t)[1]
                need(tag in {"head", "safe", "arguments", "rotation", "mixed"})
                counts[tag] += 1
            print(len(group), dict(sorted(counts.items())))
    elif sys.argv[1:] in ([], ["--stdin"]):
        run(bool(sys.argv[1:]))
    else:
        raise SystemExit("use --stdin for Lean, --frontier for the original 66")
