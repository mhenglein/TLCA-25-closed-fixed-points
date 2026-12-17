"""Finite tests of the head-trace rules in notes/open-acceleration.md."""
from dataclasses import dataclass, replace
from itertools import count, product
import json
import sys


@dataclass(frozen=True, slots=True)
class Term:
    name: str
    children: tuple = ()
    tokens: frozenset = frozenset()

    def mark(self, marks):
        return replace(self, tokens=self.tokens | marks) if marks else self

    def erase(self):
        return Term(self.name, tuple(t.erase() for t in self.children))


def lam(names, body):
    for name in reversed(names):
        body = Term(name, (body,))
    return body


def app(head, *args):
    for arg in args:
        head = Term("@", (head, arg))
    return head


f = Term("f")
identity = lam(["i"], Term("i"))


def free(t):
    if not t.children:
        return {t.name}
    if len(t.children) == 1:
        return free(t.children[0]) - {t.name}
    return free(t.children[0]) | free(t.children[1])


fresh = count()


def insert(t, name, value):
    # Head arguments are closed except for f. A development under
    # a binder can also substitute hypotheses with local free names.
    if t.name == name:
        return t if t.children else value.mark(t.tokens)
    if len(t.children) == 1 and t.name in free(value):
        new = f"local{next(fresh)}"
        t = replace(t, name=new, children=(insert(t.children[0], t.name, Term(new)),))
    return replace(t, children=tuple(insert(c, name, value) for c in t.children))


def dev(t):
    # Unlabelled complete parallel development, independent of the trace.
    c = tuple(dev(a) for a in t.children)
    if len(c) == 2 and len(t.children[0].children) == 1:
        return insert(c[0].children[0], c[0].name, c[1])
    return Term(t.name, c)


@dataclass(frozen=True)
class Event:
    layer: int
    arity: int
    binder: Term
    parents: frozenset
    rank: int


def trace(t, n, silent=False, returns=False):
    initial = t.erase()
    events = []
    for layer in range(n):
        for _ in range(100):
            frames = []
            while len(t.children) == 2:
                frames.append((t.children[1], t.tokens))
                t = t.children[0]
            if t.name == "f":
                assert len(frames) == 1
                t = frames[0][0]
                if returns:
                    assert t.erase() == initial
                break
            assert len(t.children) == 1 and frames
            body = t.children[0]
            skip = silent and body.name == t.name and not body.children
            marks = frozenset() if skip else frozenset([len(events)])
            rank = max((events[i].rank + 1 for i in t.tokens), default=0)
            events.append(Event(layer, len(frames), t.erase(), t.tokens, rank))
            value, old = frames.pop()
            t = insert(body, t.name, value.mark(marks)).mark(marks | old)
            for arg, old in reversed(frames):
                t = app(t, arg).mark(old)
        else:
            raise AssertionError("test bound exceeded")
    return events


def projection(t, n, k):
    src = trace(t, n)
    keep = {i: e for i, e in enumerate(src) if e.rank >= k}
    index = {i: j for j, i in enumerate(keep)}
    for _ in range(k):
        t = dev(t)
    dst = trace(t, n)
    assert len(dst) == len(keep)
    for a, b in zip(keep.values(), dst, strict=True):
        assert (a.layer, a.arity) == (b.layer, b.arity)
        assert {index[i] for i in a.parents if i in keep} == b.parents


def queue(m):
    d, k, r, u = map(Term, "dkru")
    xs = [Term(f"x{i}") for i in range(m)]
    c = lam(["d", "k"], app(k, app(d, d)))
    y = app(c, c)
    cont = lam(["u"], app(f, app(r, r, *xs[1:], u)))
    t = lam(["r", *(x.name for x in xs)], app(xs[0], cont))
    return app(t, t, *([y] * m)), c, t


def queues():
    out = []
    for m in range(2, 9):
        x, c, t = queue(m)
        n = 4*m
        events = trace(x, n, returns=True)
        acts = [i for i, e in enumerate(events) if e.binder == c]
        ticks = [i for i, e in enumerate(events) if e.binder == t]
        assert len(acts) == len(ticks) == n
        for i, (a, b) in enumerate(zip(acts, ticks)):
            assert events[a].rank == i // m
            assert events[a].parents == set(acts[i % m:i:m])
            assert events[b].rank == i
            assert events[b].parents == set(ticks[:i])
        out.append(dict(m=m, layers=n, last_slow=events[a].rank,
                        last_dense=events[b].rank))
    return out


def rotors():
    cases = checks = 0
    for s in range(2, 5):
        r = Term("r")
        vs = [Term(f"v{i}") for i in range(1, s)]
        source = [app(r, r), *vs]
        for route in product(range(s), repeat=s):
            body = app(f, app(*(source[i] for i in route)))
            d = lam(["r", *(x.name for x in vs)], body)
            u = app(d, d)
            t = app(u, *([u] * (s-1)))
            n = 8
            events = trace(t, n, returns=True)
            assert len(events) == n*s
            j = route[0]
            for i in range(n):
                e = events[i*s+j]
                assert e.rank >= i+j
                if i:
                    # j = 0 supplies the next r. Otherwise the jth
                    # operand is an application which supplies pop 1.
                    assert (i-1)*s+j in events[i*s+min(j, 1)].parents
                assert events[i*s+s-1].rank >= i+s-1
            cases += 1
            if s <= 3:
                for k in (1, 2, 3):
                    projection(t, n, k)
                    checks += 1
    return cases, checks


def controls():
    # Dropping identities really changes the supplies. Here c's
    # operand is a whole application, and both root tokens survive.
    a = lam(["x"], app(f, app(Term("x"), Term("x"))))
    wrap = lam(["z"], app(Term("z"), a))
    x = app(wrap, app(identity, a))
    raw = trace(x, 4)
    free = trace(x, 4, silent=True)
    assert raw[2].parents == {0, 1} and free[2].parents == {0}
    projection(x, 6, 1)
    # A token at the root can be newer than a token at that same
    # root from a prior layer. The copy's interior stays unchanged.
    w = Term("w")
    z = Term("z")
    twice = app(lam(["z"], app(f, app(lam(["w"], app(f, app(w, a))), z))), a)
    again = trace(twice, 4)
    assert again[2].parents == {0, 1}
    assert again[2].binder == a
    for m in range(2, 9):
        body = app(Term("r"), Term("r"))
        for _ in range(m):
            body = app(f, body)
        d = lam(["r"], body)
        seq = trace(app(d, d), m * 6)
        assert [(e.layer, e.rank) for e in seq] == [(m*i, i) for i in range(6)]
    return dict(identity=[sorted(raw[2].parents), sorted(free[2].parents)],
                forwarded=sorted(again[2].parents), proper_periods=list(range(2, 9)))


LEAN = r"""import Init
namespace Chain
set_option autoImplicit false
theorem ray {A : Type} {r : A → A → Prop}
    (h : ¬WellFounded r) : ∃ f : Nat → A, ∀ i, r (f (i+1)) (f i) := by
  classical
  obtain ⟨a, ha⟩ := Classical.not_forall.mp
    (show ¬∀ x, Acc r x from fun xs => h (.intro xs))
  let S := { x : A // ¬Acc r x }
  have step (s : S) : ∃ t : S, r t.val s.val := by
    apply Classical.byContradiction
    intro bad
    apply s.property
    refine .intro _ (fun y e => ?_)
    exact Classical.byContradiction (fun n => bad ⟨⟨y, n⟩, e⟩)
  let g : Nat → S := Nat.rec ⟨a, ha⟩ (fun _ s => Classical.choose (step s))
  exact ⟨fun i => (g i).val, fun i => Classical.choose_spec (step (g i))⟩

-- de Bruijn indices. All inserted partners are closed in the indices.
inductive T where
  | f
  | v (k : Nat)
  | ap (a b : T)
  | lam (m : T)
open T

def subst (u : T) (d : Nat) : T → T
  | f => f
  | v k => if k == d then u else v k
  | ap a b => ap (subst u d a) (subst u d b)
  | lam m => lam (subst u (d+1) m)

def depth : T → Nat
  | lam (ap (v 0) n) => depth n + 1
  | lam (ap f (ap (v 0) n)) => depth n + 1
  | _ => 0

theorem noNew (u : T) (h : depth (lam u) = 0) (m : T) (d : Nat) :
    depth (subst (lam u) d m) = depth m := by
  induction m using depth.induct generalizing d with
  | case1 n ih => simp [subst, depth, ih]
  | case2 n ih => simp [subst, depth, ih]
  | case3 m h1 h2 =>
    cases m with
    | f => rfl
    | v k => simp [subst]; split <;> simp [h, depth]
    | ap _ _ => rfl
    | lam body =>
      cases body with
      | f => rfl
      | v k => simp [subst]; split <;> rfl
      | lam _ => rfl
      | ap a b =>
        cases a with
        | v k => cases k <;> simp_all [subst, depth] <;> split <;> rfl
        | ap _ _ | lam _ => rfl
        | f =>
          cases b with
          | v k => simp [subst]; split <;> rfl
          | f | lam _ => rfl
          | ap c _ =>
            cases c with
            | v k => cases k <;> simp_all [subst, depth] <;> split <;> rfl
            | _ => rfl
theorem descent (u b n : T) (v w : Bool) :
    let g := lam (if w then ap f (ap (lam b) n) else ap (lam b) n)
    let e := lam (if v then ap f (ap (T.v 0) u) else ap (T.v 0) u)
    depth (subst g 0 u) < depth e := by
  cases w <;> cases v <;> dsimp <;> rw [noNew _ (by rfl)] <;> simp [depth]

#print axioms ray
#print axioms descent
end Chain
"""


if __name__ == "__main__":
    if sys.argv[1:] == ["--stdin"]:
        print(LEAN)
        raise SystemExit
    assert __debug__
    cases, projections = rotors()
    print(json.dumps(dict(controls=controls(), queues=queues(), rotors=cases,
                          rotor_projections=projections), sort_keys=True, indent=2))
