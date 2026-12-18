"""First-back control. The positive addresses in this syntax check are fillers."""
from functools import cache
from itertools import product
import json
from pathlib import Path
from runpy import run_path
import sys

lp = run_path(str(Path(__file__).resolve().parents[1] / "level-proof/trace.py"))
app, lam, step, var, sub, at, I = (
    lp[k] for k in "app lam step var sub at I".split())
omega = app(lp["beta"]["omega"], lp["beta"]["omega"])
pair, get = lp["pair"], lp["beta"]["get"]
protect = lp["protect"]
a, f, g, t, y, r, i, c, x, n, u = map(var, "afgtyricxnu")
v, z, guard, slot = map(var, ["vv", "zz", "gg", "slot"])
yes = lam("x y", x)
no = lam("x y", y)
filler = pair(I, I)


def succ(q):
    return lam("h", app(q, var("h"), I))


def num(k):
    return lam("h", app(var("h"), *([I]*(k+1))))


def check_index(n):
    # Ignore the first I. Each additional I sets the accumulator to false.
    d, b = map(var, ["dd", "bb"])
    receiver = lam("dd bb u", app(u, yes, yes, I, app(d, d, no), b))
    return app(n, lam("ignore", app(receiver, receiver, yes)), yes)


def branch(body):
    return lam("discard s", app(body, var("s")))


def program(body):
    trial = app(check_index(n), branch(body), branch(filler))
    return lam("vv gg n zz", protect(trial, guard))


def control(h, v, z):
    return lam("n", app(n, I, *([I]*h), v, v, I, n, z))


def raw(h, v, z, tag, q):
    marker = lam("mark", app(var("mark"), z)) if tag is no else tag
    return app(q, I, control(h, v, z), q, pair(q, marker))


class Model:
    def __init__(self, h, key):
        self.h = h
        self.key = key
        self.anchor = pair(num(0), pair(key, omega))
        self.left = program(self.anchor)
        self.spec = pair(num(0), pair(app(z, key),
                         self.call(v, app(z, key), self.changed(v, z))))
        self.right = program(self.spec)
        assert self.right.normal and not self.right.free
        assert self.left.normal and not self.left.free

    def front(self):
        fg, gf = app(f, f, g), app(g, f, g)
        token = app(a, raw(self.h, self.left, I, yes, t))
        return lam("f g t y tail", app(fg, t, token,
            app(fg, succ(t), y, app(gf, succ(t)), var("tail"))))

    def back(self, v, z):
        fg, gf = app(f, f, g), app(g, f, g)
        token = app(a, raw(self.h, v, z, no, t))
        return lam("f g t", app(fg, succ(t), token,
            app(gf, succ(t)), app(gf, t)))

    def install(self, v, z, q):
        l, b = self.front(), self.back(v, I)
        tail = app(self.back(v, z), l, b, num(0))
        return lam("a", app(l, l, b, num(0), app(a, q), tail))

    def changed(self, v, z):
        return self.install(v, z, self.anchor)

    def call(self, v, key, candidate):
        d = lam("r i c x", self.install(v, I, pair(i, pair(c,
            app(r, r, succ(i), c, x)))))
        return app(d, d, succ(num(0)), key, candidate)

    def row(self, key, candidate):
        return self.install(self.right, I, pair(num(0), pair(key,
            self.call(self.right, key, candidate))))


# A separate de Bruijn implementation for checking the named head paths.
# Intern nodes so traversals shared between copies of V are cheap.
class DB:
    __slots__ = ("tag", "left", "right")

    def __init__(self, tag, left, right):
        self.tag, self.left, self.right = tag, left, right


make = cache(DB)


@cache
def db(q, names=()):
    if q.op == "var":
        return make("v", names.index(q.x) if q.x in names else q.x, None)
    if q.op == "lam":
        return make("l", db(q.y, (q.x,)+names), None)
    return make("a", db(q.x, names), db(q.y, names))


@cache
def subst(q, depth, shift, arg):
    if q.tag == "v":
        index = q.left
        if type(index) is str or index < depth:
            return q
        if arg is not None and index == depth:
            return subst(arg, 0, depth, None)
        return make("v", index+shift, None)
    if q.tag == "l":
        return make("l", subst(q.left, depth+1, shift, arg), None)
    return make("a", subst(q.left, depth, shift, arg),
                subst(q.right, depth, shift, arg))


def head(q):
    assert q.tag == "a"
    if q.left.tag == "l":
        return subst(q.left.left, 0, -1, q.right)
    return make("a", head(q.left), q.right)


def replay(q, path, count):
    for _ in range(count):
        before = get(q, path)
        after = step(before)
        assert head(db(before)) == db(after)
        q = at(q, path, lambda _: after)
    return q


def clean_guards(q, template):
    if template.normal:
        return q
    if template.op == "lam":
        assert q.op == "lam" and q.x == template.x
        return lam(q.x, clean_guards(q.y, template.y))
    assert q.op == q.x.op == "app" and q.x.x is I
    left = clean_guards(q.x.y, template.x)
    right = clean_guards(q.y, template.y)
    return step(app(I, left, right))


def binder(q, prefix, stats, forced):
    count = 0
    tag = q.y
    while q.op != "lam":
        assert q.y is tag
        after = replay(q, "", 1)
        if forced and count < prefix:
            assert count_redex(q) == 1
            stats["unique_steps"] += 1
        count += 1
        assert count < 1500
        q = after
    assert count >= prefix
    stats["raw_steps"] += count
    return q


def expose(model, k, left_side, arg, stats):
    code = model.left if left_side else model.right
    label = yes if left_side else no
    if left_side:
        assert arg is I
    q = raw(model.h, code, arg, label, num(k))
    literal = model.anchor if left_side else model.spec
    if k:
        literal = filler
    q = binder(q, 2*k+model.h+7, stats, arg is I)
    # e-guards are installed before z and v are supplied.
    q = clean_guards(q, branch(literal).y)
    q = replay(q, "d", 1)
    assert q is sub(sub(literal, "vv", code), "zz", arg)
    stats["raw_branches"] += 1
    return q


def inside(m, delay, label, stats):
    # The recursive packet already lies beneath a literal list binder.
    w, d, hole = map(var, ["ww", "dd", "hole"])
    tag = lam("tag", app(var("tag"), label))
    g = app(w, lam("unused", I))
    args = [I]*delay
    body = pair(num(0), pair(m.key, m.call(m.right, m.key,
                m.install(m.right, I, hole))))
    guarded = sub(protect(body, g), "hole", app(g, d, *args, d, w))
    names = ["q"+str(j) for j in range(delay)] + ["dd", "ww"]
    half = lam(" ".join(names), guarded)
    assert half.normal and not half.free
    start = q = app(half, *args, half, tag)
    assert not q.free
    for _ in range(delay+2):
        assert q.y is tag
        # Only the spine redex and steps in the final operand are available.
        assert count_redex(q) == count_redex(label)+1
        q = replay(q, "", 1)
        stats["packet_supplies"] += 1
    assert q.op == "lam"
    q = lp["decode"](q, body, 3)
    site = "drdrrdlrr"
    q = at(q, site, lambda t: lp["steps"](t, 3))
    assert get(q, site) is start
    assert q is sub(body, "hole", start)
    assert m.install(m.right, I, q) is m.row(m.key, m.install(m.right, I, start))
    stats["delayed_packets"] += 1


@cache
def count_redex(q):
    if q.normal:
        return 0
    if q.op == "lam":
        return count_redex(q.y)
    return int(q.x.op == "lam")+count_redex(q.x)+count_redex(q.y)


def promise(stats):
    for arity in range(1, 10):
        names = ["a"+str(j) for j in range(arity)]
        key = lam(" ".join(names), app(omega, *map(var, names), I))
        for j in range(arity+1):
            eta = lam(" ".join(["x"]+names[:j]), app(x, *map(var, names[:j])))
            q = replay(app(eta, key), "", 1)
            q = replay(q, "d"*j, j)
            assert q is key
            view = step(app(eta, slot))
            for _ in range(j):
                assert view.op == "lam"
                view = view.y
            assert view is app(slot, *map(var, names[:j]))
            stats["eta_labels"] += 1
        other = lam("ignore", key)
        assert step(app(other, key)) is key and step(app(other, slot)) is key
        stats["constant_labels"] += 1


def run():
    stats = dict(raw_steps=0, unique_steps=0, raw_branches=0,
                 open_joins=0, closed_joins=0, literal_restores=0,
                 delayed_packets=0, packet_supplies=0, eta_labels=0, constant_labels=0)
    promise(stats)
    for h, key in product([0, 2, 13, 36], [I, lam("x", app(omega, x))]):
        m = Model(h, key)
        F, G = m.front(), m.back(m.right, I)
        assert F.normal and G.normal
        assert F.free == G.free == {"a"}
        for k in [1, 3, 8]:
            for left in [False, True]:
                assert expose(m, k, left, I, stats) is filler
        for label, delay in product([I, app(I, I), omega, app(omega, I)], [3, 14]):
            inside(m, delay, label, stats)
        old = expose(m, 0, True, I, stats)
        assert old is m.anchor
        P = m.changed(m.right, I)
        assert not P.free
        for arg in [slot, I, app(I, I), omega, app(omega, I), lam("z", omega)]:
            term = m.changed(m.right, arg)
            assert term.free == arg.free
            assert term is sub(m.changed(m.right, slot), "slot", arg)
            row = m.row(app(arg, key), term)
            by_back = replay(term, "dr", 3)
            by_front = replay(row, "d", 5)
            back_site, front_site = "drllrr", "dlrr"
            assert get(by_back, back_site) is raw(h, m.right, arg, no, num(0))
            assert get(by_front, front_site) is raw(h, m.left, I, yes, num(0))
            packet = expose(m, 0, False, arg, stats)
            assert packet is pair(num(0), pair(app(arg, key),
                                m.call(m.right, app(arg, key), term)))
            back_join = at(by_back, back_site, lambda _: packet)
            front_join = at(by_front, front_site, lambda _: old)
            assert back_join is front_join
            stats["open_joins" if arg is slot else "closed_joins"] += 1
            if arg is I:
                # Remove exactly the two I K heads, leaving P untouched.
                packet = replay(packet, "drdlr", 1)
                packet = replay(packet, "drdrlr", 1)
                assert packet is pair(num(0), pair(key, m.call(m.right, key, P)))
                assert get(packet, "drdrr") is P
                stats["literal_restores"] += 1
    return stats


LEAN = r"""import FrontierResearch.ZeroReturn.Search
import FrontierResearch.Directed.Budget
namespace Level
open FrontierResearch T Directed.Budget

-- From JoinCost/Grid through fill, to avoid building uncached imports.
section
variable {X U V : Closed} {i j : Nat}
theorem column (p : Rounds i X U) (q : Par X V) :
    ∃ T, Rounds i V T ∧ Par U T := by
  induction p generalizing V with
  | done => exact ⟨_,.done,q⟩
  | more a _ ih =>
    obtain ⟨_,w,d⟩ := a.diamond q
    obtain ⟨_,l,r⟩ := ih w
    exact ⟨_,.more d l,r⟩

theorem fill (p : Rounds i X U) (q : Rounds j X V) :
    ∃ T, Rounds i V T ∧ Rounds j U T := by
  induction q generalizing U with
  | done => exact ⟨_,p,.done⟩
  | more a _ ih =>
    obtain ⟨_,w,d⟩ := column p a
    obtain ⟨_,l,r⟩ := ih w
    exact ⟨_,l,.more d r⟩

end

variable {x y z : Closed} {n h d w k : Nat}

def Near (x y : Closed) (n : Nat) :=
  ∃ i j t, Rounds i x t ∧ Rounds j y t ∧ i+j ≤ n

theorem triangle (a : Near x y n) (b : Near y z k) : Near x z (n+k) := by
  obtain ⟨_,_,_,p,q,_⟩ := a
  obtain ⟨_,_,_,u,v,_⟩ := b
  obtain ⟨_,s,t⟩ := fill q u
  exact ⟨_,_,_,Directed.Budget.append p t, Directed.Budget.append v s, by omega⟩

variable {A : Closed → Closed → Closed}

def Words (A : Closed → Closed → Closed) : List Closed → Closed → Closed
  | [], t => t
  | c::l, t => A c (Words A l t)

variable {E : Type} {D : Closed → Prop} {tip : E → Closed} {weight : E → Nat}
def Hit (D : Closed → Prop) (tip : E → Closed) (weight : E → Nat) (n : Nat) :=
  ∃ u i m, D u ∧ Near u (tip i) m ∧ m + weight i ≤ n

def Pay (A : Closed → Closed → Closed) (D : Closed → Prop)
    (tip : E → Closed) (weight : E → Nat) (h : Nat) :=
  ∀ u c y n, D u → Near u (A c y) n →
    Hit D tip weight n ∨ ∃ v k, D v ∧ Near v y k ∧ k+h ≤ n

def Route (D : Closed → Prop) (tip : E → Closed) (weight : E → Nat)
    (P : Closed → Prop) :=
  ∀ u y n, D u → P y → Near u y n →
    Hit D tip weight n ∨ ∃ v y' k, D v ∧ P y' ∧ Near v y' k ∧ k < n

theorem monotoneHit (p : Hit D tip weight n) (le : n ≤ k) : Hit D tip weight k := by
  obtain ⟨v,i,j,a,b,c⟩ := p
  exact ⟨v,i,j,a,b,Nat.le_trans c le⟩

theorem wordStep (r : Pay A D tip weight h) (a : D x)
    (l : List Closed) (p : Near x (Words A l y) n) :
    Hit D tip weight n ∨ ∃ v k, D v ∧ Near v y k ∧ k+l.length*h ≤ n := by
  induction l generalizing x n with
  | nil => exact .inr ⟨_,_,a,p,by simp⟩
  | cons c l ih =>
    rcases r _ _ _ _ a p with g | ⟨v,m,e,b,w⟩
    · exact .inl g
    rcases ih e b with g | ⟨u,k,d,t,j⟩
    · exact .inl (monotoneHit g (by omega))
    refine .inr ⟨_,_,d,t,?_⟩
    rw [List.length_cons, Nat.succ_mul]
    omega

variable {P : Closed → Prop}
theorem routeStep (r : Route D tip weight P) (a : D x) (b : P y)
    (p : Near x y n) : Hit D tip weight n := by
  induction n generalizing x y with
  | zero =>
    rcases r _ _ _ a b p with g | ⟨_,_,_,_,_,_,l⟩
    · exact g
    · omega
  | succ n ih =>
    rcases r _ _ _ a b p with g | ⟨v,y',k,t,f,⟨l,j,s,h,d,c⟩,m⟩
    · exact g
    exact monotoneHit (ih t f ⟨_,_,_,h,d,by omega⟩) (by omega)

def Allowed (A : Closed → Closed → Closed) (tip : E → Closed) (weight : E → Nat)
    (P : Closed → Prop) (h : Nat) :=
  ∀ i, (∃ y c, P y ∧ Near (tip i) y c ∧ c < weight i) ∨
    ∃ l c, Near (tip i) (Words A l (tip i)) c ∧ c < weight i ∧ c < l.length*h

theorem separate (r : Pay A D tip weight h) (s : Route D tip weight P)
    (a : Allowed A tip weight P h) (n : Nat) : ¬ Hit D tip weight n := by
  induction n with
  | zero =>
    rintro ⟨_,i,_,_,_,f⟩
    rcases a i with ⟨_,_,_,_,h⟩ | ⟨_,_,_,h,_⟩ <;> omega
  | succ n ih =>
    rintro ⟨u,i,m,t,b,l⟩
    rcases a i with ⟨y,c,d,e,f⟩ | ⟨word,c,d,e,f⟩
    · exact ih (monotoneHit (routeStep s t d (triangle b e)) (by omega))
    rcases wordStep r t word (triangle b d) with g | ⟨v,k,a',q,j⟩
    · exact ih (monotoneHit g (by omega))
    exact ih ⟨v,i,k,a',q,by omega⟩

#print axioms routeStep
#print axioms separate
end Level

namespace FirstBack
open FrontierResearch T Data D Histories Factor
open FrontierResearch.ZeroReturn.Search (zeroMiss avoidable)
open FrontierResearch.OpenLabels.Wait (Zero slotZero)
local infixl:70 " ·ₗ " => T.app

variable (A b key X : Closed)

def UniqueAway := ∀ c x : Closed, ¬ Beta c key → Beta (A ·ₗ c ·ₗ x) x → Beta x (b ·ₗ c)

def oneShot := ∀ z : Closed, Beta (A ·ₗ (z ·ₗ key) ·ₗ (X ·ₗ z)) (X ·ₗ z)

theorem collapse (hk : ¬ Zero key) (h : UniqueAway A b key)
    (p : oneShot A key X) (w : Closed) :
    Beta (X ·ₗ w) (b ·ₗ (w ·ₗ key)) := by
  let test := fun z : Closed => Beta (X ·ₗ z) (b ·ₗ (z ·ₗ key))
  have s : Histories.Search test :=
    ⟨fun x d => comparison.verify (D.p (D.p (D.p (syntaxOf X) x)
      (D.p (syntaxOf b) (D.p x (syntaxOf key)))) d),
      comparison.build.after (.pair (.pair (.pair (.fixed _) (.left .input))
        (.pair (.fixed _) (.pair (.left .input) (.fixed _)))) (.right .input)),
        fun x => comparison.correct _ _⟩
  apply Classical.byContradiction
  intro m
  have a : ∀ x, Beta x w → ¬ test x := by
    intro x e r
    exact m ((Beta.app .refl e.symm).trans
      (r.trans (.app .refl (.app e .refl))))
  obtain ⟨z,zero,no⟩ := zeroMiss (avoidable s w a)
  apply no (h _ _ _ (p z))
  intro eq
  apply hk
  intro body r
  obtain ⟨t,c,d⟩ := churchRosser.mp (eq.trans r.sound)
  obtain ⟨_,e,_⟩ := Shorten.binder d
  rw [e] at c
  exact slotZero zero key _ c

theorem filtered (hk : ¬ Zero key) (h : UniqueAway A b key)
    (p : oneShot A key X)
    (defaultFix : Beta (A ·ₗ key ·ₗ (b ·ₗ key)) (b ·ₗ key))
    (q : Closed) (test : ∀ x, Beta (q ·ₗ x) key ↔
      Beta x (X ·ₗ I) ∨ Beta x (b ·ₗ key) ∨ Beta x (b ·ₗ (q ·ₗ x)))
    (x : Closed) :
    Beta (A ·ₗ (q ·ₗ x) ·ₗ x) x ↔ Beta x (b ·ₗ key) := by
  have merge : Beta (X ·ₗ I) (b ·ₗ key) :=
    (collapse A b key X hk h p I).trans (.app .refl .root)
  constructor
  · intro fixed
    have k : Beta (q ·ₗ x) key := by
      apply Classical.byContradiction
      exact fun n => n ((test x).mpr (.inr (.inr (h _ _ n fixed))))
    rcases (test x).mp k with a | c | d
    · exact a.trans merge
    · exact c
    · exact d.trans (.app .refl k)
  · intro c
    have k := (test x).mpr (.inr (.inl c))
    exact (Beta.app (.app .refl k) c).trans (defaultFix.trans c.symm)

#print axioms collapse
#print axioms filtered
end FirstBack
"""


if __name__ == "__main__":
    if sys.argv[1:] == ["--stdin"]:
        print(LEAN, end="")
    else:
        assert __debug__ and not sys.argv[1:]
        print(json.dumps(run(), indent=2))
