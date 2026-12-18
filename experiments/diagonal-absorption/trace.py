"""Symbolic controls and Lean stdin checks for diagonal-absorption.md."""
from functools import cache
from itertools import product
import json
import sys


LEAN = r"""import FrontierResearch.Directed.Budget
import FrontierResearch.Generator
namespace FrontierResearch.AbsorptionProbe
open T WeakHead Recurrence Generator Directed.Budget
local infixl:70 " ◁ " => T.app
variable {A B : Type} {a b c d u v t : T A} {i j n : Nat}

def tee : T A := lam (lam (lam
  (var (some (some none)) ◁ var (some (some none)) ◁ var none ◁ var (some none))))
def rot (a b : T A) := tee ◁ tee ◁ a ◁ b
def two : T A := lam (lam (rot (var none) (var (some none))))
def one (a : T A) := lam (rot (var none) (ren some a))

theorem h1 (a b : T A) : Head (rot a b) (two ◁ a ◁ b) := .left (.left .root)
theorem h2 (a b : T A) : Head (two ◁ a ◁ b) (one a ◁ b) := .left .root
theorem h3 (a b : T A) : Head (one a ◁ b) (rot b a) := by
  have e : sub (plug b) (rot (var none) (ren some a)) = rot b a := by
    change rot b (sub (plug b) (ren some a)) = rot b a
    rw [cancel]
  rw [←e]
  exact .root

inductive Stop (i : Nat) (a b : T A) (v : T A) : Prop where
 | both {f x y} : v = f ◁ x ◁ y → Rounds i a x → Rounds i b y → Stop i a b v
 | last {w y} : v = lam w ◁ y → Rounds i (rot (var none) (ren some a)) w →
      Rounds i b y → Stop i a b v

theorem ii {h : T A} (k : Inner i (h ◁ a ◁ b) v) : Stop i a b v := by
  obtain ⟨_,_,rfl,ka,kb⟩ := innerApp k
  obtain ⟨_,_,rfl,_,kx⟩ := innerApp ka
  exact .both rfl kx kb


theorem cp {h : T A} (p : Path h t) (r : Inner i t v) :
    ∀ a b, h = rot a b ∨ h = two ◁ a ◁ b ∨ h = one a ◁ b →
      Stop i a b v ∨ Stop i b a v := by
  induction p with
  | refl =>
    rintro a b (rfl|rfl|rfl)
    · exact .inl (ii r)
    · exact .inl (ii r)
    · obtain ⟨_,_,e,u,y⟩ := innerApp r
      obtain ⟨_,rfl,x⟩ := innerLam u
      exact .inl (.last e x y)
  | step j z ih =>
    rintro a b (rfl|rfl|rfl)
    · cases j.det (h1 a b)
      exact ih r a b (.inr (.inl rfl))
    · cases j.det (h2 a b)
      exact ih r a b (.inr (.inr rfl))
    · cases j.det (h3 a b)
      exact (ih r b a (.inl rfl)).symm

theorem view (p : Rounds i (rot a b) t) : Stop i a b t ∨ Stop i b a t := by
  obtain ⟨_,h,k⟩ := Directed.Budget.factor p
  exact cp h k _ _ (.inl rfl)

theorem undo {f : A → B} {w : T B} (h : Rounds i (ren f a) w) :
    ∃ z, Rounds i a z ∧ w = ren f z := by
  induction i generalizing a with
  | zero => cases h; exact ⟨_,.done,rfl⟩
  | succ n ih =>
    cases h with
    | more p q =>
      obtain ⟨_,s,rfl⟩ := unrenameStep a p
      obtain ⟨_,k,e⟩ := ih q
      exact ⟨_,.more s k,e⟩

def Meet (n i j : Nat) (a b : T A) :=
  ∃ w, nodes w < n ∧ Rounds i a w ∧ Rounds j b w
def Match (n i j : Nat) (a b c d : T A) :=
  (Meet n i j a c ∧ Meet n i j b d) ∨ (Meet n i j a d ∧ Meet n i j b c)

theorem Meet.raise (h : Meet n i j a b) {m : Nat} (lt : n < m) : Meet m i j a b := by
  obtain ⟨w,k,x,y⟩ := h
  exact ⟨_,Nat.lt_trans k lt,x,y⟩

theorem unlift (h : Meet n i j (ren some a) (ren some b)) : Meet n i j a b := by
  obtain ⟨w,k,x,y⟩ := h
  obtain ⟨p,r,rfl⟩ := undo x
  obtain ⟨q,s,e⟩ := undo y
  cases renInj some (fun _ _ eq => Option.some.inj eq) e
  rw [nodesRen] at k
  exact ⟨p,k,r,s⟩

theorem onlyVar {x : A} (h : Rounds i (var x) t) : t = var x := by
  induction i with
  | zero => cases h; rfl
  | succ n ih => cases h with | more p q => cases p; exact ih q

theorem noMeet (h : Meet n i j (var none) (ren some a)) : False := by
  obtain ⟨_,_,x,y⟩ := h
  cases onlyVar x
  obtain ⟨p,_,e⟩ := undo y
  cases p <;> cases e

theorem aligned (l : Stop i a b t) (r : Stop j c d t)
    (ih : ∀ {x y z w v : T (Option A)}, nodes v < nodes t →
      Rounds i (rot x y) v → Rounds j (rot z w) v → Match (nodes v) i j x y z w) :
    Meet (nodes t) i j a c ∧ Meet (nodes t) i j b d := by
  cases l with
  | @both f x y e l₁ l₂ =>
    cases r with
    | both e' r₁ r₂ =>
      cases e.symm.trans e'
      subst t
      exact ⟨⟨x,by simp only [nodes]; omega,l₁,r₁⟩,
             ⟨y,by simp only [nodes]; omega,l₂,r₂⟩⟩
    | last e' _ _ => cases e.symm.trans e'
  | @last w y e l₁ l₂ =>
    cases r with
    | both e' _ _ => cases e.symm.trans e'
    | last e' r₁ r₂ =>
      cases e.symm.trans e'
      subst t
      have lt : nodes w < nodes (lam w ◁ y) := by simp only [nodes]; omega
      rcases ih lt l₁ r₁ with ⟨_,k⟩|⟨h,_⟩
      · exact ⟨(unlift k).raise lt,⟨y,by simp only [nodes]; omega,l₂,r₂⟩⟩
      · exact (noMeet h).elim

theorem compareRot {A : Type} {a b c d t : T A} (l : Rounds i (rot a b) t) (r : Rounds j (rot c d) t) :
    Match (nodes t) i j a b c d := by
  have k : ∀ {x y z w v : T (Option A)}, nodes v < nodes t →
      Rounds i (rot x y) v → Rounds j (rot z w) v → Match (nodes v) i j x y z w :=
    fun {_ _ _ _ _} _ f g => compareRot f g
  rcases view l with u | u <;> rcases view r with v | v
  · exact .inl (aligned u v k)
  · exact .inr (aligned u v k)
  · exact .inr (aligned u v k).symm
  · exact .inl (aligned u v k).symm
termination_by nodes t

def pair (a b : T A) := lam (var none ◁ ren some (rot a b))

theorem pairView (p : Rounds i (pair a b) t) :
    ∃ v, nodes v < nodes t ∧ t = lam (var none ◁ ren some v) ∧ Rounds i (rot a b) v := by
  obtain ⟨_,rfl,r⟩ := binder p
  obtain ⟨_,_,rfl,g,h⟩ := inertApp r (by
    intro d s
    obtain ⟨k,q⟩ := count s
    cases onlyVar q)
  cases onlyVar g
  obtain ⟨v,s,rfl⟩ := undo h
  exact ⟨v,by simp only [nodes,nodesRen]; omega,rfl,s⟩

theorem pairMeet (l : Rounds i (pair a b) t) (r : Rounds j (pair c d) t) :
    Match (nodes t) i j a b c d := by
  obtain ⟨v,h,rfl,x⟩ := pairView l
  obtain ⟨w,_,e,y⟩ := pairView r
  have eq := ((T.app.inj (T.lam.inj e)).2)
  cases renInj some (fun _ _ eq => Option.some.inj eq) eq
  rcases compareRot x y with ⟨s,t⟩ | ⟨s,t⟩
  · exact .inl ⟨s.raise h,t.raise h⟩
  · exact .inr ⟨s.raise h,t.raise h⟩
#print axioms pairMeet

def stage (e u : T A) := lam (var none ◁ ren some (e ◁ e ◁ u ◁ u))
def dupl : T A :=
  let d : T (Option (Option (Option A))) := var (some (some none))
  let e : T (Option (Option (Option A))) := var (some none)
  lam (lam (lam (stage e (d ◁ d ◁ e ◁ var none))))
def data (a : T A) := dupl ◁ dupl ◁ tee ◁ a
def dh : T A :=
  let e : T (Option (Option A)) := var (some none)
  lam (lam (stage e (dupl ◁ dupl ◁ e ◁ var none)))
def dk : T A := lam (pair (data (var none)) (data (var none)))
theorem d1 (a : T A) : Head (data a) (dh ◁ tee ◁ a) := .left (.left .root)
theorem d2 (a : T A) : Head (dh ◁ tee ◁ a) (dk ◁ a) := .left .root
theorem d3 (a : T A) : Head (dk ◁ a) (pair (data a) (data a)) := .root

theorem dview (p : Rounds i (data a) t) :
    (∃ f v, t = f ◁ v ∧ Rounds i a v) ∨
    ((∃ b, t = lam b) ∧ Rounds i (pair (data a) (data a)) t) := by
  obtain ⟨_,h,k⟩ := Directed.Budget.factor p
  cases h with
  | refl =>
    obtain ⟨_,_,e,_,r⟩ := innerApp k
    exact .inl ⟨_,_,e,r⟩
  | step f g =>
    cases f.det (d1 a)
    cases g with
    | refl =>
      obtain ⟨_,_,e,_,r⟩ := innerApp k
      exact .inl ⟨_,_,e,r⟩
    | step f g =>
      cases f.det (d2 a)
      cases g with
      | refl =>
        obtain ⟨_,_,e,_,r⟩ := innerApp k
        exact .inl ⟨_,_,e,r⟩
      | step f g =>
        cases f.det (d3 a)
        cases g with
        | step f _ => cases f
        | refl =>
          obtain ⟨u,rfl,s⟩ := innerLam k
          exact .inr ⟨⟨u,rfl⟩,Directed.Budget.map lam (fun h => Par.lam h) s⟩

theorem dataMeet {a b t : T A} (l : Rounds i (data a) t) (r : Rounds j (data b) t) :
    Meet (nodes t) i j a b := by
  rcases dview l with ⟨_,_,e,x⟩ | ⟨⟨_,e⟩,x⟩ <;>
    rcases dview r with ⟨_,_,f,y⟩ | ⟨⟨_,f⟩,y⟩
  · cases e.symm.trans f
    subst t
    exact ⟨_,by simp only [nodes]; omega,x,y⟩
  · cases e.symm.trans f
  · cases e.symm.trans f
  · have h : Meet (nodes t) i j (data a) (data b) := by
      rcases pairMeet x y with z | z <;> exact z.1
    obtain ⟨w,k,u,v⟩ := h
    exact (dataMeet u v).raise k
termination_by nodes t
#print axioms dataMeet

inductive Tree (A : Type) where
 | leaf : T A → Tree A
 | fork : Tree A → Tree A → Tree A

def read : Tree A → T A
 | .leaf x => data x
 | .fork l r => pair (read l) (read r)

def has (a : T A) : Tree A → Prop
 | .leaf x => a = x
 | .fork l r => has a l ∨ has a r

theorem splitTree {x : Tree A} (k : Rounds i (read x) t) (h : has a x)
    (outer : ∃ b, t = lam b) :
    ∃ l r, has a l ∧ (∀ z, has z l ∨ has z r → has z x) ∧
      (Rounds i (pair (read l) (read r)) t ∨ Rounds i (pair (read r) (read l)) t) := by
  cases x with
  | leaf y =>
    rcases dview k with ⟨_,_,e,_⟩ | ⟨_,k'⟩
    · obtain ⟨_,f⟩ := outer; cases e.symm.trans f
    exact ⟨.leaf y,.leaf y,h,fun _ hh => hh.elim id id,.inl k'⟩
  | fork l r =>
    rcases h with g|g
    · exact ⟨l,r,g,fun _ f => f,.inl k⟩
    · exact ⟨r,l,g,fun _ f => f.symm,.inr k⟩

theorem treeShape {x : Tree A} (k : Rounds i (read x) t) :
    (∃ u f v, x = .leaf u ∧ t = f ◁ v ∧ Rounds i u v) ∨ (∃ b, t = lam b) := by
  cases x with
  | leaf y =>
    rcases dview k with ⟨_,_,e,r⟩ | ⟨h,_⟩
    · exact .inl ⟨y,_,_,rfl,e,r⟩
    · exact .inr h
  | fork l r => obtain ⟨_,e,_⟩ := binder k; exact .inr ⟨_,e⟩

theorem hasLeaf (y : Tree A) : ∃ z, has z y := by
  induction y with
  | leaf z => exact ⟨z,rfl⟩
  | fork _ _ ih _ => obtain ⟨z,h⟩ := ih; exact ⟨z,.inl h⟩

theorem treeMeet {x y : Tree A} {t : T A}
    (l : Rounds i (read x) t) (r : Rounds j (read y) t) (h : has a x) :
    ∃ b, has b y ∧ Meet (nodes t) i j a b := by
  rcases treeShape l with ⟨_,_,_,rfl,e,u⟩|outer
  · rcases treeShape r with ⟨z,_,_,rfl,f,w⟩ | ⟨_,f⟩
    · cases e.symm.trans f
      subst t
      cases (show a = _ from h)
      exact ⟨z,rfl,_,by simp only [nodes]; omega,u,w⟩
    · cases e.symm.trans f
  obtain ⟨x₁,x₂,k,_,f⟩ := splitTree l h outer
  obtain ⟨_,m⟩ := hasLeaf y
  obtain ⟨y₁,y₂,_,sub,g⟩ := splitTree r m outer
  have q : Meet (nodes t) i j (read x₁) (read y₁) ∨
           Meet (nodes t) i j (read x₁) (read y₂) := by
    rcases f with f|f <;> rcases g with g|g <;>
      rcases pairMeet f g with ⟨a,b⟩|⟨a,b⟩ <;> first | exact .inl a | exact .inl b | exact .inr a | exact .inr b
  rcases q with ⟨v,lt,p₁,p₂⟩ | ⟨v,lt,p₁,p₂⟩
  · obtain ⟨b,s,hb⟩ := treeMeet p₁ p₂ k
    exact ⟨b,sub _ (.inl s),hb.raise lt⟩
  · obtain ⟨b,s,hb⟩ := treeMeet p₁ p₂ k
    exact ⟨b,sub _ (.inr s),hb.raise lt⟩
termination_by nodes t
#print axioms treeMeet
end FrontierResearch.AbsorptionProbe
"""


@cache
def trees(n):
    if n == 1:
        return (0, 1, 2)
    return tuple(t for k in range(1, n)
                 for t in product(trees(k), trees(n-k)))


def moves(t):
    """Swap or undo a duplication anywhere. The outer padding is separate."""
    if isinstance(t, int):
        return
    a, b = t
    yield b, a
    if a == b and isinstance(a, int):
        yield a
    for x in moves(a):
        yield x, b
    for y in moves(b):
        yield a, y


def reduced(t):
    if isinstance(t, int):
        return t
    a, b = map(reduced, t)
    if isinstance(a, int) and a == b:
        return a
    return tuple(sorted((a, b), key=repr))


def strip(t):
    while isinstance(t, tuple) and 0 in t:
        t = t[t[0] == 0]
    return t


def compare_forms(limit=5):
    universe = [t for k in range(1, limit+1) for t in trees(k)]
    roots = {t: t for t in universe}

    def root(t):
        while roots[t] != t:
            roots[t] = roots[roots[t]]
            t = roots[t]
        return t

    def merge(s, t):
        roots[root(t)] = root(s)

    def check(key):
        inverse = {}
        classes = {}
        for t in universe:
            a, b = root(t), key(t)
            assert inverse.setdefault(b, a) == a
            assert classes.setdefault(a, b) == b
        return len(classes)

    for t in universe:
        for u in moves(t):
            merge(t, u)
    raw = check(reduced)
    for t in universe:
        if isinstance(t, tuple) and t[1] == 0:
            merge(t, t[0])
    padded = check(lambda t: strip(reduced(t)))
    return dict(trees=len(universe), raw_classes=raw, padded_classes=padded)


def axes(n=16):
    def chain(x, count):
        for _ in range(count):
            x = (x, 0)
        return x

    forms = set()
    for i in range(n+1):
        for j in range(i, n+1):
            def value(x, y):
                return strip(reduced((chain(x, i), chain(y, j))))
            assert value(1, 0) == value(0, 1) == 1
            assert value(0, 0) == 0
            if i+j == 0:
                assert value(1, 1) == 1
            else:
                assert value(1, 1) not in (0, 1, 2)
            assert value(1, 1) not in forms
            forms.add(value(1, 1))
    return len(forms)


def live(edges):
    # Retain just those vertices with a surviving dependency.
    active = set(range(len(edges)))
    while True:
        keep = {x for x in active if edges[x] & active}
        if keep == active:
            return active
        active = keep


def graphs():
    result = []
    for n in range(1, 5):
        cyclic = 0
        for bits in range(1 << (n*n)):
            edges = [{j for j in range(n) if bits >> (i*n+j) & 1} for i in range(n)]
            reach = [e.copy() for e in edges]
            for k in range(n):
                for row in reach:
                    if k in row:
                        row.update(reach[k])
            active = live(edges)
            assert active == {i for i in range(n) if any(j in reach[j] for j in reach[i])}
            cyclic += bool(active)
            if n <= 3:
                for r in range(1, 6):
                    layers = [{((b+1) % r)*n+j for j in edges[i]}
                              for b in range(r) for i in range(n)]
                    assert live(layers) == {b*n+i for b in range(r) for i in active}
        result.append(dict(n=n, graphs=1 << (n*n), cyclic=cyclic))
    return result


if __name__ == '__main__':
    if sys.argv[1:] == ['--stdin']:
        print(LEAN, end='')
    elif sys.argv[1:]:
        raise SystemExit('expected no arguments or --stdin')
    else:
        print(json.dumps(dict(forest=compare_forms(), axes=axes(), graphs=graphs()), indent=2))
