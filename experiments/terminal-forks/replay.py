"""Ordered history and duplication controls. Emit focused Lean using --stdin."""
from collections import Counter
import json
from pathlib import Path
import runpy
import sys

base = Path(__file__).resolve().parents[1]
p = runpy.run_path(str(base / "meeting-prefix/trace.py"))
app, lam, P, D, I, walk, one, redex, get, tag, payload, body, nest, need = (
    p[k] for k in "app lam P D I walk one redex get tag payload body nest need".split())
sites = runpy.run_path(str(base / "gate-intervals/trace.py"))["bound_sites"]
stats = Counter()


def height(word):
    return max((a for a, _ in word), default=0)


def step(obj, path, colour):
    t, words = obj
    a, b = words[path], words[path+(0,)]
    mark = (1+height(b), colour)
    u = one(t, path)
    stats["beta"] += 1
    under = path+(0, 0)
    var = set(sites(get(t, under)))
    out = {r: w for r, w in words.items() if r[:len(path)] != path}
    arg = path+(1,)
    for r, _ in walk(get(t, under)):
        if r in var:
            for q, _ in walk(get(t, arg)):
                out[path+r+q] = words[arg+q]
            out[path+r] = words[under+r]+(mark,)+out[path+r]
        else:
            out[path+r] = words[under+r]
    out[path] = a+out[path]
    need(out.keys() == {r for r, _ in walk(u)}, "word coverage")
    return u, out


def focus(obj, pos):
    t, words = obj
    u = get(t, pos)
    return u, {r: words[pos+r] for r, _ in walk(u)}


def open_once(obj, i):
    obj = step(obj, (0,), i)
    obj = step(obj, (), "q")

    def restore(current, where, goal):
        for _ in range(1200):
            sub = get(current[0], where)
            if sub == goal:
                return current
            path = next(r for r, x in walk(sub) if redex(x))
            current = step(current, where+path, "tree")
        raise AssertionError("tree did not decode")

    obj = restore(obj, (0,), I)
    obj = step(obj, (), "apply")
    obj = restore(obj, (0, 0), body)
    obj = step(obj, (0,), "tag")
    obj = step(obj, (), "old")
    need(obj[0] == nest(P, 1), "wrong opened term")
    return obj


def spine(mode, depth):
    def initial(index, r):
        if mode == "empty":
            return ()
        if mode == "high":
            return ((400 if r == (0, 1, 0, 0, 1, 1, 0, 1) else 1, "start"),)
        return tuple((1+(11*index+j) % 23, "start") for j in range(index % 4))

    obj = P, {r: initial(k, r) for k, (r, _) in enumerate(walk(P))}
    # In the right D, the r's are a bare tag and the two halves of r r q.
    positions = [(0, 1, 0)+r for r in sites(D[0])]
    need(len(positions) == 3, "r occurrences")
    w, u, v = (obj[1][r] for r in positions)
    if mode == "high":
        need(height(v) == 400, "large v missing")
    heights, profiles, qs = [], [], []
    for i in range(depth):
        b, r = obj[1][(0, 0)], obj[1][(0, 1)]
        marker = 1+height(b)
        heights.append(marker)
        qs.append(len(obj[1][(1,)]))
        field = open_once(obj, i)
        current = field[1][tag]
        cut = len(current)-len(r)-1
        suffix = ((marker, i),)+r
        need(current[cut:] == suffix, "tag did not come from this activation")
        obj = focus(field, payload)
        if i >= 1:
            need(obj[1][(0, 0)] == u+suffix, "operator")
            need(obj[1][(0, 1)] == v+suffix, "operand")
            need(current[cut-len(w):cut] == w, "bare r")
        if i >= 3:
            need(height(r) < marker, "marker in suffix")
            profiles.append(tuple(a for a, _ in current[:cut]))
    need(len(set(profiles)) == 1, "changing prefix heights")
    need(all(i < j for i, j in zip(heights, heights[1:])), "marker growth")
    need(len(set(qs)) == depth, "Q root failed to change")
    return dict(mode=mode, markers=heights, prefix_length=len(profiles[-1]),
                q_lengths=qs)


def rectangle():
    # h,g and z are open. R contracts to z. Duplicate rows and columns.
    t = app(lam(1, app(1, 0, 0)), app(lam(1, app(2, 0, 0)), app(I, 2)))
    src = t, {r: () for r, _ in walk(t)}
    a, b = (0, 1), (1,)
    cell = [i+j for i in (a, b) for j in (a, b)]
    top = step(step(src, (1,), "col"), (1,)+a, "R")
    left = step(step(src, (), "row"), a+(1,), "R")
    right = step(step(top, (), "row"), cell[1], "R")
    bottom = step(step(step(left, a, "col"), b, "col"), cell[2], "R")
    need(right == bottom, "decorated corners")
    hits = [i for i, r in enumerate(cell) if (1, "R") in right[1][r]]
    need(hits == [0, 1, 2], "overlap")
    # The fresh R on the right already occurs on the left, and conversely.
    need((1, "R") in left[1][a+(1,)], "left lacks ancestor")
    need((1, "R") in top[1][(1,)+a], "top lacks ancestor")
    return hits


if __name__ == "__main__" and not sys.argv[1:]:
    print(json.dumps(dict(rectangle=rectangle(),
                          spines=[spine(m, 7) for m in ("empty", "high", "mixed")],
                          contractions=stats["beta"]), indent=2))

LEAN = r"""
import Std
namespace TerminalFork
-- Heights from index 3 onward. A zero pads the unused end of a word.
structure Profile where
  m : Nat → Nat
  prior : Nat → Nat
  tail : Nat → Nat → Nat
  stride : Nat
  pos : 0 < stride
  inc : ∀ {i j}, i < j → m i < m j
  first : ∀ i, tail i 0 = m i
  small : ∀ i k, 0 < k → tail i k < m i
  low : ∀ i k, 0 < k → k < stride → tail (i+1) k < m 0
  shift : ∀ i k, stride ≤ k → tail (i+1) k = tail i (k-stride)

variable (h : Profile)

theorem locate {i j k : Nat} (a : i < j) (b : h.tail j k = h.m i) :
    h.stride ≤ k ∧ h.tail j (k-h.stride) = h.m (i+1) := by
  induction j generalizing k with
  | zero => omega
  | succ j ih =>
    have hk : 0 < k := by
      have := h.inc a
      by_cases hz : k = 0
      · rw [hz, h.first] at b
        omega
      · omega
    have hk' : h.stride ≤ k := by
      apply Nat.le_of_not_gt
      intro too
      have := h.low j k hk too
      by_cases hi : i = 0
      · subst i
        omega
      · have := h.inc (i := 0) (j := i) (by omega)
        omega
    rw [h.shift j k hk'] at b
    refine ⟨hk', ?_⟩
    by_cases eq : i = j
    · subst j
      have : k-h.stride = 0 := by
        by_cases ne : 0 < k-h.stride
        · have := h.small i (k-h.stride) ne
          omega
        · omega
      rw [this, h.first]
    · obtain ⟨d,e⟩ := ih (k := k-h.stride) (by omega) b
      rw [h.shift j _ d, e]

-- w seen with its distinguished bracket at p, 0-based from the left.
def See (w : Nat → Nat) (n i p : Nat) : Prop :=
  p < n ∧ (∀ k, p+k < n → w (p+k) = h.tail i k) ∧
    (∀ k, 0 < k → k ≤ p → w (p-k) = h.prior k)

theorem reuse {w n i j p q} (lt : i < j)
    (l : See h w n i p) (r : See h w n j q) :
    h.m (i+1) = h.prior h.stride := by
  obtain ⟨lp,l1,l2⟩ := l
  obtain ⟨rp,r1,_⟩ := r
  have u := l1 0 (by omega)
  have v := r1 0 (by omega)
  rw [Nat.add_zero, h.first] at u v
  have order : q < p := by
    have := h.inc lt
    by_cases rev : p < q
    · have wq := l1 (q-p) (by omega)
      rw [show p+(q-p) = q by omega] at wq
      have := h.small i (q-p) (by omega)
      omega
    · by_cases e : p = q
      · subst q
        omega
      · omega
  have wp := r1 (p-q) (by omega)
  rw [show q+(p-q) = p by omega] at wp
  obtain ⟨bound, hit⟩ := locate h lt (wp.symm.trans u)
  have w0 := r1 (p-q-h.stride) (by omega)
  rw [show q+(p-q-h.stride) = p-h.stride by omega, hit] at w0
  exact w0.symm.trans (l2 _ h.pos (by omega))

theorem charge {n s : Nat} (word : Nat → Nat → Nat) (len site pos : Nat → Nat)
    (seen : ∀ i, i < n-3 →
      site i < s ∧ See h (word (site i)) (len (site i)) i (pos i)) :
    n ≤ s+4 := by
  let f := fun i => if h.m (i+1) = h.prior h.stride then s else site i
  have distinct : ((List.range (n-3)).map f).Nodup := by
    apply List.pairwise_map.mpr
    refine List.pairwise_lt_range.imp_of_mem ?_
    intro i j hi hj lt
    obtain ⟨si,ri⟩ := seen i (List.mem_range.mp hi)
    obtain ⟨sj,rj⟩ := seen j (List.mem_range.mp hj)
    have dis := h.inc (i := i+1) (j := j+1) (by omega)
    by_cases eq : site i = site j
    · rw [eq] at ri
      have := reuse h lt ri rj
      simp only [f]
      split <;> split <;> omega
    · simp only [f]
      split <;> split <;> omega
  have sub : (List.range (n-3)).map f ⊆ List.range (s+1) := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    have := (seen i (List.mem_range.mp hi)).1
    apply List.mem_range.mpr
    simp only [f]
    split <;> omega
  have bound := distinct.length_le_of_subset sub
  rw [List.length_map,List.length_range,List.length_range] at bound
  omega

#print axioms locate
#print axioms reuse
#print axioms charge
end TerminalFork
"""

if __name__ == "__main__" and sys.argv[1:]:
    need(sys.argv[1:] == ["--stdin"], "arguments")
    print(LEAN, end="")
