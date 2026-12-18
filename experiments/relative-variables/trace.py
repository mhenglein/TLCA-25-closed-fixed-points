"""Pointwise packet, open cut and unequal-generation controls. No search."""
import json
from pathlib import Path
from runpy import run_path
import sys

LEAN = r'''import FrontierResearch.Recurrence

namespace FrontierResearch.RelativeVariables
open T Factor BohmView BohmSeed Bohm Recurrence
variable {A B : Type} {x : A} {m n : T A} {j : B → A}

theorem pullAlong (h : Mask x m n) (w : T B) (e : Beta n (ren j w)) :
    ∃ p, Red m p ∧ ∃ u : T B, Mask x p (ren j u) := by
  obtain ⟨_,r,d⟩ := churchRosser.mp e
  obtain ⟨_,_,rfl⟩ := unrename w d
  obtain ⟨_,u,v⟩ := h.pullRed r
  exact ⟨_,u,_,v⟩

theorem pushAlong (w : T B) (h : Mask x m (ren j w)) (e : Red m n) :
    ∃ u : T B, Mask x n (ren j u) := by
  obtain ⟨_,r,d⟩ := push h e
  obtain ⟨_,_,rfl⟩ := unrename w r
  exact ⟨_,d⟩

theorem twoAxes [DecidableEq A] (m : T A) (x y : A) (ne : x ≠ y)
    (j : B → A) (jx : ∀ i, j i ≠ x) (jy : ∀ i, j i ≠ y)
    (s t : A → T A) (fx : ∀ i, i ≠ x → s i = var i)
    (fy : ∀ i, i ≠ y → t i = var i)
    (u v : T B) (hx : Beta (sub s m) (ren j u))
    (hy : Beta (sub t m) (ren j v)) :
    ∃ p, Red m p ∧
      ∀ (D : Type) (α δ : A → T D), (∀ i, α (j i) = δ (j i)) → sub α p = sub δ p := by
  obtain ⟨_,r,U,h⟩ := pullAlong (Mask.inst x s m fx) u hx
  obtain ⟨_,d,V,k⟩ := pullAlong (Mask.inst y t m fy) v hy
  obtain ⟨p,rp,dp⟩ := r.confluent d
  obtain ⟨U',h'⟩ := pushAlong U h rp
  obtain ⟨V',k'⟩ := pushAlong V k dp
  exact ⟨p,r.trans rp,fun _ _ _ eq => fillUnique U' V' h' k' ne jx jy eq⟩

#print axioms twoAxes
end FrontierResearch.RelativeVariables'''

base = Path(__file__).resolve().parents[2]
lib = run_path(str(base / "experiments/argument-shift/trace.py"))
app, bind, encode, fire, need, redex, walk, I, K, om, snd, counts = (
    lib[key] for key in ("app", "bind", "encode", "fire", "need", "redex", "walk",
                         "I", "K", "omega", "snd", "counts"))


def term(t):
    return encode(t, ("a", "z", "c"))


def reach(t, goal):
    v, expected = term(t), term(goal)
    for _ in range(240):
        if v == expected:
            break
        # Restore guarded applications before allowing Ω to start.
        positions = [(p, x) for p, x in walk(v) if redex(x) and x != om]
        need(positions, "unmatched endpoint")
        choice = next((p for p, x in positions if x[0] == I), positions[0][0])
        v = fire(v, choice)
    need(v == expected, "trace limit")
    counts["matched endpoints"] += 1


def packet(l, r, e, key, code):
    def half(d):
        return bind(("v", "r", "y"), app("y", app("v", "v", d, key, code)))
    return app(half(l), half(r), e)


def box(x):
    return bind(("y",), app("y", x))


def call_test(key, code, data, labels):
    l, r, e = labels
    p = packet(l, r, e, key, code)
    nxt = packet(r, r, l, key, code)
    common = packet(r, r, r, key, code)
    u = app(nxt, key, code)
    target = box(app(common, key, code))
    mid = app(bind(("r",), box(u)), e)
    need(fire(term(p), (0,)) == term(mid), "pending discard")
    need(fire(term(mid), ()) == term(box(u)), "inside the box")
    need(fire(fire(term(nxt), (0,)), ()) == term(target), "last label")
    need(fire(fire(term(common), (0,)), ()) == term(target), "mixed join")
    reach(app(key, "z", code), app(om, data, "z"))
    reach(app(p, key, code), app(om, data, u))
    # Reading at g with N-g = h. The new packet has N-(g+1) = h-1.
    for h in range(1, 6):
        z = "z"
        for _ in range(h - 1):
            z = app(om, data, z)
        expected = box(app(om, data, z))
        read = app(bind(("r",), box(app(box(z), key, code))), e)
        reach(read, expected)
        counts["packet cuts"] += 1


def calls():
    # Normal code for λa x.Ω a x, including the self-applications.
    d = bind(("d",), app("j", "d", "d"))
    code = bind(("j", "b", "x"),
                app("j", app("j", app("j", d, d), "b"), "x"))
    need(not any(redex(x) for _, x in walk(term(code))), "code normal form")
    for s in ("a", app("a", "c"), app(om, "a", "a")):
        q = app(om, app("c", s), s)
        big = bind(("k",), app("k", s, q, q, app(s, I), s))
        for labels in ((K, I, om), (s, s, s), (big, s, big)):
            call_test(bind(("x", "k"), app("k", I, s, "x")), code, s, labels)
            call_test(bind(("x", "k"), app("k", "x")),
                      bind(("x",), app(om, q, "x")), q, labels)
    # The last a by itself could be covered if q = a.
    p = term(packet("a", "a", "a", K, I))
    need(p[1] == term("a") and p[1] != term(app(om, "a")), "cover fixture")


def shifted():
    # Successive projections of the same input use different depths.
    f = bind(("x", "k"), app("k", app(om, "a"), "x"))

    def proj(i, depth):
        u = "z"
        for _ in range(depth):
            u = app(f, u)
        return app(u, *([snd] * i), K)

    for j in range(7):
        reach(proj(j, j), app("z", K))
        goal = bind(("s",), app("s", *([app(om, "a")] * (j + 1))))
        for offsets in ([0] * (j + 1), list(range(j + 1)), list(range(j, -1, -1))):
            fields = [proj(i, j + 1 + g) for i, g in enumerate(offsets)]
            reach(bind(("s",), app("s", *fields)), goal)
            counts["offset rows"] += 1


if __name__ == "__main__":
    if sys.argv[1:] == ["--stdin"]:
        print(LEAN)
    else:
        need(len(sys.argv) == 1, "unexpected arguments")
        calls()
        shifted()
        print(json.dumps(counts, indent=2, sort_keys=True))
