"""Finite two-field specialization of notes/separate-inputs.md, plus Lean stdin."""
import itertools
import json
import sys
from collections import Counter


# A row stores positions given by its mask, then one fresh abstraction per edge.
# Each output coordinate comes from old left, old right, a new name or I.
UPDATES = tuple(itertools.product((0, 1, 2, 3), repeat=2))


def coordinate_test(rows):
    # Greatest fixed point on individual positions.
    need = [3] * len(rows)
    while True:
        after = []
        for mask, edges in rows:
            for j, sources in edges:
                for h, source in enumerate(sources):
                    if source < 2 and need[j] & 1 << h:
                        mask |= 1 << source
            after.append(mask)
        if after == need:
            break
        need = after

    def walk(fresh, test):
        current = {(i, 3) for i in range(len(rows))}
        for _ in range(4 * len(rows)):
            nxt = set()
            for i, active in current:
                if test and not active & need[i]:
                    continue
                for j, (a, b) in rows[i][1]:
                    f = active | (4 if fresh else 0)
                    target = ((f >> a) & 1) + 2 * ((f >> b) & 1)
                    if target:
                        nxt.add((j, target))
            current = nxt
        return bool(current)

    return walk(True, True), walk(False, False), need


def direct_test(rows):
    # Work forwards with pairs of symbols. A cycle is found by a repeated
    # ancestor, with no bound on the depth of the search imposed by the test.
    old = ("o", "o")
    empty = ("-", "-")

    def children(state, fresh):
        i, pair = state
        source = pair + (fresh, "-")
        for j, (a, b) in rows[i][1]:
            yield j, (source[a], source[b])

    def seen(state, path=()):
        i, pair = state
        if pair == empty:
            return False
        if state in path:
            return True
        if any(pair[k] == "o" for k in range(2) if rows[i][0] >> k & 1):
            return True
        return any(seen(y, path + (state,)) for y in children(state, "-"))

    def branch(state, allow_new, path=()):
        if state[1] == empty:
            return False
        if state in path:
            return True
        if allow_new and not seen(state):
            return False
        return any(branch(y, allow_new, path + (state,))
                   for y in children(state, "o" if allow_new else "-"))

    def exists(mode):
        return any(branch((i, old), mode) for i in range(len(rows)))

    need = [int(seen((i, ("o", "-")))) + 2 * int(seen((i, ("-", "o"))))
            for i in range(len(rows))]
    return exists(True), exists(False), need


def run(targets):
    totals = Counter()
    for masks in itertools.product(range(4), repeat=len(targets)):
        for assignments in itertools.product(UPDATES, repeat=sum(map(len, targets))):
            updates = iter(assignments)
            rows = [(m, [(j, next(updates)) for j in edges])
                    for m, edges in zip(masks, targets)]
            result = coordinate_test(rows)
            if result != direct_test(rows):
                raise ValueError(rows)
            live, retains, _ = result
            if retains and not live:
                raise ValueError(rows)
            totals["old_survives" if retains else "renewal" if live else "unique"] += 1
    return dict(totals, total=sum(totals.values()), targets=targets)


def checks():
    # Shift to (right, fresh), without display and with both positions displayed.
    assert coordinate_test([(0, [(0, (1, 2))])]) == (False, False, [0])
    assert coordinate_test([(3, [(0, (1, 2))])]) == (True, False, [3])
    specs = [[[0]], [[0, 0]], [[1], [0]], [[0, 1], [0]]]
    cases = [run(spec) for spec in specs]
    print(json.dumps(dict(cases=cases, total=sum(c["total"] for c in cases)),
                     indent=2, sort_keys=True))


STDIN = r"""import FrontierResearch.CongruenceFeedback.Systems
namespace FrontierResearch.Separate
open T RawChange.Ground CongruenceFeedback CongruenceFeedback.Guard
open Injective (box subBox)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false

abbrev Gates := List (Closed × Closed)
def pack : Gates → Closed
  | [] => const ident
  | (J,W) :: l => lam (box (ren some J ·ₗ (ren some W ·ₗ var none))
                            (ren some (pack l) ·ₗ var none))

theorem evalPack (J W X : Closed) (l : Gates) :
    Beta (pack ((J,W)::l) ·ₗ X) (box (J ·ₗ (W ·ₗ X)) (pack l ·ₗ X)) := by
  rw [pack]
  apply Beta.trans .root
  simp only [subBox,sub,cancel,plug]
  exact .refl

def freeze (H a : Closed) :=
  lam (ren some H ·ₗ box (ren some a) (var none))
theorem evalFreeze (H a p : Closed) :
    Beta (freeze H a ·ₗ p) (H ·ₗ box a p) := by
  apply Beta.trans .root
  simp only [subBox,sub,cancel,plug]
  exact .refl

def chooser (H P : Closed) :=
  lam (point (lam (ren some (ren some H) ·ₗ
       box (var (some none)) (ren some (ren some P) ·ₗ var none))))

theorem pick (H P a : Closed) :
    Beta (H ·ₗ box a (P ·ₗ (chooser H P ·ₗ a))) (chooser H P ·ₗ a) := by
  let f := lam (ren some H ·ₗ box (ren some a) (ren some P ·ₗ var none))
  have e : Beta (chooser H P ·ₗ a) (point f) := by
    apply Beta.trans .root
    simp only [point,delta,sub,BohmSeed.shift,subBox,cancel,up,plug,f]
    exact .refl
  refine (Beta.app .refl (Injective.boxCongr .refl (.app .refl e))).trans
      (Beta.trans ?_ ((pointFixed f).trans e.symm))
  apply Beta.symm
  apply Beta.trans .root
  simp only [subBox,sub,cancel,plug]
  exact .refl

theorem separate (l : Gates) (good : ∀ p ∈ l, Contractive p.1) (H X Y : Closed)
    (u : Beta (H ·ₗ (pack l ·ₗ X)) X) (v : Beta (H ·ₗ (pack l ·ₗ Y)) Y) :
    Beta X Y := by
  induction l generalizing H X Y with
  | nil =>
    exact u.symm.trans ((Beta.app .refl ((constApply ident X).trans
      (constApply ident Y).symm)).trans v)
  | cons p l ih =>
    obtain ⟨J,W⟩ := p
    let R := chooser H (pack l)
    have agrees (Z : Closed) (h : Beta (H ·ₗ (pack ((J,W)::l) ·ₗ Z)) Z) :
        Beta (R ·ₗ (J ·ₗ (W ·ₗ Z))) Z := by
      let a := J ·ₗ (W ·ₗ Z)
      apply ih (fun t m => good t (List.Mem.tail _ m)) (freeze H a)
      · exact (evalFreeze _ _ _).trans (pick _ _ _)
      · exact (evalFreeze _ _ _).trans
          ((Beta.app .refl (evalPack J W Z l).symm).trans h)
    exact Systems.unique (good (J,W) (List.Mem.head _))
      (Systems.apply (Systems.constant J R) (Systems.gate J W)) (agrees X u) (agrees Y v)
#print axioms separate
end FrontierResearch.Separate"""


if __name__ == "__main__":
    if sys.argv[1:] == ["--stdin"]:
        print(STDIN)
    elif not sys.argv[1:]:
        checks()
    else:
        raise SystemExit("usage: trace.py [--stdin]")
