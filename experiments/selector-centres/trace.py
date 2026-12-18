"""Finite controls and Lean stdin checks for selector-centres.md."""
from itertools import product
import json
from pathlib import Path
import sys


# No new Lean files. Supply the tracked Forests text on stdin to work with
# its existing dependencies, even when there is no Forests.olean.
ROOT = Path(__file__).resolve().parents[2]
BEFORE = r"""import FrontierResearch.Flexible
"""
AFTER = r"""
namespace FrontierResearch.SelectorCheck
open T Factor BohmView Bohm Recurrence
local infixl:70 " ·ₗ " => T.app
variable {A B : Type} {m n : T A} {x : A}

def arm : T A := lam (lam (var (some none) ·ₗ var (some none)))
def eps : T A := arm ·ₗ arm

theorem absorbs (w : T A) : Beta (eps ·ₗ w) eps :=
  (Beta.app (Beta.root (m := lam (var (some none) ·ₗ var (some none))) (n := arm)) .refl).trans
    (Beta.root (m := eps) (n := w))

theorem eraseHead (s : A → T A) (e : s x = eps) (h : Head x m) : Beta (sub s m) eps := by
  induction h with
  | var => rw [sub,e]; exact .refl
  | app _ ih => exact (Beta.app ih .refl).trans (absorbs _)

theorem clear {f : B → A} {z : T B} {s : A → T A} (h : Mask x m (ren f z))
    (e : s x = eps) (d : ∀ j, s (f j) = var (f j)) :
    ∃ b : T B, Beta (sub s m) (ren f b) := by
  induction m generalizing B with
  | var i =>
    cases z with
    | var j =>
      rw [ren] at h
      cases h with
      | hide a => exact ⟨eps, eraseHead s e a⟩
      | var => exact ⟨var j, by rw [sub,d]; exact .refl⟩
    | app | lam =>
      rw [ren] at h
      cases h with | hide a => exact ⟨eps, eraseHead s e a⟩
  | lam _ ih =>
    obtain ⟨_,a⟩ := maskLam h
    obtain ⟨b,t⟩ := ih (s := up s) a (by rw [up,e]; rfl) (by
      intro j
      cases j with
      | none => rfl
      | some j => simp only [Option.map,up,d,ren])
    exact ⟨lam b,.lam t⟩
  | app l r ih jh =>
    by_cases w : Head x (app l r)
    · exact ⟨eps,eraseHead s e w⟩
    obtain ⟨_,_,u,v⟩ := maskApp w h
    obtain ⟨p,a⟩ := ih u e d
    obtain ⟨q,b⟩ := jh v e d
    exact ⟨app p q,.app a b⟩

theorem simultaneous [DecidableEq A] {f : B → A} {s r : A → T A}
    (h : ∀ i, i ≠ x → r i = var i)
    (e : s x = eps) (d : ∀ j, s (f j) = var (f j))
    (a : ∃ b : T B, Beta (sub r m) (ren f b)) :
    ∃ b : T B, Beta (sub s m) (ren f b) := by
  obtain ⟨v,t⟩ := a
  obtain ⟨_,p,q⟩ := churchRosser.mp t
  obtain ⟨_,_,rfl⟩ := unrename v q
  obtain ⟨_,b,w⟩ := (Mask.inst x r m h).pullRed p
  obtain ⟨y,u⟩ := clear w e d
  exact ⟨y, ((b.map (f := sub s) (fun c => c.subst (fun _ => .refl _))).sound.trans u)⟩
#print axioms absorbs
#print axioms eraseHead
#print axioms clear
#print axioms simultaneous
end FrontierResearch.SelectorCheck

namespace FrontierResearch.SelectorReadback
open T Forests Spectrum
open DuplicationGroups.Width (Axes)
local infixl:70 " ·ₗ " => T.app
variable {A B Q F : Closed}

theorem noThird (a : Two F A B) : ¬ Infinite F := by
  rintro ⟨u,fix,inj⟩
  have mem (i : Nat) := (a.2 (u i)).mp (fix i)
  rcases mem 0 with p|p <;> rcases mem 1 with q|q
  · exact (by decide : (0:Nat) ≠ 1) (inj _ _ (p.trans q.symm))
  · rcases mem 2 with v|v
    · exact (by decide : (0:Nat) ≠ 2) (inj _ _ (p.trans v.symm))
    · exact (by decide : (1:Nat) ≠ 2) (inj _ _ (q.trans v.symm))
  · rcases mem 2 with v|v
    · exact (by decide : (1:Nat) ≠ 2) (inj _ _ (q.trans v.symm))
    · exact (by decide : (0:Nat) ≠ 2) (inj _ _ (p.trans v.symm))
  · exact (by decide : (0:Nat) ≠ 1) (inj _ _ (p.trans q.symm))

theorem pinned (r : Reverse Q A B) (h : ¬ AllCounts)
    (u v c e : Closed) (s : ∀ z : Closed, Fixed (Q ·ₗ A) (u ·ₗ z))
    (left : Beta (u ·ₗ c) (v ·ₗ A)) (right : Fixed (Q ·ₗ B) (v ·ₗ B)) :
    Beta (u ·ₗ e) A := by
  obtain ⟨z,p⟩ := Flexible.finite (noThird r.1)
  have eq := (p u e (s z) (s e)).symm.trans (p u c (s z) (s c))
  rcases (r.1.2 _).mp (s c) with a|b
  · exact eq.trans a
  · have sw := otherWay r.1 r.2 (left.symm.trans b) ((r.2 _).mp right)
    exact (h (fun n => ⟨_,every sw n⟩)).elim

theorem conclude (r : Reverse Q A B) (u v w t c e : Closed)
    (s : ∀ z : Closed, Fixed (Q ·ₗ A) (u ·ₗ z))
    (s' : ∀ z : Closed, Fixed (Q ·ₗ A) (w ·ₗ z))
    (left : Beta (u ·ₗ c) (v ·ₗ A)) (right : Fixed (Q ·ₗ B) (v ·ₗ B))
    (left' : Beta (w ·ₗ c) (t ·ₗ A)) (right' : Fixed (Q ·ₗ B) (t ·ₗ B))
    (cut : Beta (u ·ₗ e) (w ·ₗ e) → ∃ b : T Bool, Axes (Q ·ₗ A) (u ·ₗ e) b) :
    AllCounts := by
  apply Classical.byContradiction
  intro h
  have a := pinned r h u v c e s left right
  have b := pinned r h w t c e s' left' right'
  obtain ⟨_,axes⟩ := cut (a.trans b.symm)
  exact h (fromA r (move axes a))

#print axioms noThird
#print axioms pinned
#print axioms conclude
end FrontierResearch.SelectorReadback

namespace FrontierResearch.FiniteControls
open T Spectrum Forests Projection
local infixl:70 " ·ₗ " => T.app
variable {A B R F : Closed} {t : T Bool}

def Good (R A B : Closed) (t : T Bool) : Nat → Closed → Prop
  | 0, _ => True
  | n+1, a =>
      Exactly (Fixed (R ·ₗ a)) 2 ∧ Good R A B t n a ∧
      Good R A B t n (runAt t a A) ∧ Good R A B t n (runAt t a B)

theorem two (p : Exactly (Fixed F) 2) : ∃ c d, Two F c d := by
  obtain ⟨f,i,e⟩ := p
  refine ⟨f 0,f 1, fun a => (by decide : (0:Fin 2) ≠ 1) (i _ _ a),?_⟩
  intro x
  rw [e]
  constructor
  · rintro ⟨j,a⟩
    have : j = 0 ∨ j = 1 := by omega
    rcases this with rfl|rfl
    · exact .inl a
    · exact .inr a
  · rintro (a|a)
    · exact ⟨0,a⟩
    · exact ⟨1,a⟩

theorem one (p : Exactly (Fixed F) 1) : ∃ c, ∀ x, Fixed F x ↔ Beta x c := by
  obtain ⟨f,_,e⟩ := p
  refine ⟨f 0,fun x => (e x).trans ⟨?_,fun a => ⟨0,a⟩⟩⟩
  rintro ⟨i,a⟩
  have : i = 0 := by omega
  subst i
  exact a

theorem lower (R H a : Closed) {m : Nat} (p : Exactly (Fixed (R ·ₗ a)) 2)
    (h : Exactly (Fixed (H ·ₗ a)) m) :
    Exactly (Fixed (extend R (var false) H ·ₗ a)) (m+m) := by
  obtain ⟨_,_,e⟩ := two p
  exact twoChoices e .refl .refl h h

theorem binaryTree (letter : Two F A B) (single : Exactly (Fixed (R ·ₗ B)) 1)
    (left : Beta (runAt t B A) A) (right : Beta (runAt t B B) B)
    (n k : Nat) (pos : 0 < k) (bound : k ≤ 2^n) (ok : Good R A B t n A) :
    ∃ H, Exactly (Fixed (H ·ₗ B)) k ∧
      ∀ a, Good R A B t n a → Exactly (Fixed (H ·ₗ a)) (2^n) := by
  induction n generalizing k with
  | zero =>
    rw [Nat.pow_zero] at bound ⊢
    have : k = 1 := by omega
    subst k
    exact ⟨_,(initial R B B).1,fun a _ => (initial R a B).1⟩
  | succ n ih =>
    rw [Nat.pow_succ,Nat.mul_two] at bound ⊢
    by_cases b : k ≤ 2^n
    · obtain ⟨H,h,g⟩ := ih _ pos b ok.2.1
      obtain ⟨_,s⟩ := one single
      refine ⟨extend R (var false) H,oneChoice s .refl h,?_⟩
      intro a u
      exact lower _ _ _ u.1 (g a u.2.1)
    · obtain ⟨H,h,g⟩ := ih (k-2^n) (by omega) (by omega) ok.2.1
      have p (a : Closed) : Two (const F ·ₗ a) A B :=
        ⟨letter.1,fun x => (fixedCongr (constApply _ _) .refl).trans (letter.2 x)⟩
      refine ⟨extend (const F) t H,?_,?_⟩
      · have j := twoChoices (p B) left right (g A ok.2.1) h
        rw [Nat.add_sub_of_le (by omega : 2^n ≤ k)] at j
        exact j
      · intro a u
        exact twoChoices (p a) .refl .refl (g _ u.2.2.1) (g _ u.2.2.2)

theorem all (letter : Two F A B) (single : Exactly (Fixed (R ·ₗ B)) 1)
    (left : Beta (runAt t B A) A) (right : Beta (runAt t B B) B)
    (ok : ∀ n, Good R A B t n A) : AllCounts := by
  intro n
  obtain ⟨_,p,_⟩ := binaryTree letter single left right n (n+1)
    (by omega) Nat.lt_two_pow_self (ok _)
  exact ⟨_,p⟩
#print axioms two
#print axioms one
#print axioms lower
#print axioms binaryTree
#print axioms all
end FrontierResearch.FiniteControls

namespace FrontierResearch.FiniteControls
open T Spectrum Forests Projection BohmSeed Bohm
open DuplicationGroups.Width (Axes)
local infixl:70 " ·ₗ " => T.app
variable {A B R F x y : Closed} {t : T Bool}

def Below (A B x : Closed) := ∃ L : Closed, Beta (L ·ₗ A) x ∧ Beta (L ·ₗ B) A

theorem base (A B : Closed) : Below A B A :=
  ⟨const A, constApply A A, constApply A B⟩

theorem lowerStep (neutral : Beta (runAt t A B) A) (inL : Below A B x)
    (letter : Beta y A ∨ Beta y B) : Below A B (runAt t x y) := by
  obtain ⟨L,h,k⟩ := inL
  have aux : ∃ J : Closed, Beta (J ·ₗ A) y ∧ Beta (J ·ₗ B) B := by
    rcases letter with a|b
    · exact ⟨ident,Beta.root.trans a.symm,Beta.root⟩
    · exact ⟨const B, (constApply B A).trans b.symm,constApply B B⟩
  obtain ⟨J,i,j⟩ := aux
  let p := lam (sub (fill (ren some L ·ₗ var none) (ren some J ·ₗ var none)) t)
  have act (v : Closed) : Beta (p ·ₗ v) (runAt t (L ·ₗ v) (J ·ₗ v)) := by
    apply Beta.trans Beta.root
    simp only [subFill,sub,cancel,plug]; exact .refl
  exact ⟨p,(act A).trans (betaFill h i t),(act B).trans ((betaFill k j t).trans neutral)⟩

theorem belowSpectrum (letter : Two F A B) (u : Axes F B t)
    (single : Exactly (Fixed (R ·ₗ B)) 1)
    (scores : ∀ a, Below A B a → Exactly (Fixed (R ·ₗ a)) 2) : AllCounts := by
  have a := u A ((letter.2 A).mpr (.inl .refl))
  have b := u B ((letter.2 B).mpr (.inr .refl))
  have test (n : Nat) (x : Closed) (h : Below A B x) : Good R A B t n x := by
    induction n generalizing x with
    | zero => trivial
    | succ n ih =>
      exact ⟨scores x h,ih _ h,ih _ (lowerStep a.1 h (.inl .refl)),
        ih _ (lowerStep a.1 h (.inr .refl))⟩
  exact all letter single a.2 b.2 (fun n => test n _ (base A B))

theorem anyTwo (letter : Two F A B)
    (both : ∀ x y : Closed, Two F x y → ∃ Q : Closed, Exactly (Fixed (Q ·ₗ y)) 1 ∧
      ∀ z, Below x y z → Exactly (Fixed (Q ·ₗ z)) 2) : AllCounts := by
  obtain ⟨_,u|u⟩ := aUnit letter
  · have sw : Two F B A :=
      ⟨fun h => letter.1 h.symm,fun x => (letter.2 x).trans or_comm⟩
    obtain ⟨_,p,q⟩ := both B A sw
    exact belowSpectrum sw u p q
  · obtain ⟨_,p,q⟩ := both A B letter
    exact belowSpectrum letter u p q

#print axioms base
#print axioms lowerStep
#print axioms belowSpectrum
#print axioms anyTwo
end FrontierResearch.FiniteControls
"""

def connected(n):
    """K1 or one cycle, then all choices of a parent for each new leaf."""
    for k in (1, *range(3, n + 1)):
        cycle = tuple((i, (i + 1) % k) for i in range(k)) if k >= 3 else ()
        for parent in product(*(range(i) for i in range(k, n))):
            yield cycle + tuple(enumerate(parent, k))


def graphs():
    seen = {1}
    sizes = []
    for n in range(1, 9):
        counts = set()
        trials = 0
        for edges in connected(n):
            forbidden = [1 << i | 1 << j for i, j in edges]
            counts.add(sum(all(s & e != e for e in forbidden) for s in range(1 << n)))
            trials += 1
        seen.update(counts)
        sizes.append(dict(n=n, rooted_orders=trials, counts=sorted(counts)))
    # Increasing pass suffices since both factors of a composite are smaller.
    for i in range(2, 72):
        if i in seen:
            seen.update(j * i for j in tuple(seen) if i * j <= 71)
    missing = sorted(set(range(1, 72)) - seen)
    assert missing == [71]
    return dict(connected=sizes, absent_through_71=missing)


def stepped(n):
    """List actual abstract answers for the 2m and 2m-1 construction."""
    if n == 1:
        return {frozenset()}, 0
    family, j = stepped((n + 1) // 2)
    chosen = max(family, key=lambda s: (len(s), sorted(s)))
    allowed = [s for s in family if n % 2 == 0 or not chosen <= s]
    new = family | {s | {j} for s in allowed}
    assert len(new) == n and all(s - {i} in new for s in new for i in s)
    return new, j + 1


def binary_tests():
    # Explicit answer tuples. Lower steps use a *different* alphabet in
    # each off-letter state. Their values are never used as control inputs.
    def solutions(n, k, state):
        if n == 0:
            return {()}
        mid = 2 ** (n - 1)
        if k <= mid:
            heads = ['only'] if state == 'B' else [state + '-0', state + '-1']
            return {(x,) + y for x in heads for y in solutions(n - 1, k, state)}
        return {(x,) + y for x in 'AB'
                for y in solutions(n - 1, k - mid,
                                   x if state == 'B' else state + x)}

    checked = 0
    for n in range(9):
        for k in range(1, 2 ** n + 1):
            for initial in ('A', 'B', 'third'):
                assert len(solutions(n, k, initial)) == (k if initial == 'B' else 2 ** n)
                checked += 1
    gates = [stepped(n)[1] for n in range(1, 257)]
    return dict(binary_trees=checked, downsets=len(gates), max_variables=max(gates))


if __name__ == '__main__':
    if sys.argv[1:] == ['--stdin']:
        forests = (ROOT / 'formal/FrontierResearch/Forests.lean').read_text()
        print(BEFORE + forests + AFTER, end='')
    elif sys.argv[1:]:
        raise SystemExit('expected no arguments or --stdin')
    else:
        print(json.dumps(dict(graphs=graphs(), controls=binary_tests()), indent=2))
