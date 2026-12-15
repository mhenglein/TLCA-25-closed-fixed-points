# Review of one zero value

15 December 2026 · [Claim](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7733493531) · [Note](../notes/one-zero-anchor.md) · local base d697980cf65e00477a937b935aec89b6138e8c0a

## Ordinary argument

* The initial question concerned a single periodic point with a presentation as in (1). The mark in §2 must be a zero different from Ω. In particular the exclusion from a literal Ω would fail for Ω itself. The statement concerns an actual positive presentation. It does not require a decision procedure. Independent review supplied the mixed pair in §2 which defeats recovery from a left copy. For a periodic anchor the power case fixes all Ω-fixed points even when the exponent is zero.
* The first extension used periodicity, then a sufficiently deep iterate as in [A131](../notes/hidden-demand.md#5-one-depth-for-a-tree-with-applications). The later [argument with a single application](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7733775779) uses the unbounded **difference** between the two distances. Independent review checked the need for matches at unbounded charged indices and a fixed additive allowance for each open derivation. At any fixed derivation the allowance is independent of the particular match. We use A129 §1 only. No assumed growth rate of the distance to an arbitrarily chosen representative is needed.
* For §4 an independent review checked the transfer of the two supply edges. Substitution of the particular witness neither exposes a binder nor changes the semantic stop at a visited node. The full developments are taken on the original open expression. Performing them on the filling and then trying to undo the substitution is unjustified. Projection uses the [open-speed argument](../notes/open-speed.md#2-transporting-a-supply-of-an-argument), including its ranks and token convention. None of the semantic stops is assumed decidable.
* A further review of §§5–6 checked simultaneous substitution with the input variable separate, the pending versus exposed cases for both kinds of tag, and the use of the power alternative in the uniformity control. In particular the infinite set agreeing on the tests uses L at the bottom. Merely requiring common arity would not establish agreement under contexts. The fixed count of a general F having identical observations on its image is unresolved.

## Lean control of §3

The proof below passed with Lean 4.33.1 through `lake env lean --stdin` in formal/ with one thread. It uses the actual terms, parallel relation and comparison of the project. The input guards need only become zeros at their respective halves. The conclusion projects the open guards with exactly the same round budget, even if the two pending halves diverge syntactically. The key root case of step uses both different guards k and s, and recurses on the duplicated s. A first version needed explicit types on inductive constructor binders. The separate hypothesis on open guards was then removed by unfilled. The only reported axioms for project were propext and Quot.sound. The lift and the other main arguments are informal.

```lean
import FrontierResearch.Directed.Budget
namespace Capture
open FrontierResearch T FrontierResearch.Directed.Budget
variable {A : Type} {g h l r : T (Option A)} {m n : T A} {i : Nat}

def Zero (t : T A) := ∀ {b}, Red t (lam b) → False
theorem Zero.next (e : Zero m) (p : Red m n) : Zero n :=
  fun f => e (p.trans f)
def body (a : T (Option A)) := app a (app (var none) (var none))
def half (a : T (Option A)) := lam (body a)

theorem bodyStep {b : T (Option A)} (e : Zero l) (u : Par (body l) b) :
    ∃ a, b = body a ∧ Par l a := by
  unfold body at u
  cases u with
  | root => exact (e .refl).elim
  | app p q =>
    cases q with
    | app x y =>
      cases x
      cases y
      exact ⟨_,rfl,p⟩

theorem halfStep (e : Zero l) (u : Par (half l) m) :
    ∃ a, m = half a ∧ Par l a := by
  cases u with
  | lam p =>
    obtain ⟨a,rfl,q⟩ := bodyStep e p
    exact ⟨_,rfl,q⟩

inductive Tail (g : T (Option A)) : T A → T (Option A) → Prop where
  | pair {l r : T (Option A)} : Red g l → Red g r → Tail g (app (half l) (half r)) r
  | next {u v : T A} {r : T (Option A)} : Zero u → Tail g v r → Tail g (app u v) r

theorem unique (p : Tail g m l) (q : Tail h m r) : l = r := by
  induction p with
  | pair a b =>
    cases q with
    | pair => rfl
    | next z => exact (z .refl).elim
  | next z _ ih =>
    cases q with
    | pair => exact (z .refl).elim
    | next _ t => exact ih t

theorem step (e : Zero g) (f : Zero (sub (plug (half g)) g))
    (t : Tail g m r) (p : Par m n) : ∃ s, Tail g n s ∧ Par r s := by
  induction t generalizing n with
  | next z _ ih =>
    cases p with
    | root => exact (z .refl).elim
    | app a b =>
      obtain ⟨s,w,j⟩ := ih b
      exact ⟨s,.next (z.next (.step a .refl)) w,j⟩
  | @pair l r a b =>
    cases p with
    | app u v =>
      obtain ⟨_,rfl,x⟩ := halfStep (e.next a) u
      obtain ⟨_,rfl,y⟩ := halfStep (e.next b) v
      exact ⟨_,.pair (a.trans (.step x .refl)) (b.trans (.step y .refl)),y⟩
    | root u v =>
      obtain ⟨k,rfl,x⟩ := bodyStep (e.next a) u
      obtain ⟨s,rfl,y⟩ := halfStep (e.next b) v
      have l' := a.trans (.step x .refl)
      have r' := b.trans (.step y .refl)
      have q : Red (half g) (half s) := .lam (.app r' .refl)
      have z : Zero (sub (plug (half s)) k) :=
        f.next ((l'.map (f := sub (plug (half g))) (fun j => j.contract (.refl _))).trans
          (q.map (f := fun t => sub (plug t) k) (fun j => (Par.refl k).contract j)))
      exact ⟨s,.next z (.pair r' r'),y⟩

theorem follow (e : Zero g) (f : Zero (sub (plug (half g)) g))
    (t : Tail g m r) (p : Rounds i m n) : ∃ s, Tail g n s ∧ Rounds i r s := by
  induction p generalizing r with
  | done => exact ⟨_,t,.done⟩
  | more a _ ih =>
    obtain ⟨_,u,x⟩ := step e f t a
    obtain ⟨_,v,y⟩ := ih u
    exact ⟨_,v,.more x y⟩

theorem unfilled (f : Zero (sub (plug (half g)) g)) : Zero g := by
  intro b d
  have q := d.map (f := sub (plug (half g))) (fun j => j.contract (.refl _))
  exact f q

theorem project (f : Zero (sub (plug (half g)) g))
    (b : Zero (sub (plug (half h)) h))
    (p : Compare i (app (half g) (half g)) (app (half h) (half h))) :
    Compare i g h := by
  obtain ⟨_,u,v⟩ := p
  obtain ⟨_,q⟩ := count v
  obtain ⟨_,w,x⟩ := follow (unfilled f) f (.pair .refl .refl) u
  obtain ⟨_,t,y⟩ := follow (unfilled b) b (.pair .refl .refl) q
  cases unique w t
  exact ⟨_,x,erase y⟩
#print axioms project
end Capture
```

## Finite controls

Run `python3.12 -B experiments/one-zero-anchor/trace.py` with Python 3.12.4. SHA-256 of [source](../experiments/one-zero-anchor/trace.py) and [output](../results/one-zero-anchor/trace.json) respectively

    a61a4cfec827aec9f12d1b205724fc8b055e1a42ae3b664dfd930cfde543cd05
    87ccde7971e4b94d2989ebea0a46855414b5efe9a568156512dfc9d3a28fff4d

The [dual checker](../experiments/regular-separation/probe.py) verifies each individual β-contraction on de Bruijn and independently named syntax. The first schedule for Tᵢ(s) Tⱼ(t) failed because reaching the spine headed by D requires **two** head steps. After the correction the three stops at 2, 7 and 9 contractions (the last starting at Pⱼ(t) Tᵢ(s)) work for both bits and all ordered label pairs from I, K, Ω and Ω K, 64 cases. The tagged checks cover words of length at most four with and without L, excluding the empty word without L, at the same four labels. All 244 two-step unfoldings and the indicated loop stops agree.

For three rounds start with three I wrappers on Ω I. Independently choose either side's payload step or idle, and the pending root step or idle, performing selected old redexes inside out. All 1,024 schedules across the two bits recover the right payload after every round. These finite checks concern explicit paths. They decide no negative β-tests and are supplementary to the projection proof.
