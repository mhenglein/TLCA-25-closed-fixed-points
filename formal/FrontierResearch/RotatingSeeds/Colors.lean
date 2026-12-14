import FrontierResearch.RotatingSeeds.Pending

/-! Separate any union of positive colors from the rest, including the
default color. Before the default reply the last argument is the index
or the selected program itself. -/
namespace FrontierResearch.RotatingSeeds.Colors
open T WeakHead Stages Pending Partition
set_option autoImplicit false
variable {X Y Z M N U V E K : Closed} {P Q : Closed → Prop}

def Excludes (X Y : Closed) :=
  ∀ {a b}, Red X (app a b) → Red Y (app a b) → False

theorem advance (p : Delivers X Y) (h : Excludes Y Z) : Excludes X Z := by
  intro _ _ l r
  obtain ⟨_,_,j,d⟩ := p l
  exact h d (r.trans j)

theorem both (p : Delivers X M) (q : Delivers Y N)
    (h : Excludes M N) : Excludes X Y := by
  apply advance p
  intro a b l r
  obtain ⟨_,_,j,d⟩ := q r
  exact h (l.trans j) d

def Miss (X J : Closed) :=
  ∀ {a b}, Red X (app a b) → Red J b → False

theorem fallback {h j : Body}
    (p : Path E (lam (app h j))) (cut1 : Miss X K)
    (q : Path (sub (plug K) h) (lam (var none))) (cut2 : Miss X (sub (plug K) j))
    (e : Excludes X (sub (plug K) j)) : Excludes X (app E K) := by
  intro a b l r
  rcases supply p r with ⟨_,_,g,_,s⟩|d
  · obtain ⟨rfl,rfl⟩ := app.inj g
    exact cut1 l s
  · rcases supply (v := sub (plug K) j) q d with ⟨_,_,g,_,s⟩|u
    · obtain ⟨rfl,rfl⟩ := app.inj g
      exact cut2 l s
    · exact e l u

structure Sides (c : Data) (P Q : Closed → Prop) : Prop where
  pairs : ∀ k, (P (entry c k) ∧ P (twice c k)) ∨ (Q (entry c k) ∧ Q (twice c k))
  applications : ∀ {X}, P X → ∃ a b, X = app a b
  left : Next c P
  right : Next c Q
  test : ∀ {X Y}, P X → Q Y →
    ∃ M, Delivers X M ∧ (Excludes M Y ∨ ∃ N, Delivers Y N ∧ Excludes M N)

variable {c : Data}

theorem early (h : Sides c P Q) (p : P X) (q : Q Y) : Excludes X Y := by
  obtain ⟨M,f,e|⟨N,g,e⟩⟩ := h.test p q
  · exact advance f e
  · exact both f g e

theorem cutOf (h : Sides c P Q) : Cut c P Q where
  pair := h.pairs
  disjoint := by
    intro X p q
    obtain ⟨_,_,rfl⟩ := h.applications p
    exact early h p q .refl .refl
  early p q := early h p q
  left := h.left
  right := h.right

theorem distinct (h : Sides c P Q) (p : P X) (q : Q Y) : ¬ Beta X Y :=
  separate (cutOf h) p q

end FrontierResearch.RotatingSeeds.Colors
