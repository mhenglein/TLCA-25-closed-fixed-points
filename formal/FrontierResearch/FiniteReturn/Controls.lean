import FrontierResearch.FiniteReturn.Selective

/-! One prescribed row. A wrong orientation gives a genuine third
fixed datum. Either of the two anchors keeps the exact kernel. -/
namespace FrontierResearch.FiniteReturn.Controls
open T Factor Stages LiteralReturn Projection Table Kernel SwapLabels
local infixl:70 " ·ₗ " => T.app
variable {c : Data} {a b : Closed} {j : Fin 2}

def one (a b : Closed) : Rows := fun i u v => i = 0 ∧ u = a ∧ v = b

theorem compat (a b : Closed) : Compatible (one a b) := by
  rintro _ _ _ _ _ ⟨_,rfl,rfl⟩ ⟨_,e,d⟩
  cases e
  cases d
  exact .inl ⟨.refl,.refl⟩

theorem good (j : Fin 2) : Symmetric (one (witness 0) (witness j.val)) := by
  rintro _ _ _ ⟨_,rfl,rfl⟩
  exact pairRelSwapSelf j

theorem count (s : ListData c (Both (one (witness 0) (witness j.val))))
    (w : Has c (one (witness 0) (witness j.val))) :
    Realizes 1 (op c 0) ∧
    Exactly (fun X => InRange (op c 0) X ∧ Fixed (candidate c) X) 2 ∧
    Infinite (candidate c) := by
  refine ⟨(exactIff s w (compat _ _)).mpr (good j),
    countOnData s w (compat _ _) (good j),Spare.infinite s (compat _ _) ?_⟩
  rintro i u v ⟨k,_⟩
  omega

def bad := one (witness 0) (witness 2)

theorem notE : ¬ PairRel 1 (witness 0) (witness 2) (witness 2) (witness 0) := by
  rintro (g|g|⟨k,t,_⟩)
  · exact witnessNe (by decide) g.1
  · exact witnessNe (by decide) g.1
  · rcases t with t|t
    · have e := witnessDistinct _ _ t.2
      omega
    · exact witnessNe (by decide) t.2

theorem row : bad 0 (witness 0) (witness 2) := ⟨rfl,rfl,rfl⟩

theorem failure (w : Has c bad) :
    Beta (escape c 0) (out (op c 0) (witness 0) (witness 2)) ∧
    Beta (escape c 0) (out (op c 0) (witness 2) (witness 0)) ∧
    ¬ Realizes 1 (op c 0) := by
  obtain ⟨p,q,g⟩ := hit w row
  exact ⟨p,q,fun k => notE ((k _ _ _ _).mp g)⟩

variable {u v x y : Closed}

def extra (u v : Closed) := SwapPair (n := 2) 1 u v

theorem carry (h : extra u v) (s : PairRel 1 u v x y) : extra x y := by
  rcases s with g|g|⟨i,t,_⟩
  · rcases h with h|h
    · exact .inl ⟨g.1.symm.trans h.1,g.2.symm.trans h.2⟩
    · exact .inr ⟨g.1.symm.trans h.1,g.2.symm.trans h.2⟩
  · rcases h with h|h
    · exact (witnessNe (by decide) (h.1.symm.trans (g.1.trans h.2))).elim
    · exact (witnessNe (by decide) (h.1.symm.trans (g.1.trans h.2))).elim
  · rcases h with h|h <;> rcases t with t|t
    · have e : 2 = i.val + 1 := witnessDistinct _ _ (h.2.symm.trans t.2)
      omega
    · exact (witnessNe (by decide) (h.2.symm.trans t.2)).elim
    · exact (witnessNe (by decide) (h.1.symm.trans t.1)).elim
    · have e : 2 = i.val + 1 := witnessDistinct _ _ (h.1.symm.trans t.1)
      omega

theorem only (h : Joined bad u v x y) :
    PairRel 1 u v x y ∨ (extra u v ∧ extra x y) := by
  induction h with
  | base e => exact .inl e
  | row p =>
    obtain ⟨_,rfl,rfl⟩ := p
    exact .inr ⟨.inl ⟨.refl,.refl⟩,.inr ⟨.refl,.refl⟩⟩
  | symm _ ih =>
    rcases ih with h|h
    · exact .inl (flipE h)
    · exact .inr h.symm
  | trans _ _ l r =>
    rcases l with p|p <;> rcases r with q|q
    · exact .inl (transE p q)
    · exact .inr ⟨carry q.1 (flipE p),q.2⟩
    · exact .inr ⟨p.1,carry p.2 q⟩
    · exact .inr ⟨p.1,q.2⟩

theorem toNew (h : extra u v) : Joined bad u v (witness 0) (witness 2) := by
  rcases h with h|h
  · exact .base (.inl h)
  · exact .trans (.base (.inl h)) (.symm (.row row))

theorem larger : Joined bad u v x y ↔ PairRel 2 u v x y := by
  constructor
  · intro e
    rcases only e with (p|p|⟨i,p,q⟩)|⟨p,q⟩
    · exact .inl p
    · exact .inr (.inl p)
    · exact .inr (.inr ⟨⟨i.val,by omega⟩,p,q⟩)
    · exact .inr (.inr ⟨1,p,q⟩)
  · rintro (p|p|⟨i,p,q⟩)
    · exact .base (.inl p)
    · exact .base (.inr (.inl p))
    · by_cases z : i = 1
      · cases z
        exact .trans (toNew p) (.symm (toNew q))
      · have : i.val < 1 := by omega
        exact .base (.inr (.inr ⟨⟨i.val,this⟩,p,q⟩))

theorem three (s : ListData c (Both bad)) (w : Has c bad) :
    Realizes 2 (op c 0) ∧
    Exactly (fun X => InRange (op c 0) X ∧ Fixed (candidate c) X) 3 ∧
    Infinite (candidate c) := by
  have k : Realizes 2 (op c 0) :=
    fun _ _ _ _ => (Kernel.kernel s w (compat _ _)).trans larger
  obtain ⟨f,m,t⟩ := restricted k
  refine ⟨k,⟨f,m,fun X => Iff.trans ?_ (t X)⟩,Spare.infinite s (compat _ _) ?_⟩
  · exact ⟨fun ⟨a,p⟩ => ⟨a,(onData w.covers a).symm.trans p⟩,
      fun ⟨a,p⟩ => ⟨a,(onData w.covers a).trans p⟩⟩
  · rintro i u v ⟨e,_⟩
    omega

end FrontierResearch.FiniteReturn.Controls
