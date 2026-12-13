import FrontierResearch.SuffixReturn.Descent

/-! Compare any two specified data with their mixed input.
    No restrictions on the syntax or evaluation of the proposed map. -/
namespace FrontierResearch.SuffixReturn.Conflict
open T Stages Slots LiteralReturn Recurrence Projection Rules Mark Table Bridge Descent
open SwapLabels (label Realizes)
local infixl:70 " ·ₗ " => T.app
variable {probe : Probe} {f : Family} {p q : Pair} {X Y P Q : Closed} {k : Nat}

structure Test (probe : Probe) (f : Family) where
  table : ListData probe.setup f
  nums : Numbers probe.setup
  kernel : Realizes 1 (op probe.setup 0)
  diff : ¬ E probe.l probe.r
  allowed : ∀ k, E (table.atSide (k,false)) (table.atSide (k,true))

variable (g : Test probe f) (o : Pair)

noncomputable def score (g : Test probe f) (o : Pair) (X : Closed) :=
  Links.mark (∃ p, Source g.table X p ∧ Goes probe f o p)

theorem readAt (l : Source g.table X p) :
    score g o X = Links.mark (Goes probe f o p) := by
  apply congrArg Links.mark
  exact propext ⟨fun ⟨_,s,r⟩ => r.trans (.rel (sourceE g.table s l)),fun r => ⟨p,l,r⟩⟩

theorem sameAs (l : Source g.table X p) (r : Source g.table Y q) (e : Goes probe f p q) :
    score g o X = score g o Y := by
  rw [readAt g o l,readAt g o r]
  exact congrArg Links.mark (propext ⟨fun t => t.trans e,fun t => t.trans e.symm⟩)

theorem step (ih : Less probe f k) (a : ∃ p, Source g.table X p) (b : ∃ q, Source g.table Y q)
    (l : Red X P) (r : Red Y Q) (m : Match probe P Q) (lt : nodes P < k) :
    score g o X = score g o Y := by
  obtain ⟨_,x⟩ := a
  obtain ⟨_,y⟩ := b
  apply sameAs g o x y
  apply align g.table g.nums g.kernel g.diff x y l r m
  rintro _ _ ⟨_,_,i,j,w,t⟩
  exact ih ⟨_,_,i,j,w,Nat.lt_trans t lt⟩

noncomputable def weights (g : Test probe f) (o : Pair) (ih : Less probe f k) :
    Links.Weights probe.setup where
  limit := k
  ok X := ∃ p, Source g.table X p
  val := score g o
  first i := ⟨_,listed g.table (i,false)⟩
  second i := ⟨_,listed g.table (i,true)⟩
  pair i := (sameAs g o (listed g.table (i,false)) (listed g.table (i,true)) (.rel (g.allowed i))).symm
  agree a b l r := step g o ih a b l r (.refl _)

include g in
theorem compare (ih : Less probe f (nodes P))
    (l : Red (value probe.setup p.1 p.2) P) (r : Red (value probe.setup q.1 q.2) Q)
    (t : Match probe P Q) : Goes probe f p q := by
  have ok : Compare.Compatible probe (weights g p ih) := fun a b l r => step g p ih a b l r
  have a : Source g.table (raw p.1 p.2) p := .inl rfl
  have b : Source g.table (raw q.1 q.2) q := .inl rfl
  have e := Compare.read ok ⟨_,a⟩ ⟨_,b⟩ l r t (Nat.le_refl _)
  change score g p _ = score g p _ at e
  rw [readAt g p a,readAt g p b] at e
  have u : Goes probe f p p := .rel (.inl ⟨.refl,.refl⟩)
  by_cases w : Goes probe f p q
  · exact w
  · simp [Links.mark,u,w] at e

include g in
theorem descend {p q : Pair} {P Q : Closed}
    (l : Red (value probe.setup p.1 p.2) P) (r : Red (value probe.setup q.1 q.2) Q)
    (t : Match probe P Q) : Goes probe f p q := by
  apply compare g _ l r t
  rintro a d ⟨_,_,i,j,w,k⟩
  exact descend (p := a) (q := d) i j w
termination_by nodes P

include g in
theorem observe {M : Closed} (i : q = probe.l ∨ q = probe.r)
    (x : Beta (M ·ₗ mixed probe.setup probe.l probe.r) (label (op probe.setup 0) p.1 p.2))
    (y : Beta (M ·ₗ datum probe.setup q) (label (op probe.setup 0) q.1 q.2)) :
    Goes probe f p q := by
  obtain ⟨_,_,l,r,t⟩ := (input M i).change (x.trans (labels _ _ _)) (y.trans (labels _ _ _))
  exact descend g l r t

variable {c : Data} {M N : Closed}

theorem mixedTest (s : ListData c f) (d : Numbers c) (z : Close c f)
    (h : Requests c f) (a : Covers c)
    (l : Beta (M ·ₗ datum c p) (label (op c 0) p.1 p.2))
    (r : Beta (M ·ₗ datum c q) (label (op c 0) q.1 q.2))
    (x : Beta (M ·ₗ mixed c p q) (label (op c 0) X Y)) : E p q := by
  by_cases ne : E p q
  · exact ne
  let g : Test ⟨c,p,q⟩ f :=
    ⟨s,d,exactKernel s z h a,ne,fun i => admittedE z h (s.pair i)⟩
  have u := observe g (M := M) (p := (X,Y)) (q := p) (.inl rfl) x l
  have v := observe g (M := M) (p := (X,Y)) (q := q) (.inr rfl) x r
  exact walkE z (u.symm.trans v)

theorem noLaws (s : ListData c f) (d : Numbers c) (z : Close c f)
    (h : Requests c f) (a : Covers c) : ¬ Laws (op c 0) M N := by
  intro b
  obtain ⟨u,v,e⟩ := SwapLabels.proper (exactKernel s z h a)
  obtain ⟨_,_,t,_⟩ := b.1 (mixed c (u,v) (v,u))
  exact e ((exactKernel s z h a u v v u).mpr
    (mixedTest s d z h a (p := (u,v)) (q := (v,u)) (b.2 u v) (b.2 v u) t))

theorem noRetraction (s : ListData c f) (d : Numbers c) (z : Close c f)
    (h : Requests c f) (a : Covers c) : ¬ Retracts (op c 0) M := by
  intro k
  obtain ⟨_,_,w⟩ := necessary k
  exact noLaws s d z h a w

end FrontierResearch.SuffixReturn.Conflict
