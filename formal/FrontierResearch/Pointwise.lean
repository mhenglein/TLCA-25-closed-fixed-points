import FrontierResearch.StreamGap

/-! A failed test on one closed term can be put at the start of a
    complete history. The test admits an arbitrary closed observer. -/
namespace FrontierResearch.Pointwise
open T Factor Histories DeedBox.Missed StreamGap
open Injective (it itCongr box subBox)
local infixl:70 " ·ₗ " => T.app
variable {F A B G U V X Y : Closed}

/-- One may choose a different operator for every closed input. -/
def Returns (F A B : Closed) :=
  ∀ t : Closed, ∃ h : Closed, Beta (h ·ₗ A) A ∧ Beta (h ·ₗ B) B ∧ Fixed F (h ·ₗ t)

def encode : Closed := lam (point (lam (box (var (some none)) (var none))))

theorem encodeRun (t : Closed) : Beta (encode ·ₗ t) (repeatOf t) := by
  apply Beta.trans Beta.root
  simp only [repeatOf,point,delta,sub,BohmSeed.shift,subBox,up,plug]
  exact .refl

theorem one (X Y : Closed) : Listed [Y] X ↔ Beta X Y := by
  constructor
  · rintro ⟨u,i,e⟩
    have t := List.mem_singleton.mp i
    exact t ▸ e
  · exact fun e => ⟨Y,List.mem_cons_self,e⟩

theorem endsClosed (F : Closed) : ClosedUnder (Ends F) := by
  rintro x y e ⟨w,t,u⟩
  exact ⟨w,t,(meets e.symm F).trans u⟩

/-- The delay in the output can be absorbed by the observer. -/
theorem settle (a : Fixed F A) (b : Fixed F B) (h : Closed)
    (p : Beta (h ·ₗ A) A) (q : Beta (h ·ₗ B) B) (e : Ends F (h ·ₗ X)) :
    ∃ k : Closed, Beta (k ·ₗ A) A ∧ Beta (k ·ₗ B) B ∧ Fixed F (k ·ₗ X) := by
  obtain ⟨n,w⟩ := (endsIff _ _).mp e
  obtain ⟨k,l⟩ := iterateMap F h n
  exact ⟨k,(l A).trans ((itCongr .refl n p).trans (Tail.fixedIter a n)),
    (l B).trans ((itCongr .refl n q).trans (Tail.fixedIter b n)),
    transport (l X).symm w⟩

/-- Precompose with an encoding and the number of input steps already
    taken. The two fixed input streams survive this change. -/
theorem pull (a : Fixed F A) (b : Fixed F B) (u : Fixed G U) (v : Fixed G V)
    (c : Closed) (p : Beta (c ·ₗ A) U) (q : Beta (c ·ₗ B) V) (n : Nat)
    (e : Beta Y (it G n (c ·ₗ X)))
    (r : Route U V (Listed [A]) (Listed [B]) (Ends F) Y) :
    ∃ k : Closed, Beta (k ·ₗ A) A ∧ Beta (k ·ₗ B) B ∧ Fixed F (k ·ₗ X) := by
  obtain ⟨h,l,m,t⟩ := r
  obtain ⟨g,w⟩ := iterateMap G c n
  have d (x z : Closed) (f : Fixed G z) (s : Beta (c ·ₗ x) z) :
      Beta (post h g ·ₗ x) (h ·ₗ z) := (applyPost h g x).trans
        (.app .refl ((w x).trans ((itCongr .refl n s).trans (Tail.fixedIter f n))))
  refine settle a b (post h g) ((d A U u p).trans ((one _ _).mp l))
    ((d B V v q).trans ((one _ _).mp m)) ?_
  exact endsClosed F ((applyPost h g X).trans (.app .refl ((w X).trans e.symm))).symm t

/-- A stream choice may depend on the whole input history.
    The fallback uses only a single arbitrary closed term. -/
theorem fromStream (a : Fixed F A) (b : Fixed F B)
    (r : StreamReturn F A B) : Returns F A B := by
  intro x
  apply Classical.byContradiction
  intro no
  let P := Route (repeatOf A) (repeatOf B) (Listed [A]) (Listed [B]) (Ends F)
  have s : Search P := routeSearch _ _ (listSearch _) (listSearch _)
    (endsSearch comparison F) (listClosed _) (listClosed _) (endsClosed F)
  have safe : Safe (step F) (encode ·ₗ x) P :=
    fun n _ e y => no (pull a b (stable a) (stable b) encode (encodeRun A) (encodeRun B) n e y)
  obtain ⟨z,h,t,_⟩ := avoid listing s emptySearch safe
    (show Safe (step F) (encode ·ₗ x) (fun _ => False) from fun _ _ _ => id)
  obtain ⟨k,p,q,d⟩ := r z h
  exact t ⟨k,(one _ _).mpr p,(one _ _).mpr q,d⟩

theorem toStart (r : Returns F A B) : DeedBox.Missed.Routes F A B := by
  intro x _
  obtain ⟨h,p,q,t⟩ := r (x 0)
  exact ⟨h,p,q,(endsIff _ _).mpr ⟨0,t⟩⟩

theorem toStream (a : Fixed F A) (b : Fixed F B)
    (r : DeedBox.Missed.Routes F A B) : StreamReturn F A B := by
  intro s t
  obtain ⟨h,p,q,d⟩ := r _ (heads t)
  let k := post h (atIndex 0)
  refine ⟨k,((applyPost _ _ _).trans (.app .refl (constantAt a 0))).trans p,
    ((applyPost _ _ _).trans (.app .refl (constantAt b 0))).trans q,?_⟩
  exact endsClosed F ((applyPost _ _ _).trans (.app .refl (readAt t 0))).symm d

theorem streamIff (a : Fixed F A) (b : Fixed F B) :
    StreamReturn F A B ↔ Returns F A B :=
  ⟨fromStream a b, fun h => toStream a b (toStart h)⟩

theorem startIff (a : Fixed F A) (b : Fixed F B) :
    DeedBox.Missed.Routes F A B ↔ Returns F A B :=
  ⟨fun h => fromStream a b (toStream a b h),toStart⟩

theorem misses (a : Hit F A) (b : Fixed F B) (m : ¬ Hit F B) (r : Returns F A B) :
    ∃ u : Nat → Closed, (∀ i, Fixed F (u i) ∧ ¬ Hit F (u i)) ∧
      ∀ i j, Beta (u i) (u j) → i = j :=
  infinitelyMissed a b m (toStart r)

theorem identity (A B : Closed) : Returns ident A B :=
  fun x => ⟨ident,identFixed A,identFixed B,identFixed (ident ·ₗ x)⟩

theorem constant (D : Closed) (a : Fixed (const D) A) (b : Fixed (const D) B) :
    Returns (const D) A B := by
  intro t
  exact ⟨const D,a,b,((constApply _ _).trans (constApply D t).symm)⟩

/-- Demanding a return to one of just the two given classes always fails. -/
theorem twoNotEnough (d : ¬ Beta A B) :
    ∃ x : Closed, ∀ h : Closed, Beta (h ·ₗ A) A → Beta (h ·ₗ B) B →
      ¬ Beta (h ·ₗ x) A ∧ ¬ Beta (h ·ₗ x) B := by
  have dis (x) (p : Listed [A] x) (q : Listed [B] x) :=
    d (((one _ _).mp p).symm.trans ((one _ _).mp q))
  obtain ⟨x,_,u⟩ := diagonal (identFixed A) (identFixed B)
    (listSearch _) (listSearch _) (listClosed _) (listClosed _) dis
  refine ⟨x 0,?_⟩
  intro h p q
  have v := u h ((one _ _).mpr p) ((one _ _).mpr q)
  exact ⟨fun t => v.1 ((one _ _).mpr t),fun t => v.2 ((one _ _).mpr t)⟩

/-- Distinct fixed anchors suffice under the pointwise hypothesis.
    Their membership in the padded family plays no role. -/
theorem infinite (a : Fixed F A) (b : Fixed F B) (d : ¬ Beta A B)
    (r : Returns F A B) : Infinite F := by
  apply StreamGap.infinite a b
  intro x t
  obtain ⟨h,p,q,e⟩ := toStart r x t
  exact ⟨0,h,transport p.symm a,transport q.symm b,
    fun k => d (p.symm.trans (k.trans q)),e⟩

/-- No two disjoint searchable sets of classes containing the respective
    anchors can cover the fixed set under the return hypothesis. -/
theorem escape {P Q : Closed → Prop} (p : Search P) (q : Search Q)
    (cp : ClosedUnder P) (cq : ClosedUnder Q) (d : ∀ z, P z → ¬ Q z)
    (a : P A) (b : Q B) (r : Returns F A B) :
    ∃ z, Fixed F z ∧ ¬ P z ∧ ¬ Q z := by
  obtain ⟨x,_,g⟩ := diagonal (identFixed A) (identFixed B) p q cp cq d
  obtain ⟨h,u,v,t⟩ := r (x 0)
  exact ⟨_,t,g h (cp u.symm a) (cq v.symm b)⟩

end FrontierResearch.Pointwise
