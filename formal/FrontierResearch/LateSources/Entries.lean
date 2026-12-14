import FrontierResearch.LateSources.Cover
import FrontierResearch.LateSources.Search

/-! Rows taken from actual reducts of the list ends. Even a completely
non-effective choice of an ancestor cannot make a recorded binder cheap. -/
namespace FrontierResearch.LateSources.Entries
open T Stages InnerDelay.Paths Directed.Budget Directed.Project
open DiagonalTest.Steps Probe Cost Cover Search
open Injective (box)
set_option autoImplicit false
variable {c d : Data} {u v : Body} {X Y R k : Closed} {b j : Nat}

structure Entry (c : Data) where
  term : Closed
  first : Body
  second : Body
  listed : End c term
  pair : Red term (box (lam first) (lam second))

def jobs (f : Entry c → Nat) (i : Entry c) : Jobs :=
  [(lam i.first, f i), (lam i.second, f i)]

theorem covers (a : Diagonal c) (f : Entry c → Nat) : Covers (jobs f) := by
  intro R z
  obtain ⟨M,x,y,e,p,q,t⟩ := printed a (different z)
  obtain ⟨_,rfl⟩ := retained z q
  obtain ⟨_,rfl⟩ := retained z t
  refine ⟨⟨M,_,_,e,p⟩,?_⟩
  intro w m
  simp only [jobs,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl
  · exact q.sound.symm
  · exact t.sound.symm

/-- A certificate at a binder also rules out a cheap step from
the first abstraction of any of its ancestors. -/
theorem ancestor (h : Cert (lam u) b) (r : Red X (lam u))
    (p : Price d j X Y) : b < j := by
  obtain ⟨_,a,t⟩ := p
  exact raw h (t.left (first a r))

theorem endpoints (a : Diagonal c) {f : Entry c → Nat} {g : Entry c → Closed}
    (p : Binders g) (r : Run (jobs f) g R) :
    ∃ i, Beta (lam i.first) (g i) ∧ Beta (lam i.second) (g i) ∧
      Cert (lam i.first) (f i) ∧ Cert (lam i.second) (f i) := by
  obtain ⟨i,m,h,_⟩ := batch (covers a f) p r
  have l : (lam i.first, f i) ∈ jobs f i := by simp [jobs]
  have t : (lam i.second, f i) ∈ jobs f i := by simp [jobs]
  exact ⟨i,m _ l,m _ t,h _ l,h _ t⟩

theorem sources (a : Diagonal c) {S : Closed → Prop} (p : Prints c S)
    {f : Entry c → Nat} (w : ∃ u, Red k (lam u))
    (r : Run (jobs f) (fun _ => k) R) :
    ∃ i : Entry c, ∃ x, S x ∧ Beta x k ∧ Red x (lam i.first) ∧
      Red x (lam i.second) ∧ ∀ d Y j, Price d j x Y → f i < j := by
  obtain ⟨i,h,_,q,_⟩ := endpoints a (fun _ => w) r
  obtain ⟨x,m,l,t⟩ := p i.listed i.pair
  exact ⟨i,x,m,l.sound.trans h,l,t,fun _ _ _ => ancestor q l⟩

end FrontierResearch.LateSources.Entries
