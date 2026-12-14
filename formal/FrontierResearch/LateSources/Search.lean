import FrontierResearch.LateSources.Cost

/-! The search below is a proposition, with a finite success certificate.
The construction of a program running the search on its own syntax is
separate. The program need not recognize a negative answer. -/
namespace FrontierResearch.LateSources.Search
open T Stages Probe Cost Directed.Budget InnerDelay.Paths
set_option autoImplicit false
universe v
variable {ι : Type v} {R X Y : Closed} {i : ι}

abbrev Jobs := List (Closed × Nat)

/-- A row of tasks, with possibly different terms and costs. -/
def Matches (l : Jobs) (q : Closed) : Prop :=
  ∀ j ∈ l, Beta j.1 q

def Checked (l : Jobs) : Prop := ∀ j ∈ l, Cert j.1 j.2

def Covers (rows : ι → Jobs) : Prop :=
  ∀ R, Probe.Zero R → ∃ i, Matches (rows i) (wrap R)

def Hit (rows : ι → Jobs) (R : Closed) (i : ι) : Prop :=
  Matches (rows i) (wrap R) ∧ Checked (rows i)

def Run (rows : ι → Jobs) (goal : ι → Closed) (R : Closed) : Prop :=
  (Probe.Zero R ∧ ¬ ∃ i, Hit rows R i) ∨
    ∃ i, Hit rows R i ∧ Beta R (goal i)

def Binders (goal : ι → Closed) : Prop :=
  ∀ i, ∃ t, Red (goal i) (lam t)

theorem forced {rows : ι → Jobs} (h : Covers rows) (z : Probe.Zero R) :
    ∃ i, Hit rows R i := by
  obtain ⟨i,e⟩ := h R z
  exact ⟨i,e,fun j m => ready z (e j m) _⟩

theorem success {rows : ι → Jobs} {goal : ι → Closed}
    (h : Covers rows) (p : Binders goal) (r : Run rows goal R) :
    ∃ i, Hit rows R i ∧ Beta (wrap R) (goal i) := by
  rcases r with ⟨z,n⟩ | ⟨i,d,t⟩
  · exact (n (forced h z)).elim
  · obtain ⟨_,w⟩ := p i
    exact ⟨i,d,target t w⟩

/-- The same successful index defeats every output, even if its
classifier is chosen after the search. -/
theorem batch {rows : ι → Jobs} {goal : ι → Closed}
    (h : Covers rows) (p : Binders goal) (r : Run rows goal R) :
    ∃ i, Matches (rows i) (goal i) ∧ Checked (rows i) ∧
      ∀ j ∈ rows i, ∀ c Y b, Price c b j.1 Y → j.2 < b := by
  obtain ⟨i,⟨m,k⟩,e⟩ := success h p r
  exact ⟨i,fun j t => (m j t).trans e,k,fun j t _ _ _ => lower (k j t)⟩

end FrontierResearch.LateSources.Search
