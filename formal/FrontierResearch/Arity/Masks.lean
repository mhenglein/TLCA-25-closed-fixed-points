/-! Two binary operations induced by selecting coordinates on a common domain. -/
namespace FrontierResearch.Arity.Masks

universe u
variable {S : Type u} {I : Type} {m n : S → S → S} {s : S → S} {a : S}
  {H : (I → S) → S} {A B : I → Bool}

def mix (A : I → Bool) (x y : I → S) := fun i => if A i then x i else y i

def Selects (H : (I → S) → S) (m : S → S → S) (A : I → Bool) :=
  ∀ x y, m (H x) (H y) = H (mix A x y)

def Dual (s : S → S) (m : S → S → S) (x y : S) := s (m (s x) (s y))

def test (m n : S → S → S) (s : S → S) (a x : S) :=
  m (n a x) (n (s x) a)

theorem interchange (d : ∀ x, H (fun _ => x) = x)
    (p : Selects H m A) (q : Selects H n B) (x y z w : S) :
    m (n x y) (n z w) = n (m x z) (m y w) := by
  rw [← d x, ← d y, ← d z, ← d w, q, q, p, p, p, q]
  apply congrArg H
  funext i
  simp only [mix]
  cases A i <;> cases B i <;> rfl

theorem symmetric (d : ∀ x, H (fun _ => x) = x) (p : Selects H m A)
    (q : Selects H (Dual s m) B) (inv : ∀ x, s (s x) = x) (fixed : s a = a)
    (x : S) : s (test m (Dual s m) s a x) = test m (Dual s m) s a x := by
  unfold test
  conv => rhs; rw [interchange d p q]
  simp only [Dual,inv,fixed]

/-- Keep the part selected by A and rejected by B. -/
theorem slice (d : ∀ x, H (fun _ => x) = x)
    (p : Selects H m A) (q : Selects H n B) (z x y a : S) :
    m (n z x) z = m (n z (m (m (n a x) (n y a)) a)) z := by
  rw [← d z, ← d x, ← d y, ← d a, q, p, q, q, p, p, q, p]
  apply congrArg H
  funext i
  simp only [mix]
  cases A i <;> cases B i <;> rfl

theorem recover (d : ∀ x, H (fun _ => x) = x)
    (p : Selects H m A) (q : Selects H n B)
    (dm : ∀ x, m x x = x) (dn : ∀ x, n x x = x)
    (zero : ∀ x, test m n s a x = a) (z x : S) :
    m (n z x) z = z := by
  have step (u : S) : m (n z u) z = m (n z a) z := by
    have k := zero u
    unfold test at k
    rw [slice d p q z u (s u) a, k, dm]
  exact (step x).trans ((step z).symm.trans (by rw [dn,dm]))

end FrontierResearch.Arity.Masks
