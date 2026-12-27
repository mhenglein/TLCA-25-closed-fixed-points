# Clear.lean

Historical Lean input for hourly/20261227-0828/central. See [scope and replay](../../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean

-- No marked subterm is lost on pulling back a lift of the predecessor.
theorem unlift (m : T A) (f : A → B) (t : W B) (e : bare t = ren f m) :
    ∃ n, wr f n = t ∧ bare n = m := by
  induction m generalizing B with
  | var i =>
    cases t with
    | l | a => cases e
    | v c j => cases e;exact ⟨v c i,rfl,rfl⟩
  | app _ _ l r =>
    cases t with
    | l | v => cases e
    | a c u v =>
      rw [bare,ren] at e
      obtain ⟨h,g⟩ := T.app.inj e
      obtain ⟨p,hp,xp⟩ := l f u h
      obtain ⟨q,hq,xq⟩ := r f v g
      exact ⟨a c p q,by rw [wr,hp,hq],by rw [bare,xp,xq]⟩
  | lam _ ih =>
    cases t with
    | v | a => cases e
    | l c u =>
      rw [bare,ren] at e
      obtain ⟨p,hp,xp⟩ := ih _ u (T.lam.inj e)
      exact ⟨l c p,by rw [wr,hp],by rw [bare,xp]⟩

def Blank {A : Type} : W A → Prop
 | v b _ => b = false
 | l b t => b = false ∧ Blank t
 | a b t u => b = false ∧ Blank t ∧ Blank u

def allMark (_ : Nat) := true
theorem noPaint (b : Bool) (x : W A) :
    Blank (paint b x) ↔ b = false ∧ Blank x := by
  cases b <;> cases x <;> simp [paint,Blank]
theorem blankZero (m : D A B) (p q : B → Nat) :
    Blank (view allMark m) ↔ OKR 0 p q m := by
  induction m with
  | var => exact iff_of_true rfl trivial
  | tag _ _ ih => exact ih _ _
  | lam _ ih => simp only [view,Blank,OKR,← ih,true_and]
  | app _ _ l r => simp only [view,Blank,OKR,← l,← r,true_and]
  | box i b ref d ih =>
    cases b <;> simp [view,allMark,noPaint,OKR,level,← ih]

def Clears (m : D A B) := ∃ n, Path m n ∧ Blank (view allMark n)
variable {m n o : D A B}
theorem clearFuture (s : Path m n) (k : Blank (view allMark m)) :
    Blank (view allMark n) :=
   (blankZero n (zeroR B) (zeroR B)).mpr
     (s.keepsR (belowRefl _) ((blankZero m _ _).mp k))
theorem Clears.after (k : Clears m) (s : Path m n) : Clears n := by
   obtain ⟨_,u,f⟩ := k
   obtain ⟨_,l,r⟩ := u.grid s
   exact ⟨_,r,clearFuture l f⟩
theorem excludes (k : Clears m) (s : Path m n)
    (permanent : ∀ t, Path n t → Reaches 1 (zeroR B) (zeroR B) t) : False := by
   obtain ⟨t,r,b⟩ := k.after s
   have e := (permanent t r).lower ((blankZero t _ _).mp b)
   omega
theorem PathClears (v : Walk (view allMark m) x) (q : Blank x) : Clears m := by
  obtain ⟨_,p,e⟩ := v.real m rfl
  exact ⟨_,p,by rw [e];exact q⟩

#print axioms unlift
#print axioms Clears.after
#print axioms excludes
#print axioms PathClears

```
