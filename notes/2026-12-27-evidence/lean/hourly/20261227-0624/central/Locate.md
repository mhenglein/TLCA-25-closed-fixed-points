# Locate.lean

Historical Lean input for hourly/20261227-0624/central. See [scope and replay](../../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
namespace RecordCall
open FrontierResearch
abbrev CW := W Empty
def weight : Token Empty → Int
 | .close => -1
 | .mark .. => 1
 | _ => 0
def net (l : CW) : Int := (l.map weight).sum
@[simp] theorem nets (a b : CW) : net (a++b) = net a + net b := by
  simp [net]
@[simp] theorem netCons (a : Token Empty) (b : CW) : net (a::b) = weight a + net b := rfl
@[simp] theorem netZero : net [] = 0 := rfl

def balanced (w : CW) := net w=0 ∧ ∀ a b, w=a++b → 0 ≤ net a
def whole (w : CW) := net w=0 ∧ ∀ a b : CW, w=a++b → a≠[] → b≠[] → 0 < net a
def clean (i : Bool) (t : Nat) (w : CW) :=
  ∀ c ∈ w, ∀ v rest, showOne i c ≠ .site t v :: rest
def valid (i : Bool) (w : CW) :=
  ∀ c ∈ w, match c with
    | .slot _ _ p => balanced ((p i).map fromPlain)
    | _ => True

theorem noTag {i : Bool} {t : Nat} {w : CW} (cl : clean i t w) (v : Q) (rest : CW) :
    showW i w ≠ .site t v :: rest := by
  induction w with
  | nil => simp
  | cons c w ih =>
    change showOne i c ++ showW i w ≠ _
    have nc := cl c (by simp)
    have h := ih (fun d hd => cl d (List.mem_cons_of_mem _ hd))
    cases e : showOne i c with
    | nil => exact h
    | cons x xs =>
      intro bad
      have ex : x = .site t v := (List.cons.inj bad).1
      subst x
      exact nc v xs e

theorem locate {i : Bool} {w : CW} {x : Token Empty} {a b : CW}
    (cut : showW i w = a ++ x :: b) :
    ∃ (l r : CW) (c : Token Empty) (u v : CW),
      w=l++c::r ∧ showOne i c=u++x::v ∧ a=showW i l++u ∧ b=v++showW i r := by
  induction w generalizing a with
  | nil => simp [showW] at cut
  | cons c w ih =>
    change showOne i c ++ showW i w = _ at cut
    rcases List.append_eq_append_iff.mp cut with ⟨mid,l,r⟩ | ⟨mid,l,r⟩
    · obtain ⟨u,v,k,p,q,e,g,f,h⟩ := ih r
      exact ⟨c::u,v,k,p,q,by rw [e];rfl,g,by simp [l,f,showW],h⟩
    · cases mid with
      | nil =>
        obtain ⟨u,v,k,p,q,e,g,f,h⟩ := ih (a:=[]) (by simpa using r.symm)
        exact ⟨c::u,v,k,p,q,by rw [e];rfl,g,by simp [showW] at f; simp [showW,l,f];exact f.1,h⟩
      | cons y ys =>
        obtain ⟨e,h⟩ := List.cons.inj r
        subst y
        exact ⟨[],w,c,a,ys,rfl,l,rfl,h⟩

theorem stays {u v w b r : CW} {x : Token Empty} (bal : balanced (u++x::v))
    (prim : whole (x::w)) (rem : w++b = v++r) :
    ∃ k, v=w++k ∧ b=k++r := by
  rcases List.append_eq_append_iff.mp rem with g|⟨k,h,k'⟩
  · exact g
  cases k with
  | nil => exact ⟨[],by simpa using h.symm,by simpa using k'.symm⟩
  | cons a t =>
    have e := prim.2 (x::v) (a::t) (by rw [h];rfl) (by simp) (by simp)
    have := bal.2 u (x::v) rfl
    have q := bal.1
    rw [nets] at q
    omega

theorem opening {i : Bool} {t : Nat} {w a b d : CW} {k : Bool} {f x v : Q}
    (cl : clean i t w) (va : valid i w)
    (cut : showW i w = a ++ .mark k f x :: .site t v :: (d++b))
    (prim : whole (.mark k f x :: .site t v :: d)) :
    ∃ (l r : CW) (z : Nat) (y : Q) (p : Bundle Empty) (u j : CW),
      w=l++.slot z y p::r ∧
      (p i).map fromPlain = u ++ (.mark k f x :: .site t v :: d) ++ j ∧
      a=showW i l++u ∧ b=j++showW i r := by
  obtain ⟨l,r,c,u,m,e,g,h,o⟩ := locate cut
  have hc : c ∈ w := by simp [e]
  have no : m≠[] := by
    intro em
    rw [em,List.nil_append] at o
    have cr : clean i t r := by
      intro c hh
      apply cl c
      simp [e,hh]
    exact noTag cr v (d++b) o.symm
  have big : 1 < (showOne i c).length := by
    rw [g,List.length_append,List.length_cons]
    have : 0 < m.length := by cases m <;> simp_all
    omega
  cases c with
  | site | mark | close => simp [showOne] at big
  | slot z y p =>
    have bal := va _ hc
    change balanced (showOne i (.slot z y p)) at bal
    rw [g] at bal
    obtain ⟨j,hj,bj⟩ := stays bal (w:=.site t v::d) (b:=b) prim o
    exact ⟨l,r,z,y,p,u,j,e,by rw [hj] at g;simpa [showOne] using g,h,bj⟩

theorem viewNet {i : Bool} {w : CW} (h : valid i w) : net (showW i w) = net w := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    have head := h c (by simp)
    have tail := ih (fun d hd => h d (List.mem_cons_of_mem _ hd))
    change net (showOne i c ++ showW i w) = _
    rw [nets,tail,netCons]
    cases c with
    | site | mark | close => simp [showOne]
    | slot z v p =>
      have he : balanced ((p i).map fromPlain) := head
      simp only [showOne,he.1,weight]

-- The WHOLE specified bracket comes from a single slot. Only the FIRST CHILD
-- is tested for the tag. No separate matching of the children inside d.
theorem oneHost {A : Type} {m n : Tree A}
    (src : Nat → Source) (r : Run m n) (initial : Fit (ledger src) m)
    {i : Bool} {t : Nat} {w a b d : CW} {k : Bool} {q f x v : Q}
    (node : At n q w)
    (cl : clean i t w) (va : valid i w) (ba : balanced (showW i w))
    (top : net a=0) (cut : showW i w = a ++ .mark k f x :: .site t v :: (d++b))
    (prim : whole (.mark k f x :: .site t v :: d)) :
    ∃ (l r : CW) (z : Nat) (y : Q) (p : Bundle Empty) (u j : CW)
        (ρ : (src z).scope → Closed),
      w=l++.slot z y p::r ∧ net l=0 ∧ net u=0 ∧
      y=val (sub ρ (src z).term) ∧ p=boxMap (sv ρ) (src z).history ∧
      (p i).map fromPlain = u ++ (.mark k f x :: .site t v :: d) ++ j ∧
      a=showW i l++u ∧ b=j++showW i r ∧
      ∀ bit, showW bit w = showW bit l ++ (p bit).map fromPlain ++ showW bit r := by
  obtain ⟨l,h,z,y,p,u,j,e,g,pre,post⟩ := opening cl va cut prim
  have bal : balanced ((p i).map fromPlain) := va (.slot z y p) (by simp [e])
  have vu := bal.2 u ((.mark k f x :: .site t v :: d) ++ j) (by rw [g,List.append_assoc])
  have vl := ba.2 (showW i l) (showW i (.slot z y p :: h)) (by rw [e,show_add])
  rw [pre,nets] at top
  have ll : net l = 0 := by
    have vl' : valid i l := fun c h' => va c (by simp [e,h'])
    rw [← viewNet vl']
    omega
  obtain ⟨_,ρ,g1,g2⟩ := slotFound (node.valid (r.keeps initial)) e
  refine ⟨l,h,z,y,p,u,j,ρ,e,ll,by omega,g1,g2,g,pre,post,fun bit => ?_⟩
  rw [e,show_add,List.append_assoc]
  rfl
#print axioms opening
#print axioms oneHost
end RecordCall

```
