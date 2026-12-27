# join.lean

Historical Lean input for direct/transport. See [scope and replay](../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean

namespace Check26
open D26 Replay26
variable {A : Type}

theorem merge (p q : P A) (e : A) (eq : get true p = get true q) :
    ∃ r : P A, get true r = get false p ∧ get false r = get false q ∧
      Union e (inert e p) (inert e q) (inert e r) := by
  induction p with
  | hole x y =>
    exact ⟨.hole y (get false q),rfl,rfl,.left _ _⟩
  | var x =>
    cases q with
    | hole z w => exact ⟨.hole (.var x) w,rfl,rfl,.right _ _⟩
    | var y =>
      simp only [D26.get,T.var.injEq] at eq
      subst y
      exact ⟨.var x,rfl,rfl,.atom _ _⟩
    | app => cases eq
    | lam => cases eq
  | app a b l r =>
    cases q with
    | hole x y => exact ⟨.hole (get false (.app a b)) y,rfl,rfl,.right _ _⟩
    | var => cases eq
    | lam => cases eq
    | app c d =>
      simp only [D26.get,T.app.injEq] at eq
      obtain ⟨f,hf,kf,uf⟩ := l c e eq.1
      obtain ⟨g,hg,kg,ug⟩ := r d e eq.2
      exact ⟨.app f g,by simp only [D26.get,hf,hg],by simp only [D26.get,kf,kg],.ap uf ug⟩
  | lam a ih =>
    cases q with
    | hole x y => exact ⟨.hole (get false (.lam a)) y,rfl,rfl,.right _ _⟩
    | var => cases eq
    | app => cases eq
    | lam b =>
      simp only [D26.get,T.lam.injEq] at eq
      obtain ⟨f,hf,kf,uf⟩ := ih b (some e) eq
      exact ⟨.lam f,congrArg T.lam hf,congrArg T.lam kf,.abs uf⟩

theorem step (p : P A) (e : A) (out : T A) (h : Par (get true p) out) :
    ∃ (q : P A) (i : T A), get true q = out ∧ Par (get false p) (get false q) ∧
      Union e (inert e p) (inert e p) i ∧ Par i (inert e q) := by
  induction p with
  | hole x y => exact ⟨.hole out y, .var e,rfl,.refl _,.atom _ _,.refl _⟩
  | var x =>
    cases h
    exact ⟨.var x,.var x,rfl,.refl _,.atom _ _,.refl _⟩
  | lam b ih =>
    cases h with
    | lam hb =>
      obtain ⟨q,i,hq,pr,u,pi⟩ := ih (some e) _ hb
      exact ⟨.lam q,.lam i,congrArg T.lam hq,.lam pr,.abs u,.lam pi⟩
  | app a b l r =>
    rw [D26.get] at h
    generalize ha : get true a = fn at h
    cases h with
    | app hf hb =>
      rw [← ha] at hf
      obtain ⟨f,i,hf,pr,u,pi⟩ := l e _ hf
      obtain ⟨g,j,hg,ps,v,pj⟩ := r e _ hb
      exact ⟨.app f g,.app i j,congr (congrArg T.app hf) hg,.app pr ps,.ap u v,.app pi pj⟩
    | @root _ _ u _ w hf hb =>
      cases a with
      | var => cases ha
      | app => cases ha
      | hole x y =>
        exact ⟨.hole (sub (plug w) u) (.app y (get false b)), .var e,rfl,.refl _,.shrink _ _ _,.refl _⟩
      | lam a =>
        simp only [D26.get,T.lam.injEq] at ha
        rw [← ha] at hf
        obtain ⟨f,i,hf',pr,u,pi⟩ := l e _ (.lam hf)
        obtain ⟨g,j,hg,ps,v,pj⟩ := r e _ hb
        simp only [inert] at u
        cases u with
        | abs u' =>
          obtain ⟨f',rfl⟩ : ∃ w, f = P.lam w := by
            cases f with
            | lam x => exact ⟨_,rfl⟩
            | hole => simp only [inert] at pi; cases pi
            | var => cases hf'
            | app => cases hf'
          simp only [D26.get,T.lam.injEq] at hf'
          rw [← hf',← hg]
          simp only [D26.get] at pr
          simp only [inert] at pi
          cases pr with
          | lam pr' =>
            cases pi with
            | lam pi' =>
              refine ⟨fill (put g) f', _,(both f' g e).1 true,?_,.ap (.abs u') v,?_⟩
              · rw [(both f' g e).1 false]
                exact .root pr' ps
              · rw [(both f' g e).2]
                exact .root pi' pj
#print axioms merge
#print axioms step
end Check26
namespace Check26
open D26 Replay26
variable {A : Type}
def Stable (A : Type) := ∀ a b : T A, Par a b → Active a → Active b

theorem travel (st : Stable A) {x y : T A} (red : Red x y) (p : P A) (e : A)
    (eq : get true p = x) (live : Active (inert e p)) :
    ∃ r : P A, get true r = y ∧ Red (get false p) (get false r) ∧ Active (inert e r) := by
  induction red generalizing p with
  | refl => exact ⟨p,eq,.refl,live⟩
  | step h _ ih =>
    rw [← eq] at h
    obtain ⟨q,i,hq,pr,u,pi⟩ := step p e _ h
    have act := st _ _ pi (unionActive u live live)
    obtain ⟨r,er,a,b⟩ := ih q hq act
    exact ⟨r,er,.step pr a,b⟩

theorem coincidence (st : Stable A) (p q : P A) (e : A)
    (a : Active (inert e p)) (b : Active (inert e q))
    (eq : Beta (get true p) (get true q)) :
    ∃ r : P A, Red (get false p) (get true r) ∧
        Red (get false q) (get false r) ∧ Active (inert e r) := by
  obtain ⟨_,l,t⟩ := churchRosser.mp eq
  obtain ⟨u,eu,ru,au⟩ := travel st l p e rfl a
  obtain ⟨v,ev,rv,av⟩ := travel st t q e rfl b
  obtain ⟨r,hr,kr,h⟩ := merge u v e (eu.trans ev.symm)
  exact ⟨r,hr.symm ▸ ru,kr.symm ▸ rv,unionActive h au av⟩
#print axioms coincidence
#check coincidence
end Check26

```
