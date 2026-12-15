/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.C185WholeSquare.C185Screen.Physical
public import LeanPool.C185WholeSquare.C185Collar.Translates
public import LeanPool.C185WholeSquare.C185Square.Testing

/-!
# Square window and exterior

Read the window and its exterior from the whole square without losing information.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set C185Square C185Collar
namespace C185Screen
variable {N : ℕ} (a : Start N 41)
/-- The square edges outside the forty-one-edge antidiagonal segment. -/
abbrev Outside := { e : Edge N // e ∉ range (edge N 41 a) }
/-- Read the square field on the edges outside the segment. -/
def outer (s : ℝ) (x : Site N → ℝ) (e : Outside a) := squareField N s x e.val
private theorem ends (e : Outside a) :
    Protected (walk N 41 a) (e.val.1.castSucc,e.val.2.succ) ∧
    Protected (walk N 41 a) (e.val.1.succ,e.val.2.castSucc) := by
  constructor
  · intro j h; by_contra! hj
    have h₁ := congrArg (fun i : Site N => i.1.val) h
    have h₂ := congrArg (fun i : Site N => i.2.val) h
    change a.1.val+j.val=e.val.1.val at h₁
    change a.2.val+(41-j.val)=e.val.2.val+1 at h₂
    apply e.property; refine ⟨⟨j.val,by omega⟩,?_⟩
    apply Prod.ext <;> apply Fin.ext
    · exact h₁
    · change a.2.val+(41-(j.val+1)) = _; omega
  · intro j h; by_contra! hj
    have h₁ := congrArg (fun i : Site N => i.1.val) h
    have h₂ := congrArg (fun i : Site N => i.2.val) h
    change a.1.val+j.val=e.val.1.val+1 at h₁
    change a.2.val+(41-j.val)=e.val.2.val at h₂
    apply e.property; refine ⟨⟨j.val-1,by omega⟩,?_⟩
    apply Prod.ext <;> apply Fin.ext
    · change a.1.val+(j.val-1)=_; omega
    · change a.2.val+(41-(j.val-1+1))=_; omega
theorem outer_exterior (s : ℝ) : Exterior (walk N 41 a) (outer a s) := by
  intro x y h; funext e
  simp only [outer,squareField,h _ (ends a e).1,h _ (ends a e).2]
theorem measurable_outer_fiber (s : ℝ) (y) : MeasurableSet (fiber (outer a s) y) := by
  have hm : Measurable (outer a s) := by
    apply Measurable.of_eval; intro e
    unfold outer squareField C185Square.code
    exact Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) measurable_const
      (Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop))
        measurable_const measurable_const)
  exact hm (measurableSet_singleton y)
/-- Translate a buffer-letter index into a segment-edge index. -/
def idx (b : Bool) (j : Fin 20) : Fin 41 := ⟨offset b+j.val,by cases b <;> simp [offset] <;> omega⟩
/-- Read the full square as two buffers, the outside edges, and the center letter. -/
def readAll (w : Edge N → Fin 3) :=
  ((fun b j => w (edge N 41 a (idx b j)), fun e : Outside a => w e.val),w (edge N 41 a 20))
theorem readAll_inj : Function.Injective (readAll a) := by
  intro y z eq; funext e
  by_cases h : e ∈ range (edge N 41 a)
  · obtain ⟨j,rfl⟩ := h
    by_cases l : j.val<20
    · have h' : idx false ⟨j.val,l⟩ = j := Fin.ext (by simp [idx,offset])
      exact h' ▸ congrArg (fun t => t.1.1 false ⟨j.val,l⟩) eq
    · by_cases c : j.val=20
      · have h' : (20 : Fin 41)=j := Fin.ext (by simpa using c.symm)
        exact h' ▸ congrArg Prod.snd eq
      · let k : Fin 20 := ⟨j.val-21,by omega⟩
        have h' : idx true k=j := Fin.ext (by simp [k,idx,offset]; omega)
        exact h' ▸ congrArg (fun t => t.1.1 true k) eq
  · exact congrArg (fun t => t.1.2 ⟨e,h⟩) eq
theorem readAll_physical (s : ℝ) (x : Site N → ℝ) :
    readAll a (squareField N s x) =
      (keep (rawW (walk N 41 a) s) (outer a s) x, rawEdge (walk N 41 a) s x 20) := by
  have eq (j : Fin 41) : squareField N s x (edge N 41 a j) = rawEdge (walk N 41 a) s x j.val := by
    have H := congrFun (read_eq_cell N 41 a s x) j
    have e0 : ix j.val = j.castSucc := Fin.ext (Nat.min_eq_left (by omega))
    have e1 : ix (j.val+1) = j.succ := Fin.ext (Nat.min_eq_left (by omega))
    change squareField N s x (edge N 41 a j) =
      C185Square.code s (x (walk N 41 a j.castSucc)) (x (walk N 41 a j.succ)) at H
    simpa only [rawEdge,e0,e1] using H
  exact Prod.ext (Prod.ext (funext fun b => funext fun j => eq (idx b j)) rfl) (eq 20)
end C185Screen
