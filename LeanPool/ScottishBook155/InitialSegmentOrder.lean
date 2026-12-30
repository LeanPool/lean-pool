/-
Copyright (c) 2026 Yoshito Ishiki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoshito Ishiki
-/
module

public import LeanPool.ScottishBook155.RecursionCardinal


/-!
# Closed initial segments as an open segment with a new top
-/

@[expose] public section

namespace ScottishBook155

universe u

variable {J : Type u} [LinearOrder J]

/-- Map the endpoint of a closed initial segment to the added top element. -/
noncomputable def initialSegmentToWithTop (j : J) :
    Set.Iic j → WithTop (Set.Iio j) := fun x ↦
  if hx : x.val < j then ((⟨x.val, hx⟩ : Set.Iio j) : WithTop (Set.Iio j)) else ⊤

/-- Insert the added top element as the endpoint of the closed initial segment. -/
def initialSegmentFromWithTop (j : J) :
    WithTop (Set.Iio j) → Set.Iic j := fun x ↦
  x.recTopCoe ⟨j, le_rfl⟩ (fun i ↦ ⟨i.val, i.property.le⟩)

private theorem initialSegment_leftInverse (j : J) :
    Function.LeftInverse (initialSegmentFromWithTop j)
      (initialSegmentToWithTop j) := by
  intro x
  by_cases hx : x.val < j
  · apply Subtype.ext
    simp [initialSegmentToWithTop, initialSegmentFromWithTop, hx]
  · apply Subtype.ext
    have hxj : x.val = j := le_antisymm x.property (le_of_not_gt hx)
    simp [initialSegmentToWithTop, initialSegmentFromWithTop, hxj]

private theorem initialSegment_rightInverse (j : J) :
    Function.RightInverse (initialSegmentFromWithTop j)
      (initialSegmentToWithTop j) := by
  intro x
  induction x using WithTop.recTopCoe with
  | top => simp [initialSegmentToWithTop, initialSegmentFromWithTop]
  | coe x =>
      change initialSegmentToWithTop j ⟨x.val, x.property.le⟩ = (x : WithTop (Set.Iio j))
      have hx : (⟨x.val, x.property.le⟩ : Set.Iic j).val < j := x.property
      rw [initialSegmentToWithTop, dite_eq_left hx]

private theorem initialSegmentToWithTop_monotone (j : J) :
    Monotone (initialSegmentToWithTop j) := by
  intro x y hxy
  by_cases hy : y.val < j
  · have hx : x.val < j := lt_of_le_of_lt hxy hy
    simp only [initialSegmentToWithTop, hx, hy, ↓reduceDIte, WithTop.coe_le_coe]
    exact hxy
  · simp [initialSegmentToWithTop, hy]

private theorem initialSegmentFromWithTop_monotone (j : J) :
    Monotone (initialSegmentFromWithTop j) := by
  intro x y hxy
  induction y using WithTop.recTopCoe with
  | top =>
      change (initialSegmentFromWithTop j x).val ≤ j
      exact (initialSegmentFromWithTop j x).property
  | coe y =>
      induction x using WithTop.recTopCoe with
      | top => exact False.elim (by simp at hxy)
      | coe x =>
          change x.val ≤ y.val
          have h : x ≤ y := WithTop.coe_le_coe.mp hxy
          exact h

/-- A closed initial segment is the corresponding open segment with one new
top point. -/
noncomputable def initialSegmentWithTop (j : J) :
    Set.Iic j ≃o WithTop (Set.Iio j) where
  toEquiv := {
    toFun := initialSegmentToWithTop j
    invFun := initialSegmentFromWithTop j
    left_inv := by exact initialSegment_leftInverse j
    right_inv := by exact initialSegment_rightInverse j }
  map_rel_iff' := by
    intro x y
    change initialSegmentToWithTop j x ≤ initialSegmentToWithTop j y ↔ x ≤ y
    constructor
    · intro h
      have h' := initialSegmentFromWithTop_monotone j h
      rw [initialSegment_leftInverse j x, initialSegment_leftInverse j y] at h'
      exact h'
    · intro h
      exact initialSegmentToWithTop_monotone j h

variable [SuccOrder J]

/-- The open segment below a successor is the closed segment below its
predecessor. -/
noncomputable def openSuccOrderIso (j : J) (hj : ¬ IsMax j) :
    Set.Iio (Order.succ j) ≃o Set.Iic j where
  toEquiv := {
    toFun := fun x ↦ ⟨x.val, (Order.lt_succ_iff_of_not_isMax hj).mp x.property⟩
    invFun := fun x ↦ ⟨x.val, (Order.lt_succ_iff_of_not_isMax hj).mpr x.property⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl }
  map_rel_iff' := by intro _ _; rfl

/-- Decompose the closed segment at a successor into the previous closed
segment and a new top. -/
noncomputable def successorSegmentWithTop (j : J) (hj : ¬ IsMax j) :
    Set.Iic (Order.succ j) ≃o WithTop (Set.Iic j) :=
  (initialSegmentWithTop (Order.succ j)).trans
    (OrderIso.withTopCongr (openSuccOrderIso j hj))

omit [SuccOrder J] in
@[simp]
theorem initialSegmentWithTop_apply_lt (j : J) (i : J) (hij : i < j) :
    initialSegmentWithTop j ⟨i, hij.le⟩ =
      (⟨i, hij⟩ : Set.Iio j) := by
  simp [initialSegmentWithTop, initialSegmentToWithTop, hij]

@[simp]
theorem successorSegmentWithTop_apply_old (j : J) (hj : ¬ IsMax j)
    (i : Set.Iic j) :
    successorSegmentWithTop j hj
        ⟨i.val, i.property.trans (Order.le_succ j)⟩ =
      (i : WithTop (Set.Iic j)) := by
  change WithTop.map (openSuccOrderIso j hj)
      (initialSegmentWithTop (Order.succ j)
        ⟨i.val, i.property.trans (Order.le_succ j)⟩) = i
  have hi : i.val < Order.succ j :=
    (Order.lt_succ_iff_of_not_isMax hj).mpr i.property
  rw [initialSegmentWithTop_apply_lt (Order.succ j) i.val hi]
  rfl

end ScottishBook155
