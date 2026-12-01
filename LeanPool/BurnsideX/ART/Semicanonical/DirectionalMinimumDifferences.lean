/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideART for Lean Pool.

module

public import LeanPool.BurnsideX.ART.Semicanonical.DirectionalProfileMinima

/-! # An attained full minimum fixes both directional minimum differences -/

@[expose] public section

namespace ART

/-- The two independent improvements are each nonnegative. Equality of the
attained full value makes their sum zero, so both directional differences
agree separately at the same reference corner. -/
theorem directional_minimum_differences_eq_of_attained_full_value
    (oldCost newCost : Bool → Bool → ℚ)
    (hOld : oldCost false false + oldCost true true = oldCost true false + oldCost false true)
    (hNew : newCost false false + newCost true true = newCost true false + newCost false true)
    (left right : Bool → Prop) (oldPoint newPoint reference : Bool × Bool)
    (hallowed : left newPoint.1 ∧ right newPoint.2)
    (hminimum : ∀ q : Bool × Bool, left q.1 ∧ right q.2 →
      newCost newPoint.1 newPoint.2 ≤ newCost q.1 q.2)
    (hreference : newCost reference.1 reference.2 = oldCost false false)
    (hvalue : newCost newPoint.1 newPoint.2 = oldCost oldPoint.1 oldPoint.2)
    (hleft : ∃ l, left l ∧
      newCost l reference.2 - newCost reference.1 reference.2 =
        oldCost oldPoint.1 false - oldCost false false)
    (hright : ∃ q, right q ∧
      newCost reference.1 q - newCost reference.1 reference.2 =
        oldCost false oldPoint.2 - oldCost false false) :
    (newCost newPoint.1 reference.2 - newCost reference.1 reference.2 =
      oldCost oldPoint.1 false - oldCost false false) ∧
    (newCost reference.1 newPoint.2 - newCost reference.1 reference.2 =
      oldCost false oldPoint.2 - oldCost false false) := by
  obtain ⟨l, hl, hlvalue⟩ := hleft
  obtain ⟨q, hq, hqvalue⟩ := hright
  have hmin := minimizing_rectangle_row_minimizes_each_side newCost hNew
    left right newPoint hallowed hminimum
  have hleftMin : newCost newPoint.1 reference.2 ≤ newCost l reference.2 := by
    have hle := hmin.1 l hl
    have hrectangle := rational_rectangle_about_reference newCost hNew
      newPoint.1 reference.2 l false
    linarith only [hle, hrectangle]
  have hrightMin : newCost reference.1 newPoint.2 ≤ newCost reference.1 q := by
    have hle := hmin.2 q hq
    have hrectangle := rational_rectangle_about_reference newCost hNew
      reference.1 newPoint.2 false q
    linarith only [hle, hrectangle]
  have hold := rational_rectangle_about_reference oldCost hOld
    oldPoint.1 oldPoint.2 false false
  have hnew := rational_rectangle_about_reference newCost hNew
    newPoint.1 newPoint.2 reference.1 reference.2
  constructor <;> linarith only [hlvalue, hqvalue, hleftMin, hrightMin,
    hold, hnew, hreference, hvalue]

end ART
