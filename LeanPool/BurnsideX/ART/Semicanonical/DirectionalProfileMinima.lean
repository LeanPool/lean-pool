/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideART for Lean Pool.

module

public import Mathlib.Tactic.Linarith

/-! # Combining the two certified directional profile minima -/

@[expose] public section

namespace ART

/-- The rectangle identity holds about any of its four reference corners. -/
theorem rational_rectangle_about_reference (cost : Bool → Bool → ℚ)
    (hrectangle : cost false false + cost true true = cost true false + cost false true)
    (l r l₀ r₀ : Bool) : cost l r + cost l₀ r₀ = cost l r₀ + cost l₀ r := by
  cases l <;> cases r <;> cases l₀ <;> cases r₀ <;> linarith only [hrectangle]

/-- A minimum over independently allowed left and right choices minimizes
each directional term separately. The reference corner need not be allowed. -/
theorem minimizing_rectangle_row_minimizes_each_side (cost : Bool → Bool → ℚ)
    (hrectangle : cost false false + cost true true = cost true false + cost false true)
    (left right : Bool → Prop) (p : Bool × Bool) (hp : left p.1 ∧ right p.2)
    (hmin : ∀ q : Bool × Bool, left q.1 ∧ right q.2 → cost p.1 p.2 ≤ cost q.1 q.2) :
    (∀ l, left l → cost p.1 false ≤ cost l false) ∧
      ∀ r, right r → cost false p.2 ≤ cost false r := by
  have hpRect := rational_rectangle_about_reference cost hrectangle p.1 p.2 false false
  constructor
  · intro l hl
    have hle := hmin (l, p.2) ⟨hl, hp.2⟩
    have hlRect := rational_rectangle_about_reference cost hrectangle l p.2 false false
    dsimp only at hle
    linarith only [hle, hpRect, hlRect]
  · intro r hr
    have hle := hmin (p.1, r) ⟨hp.1, hr⟩
    have hrRect := rational_rectangle_about_reference cost hrectangle p.1 r false false
    dsimp only at hle
    linarith only [hle, hpRect, hrRect]

/-- The two transported directional differences and one actual reference
value give an admissible full row of exactly the original value. This does
not infer feasibility from equal costs: both new choices are supplied. -/
theorem rectangle_row_value_eq_of_directional_differences
    (oldCost newCost : Bool → Bool → ℚ)
    (hOld : oldCost false false + oldCost true true = oldCost true false + oldCost false true)
    (hNew : newCost false false + newCost true true = newCost true false + newCost false true)
    (left right : Bool → Prop) (p reference : Bool × Bool)
    (hreference : newCost reference.1 reference.2 = oldCost false false)
    (hleft : ∃ l, left l ∧ newCost l reference.2 - newCost reference.1 reference.2 =
      oldCost p.1 false - oldCost false false)
    (hright : ∃ r, right r ∧ newCost reference.1 r - newCost reference.1 reference.2 =
      oldCost false p.2 - oldCost false false) :
    ∃ q : Bool × Bool, (left q.1 ∧ right q.2) ∧ newCost q.1 q.2 = oldCost p.1 p.2 := by
  obtain ⟨l, hl, hlvalue⟩ := hleft
  obtain ⟨r, hr, hrvalue⟩ := hright
  refine ⟨(l, r), ⟨hl, hr⟩, ?_⟩
  have hOldRect := rational_rectangle_about_reference oldCost hOld p.1 p.2 false false
  have hNewRect := rational_rectangle_about_reference newCost hNew l r reference.1 reference.2
  dsimp only
  linarith only [hreference, hlvalue, hrvalue, hOldRect, hNewRect]

end ART
