/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.FrontWeights

/-! # Two tests for the polynomial through degree 110

With top zero we check each coefficient against the first exponential
alone. For the other bands we bound the polynomial on a grid.
-/

public section

namespace LiebAll.Cycles.Mesh

open Bands

/-- The sentinel band for which the polynomial comparison is replaced by the linear bound. -/
@[expose] def linear : Band := ⟨0, [], 0, []⟩

/-- Checks the front coefficient cost against its linear or polynomial allowance. -/
@[expose] def costCheck (z : Cell) (u : Targets) (d : Band) (j : ℕ) : Bool :=
  if d.top = 0 then
    decide (20 * budget z u (j+1) * 5000000^(j+1) ≤
      19 * factorScale * 279849^(j+1))
  else decide (20 * budget z u (j+1) ≤ 19 * d.coeffs[j]?.getD 0)

/-- Checks that the nonlinear band's coefficients cover the entire order cell. -/
@[expose] def polyCheck (z : Cell) (d : Band) : Bool :=
  if d.top = 0 then true
  else decide (z.hi ≠ 0 ∧ z.hi ≤ d.top ∧ d.coeffs.length = 110) &&
    verify factorScale d.coeffs d.top d.start d.blocks

/-- Conjunction of a Boolean test on a contiguous interval of indices. -/
@[expose] def window (f : ℕ → Bool) (lo count : ℕ) : Bool :=
  (List.range count).all fun i => f (lo+i)

theorem window_sound {f : ℕ → Bool} {lo count j : ℕ}
    (ht : window f lo count = true) (hl : lo ≤ j) (hu : j < lo + count) :
    f j = true := by
  have h := List.all_eq_true.mp ht (j-lo) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le hl] using h

theorem window_append {f : ℕ → Bool} {lo m n : ℕ}
    (left : window f lo m = true) (right : window f (lo + m) n = true) :
    window f lo (m + n) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  have hi' := List.mem_range.mp hi
  by_cases hm : i < m
  · exact window_sound left (by omega) (by omega)
  · exact window_sound right (by omega) (by omega)

/-- The verified support, coefficient and polynomial bounds for one infinite-order front. -/
structure Checked (t : Tier) (z : Cell) (u : Targets) (d : Band) : Prop where
  mass : ∀ l ≤ 220, massTest t z u l = true
  cost : ∀ j < 110, costCheck z u d j = true
  poly : polyCheck z d = true

end LiebAll.Cycles.Mesh
