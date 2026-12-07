/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FixedTargetFourierLimits.NearbyEigenvalue
public import LeanPool.FixedTargetFourierLimits.Uniformization

/-! Physical Nearby Join for the selected C153 scope. -/

@[expose] public section

noncomputable section

open Matrix Finset
open C153.FiniteSampleCH

namespace C153.PhysicalNearbyJoin

/-- For the literal finite marked model, physical unit-circle contraction supplies
the coefficient bound needed for the first-q endpoint sample estimate. The
one-time preparation remains the model's arbitrary normalized preparation. -/
theorem physical_nearby_eigenvalue {q R : ℕ} (hq : 0 < q)
    (m : Model q R) (z T : ℂ) (hz : ‖z‖ = 1) (e : ℝ) (he : 0 ≤ e)
    (happrox : ∀ n ∈ Finset.range (q + 1), n ≠ 0 →
      ‖T ^ n - m.endpoint z n‖ ≤ e) :
    ∃ μ : ℂ, (NormedSpace.exp (m.tilted z)).charpoly.IsRoot μ ∧
      ‖μ - T‖ ^ q ≤ ((2 : ℝ) ^ q - 1) * e := by
  apply C153.NearbyEigenvalue.physical_nearby_eigenvalue_of_coeff_bound
    hq m z T e he ?_ happrox
  intro n hn
  exact C153.Uniformization.physical_binomial_coeff_bound m z hz n


end C153.PhysicalNearbyJoin
