/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.HalflineCapacityBounds.C112BandTransformInjectivity
public import LeanPool.HalflineCapacityBounds.C112BandTrials

/-! Positive and negative trial subspaces for bounded band compression. -/

@[expose] public section

open ComplexInnerProductSpace

namespace C112

/-- Arbitrarily large strictly positive trial spaces of the literal bounded-band backflow. -/
theorem bandBackflow_positive_trials {a b : ℝ} (hab : a < b) (n : ℕ) :
    ∃ f : EuclideanSpace ℂ (Fin n) →L[ℂ] BandL2 a b,
      ∀ x, x ≠ 0 → 0 < (⟪bandBackflow a b (f x), f x⟫).re := by
  obtain ⟨g, hg⟩ := BandTrials.exists_time_embedding n
  let r : ℝ := -(2 * Real.pi)⁻¹
  have hr : r ≠ 0 := neg_ne_zero.mpr (ne_of_gt (by positivity))
  obtain ⟨f, hf⟩ := BandTrials.exists_exchange_trial bandExchange (fun _ => rfl)
    (bandTransform a b) (bandTransform_denseRange hab) g hg hr
  exact ⟨f, fun x hx => by
    simpa [bandBackflow, r, Complex.ofReal_inv] using hf x hx⟩

/-- Arbitrarily large strictly negative trial spaces of the literal bounded-band backflow. -/
theorem bandBackflow_negative_trials {a b : ℝ} (hab : a < b) (n : ℕ) :
    ∃ f : EuclideanSpace ℂ (Fin n) →L[ℂ] BandL2 a b,
      ∀ x, x ≠ 0 → 0 < (⟪(-bandBackflow a b) (f x), f x⟫).re := by
  obtain ⟨g, hg⟩ := BandTrials.exists_time_embedding n
  let r : ℝ := (2 * Real.pi)⁻¹
  have hr : r ≠ 0 := ne_of_gt (by positivity)
  obtain ⟨f, hf⟩ := BandTrials.exists_exchange_trial bandExchange (fun _ => rfl)
    (bandTransform a b) (bandTransform_denseRange hab) g hg hr
  exact ⟨f, fun x hx => by
    simpa [bandBackflow, r, Complex.ofReal_inv] using hf x hx⟩


end C112
