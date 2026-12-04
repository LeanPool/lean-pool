/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.HalflineCapacityBounds.C112PhysicalBandLift
public import LeanPool.HalflineCapacityBounds.C112BandModes
public import LeanPool.HalflineCapacityBounds.C112VenueModel

/-! Proposition 1 on the literal bounded bands of ordinary physical backflow. -/

@[expose] public section


noncomputable section

namespace C112

open InnerProductSpace


theorem ordinaryBandCompression_eq {a b : ℝ} (ha : 0 ≤ a) :
    ordinaryBandCompression a b = bandBackflow a b :=
  ordinary_band_compression_eq_bandBackflow ha

theorem ordinaryBandCompression_injective {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    Function.Injective (ordinaryBandCompression a b) := by
  rw [ordinaryBandCompression_eq ha]
  exact bandBackflow_injective ha hab

theorem ordinaryBandCompression_nuclear {ι : Type*} {a b : ℝ} (ha : 0 ≤ a)
    (e : HilbertBasis ι ℂ BandTimeL2) :
    ∃ u v : ι → BandL2 a b, Summable (fun i => ‖u i‖ * ‖v i‖) ∧
      HasSum (fun i => (-(2 * (Real.pi : ℂ))⁻¹) •
        (rankOne ℂ (u i) (v i) + rankOne ℂ (v i) (u i)))
        (ordinaryBandCompression a b) := by
  rw [ordinaryBandCompression_eq ha]
  exact bandBackflow_nuclear a b e

theorem ordinaryBandCompression_modes {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (n : ℕ) :
    (∃ v : Fin n → BandL2 a b, ∃ c : Fin n → ℝ, Orthonormal ℂ v ∧
      ∀ i, 0 < c i ∧ ordinaryBandCompression a b (v i) = (c i : ℂ) • v i) ∧
    (∃ v : Fin n → BandL2 a b, ∃ c : Fin n → ℝ, Orthonormal ℂ v ∧
      ∀ i, c i < 0 ∧ ordinaryBandCompression a b (v i) = (c i : ℂ) • v i) := by
  rw [ordinaryBandCompression_eq ha]
  exact bandBackflow_modes hab n

end C112

end
