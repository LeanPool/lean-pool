/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FixedTargetFourierLimits.GeneralCommonZeros
public import LeanPool.FixedTargetFourierLimits.NoisyMargin
public import LeanPool.FixedTargetFourierLimits.AnalyticComposition
public import Mathlib.Tactic

/-! Common Physical Zeros for the selected C153 scope. -/

@[expose] public section

noncomputable section
open Finset Polynomial Filter
open scoped LaurentPolynomial Topology

namespace C153.CommonPhysicalZeros
open C153.NormalizedCompactness C153.LaurentSupport C153.FiniteSampleCH

/-- The noisy-shift logarithmic branch evaluated at the selected root of unity. -/
def rootEll (D : ℝ) (n : ℕ) : ℂ :=
  C153.LocalTargetLog.noisyShiftBranch D (rootZ n)

/-- One sequence of physical models produces one nonzero finite-support
Laurent polynomial, zero at the DRE1 noisy-shift branch for every sufficiently
large root order. The leading spectral coefficient may vanish in the limit. -/
theorem noisyShift_common_physical_zeros {q R : ℕ} (hq : 0 < q)
    (D : ℝ) (_hD : 0 < D) (m : ℕ → Model q R)
    (e : ℕ → ℝ) (he : ∀ j, 0 ≤ e j)
    (he0 : Tendsto e atTop (𝓝 0))
    (happrox : ∀ j, ∀ k ∈ Finset.range (q + 1), k ≠ 0 →
      ∀ z : ℂ, ‖z‖ = 1 →
        ‖(C153.LocalTargetLog.noisyShiftTarget D z)^k -
          (m j).endpoint z k‖ ≤ e j) :
    ∃ a : Coord q R → ℂ, ∃ F : (LaurentPolynomial ℂ)[X],
      ∃ φ : ℕ → ℕ,
        ‖a‖ = 1 ∧ F = polyOfCoords a ∧ F ≠ 0 ∧ StrictMono φ ∧
        Tendsto (fun j => (‖coeffVector (m (φ j))‖⁻¹ : ℝ) •
          coeffVector (m (φ j))) atTop (𝓝 a) ∧
        ∀ᶠ n : ℕ in atTop,
          Polynomial.eval₂ (LaurentPolynomial.eval₂ (RingHom.id ℂ) (rootUnit n))
            (rootEll D n) F = 0 := by
  refine C153.GeneralCommonZeros.common_physical_zeros_of_margin hq m
    (C153.LocalTargetLog.noisyShiftTarget D) (C153.LocalTargetLog.noisyShiftBranch D)
    e he he0 happrox ?_
    (Filter.Eventually.of_forall (C153.NoisyMargin.exp_branch_eq_noisy_shift_at_root D))
  simpa only [rootZ, Nat.cast_add, Nat.cast_one]
    using C153.NoisyMargin.eventual_noisy_shift_margin D q

end C153.CommonPhysicalZeros
