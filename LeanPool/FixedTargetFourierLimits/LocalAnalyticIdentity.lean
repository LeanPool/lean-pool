/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FixedTargetFourierLimits.CommonPhysicalZeros
public import LeanPool.FixedTargetFourierLimits.GeneralLocalIdentity
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Tactic

/-! Local Analytic Identity for the selected C153 scope. -/

@[expose] public section

noncomputable section

open Filter Set Polynomial
open scoped Topology LaurentPolynomial

namespace C153.LocalAnalyticIdentity
open C153.CommonPhysicalZeros C153.NormalizedCompactness C153.LaurentSupport C153.FiniteSampleCH

/-- The same physical nonzero Laurent limit polynomial from one normalized
subsequence vanishes identically after substitution of the exact noisy-shift
local logarithm on the right half-plane. This does not assert annular
continuation or the winding contradiction. -/
theorem noisyShift_local_analytic_identity {q R : ℕ} (hq : 0 < q)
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
        EqOn (fun z : ℂ => C153.AnalyticComposition.finiteEvalComplex a z
          (C153.LocalTargetLog.noisyShiftBranch D z)) 0
          {z : ℂ | 0 < z.re} := by
  refine C153.GeneralLocalIdentity.local_identity_of_margin hq m
    (C153.LocalTargetLog.noisyShiftTarget D) (C153.LocalTargetLog.noisyShiftBranch D)
    e he he0 happrox ?_
    (Filter.Eventually.of_forall (C153.NoisyMargin.exp_branch_eq_noisy_shift_at_root D))
    {z : ℂ | 0 < z.re} (isOpen_lt continuous_const Complex.continuous_re)
    (convex_halfSpace_re_gt 0).isPreconnected (by simp) ?_ ?_
  · simpa only [rootZ, Nat.cast_add, Nat.cast_one]
      using C153.NoisyMargin.eventual_noisy_shift_margin D q
  · intro z hz hzero
    simp [hzero] at hz
  · intro z hz
    exact C153.LocalTargetLog.noisyShiftBranch_analyticOnNhd D z (Or.inl hz)

end C153.LocalAnalyticIdentity
