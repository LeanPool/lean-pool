/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FixedTargetFourierLimits.GeneralPhysicalFloor
public import LeanPool.FixedTargetFourierLimits.AnnularZeroFree
public import LeanPool.FixedTargetFourierLimits.CircleWinding

/-! General Full Floor for the selected C153 scope. -/

@[expose] public section

noncomputable section
open Filter Set Polynomial MeasureTheory
open scoped Topology LaurentPolynomial

namespace C153.GeneralFullFloor
open C153.FiniteSampleCH C153.AnnularLogLift

/-- DRE1 Corollary A1 at the original physical endpoint/Fourier scope. The
target is the analytic generating function of an arbitrary integer probability
law; only unit-circle nonvanishing and its actual topological winding are
assumed. The zero-free annulus is derived by compactness. Rates and preparation
are arbitrary, and the positive error floor need not be explicit. -/
theorem positive_fourier_floor_of_circle_winding {q R : ℕ} (hq : 0 < q)
    (p : PMF ℤ) (T : ℂ → ℂ) {σ : ℝ} (hσ : 0 < σ)
    (hT : AnalyticOnNhd ℂ T (annulus σ))
    (hTcircle : ∀ z : ℂ, ‖z‖ = 1 → T z ≠ 0)
    (hchar : ∀ z : ℂ, ‖z‖ = 1 →
      T z = ∫ x : ℤ, z ^ x ∂p.toMeasure)
    (hw : C153.CircleWinding.circleWinding T
      (hT.continuousOn.mono (C153.CircleWinding.circle_subset_annulus hσ))
      hTcircle
      (C153.GeneralTargetMargin.normalized_of_probability_characteristic p hchar)
      ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ m : Model q R,
      ∃ k ∈ Finset.range (q + 1), k ≠ 0 ∧
        ∃ z : ℂ, ‖z‖ = 1 ∧ δ < ‖(T z)^k - m.endpoint z k‖ := by
  have hT1 : T 1 = 1 :=
    C153.GeneralTargetMargin.normalized_of_probability_characteristic p hchar
  obtain ⟨ρ, hρ, hρσ, hsub, hTρ, hT0ρ⟩ :=
    C153.AnnularZeroFree.exists_zeroFree_subannulus hσ T hT hTcircle
  have hCc : ContinuousOn T {z : ℂ | ‖z‖ = 1} :=
    hT.continuousOn.mono (C153.CircleWinding.circle_subset_annulus hσ)
  have hwρ : C153.AnnularWinding.winding hρ T hTρ.continuousOn hT0ρ hT1 ≠ 0 := by
    rw [← C153.CircleWinding.circleWinding_eq_annular_winding
      T hCc hTcircle hT1 hρ hTρ.continuousOn hT0ρ]
    simpa only [hCc, hT1] using hw
  exact C153.GeneralPhysicalFloor.positive_fourier_floor_of_annular_nonzero_winding
    hq p T hρ hTρ hT0ρ hchar (by simpa only [hT1] using hwρ)


end C153.GeneralFullFloor
