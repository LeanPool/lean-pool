/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FixedTargetFourierLimits.GeneralAlgebraicity
public import LeanPool.FixedTargetFourierLimits.AnnularWinding

/-! General Physical Floor for the selected C153 scope. -/

@[expose] public section

noncomputable section
open Filter Set Polynomial MeasureTheory
open scoped Topology LaurentPolynomial

namespace C153.GeneralPhysicalFloor
open C153.NormalizedCompactness C153.LaurentSupport C153.FiniteSampleCH
open C153.AnnularLogLift C153.AnnularWinding

/-- The arbitrary fixed probability target of nonzero annular winding cannot
be the limit of first-`q` physical endpoint samples, even with unbounded
rates and arbitrary preparations. This version assumes a zero-free annulus;
the source's circle-only nonvanishing requires a separate thinning bridge. -/
theorem probability_target_approx_sequence_impossible {q R : ℕ} (hq : 0 < q)
    (p : PMF ℤ) (T : ℂ → ℂ) {ρ : ℝ} (hρ : 0 < ρ)
    (hT : AnalyticOnNhd ℂ T (annulus ρ))
    (hT0 : ∀ z ∈ annulus ρ, T z ≠ 0)
    (hchar : ∀ z : ℂ, ‖z‖ = 1 →
      T z = ∫ x : ℤ, z ^ x ∂p.toMeasure)
    (hw : winding hρ T hT.continuousOn hT0
      (C153.GeneralTargetMargin.normalized_of_probability_characteristic p hchar) ≠ 0)
    (m : ℕ → Model q R)
    (e : ℕ → ℝ) (he : ∀ j, 0 ≤ e j)
    (he0 : Tendsto e atTop (𝓝 0))
    (happrox : ∀ j, ∀ k ∈ Finset.range (q + 1), k ≠ 0 →
      ∀ z : ℂ, ‖z‖ = 1 →
        ‖(T z)^k - (m j).endpoint z k‖ ≤ e j) : False := by
  have hT1 : T 1 = 1 :=
    C153.GeneralTargetMargin.normalized_of_probability_characteristic p hchar
  have hTa : AnalyticAt ℂ T 1 := hT 1 (one_mem_annulus hρ)
  obtain ⟨a, F, ε, hε, ha, hF, hFne, hlocal⟩ :=
    C153.GeneralAlgebraicity.probability_target_local_algebraicity
      hq p T hTa hchar m e he he0 happrox
  have hane : polyOfCoords a ≠ 0 := by simpa only [hF] using hFne
  have hnear :
      (fun z : ℂ => C153.AnalyticComposition.finiteEvalComplex a z
        (Complex.log (T z))) =ᶠ[𝓝 1] 0 := by
    filter_upwards [Metric.ball_mem_nhds (1 : ℂ) hε] with z hz
    exact hlocal hz
  exact impossible_local_polynomial_of_nonzero_winding a hane hρ T hT hT0
    hT1 (by simpa only [hT1] using hw) hnear

/-- A fixed arbitrary analytic probability target with nonzero winding has
a positive first-`q` physical Fourier error floor. The positive number is
qualitative and target-dependent; no rate cap or TV consequence is claimed. -/
theorem positive_fourier_floor_of_annular_nonzero_winding {q R : ℕ} (hq : 0 < q)
    (p : PMF ℤ) (T : ℂ → ℂ) {ρ : ℝ} (hρ : 0 < ρ)
    (hT : AnalyticOnNhd ℂ T (annulus ρ))
    (hT0 : ∀ z ∈ annulus ρ, T z ≠ 0)
    (hchar : ∀ z : ℂ, ‖z‖ = 1 →
      T z = ∫ x : ℤ, z ^ x ∂p.toMeasure)
    (hw : winding hρ T hT.continuousOn hT0
      (C153.GeneralTargetMargin.normalized_of_probability_characteristic p hchar) ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ m : Model q R,
      ∃ k ∈ Finset.range (q + 1), k ≠ 0 ∧
        ∃ z : ℂ, ‖z‖ = 1 ∧ δ < ‖(T z)^k - m.endpoint z k‖ := by
  classical
  by_contra h
  push Not at h
  let e : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 1)
  have he : ∀ j, 0 ≤ e j := by intro j; dsimp [e]; positivity
  have he0 : Tendsto e atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  let m : ℕ → Model q R := fun j =>
    Classical.choose (h (e j) (by dsimp [e]; positivity))
  have happrox : ∀ j, ∀ k ∈ Finset.range (q + 1), k ≠ 0 →
      ∀ z : ℂ, ‖z‖ = 1 →
        ‖(T z)^k - (m j).endpoint z k‖ ≤ e j := by
    intro j k hk hk0 z hz
    exact Classical.choose_spec (h (e j) (by dsimp [e]; positivity)) k hk hk0 z hz
  exact probability_target_approx_sequence_impossible hq p T hρ hT hT0 hchar
    hw m e he he0 happrox


end C153.GeneralPhysicalFloor
