/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/

module

public import LeanPool.FixedTargetFourierLimits.GeneralFullFloor
public import LeanPool.FixedTargetFourierLimits.PhysicalTimeK
public import LeanPool.FixedTargetFourierLimits.FourierTV
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The fixed-target winding obstruction for the actual integer-time probability laws. -/

@[expose] public section

noncomputable section

open MeasureTheory
open C153.FiniteSampleCH C153.PMFFourierRecursion C153.FourierTV
open C153.AnnularLogLift

namespace C153.GeneralTV

/-- The law of the sum of two independent integer variables. -/
def sumLaw (p r : PMF ℤ) : PMF ℤ :=
  p.bind (fun a => r.map (fun b => a + b))

/-- The law of the sum of `k` independent increments with common law `p`. -/
def convolutionPower (p : PMF ℤ) (k : ℕ) : PMF ℤ :=
  Nat.rec (PMF.pure 0) (fun _ previous => sumLaw p previous) k

private theorem pmfFourier_sumLaw (p r : PMF ℤ) (z : ℂ) (hz : ‖z‖ = 1) :
    pmfFourier (sumLaw p r) z = pmfFourier p z * pmfFourier r z := by
  let addLaw (a : ℤ) := r.map (fun b => a + b)
  have hz0 : z ≠ 0 := by
    intro h
    simp [h] at hz
  have hinner (a : ℤ) :
      (∫ x : ℤ, z ^ x ∂(addLaw a).toMeasure) = z ^ a * pmfFourier r z := by
    change (∫ x : ℤ, z ^ x ∂(r.map (fun b => a + b)).toMeasure) = _
    rw [← PMF.toMeasure_map (f := fun b => a + b) r (measurable_of_countable _)]
    rw [integral_map (measurable_of_countable (fun b : ℤ => a + b)).aemeasurable
      (measurable_of_countable (fun x : ℤ => z ^ x)).aestronglyMeasurable]
    simp only [zpow_add₀ hz0, integral_const_mul, pmfFourier]
  change (∫ x : ℤ, z ^ x ∂(p.bind addLaw).toMeasure) = _
  rw [pmf_bind_integral p addLaw _ (integrable_zpow (p.bind addLaw) z hz)]
  simp only [hinner, ← mul_assoc]
  rw [tsum_mul_right]
  congr 1
  rw [pmfFourier, PMF.integral_eq_tsum p _ (integrable_zpow p z hz)]
  simp

/-- Fourier transforms of independent-increment sums are convolution powers. -/
theorem pmfFourier_convolutionPower (p : PMF ℤ) (k : ℕ) (z : ℂ) (hz : ‖z‖ = 1) :
    pmfFourier (convolutionPower p k) z = pmfFourier p z ^ k := by
  induction k with
  | zero => simp [convolutionPower, pmfFourier, PMF.toMeasure_pure]
  | succ k ih =>
      change pmfFourier (sumLaw p (convolutionPower p k)) z = _
      rw [pmfFourier_sumLaw p _ z hz, ih, pow_succ']

/-- A fixed analytic probability target with a circle point gap and nonzero winding
has a strictly positive first-`q` total-variation floor against the physical integer-time
endpoint laws of all `q`-state models of a fixed finite range. -/
theorem positive_tv_floor_of_circle_winding {q R : ℕ} (hq : 0 < q)
    (p : PMF ℤ) (T : ℂ → ℂ) {σ : ℝ} (hσ : 0 < σ)
    (hT : AnalyticOnNhd ℂ T (annulus σ))
    (hTcircle : ∀ z : ℂ, ‖z‖ = 1 → T z ≠ 0)
    (hchar : ∀ z : ℂ, ‖z‖ = 1 → T z = ∫ x : ℤ, z ^ x ∂p.toMeasure)
    (hw : C153.CircleWinding.circleWinding T
      (hT.continuousOn.mono (C153.CircleWinding.circle_subset_annulus hσ))
      hTcircle
      (C153.GeneralTargetMargin.normalized_of_probability_characteristic p hchar) ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ m : Model q R,
      ∃ k ∈ Finset.range (q + 1), k ≠ 0 ∧
        ε < tvDistance (convolutionPower p k) (C153.PhysicalTimeK.physicalTimeLaw m k) := by
  obtain ⟨δ, hδ, hfloor⟩ :=
    C153.GeneralFullFloor.positive_fourier_floor_of_circle_winding
      (R := R) hq p T hσ hT hTcircle hchar hw
  refine ⟨δ / 2, by positivity, ?_⟩
  intro m
  obtain ⟨k, hk, hkn, z, hz, hgap⟩ := hfloor m
  refine ⟨k, hk, hkn, ?_⟩
  have htv := fourier_diff_le_two_tv
    (convolutionPower p k) (C153.PhysicalTimeK.physicalTimeLaw m k) z hz
  have hph : pmfFourier p z = T z := (hchar z hz).symm
  rw [pmfFourier_convolutionPower p k z hz, hph,
    C153.PhysicalTimeK.physicalTimeLaw_fourier m k z hz] at htv
  linarith

end C153.GeneralTV
