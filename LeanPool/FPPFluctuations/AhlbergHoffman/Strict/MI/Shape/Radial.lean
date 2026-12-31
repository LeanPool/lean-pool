/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.MI.Shape.Means
import LeanPool.FPPFluctuations.CurvatureVariance.Infra.FPP.TimeConstant

/-!
# Radial convergence, mean convergence, and the lower mean bound

The given shape norm is identified with the subadditive mean limit; the nonnegative Scheffé
argument then gives `L¹`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.MI

variable {P : Measure Config} {F : Measure ℝ≥0} {μ : PlaneNorm}

/-- The cofinite shape limit gives the radial limit, deterministically. -/
theorem tendsto_radial {ω : Config}
    (h : Tendsto (fun z : ℤ × ℤ => |(passageTime ω 0 z : ℝ) - μ.val (toPlane z)| /
      ‖toPlane z‖) cofinite (𝓝 0)) {z : ℤ × ℤ} (hz : z ≠ 0) :
    Tendsto (fun n : ℕ => (passageTime ω 0 (n • z) : ℝ) / n) atTop
      (𝓝 (μ.val (toPlane z))) := by
  have hinj : Function.Injective fun n : ℕ => n • z := fun a b hab => by
    have h1 := congrArg Prod.fst hab
    have h2 := congrArg Prod.snd hab
    simp only [nsmul_eq_mul] at h1 h2
    have h1' : a = b ∨ z.1 = 0 := by simpa using h1
    have h2' : a = b ∨ z.2 = 0 := by simpa using h2
    rcases h1' with h | h
    · exact h
    rcases h2' with h' | h'
    · exact h'
    exact absurd (Prod.ext h h') hz
  have h' := h.comp hinj.tendsto_cofinite
  rw [Nat.cofinite_eq_atTop] at h'
  have hzn : 0 < ‖toPlane z‖ := norm_pos_iff.mpr (AhlbergHoffman.Shape.toPlane_ne_zero hz)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h3 := h'.mul_const ‖toPlane z‖
  rw [zero_mul] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [Function.comp_apply, AhlbergHoffman.Shape.toPlane_nsmul,
    map_smul_eq_mul, norm_smul, Real.norm_natCast]
  rw [Real.norm_eq_abs, show (passageTime ω 0 (n • z) : ℝ) / n - μ.val (toPlane z) =
    ((passageTime ω 0 (n • z) : ℝ) - n * μ.val (toPlane z)) / n by field_simp,
    abs_div, abs_of_pos hn0]
  field_simp

/-- For every fixed direction the radial limit holds almost surely. -/
theorem ae_tendsto_radial (hμ : IsShapeNorm P μ) (z : ℤ × ℤ) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (passageTime ω 0 (n • z) : ℝ) / n)
      atTop (𝓝 (μ.val (toPlane z))) := by
  by_cases hz : z = 0
  · subst z
    exact ae_of_all _ fun _ => by
      simpa only [smul_zero, AhlbergHoffman.Shape.passageTime_self, NNReal.coe_zero,
        zero_div, AhlbergHoffman.Shape.toPlane_zero, map_zero] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  · filter_upwards [hμ] with ω hω using tendsto_radial hω hz

/-- The subadditive mean limit is the supplied shape norm. -/
theorem latticeTimeConstant_eq_shapeNorm [IsProbabilityMeasure P] [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (hF : Integrable (fun t : ℝ≥0 => (t : ℝ)) F)
    (hμ : IsShapeNorm P μ) (z : ℤ × ℤ) :
    CurvatureVariance.Infra.FPP.latticeTimeConstant (P.map Bridge.configEquiv)
      (Bridge.toVertex z) = μ.val (toPlane z) := by
  rw [AhlbergHoffman.Shape.latticeTimeConstant_toVertex]
  by_cases hz : z = 0
  · subst z
    simp only [smul_zero, AhlbergHoffman.Shape.passageTime_self, NNReal.coe_zero,
      integral_zero, zero_div, ciInf_const, AhlbergHoffman.Shape.toPlane_zero, map_zero]
  · obtain ⟨ω, hω, hω'⟩ := ((AhlbergHoffman.Shape.ae_tendsto_passageTime_div hPF hz
      (integrable_passageTime hPF hF 0 z)).and (ae_tendsto_radial hμ z)).exists
    exact tendsto_nhds_unique hω hω'

/-- The time-constant norm lies below the mean passage time. -/
theorem shapeNorm_le_meanPassageTime [IsProbabilityMeasure P] [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (hF : Integrable (fun t : ℝ≥0 => (t : ℝ)) F)
    (hμ : IsShapeNorm P μ) (z : ℤ × ℤ) :
    μ.val (toPlane z) ≤ meanPassageTime P z := by
  rw [← latticeTimeConstant_eq_shapeNorm hPF hF hμ,
    AhlbergHoffman.Shape.latticeTimeConstant_toVertex]
  have hb : BddBelow (Set.range fun n : ℕ =>
      (∫ ω, (passageTime ω 0 ((n + 1) • z) : ℝ) ∂P) / (n + 1)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact div_nonneg (integral_nonneg fun _ => NNReal.coe_nonneg _) (by positivity)
  simpa only [zero_add, Nat.cast_zero, Nat.cast_one, one_nsmul, div_one, meanPassageTime] using
    (ciInf_le hb 0)

end AhlbergHoffman.Strict.MI
