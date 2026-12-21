/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Analysis.Real.Pi.Bounds
public import LeanPool.LiYau.Parabolic.Normalize
public import LeanPool.LiYau.FourierRegularity
public import LeanPool.LiYau.Parabolic.Decay

/-! # Comparison of Fourier and parabolic frequencies -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped ContDiff Manifold
namespace LiYau.VectorForm.Parabolic
noncomputable section
variable {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
local notation "D" => ℝ × X
local notation "J" => 𝓘(ℝ,X)
local notation "S" => 𝓘(ℝ,ℝ)
local notation "Q" => ModelWithCorners.prod S J
variable {Y : ι → Field 𝓘(ℝ, X) X}
local notation "P" => ℝ × (X →L[ℝ] ℝ)
variable {f g : (ℝ × X) → ℂ} {p : ℝ × (X →L[ℝ] ℝ)} {r : ℝ}
variable {K : Set (ℝ × X)} {A B : (ℝ × (X →L[ℝ] ℝ)) → (ℝ × X) → ℂ}
variable [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
  {ν : Measure X} [ν.IsAddHaarMeasure] {w : ℝ → X → ℝ} {T : ℝ} {U : Set X}
local notation "Λ" => (Measure.prod (volume : Measure ℝ) ν)
open FourierTransform Regularity
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  (e : E ≃L[ℝ] (ℝ × X))
local notation "μ" => (volume : Measure E)

/-- The real Fourier covector in the chosen linear coordinates, with the negative frequency
convention. -/
def frequency (ξ : E) : (D) →L[ℝ] ℝ :=
  (-2 * Real.pi) • ((innerSL ℝ ξ).comp e.symm.toContinuousLinearMap)

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem compare_frequency (ξ : E) :
    1 + ‖ξ‖ ≤ (1 + 2 * ‖e.toContinuousLinearMap‖) * (1 + radius (frequency e ξ)^2) := by
  let l := frequency e ξ
  have t : l.comp e.toContinuousLinearMap = (-2 * Real.pi) • innerSL ℝ ξ := by
    apply ContinuousLinearMap.ext
    intro x
    simp [l,frequency]
  have b := l.opNorm_comp_le e.toContinuousLinearMap
  rw [t,norm_smul,Real.norm_eq_abs,abs_mul,abs_neg,abs_of_pos Real.pi_pos,
    abs_of_pos (by norm_num : (0:ℝ) < 2), innerSL_apply_norm] at b
  have m : ‖ξ‖ ≤ ‖l‖ * ‖e.toContinuousLinearMap‖ :=
    le_trans (le_mul_of_one_le_left (norm_nonneg _) (by linarith [Real.pi_gt_three])) b
  have v := m.trans (mul_le_mul_of_nonneg_right (norm_split l) (norm_nonneg _))
  change 1 + ‖ξ‖ ≤ (1 + 2 * ‖e.toContinuousLinearMap‖) * (1 + radius l ^ 2)
  nlinarith [sq_nonneg (radius l)]

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem phase_match (ξ : E) (h : 0 < radius (frequency e ξ)) (x : E) :
    wave (normalize (frequency e ξ)) (radius (frequency e ξ)) (e x) =
      Complex.exp (↑(-2 * Real.pi * inner ℝ x ξ) * Complex.I) := by
  rw [wave,recover h]
  simp [frequency,real_inner_comm ξ x,mul_comm]


/-- The product of the pulled-back test function and the solution being analyzed. -/
def data (w : ℝ → X → ℝ) (f : D → ℂ) (x : E) := f (e x) * (w.uncurry (e x) : ℂ)

theorem transfer :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ g : (D) → ℂ, (∫ x, g (e x) ∂μ) = c • ∫ z, g z ∂Λ := by
  have := e.isAddHaarMeasure_map μ
  have a : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  refine ⟨((μ).map e).addHaarScalarFactor Λ,by positivity,?_⟩
  intro g
  rw [← a.integral_map]
  conv_lhs => rw [Measure.isAddLeftInvariant_eq_smul ((μ).map e) Λ,integral_smul_nnreal_measure]
  rfl

theorem transform (ν : Measure X) [ν.IsAddHaarMeasure] (w : ℝ → X → ℝ) (f : D → ℂ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ ξ : E, 0 < radius (frequency e ξ) →
      ‖𝓕 (data e w f) ξ‖ = c *
        ‖pair ν w (fun _ => f) (normalize (frequency e ξ)) (radius (frequency e ξ))‖ := by
  obtain ⟨c,b,a⟩ := transfer (ν := ν) e
  refine ⟨c,b,fun ξ h => ?_⟩
  have l := a (fun z => wave (normalize (frequency e ξ)) (radius (frequency e ξ)) z *
    f z * (w.uncurry z : ℂ))
  rw [Real.fourier_eq',pair,← abs_of_nonneg b,← Real.norm_eq_abs,← norm_smul,← l]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  simp only [phase_match e ξ h,data,smul_eq_mul,mul_assoc]

end
end LiYau.VectorForm.Parabolic
