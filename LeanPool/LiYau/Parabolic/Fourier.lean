/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Parabolic.Dual

/-! # Rapid decay of the Fourier transform of localized weak solutions -/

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

variable [Fintype ι]

theorem data_integrable (q : ChartEquation ν Y T U w) (a : Family K (fun _ => f))
    (k : IsCompact K) (j : K ⊆ Ioo 0 T ×ˢ U) : Integrable (data e w f) μ := by
  have t := a.integrable q k j 0 0
  have b : Integrable (fun z => f z * (w.uncurry z : ℂ)) Λ := by
    simpa [wave,phase] using t
  have := e.isAddHaarMeasure_map μ
  have d : Integrable (fun z => f z * (w.uncurry z : ℂ)) ((μ).map e) := by
    rw [Measure.isAddLeftInvariant_eq_smul ((μ).map e) Λ]
    exact b.smul_measure_nnreal
  exact d.comp_aemeasurable e.continuous.aemeasurable

theorem fourier_rapid (q : ChartEquation ν Y T U w) (a : Family K (fun _ => f))
    (k : IsCompact K) (j : K ⊆ Ioo 0 T ×ˢ U) (s : ∀ z ∈ K, Spanning Y z.2) :
    Rapid (𝓕 (data e w f)) := by
  intro n
  obtain ⟨c,l,h⟩ := transform e ν w f
  obtain ⟨C,m,b⟩ := rapid q k j s (2*n) a
  let M := (1 + 2 * ‖e.toContinuousLinearMap‖) * 2
  let L := ∫ x, ‖data e w f x‖ ∂μ
  have p : 0 ≤ M := by unfold M; positivity
  have v : 0 ≤ L := integral_nonneg fun _ => norm_nonneg _
  refine ⟨M^n * max L (c*C),by positivity,?_⟩
  intro ξ
  let r := radius (frequency e ξ)
  have t := compare_frequency e ξ
  by_cases d : 1 ≤ r
  · have u : 1 + ‖ξ‖ ≤ M * r^2 := by
      unfold M
      rw [mul_assoc]
      exact t.trans (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity))
    have z := b _ (normalized (by linarith : 0 < r)) r d
    calc
      _ ≤ (M * r^2)^n * ‖𝓕 (data e w f) ξ‖ := by gcongr
      _ = M^n * (c * (r^(2*n) * ‖pair ν w (fun _ => f) (normalize (frequency e ξ)) r‖)) := by
        rw [h ξ (by change 0 < r; linarith),mul_pow,pow_mul]
        unfold r
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (le_max_of_le_right (mul_le_mul_of_nonneg_left z l)) (by positivity)
  have u : 1 + ‖ξ‖ ≤ M := by
    have r₀ : 0 ≤ r := Real.sqrt_nonneg _
    exact t.trans (mul_le_mul_of_nonneg_left (by change 1 + r^2 ≤ 2; nlinarith) (by positivity))
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) u n)
    (le_max_of_le_left (Real.norm_fourier_le_integral_norm _ _)) (norm_nonneg _) (by positivity)

end
end LiYau.VectorForm.Parabolic
