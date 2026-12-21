/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Varying.Select

/-! # The low-frequency bound from normalized local mass -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Distributions ContDiff
namespace LiYau.Varying
noncomputable section
open Subelliptic
variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : TopologicalSpace.Compacts E}
local notation "D" => 𝓓_{K}(E, ℝ)
open Subelliptic.Localizer (Near Uniform)


variable {n : ℕ} {r : ℝ} {z : E × E}
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [MeasurableSpace H] [BorelSpace H] (e : H ≃L[ℝ] E)
local notation "λ₀" => Measure.map e (volume : Measure H)
local notation "F" => ℝ → 𝓓_{K}(E, ℝ)
open FourierTransform
open Subelliptic.Localizer (pull repeatD directions uniform_fourier repeat_frequency
  Weak near_origin enough_gains choose_scale convolve_norm trade)

variable {φ : E → ℝ}

theorem mass_bound {w : E → ℝ} (i : IntegrableOn w K λ₀)
    (m : (∫ y in K, |w y| ∂λ₀) ≤ 1) (c : Continuous φ) (k : Function.support φ ⊆ K)
    {B : ℝ} (p : 0 ≤ B) (h : ∀ x ∈ K, ‖φ x‖ ≤ B) :
    (∫ y, ‖pull e (w * φ) y‖) ≤ B := by
  have g : (∫ y, ‖pull e (w * φ) y‖) = ∫ y, ‖(w * φ) y‖ ∂λ₀ := by
    have t : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
    rw [t.integral_map]
    simp [Localizer.pull]
  rw [g,← setIntegral_eq_integral_of_forall_compl_eq_zero (s:=(K : Set E))
    (fun x l => by simp [Function.notMem_support.mp (mt (@k x) l)])]
  apply le_trans _ (mul_le_of_le_one_left p m)
  rw [← integral_mul_const]
  apply setIntegral_mono_on (Localizer.weighted_integrable i c).norm (i.abs.mul_const B)
    K.isCompact.measurableSet
  intro x j
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (h x j) (abs_nonneg _)

end
end LiYau.Varying
