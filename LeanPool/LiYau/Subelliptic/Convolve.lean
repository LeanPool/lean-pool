/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Analysis.Fourier.Convolution
public import LeanPool.LiYau.Subelliptic.Dilation

/-! # The actual smoothing agrees with convolution at sufficiently small radii -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Distributions ContDiff
namespace LiYau.Subelliptic
noncomputable section
variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : TopologicalSpace.Compacts E}
local notation "D" => 𝓓_{K}(E, ℝ)
local notation "B" => E × E
local notation "A" => ℝ → (E × E) → ℝ
variable {a b : ℝ → (E × E) → ℝ} {n : ℕ} {r : ℝ} {z : E × E}
namespace Localizer
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [MeasurableSpace H] [BorelSpace H] (e : H ≃L[ℝ] E)
local notation "F" => ℝ → 𝓓_{K}(E, ℝ)
open FourierTransform

variable {w ψ φ χ : E → ℝ} {δ : ℝ} (i : IntegrableOn w K (Measure.map e (volume : Measure H)))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem pull_int {f : E → ℝ} (c : Continuous f) (k : HasCompactSupport f) :
    Integrable (pull e f) :=
  ((c.comp e.continuous).integrable_of_hasCompactSupport
    (μ := volume) (k.comp_homeomorph e.toHomeomorph)).ofReal

include i in
theorem local_int (d : Continuous φ) (k : Function.support φ ⊆ K) :
    Integrable (pull e (w * φ)) := by
  have t : Integrable (w * φ) (Measure.map e (volume : Measure H)) := by
    have a : IntegrableOn (w * φ) K (Measure.map e (volume : Measure H)) := weighted_integrable i d
    have b := a.integrable_indicator K.isCompact.measurableSet
    have s : Function.support (w * φ) ⊆ K := fun x l => k (right_ne_zero_of_mul l)
    rwa [Set.indicator_eq_self.mpr s] at b
  have m : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  exact (m.integrable_map_iff.mp t).ofReal

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem remove_outer (k : Function.support ψ ⊆ closedBall 0 1)
    (j : ∀ x ∈ cthickening δ (tsupport φ), χ x = 1) (p : 0 < r)
    (s : 1 ≤ δ * r) (x y : E) :
    seed ψ φ χ r (x,y) = φ y * ψ (r • (x-y)) := by
  change χ x * (φ y * ψ (r • (x-y))) = _
  by_cases n : φ y * ψ (r • (x-y)) = 0
  · rw [n,mul_zero]
  have b := k (show r • (x-y) ∈ Function.support ψ from right_ne_zero_of_mul n)
  rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos p] at b
  rw [j x (mem_cthickening_of_dist_le x y δ _
    (subset_tsupport _ (left_ne_zero_of_mul n)) (by
      rw [dist_eq_norm]; exact le_of_mul_le_mul_left ((b.trans s).trans_eq (mul_comm _ _)) p)),
    one_mul]


theorem convolve (h : Admissible K (seed ψ φ χ)) (k : Function.support ψ ⊆ closedBall 0 1)
    (j : ∀ x ∈ cthickening δ (tsupport φ), χ x = 1) (p : 0 < r) (s : 1 ≤ δ * r) :
    pull e (lift i h r) = convolution (pull e (w * φ))
      (fun x => pull e ψ (r • x)) (ContinuousLinearMap.mul ℂ ℂ) volume := by
  funext x
  have m : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  rw [convolution_def,pull,lift_apply,average,setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun y l => by
      by_contra v
      exact l (h.2 r (right_ne_zero_of_mul v)).2.1),m.integral_map,← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards with y
  simp [remove_outer k j p s,pull,mul_assoc]


theorem convolve_norm (h : Admissible K (seed ψ φ χ)) (k : Function.support ψ ⊆ closedBall 0 1)
    (j : ∀ x ∈ cthickening δ (tsupport φ), χ x = 1) (p : 0 < r) (s : 1 ≤ δ * r)
    (b : Integrable (pull e (w * φ))) (d : Integrable (pull e ψ)) (ξ : H) :
    ‖𝓕 (pull e (lift i h r)) ξ‖ =
      ‖𝓕 (pull e (w * φ)) ξ‖ *
        ((r ^ Module.finrank ℝ H)⁻¹ * ‖𝓕 (pull e ψ) (r⁻¹ • ξ)‖) := by
  rw [convolve e i h k j p s,Real.fourier_mul_convolution_eq b
    ((integrable_comp_smul_iff volume _ p.ne').mpr d),norm_mul,dilate _ p]

end Localizer
end
end LiYau.Subelliptic
