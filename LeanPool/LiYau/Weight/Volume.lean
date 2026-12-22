/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Weight.Scale
public import LeanPool.LiYau.Haar.Graded

/-! # Exact volume of scaled boxes -/

@[expose] public section

open Set Filter Topology
open scoped ContDiff
namespace LiYau.Horizontal
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {U : ℕ → Submodule ℝ E}
variable [FiniteDimensional ℝ E]
namespace Weights
variable (W : Weights U) {r s : ℝ} {n : ℕ} {v : E}
local notation "κ" => Fin (Module.finrank ℝ E)

open MeasureTheory Metric

/-- The homogeneous dimension calculated as the sum of the basis weights. -/
def dimension : ℕ := ∑ i, (W.level i + 1)

theorem scale_det (r : ℝ) : (W.scale r).det = r^W.dimension := by
  rw [HaarChart.diagonal_det W.B _ _ (W.scale_basis r),dimension,Finset.prod_pow_eq_pow_sum]

theorem volume [MeasurableSpace E] [BorelSpace E] (ν : Measure E) [ν.IsAddHaarMeasure]
    (p : 0 < r) (S : Set E) :
    ν.real (W.scale r '' S) = r^W.dimension * ν.real S := by
  have j := W.scale_det r
  rw [ContinuousLinearMap.det] at j
  simp only [Measure.real,Measure.addHaar_image_continuousLinearMap,j,abs_of_pos (pow_pos p _),
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_pos p _).le]

theorem small {S : Set E} (s : S ∈ 𝓝 0) (a : ℝ) :
    ∀ᶠ r in 𝓝 (0:ℝ), W.scale r '' closedBall 0 a ⊆ S := by
  obtain ⟨d,p,b⟩ := Metric.mem_nhds_iff.mp s
  have k : Tendsto (fun r => ‖W.scale r‖*a) (𝓝 0) (𝓝 0) := by
    simpa [W.scale_zero] using! (W.scale_continuous.norm.mul continuous_const).tendsto (0:ℝ)
  filter_upwards [k.eventually (gt_mem_nhds p)] with r j
  rintro _ ⟨x,i,rfl⟩
  apply b
  rw [mem_ball,dist_zero_right]
  exact ((W.scale r).le_opNorm x).trans_lt ((mul_le_mul_of_nonneg_left
    (by simpa using i : ‖x‖ ≤ a) (norm_nonneg _)).trans_lt j)

end Weights
end
end LiYau.Horizontal
