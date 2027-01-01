/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Nash.Exponential

/-! # Integrating an exponential distance weight under local doubling -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
namespace LiYau
noncomputable section
namespace ShortTimeKernel
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  (G : ShortTimeKernel X) {c R t r s M : ℝ} {x y o : X}
variable [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X]

omit [ProperSpace X] in
theorem radial_center (hc : 1 ≤ c) (D : G.rowVolume R c) (hr : 0 < r) (j : r ≤ R)
    (x y : X) :
    ((G.V x r)⁻¹ + (G.V y r)⁻¹)*exp (-(2*(growthRate c*(dist x y/r)))) ≤
      (1+growthCost c) * (G.V x r)⁻¹ * exp (-(growthRate c*(dist x y/r))) := by
  let u := dist x y/r
  have b : 0 ≤ u := by unfold u; positivity
  have q := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (G.measure_ball_lt_top y _).ne) (rev_vol2 G.μ geo_step hc D y x hr j)
  rw [dist_comm y x, ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)] at q
  have z : (G.V y r)⁻¹ ≤ growthCost c * exp (4*log c*u) * (G.V x r)⁻¹ := by
    rw [← one_div,← div_eq_mul_inv,div_le_div_iff₀ (G.V_pos _ hr) (G.V_pos _ hr),one_mul]
    exact q
  have i := (G.V_pos x hr).le
  have e := mul_nonneg (show 0 ≤ growthCost c by unfold growthCost; positivity)
    (inv_nonneg.mpr i)
  rw [add_mul,add_mul,add_mul,one_mul]
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr i)
    rw [exp_le_exp,neg_le_neg_iff]
    have := mul_nonneg (zero_le_one.trans (growthRate_one hc)) b
    change growthRate c*u ≤ 2*(growthRate c*u)
    linarith
  apply (mul_le_mul_of_nonneg_right z (exp_pos _).le).trans
  rw [mul_right_comm (growthCost c),mul_assoc,← exp_add]
  apply mul_le_mul_of_nonneg_left _ e
  rw [exp_le_exp]
  change 4*log c*u + -(2*(growthRate c*u)) ≤ -(growthRate c*u)
  unfold growthRate
  linarith

end ShortTimeKernel
end
end LiYau
