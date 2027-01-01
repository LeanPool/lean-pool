/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Row.Center

/-! # Uniform volume comparison and Gaussian decay away from a ball -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
namespace LiYau
noncomputable section
namespace ShortTimeKernel
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  (G : ShortTimeKernel X) {c R C t r B A : ℝ} {x y : X}
variable [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X]

/-- The exponential loss when absorbing logarithmic volume growth into Gaussian decay. -/
def decayCost (c B : ℝ) :=
  exp (B*(logb 2 c+2)^2/4)

theorem decay_scale (hc : 1 ≤ c) (hb : 0 < B) {u : ℝ} (hu : 0 < u) :
    u ^ (-logb 2 c) * exp (-(1/(B*u^2))) ≤ decayCost c B * u^2 := by
  have a := logb_nonneg (b := 2) (by norm_num) hc
  have e : u^2 = exp (log u*2) := by
    rw [mul_two,exp_add,exp_log hu,sq]
  rw [rpow_def_of_pos hu,← exp_add,decayCost,e,← exp_add,exp_le_exp,← e]
  have z := log_le_sub_one_of_pos (inv_pos.mpr hu)
  rw [log_inv] at z
  have j := mul_le_mul_of_nonneg_right z (show 0 ≤ logb 2 c+2 by positivity)
  have f : (logb 2 c+2)*u⁻¹ ≤ B*(logb 2 c+2)^2/4 + 1/(B*u^2) := by
    field_simp
    nlinarith [sq_nonneg (B*(logb 2 c+2)*u-2)]
  linarith

omit [OpensMeasurableSpace X] [SecondCountableTopology X] [ProperSpace X] in
theorem inverse_volume (hc : 1 ≤ c) (D : G.rowVolume R c) (hr : 0 < r) (j : r ≤ R)
    (ht : 0 < t) (w : t ≤ r ^ 2) {o : X} (i : dist o x ≤ r) :
    (G.V x (√t))⁻¹ ≤ c^2 * (G.V o r)⁻¹ * (√t/r)^(-logb 2 c) := by
  have hp := sqrt_pos.mpr ht
  have k := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (G.measure_ball_lt_top x _).ne)
      (rev_vol3 G.μ hc D x hr j (div_pos hp hr)
        (div_le_one_of_le₀ ((sqrt_le_sqrt w).trans_eq (sqrt_sq hr.le)) hr.le))
  rw [div_mul_cancel₀ _ hr.ne',ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)] at k
  have l := G.volume_move hc D hr j (x := o) (y := x) (n := 1) (by simpa)
  rw [pow_one] at l
  have v := l.trans (mul_le_mul_of_nonneg_left k (by linarith))
  rw [← one_div, mul_right_comm, ← div_eq_mul_inv,
    div_le_div_iff₀ (G.V_pos _ hp) (G.V_pos _ hr), one_mul]
  exact v.trans_eq (by unfold HeatKernelSpace.V;ring)

omit [OpensMeasurableSpace X] [SecondCountableTopology X] [ProperSpace X] in
theorem far_scale (hc : 1 ≤ c) (D : G.rowVolume R c) (hr : 0 < r) (j : r ≤ R)
    (ht : 0 < t) (w : t ≤ r ^ 2) {o : X} (i : dist o x ≤ r) (u : r / 4 ≤ dist x y)
    (b : 0 < B) :
    (G.V x (√t))⁻¹ * exp (-(dist x y^2/(B*t))) ≤
      c^2 * (G.V o r)⁻¹ * decayCost c (16*B) * (t/r ^ 2) := by
  have p := G.inverse_volume hc D hr j ht w i
  have v := (G.V_pos o hr).le
  have g : exp (-(dist x y^2/(B*t))) ≤ exp (-(1/(16*B*(√t/r)^2))) := by
    rw [exp_le_exp,neg_le_neg_iff,div_pow,sq_sqrt ht.le]
    field_simp
    nlinarith [pow_le_pow_left₀ (show 0 ≤ r / 4 by positivity) u 2]
  apply le_trans (mul_le_mul p g (exp_pos _).le (by positivity))
  rw [mul_assoc, mul_assoc (c^2 * _⁻¹) (decayCost _ _)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have z := decay_scale hc (show 0 < 16*B by positivity) (div_pos (sqrt_pos.mpr ht) hr)
  exact z.trans_eq (by rw [div_pow,sq_sqrt ht.le])

end ShortTimeKernel
end
end LiYau
