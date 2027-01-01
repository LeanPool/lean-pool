/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Row.Upper

/-! # Recentring the inverse volume in the short-time Gaussian bound -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
namespace LiYau
noncomputable section
namespace ShortTimeKernel
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  (G : ShortTimeKernel X) {c R C t r B A : ℝ} {x y : X}
variable [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X]

/-- The normalization constant for comparing Gaussian row envelopes at nearby centers. -/
def centerCost (c B : ℝ) := c^2 * exp (4*log c) * exp (B*(4*log c)^2/2)

omit [ProperSpace X] in
theorem center_volume (hc : 1 ≤ c) (D : G.rowVolume R c) (hR : 0 < R)
    (ht : 0 < t) (j : t ≤ R ^ 2) (x y : X) (b : 0 < B) :
    (G.V y (√t))⁻¹ * exp (-(dist x y ^ 2 / (B*t))) ≤
      centerCost c B * (G.V x (√t))⁻¹ * exp (-(dist x y ^ 2 / (2*B*t))) := by
  let u := dist x y / √t
  have hp := sqrt_pos.mpr ht
  have q := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (G.measure_ball_lt_top y _).ne)
      (rev_vol2 G.μ geo_step hc D y x hp ((sqrt_le_sqrt j).trans_eq (sqrt_sq hR.le)))
  rw [dist_comm y x, ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)] at q
  have z : (G.V y (√t))⁻¹ ≤ c^2 * exp (4*log c) * exp (4*log c*u) * (G.V x (√t))⁻¹ := by
    rw [← one_div,← div_eq_mul_inv,div_le_div_iff₀ (G.V_pos _ hp) (G.V_pos _ hp),one_mul]
    exact q
  apply le_trans (mul_le_mul_of_nonneg_right z (exp_pos _).le)
  have e : exp (4*log c*u) * exp (-(dist x y ^ 2 / (B*t))) ≤
      exp (B*(4*log c)^2/2) * exp (-(dist x y ^ 2 / (2*B*t))) := by
    have r : u^2 = dist x y^2 / t := by unfold u; rw [div_pow,sq_sqrt ht.le]
    rw [← exp_add,← exp_add,exp_le_exp,mul_comm B t,← div_div,
      mul_comm (2*B) t,← div_div,← r]
    field_simp
    nlinarith [sq_nonneg (u-B*(4*log c))]
  have l := mul_le_mul_of_nonneg_left e
    (mul_nonneg (show 0 ≤ c^2 * exp (4*log c) by positivity) (inv_nonneg.mpr (G.V_pos x hp).le))
  unfold centerCost
  convert l using 1 <;> ring

theorem upper_centered (hc : 1 ≤ c) (D : G.rowVolume R c)
    (hC : 0 ≤ C) (L : G.rowLip R C) (hR : 0 < R)
    (mass : ∀ s > 0, ∀ x, ∫ y, G.p s x y ∂G.μ ≤ 1)
    (ha : 0 ≤ A) (a : ∀ s > 0, s ≤ R ^ 2 → ∀ x y, G.p s x y ≤ A * (G.V x (√s))⁻¹)
    (b : 1 ≤ B) (q : ∀ n : ℕ, 2 ≤ n →
      (∑' j : ℕ, ENNReal.ofReal (tailb c C (j+n))) ≤
        ENNReal.ofReal (B * exp (-((n:ℝ)-1)^2 / tailScale c)))
    (ht : 0 < t) (j : t ≤ R ^ 2) (x y : X) :
    G.p t x y ≤ (A*c*B*exp 1*(1+centerCost c (8*tailScale c))) * (G.V x (√t))⁻¹ *
      exp (-(dist x y ^ 2 / (16*tailScale c*t))) := by
  have z := tailScale_pos c
  have i := G.center_volume hc D hR ht j x y (show 0 < 8*tailScale c by positivity)
  rw [show 2*(8*tailScale c) = 16*tailScale c by ring] at i
  have l : exp (-(dist x y ^ 2 / (8*tailScale c*t))) ≤
      exp (-(dist x y ^ 2 / (16*tailScale c*t))) := by
    rw [exp_le_exp,neg_le_neg_iff]
    apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    gcongr; norm_num
  have m := mul_le_mul_of_nonneg_left l (inv_nonneg.mpr (G.V_pos x (sqrt_pos.mpr ht)).le)
  refine (G.upper_symmetric hc D hC L hR mass ha a b q ht j x y).trans ?_
  convert mul_le_mul_of_nonneg_left (add_le_add m i)
    (show 0 ≤ A*c*B*exp 1 by positivity) using 1 <;> ring

end ShortTimeKernel
end
end LiYau
