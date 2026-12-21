/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AiryContourODE
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AiryNegativeEnergy
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AirySpectralTimeSymmetries

/-! # Airy negative argument bounds -/

@[expose] public section

namespace PathLaws

noncomputable section

private theorem deriv_physicalAiryProfile_neg :
    deriv (fun y : ℝ => physicalAiryProfile (-y)) =
      fun y : ℝ => -deriv physicalAiryProfile (-y) := by
  -- Reflect the first derivative by the chain rule.
  funext y
  have hp : HasDerivAt physicalAiryProfile (deriv physicalAiryProfile (-y)) (-y) :=
    (hasDerivAt_airyContour_physical (-y)).2.2.differentiableAt.hasDerivAt
  simpa only [Function.comp_def, mul_neg, mul_one] using
    (hp.comp y (hasDerivAt_id y).neg).deriv

/-- The reflected physical contour satisfies the reflected Airy equation, by
`hasDerivAt_airyContour_physical` and `hasDerivAt_deriv_airyContour_physical`. -/
theorem hasDerivAt_deriv_physicalAiryProfile_neg (x : ℝ) :
    HasDerivAt (deriv (fun y : ℝ => physicalAiryProfile (-y)))
      (-x * physicalAiryProfile (-x)) x := by
  -- Apply the accepted Airy ODE and the chain rule a second time.
  rw [deriv_physicalAiryProfile_neg]
  have hode : HasDerivAt (deriv physicalAiryProfile)
      (-x * physicalAiryProfile (-x)) (-x) := by
    unfold physicalAiryProfile
    exact (hasDerivAt_deriv_airyContour_physical (-x)).2.2.2
  convert ((hode.comp x (hasDerivAt_id x).neg).neg) using 1
  · rfl
  · ring

/-- The first product-rule step in the Liouville ODE derivation of the
negative-argument estimates in Dauvergne–Virág, Corollary 5.6, (45). -/
theorem hasDerivAt_airy_liouville_product (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => y ^ (1 / 4 : ℝ) * physicalAiryProfile (-y))
      ((1 / 4 : ℝ) * x ^ ((1 / 4 : ℝ) - 1) * physicalAiryProfile (-x) -
        x ^ (1 / 4 : ℝ) * deriv physicalAiryProfile (-x)) x := by
  -- Differentiate the reflected physical profile by the chain rule.
  have hf : HasDerivAt (fun y : ℝ => physicalAiryProfile (-y))
      (-deriv physicalAiryProfile (-x)) x := by
    have hp : HasDerivAt physicalAiryProfile (deriv physicalAiryProfile (-x)) (-x) :=
      (hasDerivAt_airyContour_physical (-x)).2.2.differentiableAt.hasDerivAt
    simpa only [Function.comp_def, mul_neg, mul_one] using hp.comp x (hasDerivAt_id x).neg
  -- Apply the positive-domain real-power rule and the product rule.
  convert (Real.hasDerivAt_rpow_const (x := x) (p := (1 / 4 : ℝ))
    (Or.inl hx.ne')).mul hf using 1
  ring

/-- The derivative of the product-rule expression in the Liouville ODE derivation
of the negative-argument estimates in Dauvergne–Virág, Corollary 5.6, (45). -/
theorem hasDerivAt_airy_liouville_product_derivative (x : ℝ) (hx : 0 < x) :
    HasDerivAt
      (fun y : ℝ => (1 / 4 : ℝ) * y ^ ((1 / 4 : ℝ) - 1) *
        physicalAiryProfile (-y) - y ^ (1 / 4 : ℝ) *
        deriv physicalAiryProfile (-y))
      (((1 / 4 : ℝ) * ((1 / 4 : ℝ) - 1) *
          x ^ ((1 / 4 : ℝ) - 1 - 1) * physicalAiryProfile (-x) -
        (1 / 4 : ℝ) * x ^ ((1 / 4 : ℝ) - 1) *
          deriv physicalAiryProfile (-x)) -
        ((1 / 4 : ℝ) * x ^ ((1 / 4 : ℝ) - 1) *
          deriv physicalAiryProfile (-x) +
        x ^ (1 / 4 : ℝ) * (x * physicalAiryProfile (-x)))) x := by
  -- Differentiate the reflected profile and its derivative using the Airy ODE.
  have hf : HasDerivAt (fun y : ℝ => physicalAiryProfile (-y))
      (-deriv physicalAiryProfile (-x)) x := by
    have hp : HasDerivAt physicalAiryProfile (deriv physicalAiryProfile (-x)) (-x) :=
      (hasDerivAt_airyContour_physical (-x)).2.2.differentiableAt.hasDerivAt
    simpa only [Function.comp_def, mul_neg, mul_one] using hp.comp x (hasDerivAt_id x).neg
  have hfp : HasDerivAt (fun y : ℝ => deriv physicalAiryProfile (-y))
      (x * physicalAiryProfile (-x)) x := by
    have hp := (hasDerivAt_deriv_physicalAiryProfile_neg x).neg
    rw [deriv_physicalAiryProfile_neg] at hp
    change HasDerivAt (fun y : ℝ => - -deriv physicalAiryProfile (-y))
      (-(-x * physicalAiryProfile (-x))) x at hp
    simpa only [neg_neg, neg_mul] using hp
  -- Apply the power and product rules to both terms.
  have hp₁ := Real.hasDerivAt_rpow_const (x := x) (p := ((1 / 4 : ℝ) - 1))
    (Or.inl hx.ne')
  have hp₂ := Real.hasDerivAt_rpow_const (x := x) (p := (1 / 4 : ℝ))
    (Or.inl hx.ne')
  convert (((hasDerivAt_const x (1 / 4 : ℝ)).mul hp₁).mul hf).sub
    (hp₂.mul hfp) using 1
  simp
  ring

/-- The second derivative in the Liouville ODE derivation of the negative-argument
estimates in Dauvergne–Virág, Corollary 5.6, (45). -/
theorem hasDerivAt_deriv_airy_liouville_product (x : ℝ) (hx : 0 < x) :
    HasDerivAt
      (deriv (fun y : ℝ => y ^ (1 / 4 : ℝ) * physicalAiryProfile (-y)))
      (((1 / 4 : ℝ) * ((1 / 4 : ℝ) - 1) *
          x ^ ((1 / 4 : ℝ) - 1 - 1) * physicalAiryProfile (-x) -
        (1 / 4 : ℝ) * x ^ ((1 / 4 : ℝ) - 1) *
          deriv physicalAiryProfile (-x)) -
        ((1 / 4 : ℝ) * x ^ ((1 / 4 : ℝ) - 1) *
          deriv physicalAiryProfile (-x) +
        x ^ (1 / 4 : ℝ) * (x * physicalAiryProfile (-x)))) x := by
  -- On the positive half-line the product derivative has the explicit form above.
  have heq : (deriv (fun y : ℝ => y ^ (1 / 4 : ℝ) * physicalAiryProfile (-y)))
      =ᶠ[nhds x] (fun y : ℝ => (1 / 4 : ℝ) * y ^ ((1 / 4 : ℝ) - 1) *
        physicalAiryProfile (-y) - y ^ (1 / 4 : ℝ) *
        deriv physicalAiryProfile (-y)) := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
    exact (hasDerivAt_airy_liouville_product y hy).deriv
  -- Transfer the differentiated expression to the derivative of the product.
  exact (hasDerivAt_airy_liouville_product_derivative x hx).congr_of_eventuallyEq heq

/-- The second Liouville equation, derived in Lean for the negative Airy
estimates in Dauvergne–Virág, Corollary 5.6, (45), and for the queued diagonal
normalization. -/
theorem hasDerivAt_airy_liouville_normalized_derivative (x : ℝ) (hx : 0 < x) :
    HasDerivAt
      (fun y : ℝ => deriv (fun t : ℝ => t ^ (1 / 4 : ℝ) * physicalAiryProfile (-t)) y /
        Real.sqrt y)
      (-Real.sqrt x * (1 + 5 / (16 * x ^ 3)) *
        (x ^ (1 / 4 : ℝ) * physicalAiryProfile (-x))) x := by
  have hs : Real.sqrt x ≠ 0 := (Real.sqrt_pos.2 hx).ne'
  -- Differentiate the inverse square root as a real power.
  have hinv : HasDerivAt (fun y : ℝ => y ^ (-(1 / 2) : ℝ))
      (-(1 / 2) * (Real.sqrt x)⁻¹ / x) x := by
    have hp := Real.hasDerivAt_rpow_const (x := x) (p := (-(1 / 2) : ℝ))
      (Or.inl hx.ne')
    rw [Real.rpow_sub_one hx.ne', Real.rpow_neg hx.le, ← Real.sqrt_eq_rpow] at hp
    convert hp using 1
    ring
  -- Multiply by the checked derivative of the Liouville profile.
  have hm := hinv.mul (hasDerivAt_deriv_airy_liouville_product x hx)
  rw [Real.rpow_neg hx.le, ← Real.sqrt_eq_rpow,
    (hasDerivAt_airy_liouville_product x hx).deriv,
    Real.rpow_sub_one hx.ne' ((1 / 4 : ℝ) - 1),
    Real.rpow_sub_one hx.ne' (1 / 4 : ℝ)] at hm
  have heq :
      (fun y : ℝ => deriv (fun t : ℝ => t ^ (1 / 4 : ℝ) * physicalAiryProfile (-t)) y /
        Real.sqrt y) =ᶠ[nhds x]
      (fun y : ℝ => y ^ (-(1 / 2) : ℝ) *
        deriv (fun t : ℝ => t ^ (1 / 4 : ℝ) * physicalAiryProfile (-t)) y) := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
    rw [Real.rpow_neg (show 0 ≤ y from le_of_lt hy), ← Real.sqrt_eq_rpow, div_eq_mul_inv,
      mul_comm]
  -- Cancel the physical derivative terms and use the square of the square root.
  have hsx : Real.sqrt x = x / Real.sqrt x := by
    apply (eq_div_iff hs).2
    rw [← sq, Real.sq_sqrt hx.le]
  convert hm.congr_of_eventuallyEq heq using 1
  conv_lhs => rw [hsx]
  field_simp [hx.ne', hs]
  ring

/-- The physical Airy profile and its derivative satisfy the negative-argument
bounds in Dauvergne–Virág, Corollary 5.6, equation (45). -/
theorem physicalAiryProfile_negative_argument_bounds :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x →
      |physicalAiryProfile (-x)| ≤ C * x ^ (-(1 / 4) : ℝ) ∧
      |deriv physicalAiryProfile (-x)| ≤ C * x ^ (1 / 4 : ℝ) := by
  let g := fun x : ℝ => x ^ (1 / 4 : ℝ) * physicalAiryProfile (-x)
  let h := fun x : ℝ => deriv g x / Real.sqrt x
  -- The two Liouville equations put the physical profile within the energy estimate.
  have hg (x : ℝ) (hx : 0 < x) : HasDerivAt g (Real.sqrt x * h x) x := by
    have hs : Real.sqrt x ≠ 0 := (Real.sqrt_pos.2 hx).ne'
    have he : Real.sqrt x * h x = deriv g x := by
      dsimp [h]
      field_simp
    rw [he]
    exact (hasDerivAt_airy_liouville_product x hx).differentiableAt.hasDerivAt
  have hh (x : ℝ) (hx : 0 < x) :
      HasDerivAt h (-Real.sqrt x * (1 + 5 / (16 * x ^ 3)) * g x) x :=
    hasDerivAt_airy_liouville_normalized_derivative x hx
  let B := Real.sqrt (h 1 ^ 2 + (1 + 5 / (16 * (1 : ℝ) ^ 3)) * g 1 ^ 2)
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  refine ⟨2 * B + 1, by linarith, ?_⟩
  intro x hx
  have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have ha : 0 < x ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hxpos _
  -- The energy at 1 gives the common bound B for both transformed variables.
  obtain ⟨_, hgb, hhb⟩ := airy_normalized_energy_bounded g h hg hh x hx
  change |g x| ≤ B at hgb
  change |h x| ≤ B at hhb
  -- Recover the physical profile by dividing the transformed bound by the positive power.
  have hf : |physicalAiryProfile (-x)| ≤ B * x ^ (-(1 / 4) : ℝ) := by
    rw [Real.rpow_neg hxpos.le, ← div_eq_mul_inv, le_div_iff₀ ha]
    simpa only [g, abs_mul, abs_of_pos ha, mul_comm] using hgb
  have hC : B ≤ 2 * B + 1 := by linarith
  refine ⟨hf.trans (mul_le_mul_of_nonneg_right hC (by positivity)), ?_⟩
  -- Solve the product rule for the physical derivative using the first Liouville equation.
  have hroot : Real.sqrt x = x ^ (1 / 4 : ℝ) * x ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hxpos]
    norm_num
  have hfirst := (hg x hxpos).deriv.symm.trans (hasDerivAt_airy_liouville_product x hxpos).deriv
  rw [hroot, Real.rpow_sub_one hxpos.ne'] at hfirst
  have hd : deriv physicalAiryProfile (-x) =
      (1 / (4 * x)) * physicalAiryProfile (-x) - x ^ (1 / 4 : ℝ) * h x := by
    apply (mul_right_inj' ha.ne').mp
    calc
      x ^ (1 / 4 : ℝ) * deriv physicalAiryProfile (-x) =
          (1 / 4 : ℝ) * (x ^ (1 / 4 : ℝ) / x) * physicalAiryProfile (-x) -
            (x ^ (1 / 4 : ℝ) * x ^ (1 / 4 : ℝ)) * h x := by linarith only [hfirst]
      _ = _ := by field_simp [hxpos.ne']
  -- On x ≥ 1 the coefficient is at most one and the negative power is at most the positive power.
  have hcoef : 0 ≤ 1 / (4 * x) := by positivity
  have hcoefle : 1 / (4 * x) ≤ 1 := (div_le_iff₀ (by positivity)).2 (by linarith)
  have hpow : x ^ (-(1 / 4) : ℝ) ≤ x ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  have hf' := hf.trans (mul_le_mul_of_nonneg_left hpow hB)
  calc
    |deriv physicalAiryProfile (-x)| ≤
        1 / (4 * x) * |physicalAiryProfile (-x)| + x ^ (1 / 4 : ℝ) * |h x| := by
      rw [hd]
      simpa only [abs_mul, abs_of_nonneg hcoef, abs_of_pos ha, sub_zero, zero_sub, abs_neg] using
        abs_sub_le
        (1 / (4 * x) * physicalAiryProfile (-x)) 0 (x ^ (1 / 4 : ℝ) * h x)
    _ ≤ B * x ^ (1 / 4 : ℝ) + x ^ (1 / 4 : ℝ) * B :=
      add_le_add ((mul_le_mul_of_nonneg_right hcoefle (abs_nonneg _)).trans
        (by simpa only [one_mul] using hf')) (mul_le_mul_of_nonneg_left hhb ha.le)
    _ ≤ (2 * B + 1) * x ^ (1 / 4 : ℝ) := by linarith only [ha.le]

end
end PathLaws
