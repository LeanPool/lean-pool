/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.ContinuousProduct

/-! # Vanishing of products along bounded core approximations -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped CompactlySupported
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}
  [CompleteSpace F] [LocallyCompactSpace X] [SecondCountableTopology X]
  [BorelSpace X] [μ.Regular] (h : D.IsDirichlet)
variable [SigmaFinite μ] (d : h.EnergyDominant)


variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
  {f g : ι → D.coreSpace} {M N : ℝ} {v : F}

omit [CompleteSpace F] [μ.Regular] [LocallyCompactSpace X]
    [SecondCountableTopology X] [SigmaFinite μ] in
theorem weighted_zero (b : ∀ i x, |(f i).val x| ≤ M)
    (e : ∀ᵐ x ∂μ, Tendsto (fun i => (f i).val x) l (𝓝 0)) (w : Lp ℝ 2 μ) :
    Tendsto (fun i => ∫ x, ((f i).val x)^2 * (w x)^2 ∂μ) l (𝓝 0) := by
  have t : Tendsto (fun i => ∫ x, ((f i).val x)^2 * (w x)^2 ∂μ) l (𝓝 (∫ _ : X, (0:ℝ) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => M^2 * (w x)^2)
      (Eventually.of_forall fun i => ?_) (Eventually.of_forall fun i => ?_)
      (((sq_L2 w EventuallyEq.rfl).1).const_mul _) ?_
    · exact ((f i).val.continuous.pow 2).aestronglyMeasurable.mul
        (sq_L2 w EventuallyEq.rfl).1.1
    · refine Eventually.of_forall fun x => ?_
      rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right
        (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (b i x) 2) (sq_nonneg _)
    filter_upwards [e] with x hx
    simpa using (hx.pow 2).mul_const ((w x)^2)
  simpa only [integral_zero] using t

omit [CompleteSpace F] [μ.Regular] [LocallyCompactSpace X]
    [SecondCountableTopology X] [SigmaFinite μ] in
theorem weighted_integrable (k : D.coreSpace) (w : Lp ℝ 2 μ) :
    Integrable (fun x => (k.val x)^2 * (w x)^2) μ := by
  obtain ⟨B,hB⟩ := k.val.hasCompactSupport.exists_bound_of_continuous k.val.continuous
  refine (sq_L2 w EventuallyEq.rfl).1.bdd_mul
    ((k.val.continuous.pow 2).aestronglyMeasurable) (c := B^2) ?_
  exact Eventually.of_forall fun x => (norm_pow _ _).trans_le
    (pow_le_pow_left₀ (norm_nonneg _) (hB x) 2)

theorem product_slope_bound (f g : D.coreSpace) (a : Lp ℝ 2 μ)
    (b : ∀ x, |f.val x| ≤ M) (c : ∀ x, |g.val x| ≤ N) :
    D.energy (h.coreLift (h.coreProd f g)) (h.coreLift (h.coreProd f g)) ≤
      4*M^2 * ‖h.formSlope d (h.coreLift g) - a‖^2 +
      4 * (∫ x, (f.val x)^2 * (a x)^2 ∂μ) + 2*N^2 * D.energy (h.coreLift f) (h.coreLift f) := by
  let w := h.formSlope d (h.coreLift g)
  have i := sq_L2 (w-a) (Lp.coeFn_sub w a)
  rw [← h.formGamma_mass d,← h.formGamma_mass d (h.coreLift f),← i.2,
    ← integral_const_mul,← integral_const_mul,← integral_const_mul]
  have A := i.1.const_mul (4*M^2)
  have B := (weighted_integrable f a).const_mul 4
  have C := (h.formGamma_integrable d (h.coreLift f)).const_mul (2*N^2)
  erw [← integral_add A B,← integral_add (A.add B) C]
  refine integral_mono_ae (h.formGamma_integrable d _) ((A.add B).add C) ?_
  filter_upwards [h.core_product_slope d f g] with x hx
  let p := h.formSlope d (h.coreLift (h.coreProd f g)) x
  let q := h.formSlope d (h.coreLift f) x
  have m : |p| ≤ M * |w x - a x| + |f.val x| * |a x| + N * |q| := by
    apply hx.trans
    apply add_le_add _ (mul_le_mul_of_nonneg_right (c x) (abs_nonneg _))
    have j : |w x| ≤ |w x - a x| + |a x| := by simpa using abs_sub_le (w x) (a x) 0
    apply (mul_le_mul_of_nonneg_left j (abs_nonneg (f.val x))).trans
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (b x) (abs_nonneg _)) le_rfl
  change p^2 ≤ 4*M^2 * (w x - a x)^2 + 4*((f.val x)^2 * (a x)^2) + 2*N^2*q^2
  have aux (r s t : ℝ) : (r+s+t)^2 ≤ 4*r^2 + 4*s^2 + 2*t^2 := by
    nlinarith [sq_nonneg (r+s-t),sq_nonneg (r-s)]
  have t := (pow_le_pow_left₀ (abs_nonneg _) m 2).trans (aux _ _ _)
  simp only [mul_pow,sq_abs] at t
  linarith

end
end LiYau.FormData.IsDirichlet
