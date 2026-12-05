/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Extend a weak coordinate identity by testing against a fixed smooth function
whose three relevant pairings are integrable. -/

@[expose] public section

open Filter MeasureTheory
open scoped ContDiff Topology

namespace C187

private theorem tendsto_integral_mul_cutoff {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {a : X → ℝ}
    (ha : Integrable a μ) (b : ℕ → X → ℝ) (c : ℝ)
    (hb : ∀ n, AEStronglyMeasurable (b n) μ) (C : ℝ)
    (hB : ∀ n x, ‖b n x‖ ≤ C)
    (hlim : ∀ x, Tendsto (fun n ↦ b n x) atTop (𝓝 c)) :
    Tendsto (fun n ↦ ∫ x, a x * b n x ∂μ) atTop (𝓝 (∫ x, a x * c ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖a x‖ * C)
    (fun n ↦ ha.aestronglyMeasurable.mul (hb n)) (ha.norm.mul_const C) ?_ ?_
  · intro n
    exact ae_of_all _ fun x ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hB n x) (norm_nonneg _)
  · exact ae_of_all _ fun x ↦ (hlim x).const_mul (a x)

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]

/-- The compact support condition can be dropped for a single smooth test whose
mass and derivative pairings with the weak derivative data are integrable. -/
theorem weakDirection_test_smooth {μ : Measure X} {u D : X → ℝ} (v : X)
    (hw : ∀ ψ : X → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      (∫ x, u x * fderiv ℝ ψ x v ∂μ) = -(∫ x, D x * ψ x ∂μ))
    {φ : X → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (huφ : Integrable (fun x ↦ u x * φ x) μ)
    (huφ' : Integrable (fun x ↦ u x * fderiv ℝ φ x v) μ)
    (hDφ : Integrable (fun x ↦ D x * φ x) μ) :
    (∫ x, u x * fderiv ℝ φ x v ∂μ) = -(∫ x, D x * φ x ∂μ) := by
  let β : ContDiffBump (0 : X) := ⟨1, 2, one_pos, one_lt_two⟩
  let r : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  let χ : ℕ → X → ℝ := fun n x ↦ β (r n • x)
  let χ' : ℕ → X → ℝ := fun n x ↦ fderiv ℝ (χ n) x v
  have hr : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hr_pos (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  have hr_le (n : ℕ) : r n ≤ 1 := by
    dsimp [r]
    apply (div_le_iff₀ (by positivity)).2
    rw [one_mul]
    exact le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hs (n : ℕ) : ContDiff ℝ ∞ (χ n) := β.contDiff.comp (contDiff_const_smul _)
  have hc (n : ℕ) : HasCompactSupport (χ n) :=
    β.hasCompactSupport.comp_smul (hr_pos n).ne'
  obtain ⟨C, hC, hbound⟩ := β.hasCompactSupport.exists_bound_iteratedFDeriv β.contDiff 1
  have hβ' (x : X) : ‖fderiv ℝ (β : X → ℝ) x‖ ≤ C := by
    have hh := hbound 1 le_rfl x
    rwa [norm_iteratedFDeriv_one] at hh
  have hχ' (n : ℕ) (x : X) :
      χ' n x = r n * fderiv ℝ (β : X → ℝ) (r n • x) v := by
    change fderiv ℝ (fun y ↦ β (r n • y)) x v = _
    rw [fderiv_comp_smul, smul_apply, smul_eq_mul]
  have hsmall (n : ℕ) (x : X) : ‖χ' n x‖ ≤ r n * (C * ‖v‖) := by
    rw [hχ', norm_mul, Real.norm_of_nonneg (hr_pos n).le]
    exact mul_le_mul_of_nonneg_left
      (((fderiv ℝ (β : X → ℝ) (r n • x)).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (hβ' _) (norm_nonneg _))) (hr_pos n).le
  have hBd (n : ℕ) (x : X) : ‖χ' n x‖ ≤ C * ‖v‖ := by
    simpa only [one_mul] using
      (hsmall n x).trans (mul_le_mul_of_nonneg_right (hr_le n) (by positivity))
  have hBv (n : ℕ) (x : X) : ‖χ n x‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (β.nonneg' _)]
    exact β.le_one
  have hlim (x : X) : Tendsto (fun n ↦ χ n x) atTop (𝓝 1) := by
    have hv := hr.smul (tendsto_const_nhds (x := x) (f := atTop))
    have hh := β.continuous.continuousAt.tendsto.comp hv
    simpa only [Function.comp_def, zero_smul, β.one_of_mem_closedBall
        (Metric.mem_closedBall_self β.rIn_pos.le)]
      using hh
  have hlim' (x : X) : Tendsto (fun n ↦ χ' n x) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero (fun n ↦ norm_nonneg _) (fun n ↦ hsmall n x) ?_
    simpa only [zero_mul] using hr.mul_const (C * ‖v‖)
  have hmeas (n : ℕ) : AEStronglyMeasurable (χ n) μ :=
    (hs n).continuous.aestronglyMeasurable
  have hcont' (n : ℕ) : Continuous (χ' n) :=
    ((hs n).continuous_fderiv (by simp)).clm_apply continuous_const
  have hL := tendsto_integral_mul_cutoff huφ' χ 1 hmeas 1 hBv hlim
  have hE := tendsto_integral_mul_cutoff huφ χ' 0
    (fun n ↦ (hcont' n).aestronglyMeasurable) (C * ‖v‖) hBd hlim'
  have hR := tendsto_integral_mul_cutoff hDφ χ 1 hmeas 1 hBv hlim
  have hin {a b : X → ℝ} {B : ℝ} (ha : Integrable a μ)
      (hb : AEStronglyMeasurable b μ) (hh : ∀ x, ‖b x‖ ≤ B) :
      Integrable (fun x ↦ a x * b x) μ := by
    refine (ha.norm.mul_const B).mono' (ha.aestronglyMeasurable.mul hb) ?_
    exact ae_of_all _ fun x ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hh x) (norm_nonneg _)
  have hseq (n : ℕ) :
      (∫ x, (u x * fderiv ℝ φ x v) * χ n x ∂μ) +
        (∫ x, (u x * φ x) * χ' n x ∂μ) = -(∫ x, (D x * φ x) * χ n x ∂μ) := by
    have hw' := hw (fun x ↦ φ x * χ n x) (hφ.mul (hs n)) (hc n).mul_left
    have hsplit : (fun x ↦ u x * fderiv ℝ (fun y ↦ φ y * χ n y) x v) =
        fun x ↦ (u x * fderiv ℝ φ x v) * χ n x + (u x * φ x) * χ' n x := by
      funext x
      rw [fderiv_fun_mul (hφ.differentiable (by simp) x) ((hs n).differentiable (by simp) x),
        add_apply, smul_apply,
        smul_apply, smul_eq_mul, smul_eq_mul]
      change u x * (φ x * χ' n x + χ n x * fderiv ℝ φ x v) = _
      ring
    rw [hsplit, integral_add (hin huφ' (hmeas n) (hBv n))
      (hin huφ (hcont' n).aestronglyMeasurable (hBd n))] at hw'
    simpa only [mul_assoc] using hw'
  have hLL := hL.add hE
  have hRR := hR.neg
  simp only [mul_one, mul_zero, integral_zero, add_zero] at hLL hRR
  exact tendsto_nhds_unique hLL (hRR.congr fun n ↦ (hseq n).symm)


end C187
