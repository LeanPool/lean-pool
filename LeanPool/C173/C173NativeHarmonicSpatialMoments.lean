/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.C173.C173HarmonicInitialGaussian
public import LeanPool.C173.C173GaussianOccurrenceMoments

/-! # Polynomial moments of the physical harmonic equilibrium -/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace C173

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private theorem gaussian_memLp_of_polynomial_bound (μ : Measure (EuclideanSpace ℝ ι)) [IsGaussian μ]
    {f : EuclideanSpace ℝ ι → ℝ} (hf : Measurable f) {c : ℝ} (d n : ℕ) (hn : n ≠ 0)
    (hbound : ∀ z, ‖f z‖ ≤ c * (1 + ‖z‖) ^ d) : MemLp f n μ := by
  have hn₀ : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn
  apply (integrable_norm_rpow_iff hf.aestronglyMeasurable hn₀ (by simp)).1
  simp only [ENNReal.toReal_natCast, Real.rpow_natCast]
  have hM := (gaussian_radial_polynomial_exp_integrable μ (d*n) 0).const_mul (c^n)
  refine hM.mono' (hf.norm.pow_const n).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z ↦ ?_)
  simp only [norm_pow, norm_norm, zero_mul, Real.exp_zero, mul_one]
  calc
    _ ≤ (c * (1 + ‖z‖)^d)^n := pow_le_pow_left₀ (norm_nonneg _) (hbound z) n
    _ = _ := by rw [mul_pow, pow_mul]

omit [DecidableEq ι] in
/-- A physical spatial observable of polynomial growth has every positive
integer moment under the actual harmonic Gibbs start. -/
theorem harmonic_gibbs_memLp_of_polynomial_bound (K : Matrix ι ι ℝ) (hK : K.PosDef)
    {T : ℝ} (hT : 0 < T) [IsProbabilityMeasure (gibbsMeasure 0 0 K T)]
    {F : (ι → ℝ) → ℝ} (hF : Measurable F) {c : ℝ} (d n : ℕ) (hn : n ≠ 0)
    (hbound : ∀ z : EuclideanSpace ℝ ι, ‖F (WithLp.ofLp z)‖ ≤ c * (1 + ‖z‖)^d) :
    MemLp F n (gibbsMeasure 0 0 K T) := by
  classical
  let f : EuclideanSpace ℝ ι → ℝ := F ∘ WithLp.ofLp
  have hf : Measurable f := hF.comp (WithLp.measurable_ofLp _ _)
  have hGaussian : MemLp f n (multivariateGaussian 0 (T • K⁻¹)) :=
    gaussian_memLp_of_polynomial_bound _ hf d n hn hbound
  have hLaw := RootDensity.harmonic_gibbs_hasLaw_multivariate K hK hT
  have hComp : f ∘ (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι) = F := by
    funext x
    simp only [f, Function.comp_apply]
  have h := hLaw.memLp_comp hGaussian
  rw [hComp] at h
  exact h

omit [DecidableEq ι] in
/-- Every power of a physical site coordinate has all positive integer Gibbs moments. -/
theorem harmonic_gibbs_coordinate_pow_memLp (K : Matrix ι ι ℝ) (hK : K.PosDef)
    {T : ℝ} (hT : 0 < T) [IsProbabilityMeasure (gibbsMeasure 0 0 K T)]
    (i : ι) (p n : ℕ) (hn : n ≠ 0) :
    MemLp (fun x : ι → ℝ ↦ (x i)^p) n (gibbsMeasure 0 0 K T) := by
  classical
  refine harmonic_gibbs_memLp_of_polynomial_bound K hK hT ((measurable_pi_apply i).pow_const p)
    (c := 1) p n hn (fun z ↦ ?_)
  simp only [one_mul, norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) ((PiLp.norm_apply_le z i).trans (by linarith)) p

omit [DecidableEq ι] in
/-- The cubic site factor paired with the literal harmonic force has all
positive integer Gibbs moments. -/
theorem harmonic_gibbs_coordinate_cube_force_memLp (K : Matrix ι ι ℝ) (hK : K.PosDef)
    {T : ℝ} (hT : 0 < T) [IsProbabilityMeasure (gibbsMeasure 0 0 K T)]
    (i : ι) (n : ℕ) (hn : n ≠ 0) :
    MemLp (fun x : ι → ℝ ↦ (x i)^3 * quarticForce K 0 0 x i) n (gibbsMeasure 0 0 K T) := by
  classical
  have hMeas : Measurable (fun x : ι → ℝ ↦ (x i)^3 * quarticForce K 0 0 x i) := by
    simp only [quarticForce, Pi.zero_apply, zero_mul, add_zero]
    exact ((measurable_pi_apply i).pow_const 3).mul
      (Finset.measurable_fun_sum _ fun j _ ↦ (measurable_pi_apply j).const_mul _)
  refine harmonic_gibbs_memLp_of_polynomial_bound K hK hT hMeas
    (c := ∑ j, ‖K i j‖) 4 n hn (fun z ↦ ?_)
  have hzi (j : ι) : ‖z j‖ ≤ 1 + ‖z‖ := (PiLp.norm_apply_le z j).trans (by linarith)
  have hf : ‖∑ j, K i j * z j‖ ≤ (∑ j, ‖K i j‖) * (1 + ‖z‖) := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hzi j) (norm_nonneg _)
  simp only [quarticForce, Pi.zero_apply, zero_mul, add_zero, norm_mul, norm_pow]
  refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hzi i) 3) hf
    (norm_nonneg _) (by positivity)).trans ?_
  rw [show (1 + ‖z‖)^4 = (1 + ‖z‖)^3 * (1 + ‖z‖) by ring]
  exact le_of_eq (by ring)

end
end C173
