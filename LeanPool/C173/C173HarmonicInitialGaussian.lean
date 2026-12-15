/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.C173.C173HarmonicLinearLaw
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-! # Joint Gaussian law of the native harmonic initial state -/

@[expose] public section

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace C173.RootDensity

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The full spatial vector in the native harmonic Gibbs equilibrium has
its actual multivariate Gaussian law, with covariance T times the inverse
physical stiffness. -/
theorem harmonic_gibbs_hasLaw_multivariate (M : Matrix ι ι ℝ) (hM : M.PosDef)
    {T : ℝ} (hT : 0 < T) [IsProbabilityMeasure (gibbsMeasure 0 0 M T)] :
    HasLaw (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι)
      (multivariateGaussian 0 (T • M⁻¹)) (gibbsMeasure 0 0 M T) := by
  let e : (ι → ℝ) → EuclideanSpace ℝ ι := WithLp.toLp 2
  let Q := gibbsMeasure 0 0 M T
  have he : Measurable e := WithLp.measurable_toLp _ _
  refine ⟨he.aemeasurable, ?_⟩
  apply Measure.ext_of_charFun
  funext t
  let b : ι → ℝ := WithLp.ofLp t
  have hB : (fun x : ι → ℝ ↦ ⟪e x,t⟫) = (fun x ↦ b ⬝ᵥ x) := by
    funext x
    simp [e, b, PiLp.inner_apply, dotProduct]
  have hcov : (T • M⁻¹).PosSemidef := hM.inv.posSemidef.smul hT.le
  have hvar : 0 ≤ T * (b ⬝ᵥ (M⁻¹ *ᵥ b)) := by
    exact mul_nonneg hT.le
      (by simpa only [star_trivial] using hM.inv.posSemidef.dotProduct_mulVec_nonneg b)
  have hproj := harmonic_linear_gibbs_hasLaw M hM b hT
  change charFun (Q.map e) t = charFun (multivariateGaussian 0 (T • M⁻¹)) t
  rw [charFun_map_eq_charFun_map_inner_one he.aemeasurable, hB, hproj.map_eq,
    charFun_gaussianReal, charFun_multivariateGaussian hcov, Real.coe_toNNReal _ hvar]
  simp only [Complex.ofReal_one, Complex.ofReal_zero, mul_zero, one_pow, mul_one,
    inner_zero_right, smul_mulVec, dotProduct_smul, smul_eq_mul, b]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The native harmonic realization has the same exact multivariate
Gaussian at its actual initial state. -/
theorem harmonic_native_initial_hasLaw_multivariate [IsProbabilityMeasure P]
    (M : Matrix ι ι ℝ) (hM : M.PosDef) {T : ℝ} (hT : 0 < T)
    (path : GibbsQuarticPath P M 0 0 T) :
    HasLaw (fun w ↦ WithLp.toLp 2 (path.state 0 w) : Ω → EuclideanSpace ℝ ι)
      (multivariateGaussian 0 (T • M⁻¹)) P := by
  let : IsProbabilityMeasure (gibbsMeasure 0 0 M T) := by
    rw [← path.state_initial.map_eq]
    exact (Measure.isProbabilityMeasure_map_iff path.state_initial.aemeasurable).2 inferInstance
  exact (harmonic_gibbs_hasLaw_multivariate M hM hT).comp path.state_initial

end
end C173.RootDensity
