/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Exact Gaussian law of the labeled continuum limit -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace Topology

namespace C173

noncomputable section

variable {Ω J : Type*} [MeasurableSpace Ω] [Fintype J] [DecidableEq J]
variable {P : Measure Ω} [IsProbabilityMeasure P]

/-- A pointwise a.e. limit of centered Gaussian vectors has the exact
Gaussian law of the limiting directional variances. This also handles
singular covariance matrices and repeated evaluation labels. -/
theorem gaussian_hasLaw_of_ae_of_directionalVariance
    {X : ℕ → Ω → EuclideanSpace ℝ J} {Y : Ω → EuclideanSpace ℝ J}
    {S : Matrix J J ℝ} (hS : S.PosSemidef) (hX : ∀ n, HasGaussianLaw (X n) P)
    (hY : AEMeasurable Y P)
    (hlim : ∀ᵐ w ∂P, Tendsto (fun n ↦ X n w) atTop (𝓝 (Y w)))
    (hmean : ∀ n (v : EuclideanSpace ℝ J), (∫ w, ⟪v, X n w⟫ ∂P) = 0)
    (hvariance : ∀ v : EuclideanSpace ℝ J, Tendsto
      (fun n ↦ Var[fun w ↦ ⟪v, X n w⟫; P]) atTop
      (𝓝 (dotProduct (WithLp.ofLp v) (S.mulVec (WithLp.ofLp v))))) :
    HasLaw Y (multivariateGaussian 0 S) P := by
  refine ⟨hY, Measure.ext_of_charFun ?_⟩
  funext v
  let f : EuclideanSpace ℝ J → ℂ := fun x ↦ Complex.exp ((⟪x, v⟫ : ℝ) * Complex.I)
  have hf : Continuous f := by unfold f; fun_prop
  have hFun {Z : Ω → EuclideanSpace ℝ J} (hZ : AEMeasurable Z P) :
      charFun (P.map Z) v = ∫ w, f (Z w) ∂P := by
    rw [charFun_apply, integral_map hZ hf.aestronglyMeasurable]
  have h1 : Tendsto (fun n ↦ charFun (P.map (X n)) v) atTop (𝓝 (charFun (P.map Y) v)) := by
    simp_rw [hFun (hX _).aemeasurable]
    rw [hFun hY]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ 1)
      (fun n ↦ hf.measurable.comp_aemeasurable (hX n).aemeasurable |>.aestronglyMeasurable)
      (integrable_const _) (fun n ↦ Filter.Eventually.of_forall fun w ↦ ?_) ?_
    · exact (Complex.norm_exp_ofReal_mul_I _).le
    · filter_upwards [hlim] with w hw
      exact (hf.tendsto _).comp hw
  have h2 : Tendsto (fun n ↦ charFun (P.map (X n)) v) atTop
      (𝓝 (charFun (multivariateGaussian 0 S) v)) := by
    have hV := Complex.continuous_ofReal.continuousAt.tendsto.comp (hvariance v)
    simp_rw [(hX _).charFun_map_eq, hmean, Complex.ofReal_zero, zero_mul, zero_sub]
    rw [charFun_multivariateGaussian hS]
    simpa only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, Function.comp_def] using
      Complex.continuous_exp.continuousAt.tendsto.comp (hV.div_const (2 : ℂ)).neg
  exact tendsto_nhds_unique h1 h2

end
end C173
