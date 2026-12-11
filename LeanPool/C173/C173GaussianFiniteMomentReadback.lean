/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.C173.C173NativeGaussianWick
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-! # Gaussian occurrence moments from native means and covariances -/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace C173

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {ι : Type} [Fintype ι] [DecidableEq ι]
variable {P : Measure Ω}

/-- For any finite native Gaussian vector, the law read from its actual
coordinate means and covariance is the exact multivariate Gaussian law. -/
theorem gaussian_finite_law_from_moments {X : Ω → ι → ℝ} (hX : HasGaussianLaw X P) :
    let m := WithLp.toLp 2 (fun i ↦ ∫ w, X w i ∂P)
    let S : Matrix ι ι ℝ := fun i j ↦ cov[fun w ↦ X w i, fun w ↦ X w j; P]
    S.PosSemidef ∧ HasLaw (fun w ↦ WithLp.toLp 2 (X w)) (multivariateGaussian m S) P := by
  let : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let m : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i ↦ ∫ w, X w i ∂P)
  let S : Matrix ι ι ℝ := fun i j ↦ cov[fun w ↦ X w i, fun w ↦ X w j; P]
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)).symm
  let X₀ := fun w ↦ WithLp.toLp 2 (X w)
  have hG : HasGaussianLaw X₀ P := hX.map_equiv_fun e
  have hDep (v : EuclideanSpace ℝ ι) (w : Ω) :
      ⟪v, X₀ w⟫ = ∑ i, v i * X w i := by
    simp [X₀, PiLp.inner_apply, mul_comm]
  have hVar (v : EuclideanSpace ℝ ι) :
      Var[fun w ↦ ⟪v, X₀ w⟫; P] = v ⬝ᵥ (S *ᵥ v) := by
    simp_rw [hDep]
    rw [variance_fun_sum fun j ↦ (hX.eval j).memLp_two.const_mul (v j)]
    simp only [dotProduct, mulVec, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [covariance_const_mul_left, covariance_const_mul_right]
    unfold S
    ring
  have hMean (v : EuclideanSpace ℝ ι) :
      (∫ w, ⟪v, X₀ w⟫ ∂P) = ⟪v,m⟫ := by
    simp_rw [hDep]
    rw [integral_finsetSum _ (fun i _ ↦ ((hX.eval i).integrable.const_mul (v i)))]
    simp_rw [integral_const_mul]
    simp [m, PiLp.inner_apply, mul_comm]
  have hS : S.PosSemidef := by
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    · apply Matrix.isHermitian_iff_isSymm.mpr
      exact Matrix.IsSymm.ext fun i j ↦ covariance_comm _ _
    · intro u
      simpa only [star_trivial, WithLp.ofLp_toLp] using
        (hVar (WithLp.toLp 2 u)).symm ▸ (variance_nonneg (fun w ↦ ⟪WithLp.toLp 2 u, X₀ w⟫) P)
  change S.PosSemidef ∧ HasLaw X₀ (multivariateGaussian m S) P
  refine ⟨hS, hG.aemeasurable, Measure.ext_of_charFun ?_⟩
  funext v
  rw [hG.charFun_map_eq, hMean, hVar, charFun_multivariateGaussian hS]

omit [Fintype ι] [DecidableEq ι] in
/-- The actual native product integral is the verified Wick polynomial in
the actual moments. This transports the recurrence to the physical law. -/
theorem gaussian_native_occurrence_eq_wick [Finite ι] {X : Ω → ι → ℝ}
    (hX : HasGaussianLaw X P) (xs : List ι) :
    let m := fun i ↦ ∫ w, X w i ∂P
    let S : Matrix ι ι ℝ := fun i j ↦ cov[fun w ↦ X w i, fun w ↦ X w j; P]
    (∫ w, Call29.occurrenceProduct (X w) xs ∂P) = Call17.wickFuel m S xs.length xs := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  dsimp only
  obtain ⟨hS, hLaw⟩ := gaussian_finite_law_from_moments hX
  have hf : Measurable (fun x : EuclideanSpace ℝ ι ↦ Call29.occurrenceProduct (fun i ↦ x i) xs) :=
    measurable_occurrence (fun i ↦ (measurable_pi_apply i).comp (WithLp.measurable_ofLp _ _)) xs
  have h := hLaw.integral_comp hf.aestronglyMeasurable
  exact h.trans (gaussian_occurrence_moment_eq_wick _ hS xs)

end
end C173
