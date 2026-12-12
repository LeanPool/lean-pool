/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.C173.C173HarmonicInitialGaussian
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-! # Bright and dark splitting of the actual harmonic initial law -/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory

namespace C173.RootDensity

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The scalar unweighted readout of a spatial vector. -/
def initialBright (x : ι → ℝ) : ℝ := ∑ i, x i

/-- The centered spatial residual after the uniform component is removed. -/
def initialDark (x : ι → ℝ) (j : ι) : ℝ :=
  x j - (Fintype.card ι : ℝ)⁻¹ * initialBright x

private theorem harmonicGraphMatrix_inv_mulVec_one (G : SimpleGraph ι) [DecidableRel G.Adj]
    {α κ : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ) :
    (harmonicGraphMatrix G α κ)⁻¹ *ᵥ (1 : ι → ℝ) = α⁻¹ • 1 := by
  let M := harmonicGraphMatrix G α κ
  have hdet : IsUnit M.det :=
    isUnit_iff_ne_zero.2 (harmonicGraphMatrix_posDef G hα hκ).det_pos.ne'
  have hRow : M *ᵥ (1 : ι → ℝ) = α • 1 := by
    ext i
    simpa [M, Matrix.mulVec, dotProduct] using harmonicGraphMatrix_row G α κ i
  have hRight : M *ᵥ (α⁻¹ • (1 : ι → ℝ)) = 1 := by
    rw [mulVec_smul, hRow, smul_smul, inv_mul_cancel₀ hα.ne', one_smul]
  change M⁻¹ *ᵥ (1 : ι → ℝ) = α⁻¹ • 1
  calc
    _ = M⁻¹ *ᵥ (M *ᵥ (α⁻¹ • (1 : ι → ℝ))) := congrArg (M⁻¹ *ᵥ ·) hRight.symm
    _ = _ := by rw [mulVec_mulVec, M.nonsing_inv_mul hdet, one_mulVec]

/-- The physical harmonic covariance has the constant row sum `T / α`. -/
theorem harmonicGraphMatrix_covariance_row (G : SimpleGraph ι) [DecidableRel G.Adj]
    {α κ T : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ) (i : ι) :
    ∑ j, (T • (harmonicGraphMatrix G α κ)⁻¹) i j = T / α := by
  have h := congrFun (harmonicGraphMatrix_inv_mulVec_one G hα hκ) i
  simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, Pi.smul_apply, smul_eq_mul] at h
  change ∑ j, T * (harmonicGraphMatrix G α κ)⁻¹ i j = T / α
  rw [← Finset.mul_sum, h, div_eq_mul_inv]

/-- The exact joint Gaussian bright/dark split for a constant covariance row sum.
The residual covariance loses only the rank-one uniform component. -/
theorem gaussian_initial_split [Nonempty ι] [IsProbabilityMeasure P] {X : Ω → ι → ℝ}
    {S : Matrix ι ι ℝ} {v : ℝ} (hS : S.PosSemidef)
    (hrow : ∀ i, ∑ j, S i j = v)
    (hX : HasLaw (fun w ↦ WithLp.toLp 2 (X w)) (multivariateGaussian 0 S) P) :
    HasGaussianLaw (fun w ↦ (initialBright (X w), initialDark (X w))) P ∧
      IndepFun (fun w ↦ initialBright (X w)) (fun w ↦ initialDark (X w)) P ∧
      (∀ i j, cov[fun w ↦ initialDark (X w) i, fun w ↦ initialDark (X w) j; P] =
        S i j - v / (Fintype.card ι : ℝ)) := by
  let Y : Ω → ℝ := fun w ↦ initialBright (X w)
  let U : Ω → ι → ℝ := fun w ↦ initialDark (X w)
  let c : ℝ := (Fintype.card ι : ℝ)⁻¹
  let B : (ι → ℝ) →L[ℝ] ℝ := ∑ j, ContinuousLinearMap.proj j
  let D : (ι → ℝ) →L[ℝ] (ι → ℝ) :=
    ContinuousLinearMap.pi fun j ↦ ContinuousLinearMap.proj j - c • B
  have hGX : HasGaussianLaw X P := by
    have h := hX.hasGaussianLaw.map_equiv_fun (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ))
    exact h
  have hB (x : ι → ℝ) : B x = initialBright x := by simp [B, initialBright]
  have hD (x : ι → ℝ) : D x = initialDark x := by
    ext j
    simp [D, initialDark, hB, c]
  have hGauss : HasGaussianLaw (fun w ↦ (Y w, U w)) P := by
    simpa [Y, U, hB, hD] using hGX.map_fun (B.prod D)
  have hPair : HasGaussianLaw (fun w ↦ (fun _ : Unit ↦ Y w, U w)) P := by
    let C : (ι → ℝ) →L[ℝ] (Unit → ℝ) := ContinuousLinearMap.pi fun _ ↦ B
    simpa [C, Y, U, hB, hD] using hGX.map_fun (C.prod D)
  have hLp (i : ι) : MemLp (fun w ↦ X w i) 2 P := (hGX.eval i).memLp_two
  have hYLp : MemLp Y 2 P := hGauss.fst.memLp_two
  have hEntry (i j : ι) : cov[fun w ↦ X w i, fun w ↦ X w j; P] = S i j := by
    rw [← covariance_eval_multivariateGaussian hS (μ := 0) i j, ← hX.map_eq,
      covariance_map_fun (by fun_prop) (by fun_prop) hX.aemeasurable]
  have hCol (i : ι) : ∑ j, S j i = v := by
    simpa only [fun j ↦ hS.isHermitian.isSymm.apply j i] using hrow i
  have hXY (i : ι) : cov[fun w ↦ X w i, Y; P] = v := by
    simp only [Y, initialBright, covariance_fun_sum_right hLp (hLp i), hEntry, hrow]
  have hYX (i : ι) : cov[Y, fun w ↦ X w i; P] = v := by
    simp only [Y, initialBright, covariance_fun_sum_left hLp (hLp i), hEntry, hCol]
  have hYY : cov[Y, Y; P] = (Fintype.card ι : ℝ) * v := by
    conv_lhs => congr; rw [show Y = (fun w ↦ ∑ i, X w i) from rfl]
    rw [covariance_fun_sum_left hLp hYLp]
    simp [hXY]
  have hc : c * ((Fintype.card ι : ℝ) * v) = v := by
    have hN : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    rw [← mul_assoc, inv_mul_cancel₀ hN, one_mul]
  have hUY (j : ι) : cov[Y, fun w ↦ U w j; P] = 0 := by
    change cov[Y, fun w ↦ X w j - c * Y w; P] = 0
    rw [covariance_fun_sub_right hYLp (hLp j) (hYLp.const_mul c),
      covariance_const_mul_right, hYX, hYY, hc, sub_self]
  refine ⟨hGauss, ?_, ?_⟩
  · exact (hPair.indepFun_of_covariance_eval fun _ j ↦ hUY j).comp
      (measurable_pi_apply ()) measurable_id
  · intro i j
    change cov[fun w ↦ X w i - c * Y w, fun w ↦ U w j; P] =
      S i j - v / (Fintype.card ι : ℝ)
    have hULp : MemLp (fun w ↦ U w j) 2 P := (hGauss.snd.eval j).memLp_two
    rw [covariance_fun_sub_left (hLp i) (hYLp.const_mul c) hULp,
      covariance_const_mul_left, hUY, mul_zero, sub_zero]
    change cov[fun w ↦ X w i, fun w ↦ X w j - c * Y w; P] = _
    rw [covariance_fun_sub_right (hLp i) (hLp j) (hYLp.const_mul c),
      covariance_const_mul_right, hEntry, hXY, div_eq_mul_inv, mul_comm c v]

/-- The actual harmonic graph path starts with independent unweighted scalar
readout and dark Gaussian vector, with the exact physical covariance. -/
theorem harmonic_native_initial_split [Nonempty ι] [IsProbabilityMeasure P]
    (G : SimpleGraph ι) [DecidableRel G.Adj] {α κ T : ℝ}
    (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
    (path : GibbsQuarticPath P (harmonicGraphMatrix G α κ) 0 0 T) :
    HasGaussianLaw (fun w ↦ (initialBright (path.state 0 w), initialDark (path.state 0 w))) P ∧
      IndepFun (fun w ↦ initialBright (path.state 0 w)) (fun w ↦ initialDark (path.state 0 w)) P ∧
      (∀ i j, cov[fun w ↦ initialDark (path.state 0 w) i,
        fun w ↦ initialDark (path.state 0 w) j; P] =
        T * (harmonicGraphMatrix G α κ)⁻¹ i j - (T / α) / (Fintype.card ι : ℝ)) := by
  let M := harmonicGraphMatrix G α κ
  have hM := harmonicGraphMatrix_posDef G hα hκ
  exact gaussian_initial_split (hM.inv.posSemidef.smul hT.le)
    (harmonicGraphMatrix_covariance_row G hα hκ)
    (harmonic_native_initial_hasLaw_multivariate M hM hT path)

end
end C173.RootDensity
