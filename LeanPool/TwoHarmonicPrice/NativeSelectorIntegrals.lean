/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeSelectorCoefficients
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Topology.Instances.Matrix

/-! # Selector density, visible mobility and entropy on the actual product measure -/

@[expose] public section

noncomputable section

open Matrix MeasureTheory Set

namespace C201.AppendixB.Selector

/-- Normalized length on the representative interval of the period-one circle. -/
def selectorIntervalHaar : Measure ℝ :=
  volume.restrict (Ioc 0 1)

instance : IsProbabilityMeasure selectorIntervalHaar := by
  constructor
  change (volume.restrict (Ioc (0 : ℝ) 1)) univ = 1
  rw [Measure.restrict_apply_univ, Real.volume_Ioc]
  norm_num

namespace SelectorData

variable {ι n : Type*} [Fintype ι] [Fintype n] (D : SelectorData ι n)

private theorem c_integrable (i : ι) : Integrable (D.c i) selectorIntervalHaar :=
  ((D.c_smooth i).continuous.intervalIntegrable 0 1).1

theorem c_haar_integral (i : ι) : (∫ s, D.c i s ∂selectorIntervalHaar) = D.weight i := by
  simpa only [selectorIntervalHaar, intervalIntegral.integral_of_le zero_le_one] using
    D.c_integral i

/-- Exact horizontal integral at each selector coordinate. Finite smooth
partitions of prescribed means `d_i` can be reused across the weight disk. -/
theorem density_selector_marginal (μ : Measure (n → ℝ)) (hρi : ∀ i, Integrable (D.rho i) μ)
    (hρ : ∀ i, (∫ y, D.rho i y ∂μ) = 1) (s : ℝ) : (∫ y, D.density (y, s) ∂μ) = ∑ i, D.c i s := by
  change (∫ y, ∑ i, D.c i s * D.rho i y ∂μ) = _
  rw [integral_finsetSum _ (fun i _ ↦ (hρi i).const_mul (D.c i s))]
  simp only [integral_const_mul, hρ, mul_one]

/-- In the manuscript's equal-width-mean choice `d_i = λ_i`, the actual
selector marginal is uniform. -/
theorem density_selector_marginal_eq_one (μ : Measure (n → ℝ))
    (hρi : ∀ i, Integrable (D.rho i) μ) (hρ : ∀ i, (∫ y, D.rho i y ∂μ) = 1)
    (hd : ∀ i, (∫ s in 0..1, D.patch i s) = D.weight i) (s : ℝ) :
    (∫ y, D.density (y, s) ∂μ) = 1 := by
  rw [D.density_selector_marginal μ hρi hρ]
  have hc (i : ι) : D.c i s = D.patch i s := by
    unfold c
    rw [hd i, div_self (D.weight_pos i).ne', one_mul]
  simpa only [hc] using D.patch_sum s

/-- The physical joint density integrates to one for the actual product of
horizontal torus reference measure and selector length. -/
theorem density_integral (μ : Measure (n → ℝ)) [IsProbabilityMeasure μ]
    (hρi : ∀ i, Integrable (D.rho i) μ) (hρ : ∀ i, (∫ y, D.rho i y ∂μ) = 1) :
    (∫ x, D.density x ∂(μ.prod selectorIntervalHaar)) = 1 := by
  have heq (x : (n → ℝ) × ℝ) : D.density x = ∑ i, D.rho i x.1 * D.c i x.2 := by
    simp only [density, mul_comm]
  simp_rw [heq]
  rw [integral_finsetSum _ (fun i _ ↦ (hρi i).mul_prod (D.c_integrable i))]
  simp only [integral_prod_mul, hρ, D.c_haar_integral, one_mul, D.weight_sum]

/-- Each diagonal value shared by the input mobility densities is preserved
exactly under the stationary mixture, including the visible entry `m`. -/
theorem visible_mobility_integral (μ : Measure (n → ℝ)) [IsProbabilityMeasure μ] (j : n)
    (m : ℝ) (hA : ∀ i, D.A i j j = m) :
    (∫ x, D.density x * D.mobility x (Sum.inl j) (Sum.inl j) ∂(μ.prod selectorIntervalHaar)) =
      m := by
  have heq (x : (n → ℝ) × ℝ) :
    D.density x * D.mobility x (Sum.inl j) (Sum.inl j) = m * ∑ i, D.c i x.2 := by
    have H :=
      congrArg (fun A : Matrix (n ⊕ Unit) (n ⊕ Unit) ℝ ↦ A (Sum.inl j) (Sum.inl j))
        (D.density_mul_mobility x)
    rw [show
        D.density x * D.mobility x (Sum.inl j) (Sum.inl j) =
          (mixedMatrix (fun i ↦ D.c i x.2) D.A) j j
        from H]
    simp only [mixedMatrix, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hA,
      Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ ↦ mul_comm _ _)
  simp_rw [heq]
  rw [integral_prod_mul (fun _ : n → ℝ => m) (fun s => ∑ i, D.c i s), integral_const]
  have hs : (∫ s, ∑ i, D.c i s ∂selectorIntervalHaar) = 1 := by
    rw [integral_finsetSum _ (fun i _ ↦ D.c_integrable i)]
    simp only [D.c_haar_integral, D.weight_sum]
  rw [hs]
  simp [measureReal_def]

variable [DecidableEq n]

private theorem mixture_cost_continuous :
    Continuous
      (fun s ↦
        fluxCost (mixedMatrix (fun i ↦ D.c i s) D.A) (mixedFlux (fun i ↦ D.c i s) D.J)) := by
  let A : ℝ → Matrix n n ℝ := fun s ↦ mixedMatrix (fun i ↦ D.c i s) D.A
  let J : ℝ → n → ℝ := fun s ↦ mixedFlux (fun i ↦ D.c i s) D.J
  have ha : Continuous A := by
    apply continuous_matrix
    intro i j
    simp only [A, mixedMatrix, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact continuous_finsetSum _ (fun k _ ↦ (D.c_smooth k).continuous.mul continuous_const)
  have hj : Continuous J := by
    apply continuous_pi
    intro i
    simp only [J, mixedFlux, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact continuous_finsetSum _ (fun k _ ↦ (D.c_smooth k).continuous.mul continuous_const)
  have hdet (s : ℝ) : (A s).det ≠ 0 :=
    (mixedMatrix_posDef D.A (fun i ↦ D.c_nonneg i s) (D.c_sum_pos s) D.A_posDef).det_pos.ne'
  have hinv : Continuous (fun s ↦ (A s)⁻¹) := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv]
    exact (ha.matrix_det.inv₀ hdet).smul ha.matrix_adjugate
  exact hj.dotProduct (hinv.matrix_mulVec hj)

/-- The true integrated density-weighted entropy cost of the smooth
strictly elliptic selector is bounded by the finite weighted cell cost. -/
theorem integrated_entropy_le (μ : Measure (n → ℝ)) [IsProbabilityMeasure μ] :
    (∫ x,
        D.density x * fluxCost (D.mobility x) (D.current x) ∂(μ.prod selectorIntervalHaar)) ≤
      ∑ i, D.weight i * fluxCost (D.A i) (D.J i) := by
  simp_rw [D.density_mul_current_energy]
  rw [integral_fun_snd
      (fun s =>
        fluxCost (mixedMatrix (fun i => D.c i s) D.A) (mixedFlux (fun i => D.c i s) D.J)),
    show μ.real univ = 1 by simp [measureReal_def], one_smul,
    show ∀ f : ℝ → ℝ, (∫ s, f s ∂selectorIntervalHaar) = ∫ s in 0..1, f s by
      intro f
      rw [selectorIntervalHaar, intervalIntegral.integral_of_le zero_le_one]]
  have hcont : Continuous (fun s ↦ ∑ i, D.c i s * fluxCost (D.A i) (D.J i)) :=
    continuous_finsetSum _ (fun i _ ↦ (D.c_smooth i).continuous.mul continuous_const)
  calc
    _ ≤ ∫ s in 0..1, ∑ i, D.c i s * fluxCost (D.A i) (D.J i) := by
      apply
        intervalIntegral.integral_mono_on zero_le_one
          (D.mixture_cost_continuous.intervalIntegrable 0 1) (hcont.intervalIntegrable 0 1)
      exact fun s _ ↦
        mixedFluxCost_le (fun i ↦ D.c i s) D.A D.J (fun i ↦ D.c_nonneg i s) (D.c_sum_pos s)
          D.A_posDef
    _ = _ := by
      erw [intervalIntegral.integral_finsetSum (s := Finset.univ)
          (fun i _ ↦
            ((D.c_smooth i).continuous.mul
                  (continuous_const (y := fluxCost (D.A i) (D.J i)))).intervalIntegrable
              0 1)]
      apply Finset.sum_congr rfl
      intro i _
      change (∫ s in (0 : ℝ)..1, D.c i s * fluxCost (D.A i) (D.J i)) = _
      rw [intervalIntegral.integral_mul_const, D.c_integral]

end SelectorData
end C201.AppendixB.Selector
