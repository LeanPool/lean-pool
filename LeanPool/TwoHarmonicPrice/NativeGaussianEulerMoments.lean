/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeGaussianEulerPushforward
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.HasLaw

/-! # Mean and covariance of the actual Gaussian Euler transition -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory BigOperators

namespace C201.AppendixB.Path

private theorem centeredDriver_coordinate_hasLaw {I : Type*} [Fintype I] (h : ℝ≥0) (i : I) :
    HasLaw (fun z : I → ℝ ↦ z i) (gaussianReal 0 h)
      (Measure.pi fun _ : I ↦ gaussianReal 0 h) := by
  have hi := measurePreserving_eval (fun _ : I ↦ gaussianReal 0 h) i
  exact ⟨hi.aemeasurable, hi.map_eq⟩

private theorem centeredDriver_coordinate_memLp {I : Type*} [Fintype I] (h : ℝ≥0) (i : I) :
    MemLp (fun z : I → ℝ ↦ z i) 2 (Measure.pi fun _ : I ↦ gaussianReal 0 h) :=
  (centeredDriver_coordinate_hasLaw h i).memLp (memLp_id_gaussianReal' 2 (by simp))

private theorem centeredDriver_coordinate_covariance {I : Type*} [Fintype I] [DecidableEq I]
    (h : ℝ≥0) (i j : I) :
    cov[fun z : I → ℝ ↦ z i, fun z : I → ℝ ↦ z j; Measure.pi fun _ : I ↦ gaussianReal 0 h] =
      if i = j then (h : ℝ) else 0 := by
  by_cases hij : i = j
  · subst j
    rw [ite_eq_left rfl, covariance_self (measurable_pi_apply i).aemeasurable,
      (centeredDriver_coordinate_hasLaw h i).variance_eq, variance_id_gaussianReal]
  · rw [ite_eq_right hij]
    have hIndep : iIndepFun (fun (i : I) z ↦ z i) (Measure.pi fun _ : I ↦ gaussianReal 0 h) :=
      iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)
    exact
      (hIndep.indepFun hij).covariance_eq_zero (centeredDriver_coordinate_memLp h i)
        (centeredDriver_coordinate_memLp h j)

/-- The mean of the actual signed Euler coordinate is its native drift step. -/
theorem nativeGaussianEulerStepLaw_mean {d I : Type*} [Fintype I] (sign : NativeCurrentSign)
    (β v : (d → ℝ) → d → ℝ) (σ : (d → ℝ) → d → I → ℝ) (x : d → ℝ) (h : ℝ≥0) (i : d) :
    ∫ y, y i ∂(nativeGaussianEulerStepLaw sign β v σ x h) =
      x i + (h : ℝ) * (β x i + sign.value * v x i) := by
  let P := Measure.pi fun _ : I ↦ gaussianReal 0 h
  have hTerm (j : I) : Integrable (fun z : I → ℝ ↦ σ x i j * z j) P :=
    ((centeredDriver_coordinate_memLp h j).const_mul _).integrable (by simp)
  have hSum : Integrable (fun z : I → ℝ ↦ ∑ j, σ x i j * z j) P :=
    integrable_finsetSum _ fun j _ ↦ hTerm j
  unfold nativeGaussianEulerStepLaw
  rw [integral_map (measurable_nativeSignedLiftEulerStep_driver _ _ _ _ _ _).aemeasurable
      (measurable_pi_apply i).aestronglyMeasurable]
  rw [show
      (fun z : I → ℝ ↦ nativeSignedLiftEulerStep sign β v σ x h z i) =
        (fun z ↦
          x i + (h : ℝ) * (β x i + sign.value * v x i) + Real.sqrt 2 * ∑ j, σ x i j * z j)
      by rfl]
  rw [integral_add (integrable_const _) (hSum.const_mul _), integral_const, probReal_univ,
    one_smul, integral_const_mul, integral_finsetSum _ (fun j _ ↦ hTerm j)]
  have hMean (j : I) : (∫ z, z j ∂P) = 0 := by
    rw [(centeredDriver_coordinate_hasLaw h j).integral_eq, integral_id_gaussianReal]
  simp [integral_const_mul, hMean]

/-- The full cross-covariance of the actual signed Euler transition is
2hσσᵀ, entry by entry. The two signs have the same covariance. -/
theorem nativeGaussianEulerStepLaw_covariance {d I : Type*} [Fintype I]
    (sign : NativeCurrentSign) (β v : (d → ℝ) → d → ℝ) (σ : (d → ℝ) → d → I → ℝ) (x : d → ℝ)
    (h : ℝ≥0) (i j : d) :
    cov[fun y ↦ y i, fun y ↦ y j; nativeGaussianEulerStepLaw sign β v σ x h] =
      (2 * (h : ℝ)) * ∑ k, σ x i k * σ x j k := by
  classical
  let P := Measure.pi fun _ : I ↦ gaussianReal 0 h
  let g (a : d) (k : I) (z : I → ℝ) : ℝ := σ x a k * z k
  let noise (a : d) (z : I → ℝ) : ℝ := ∑ k, g a k z
  have hTerm (a : d) (k : I) : MemLp (g a k) 2 P :=
    (centeredDriver_coordinate_memLp h k).const_mul _
  have hNoise (a : d) : Integrable (fun z ↦ Real.sqrt 2 * noise a z) P := by
    have ha : MemLp (noise a) 2 P := memLp_finsetSum _ (fun k _ ↦ hTerm a k)
    exact (ha.const_mul _).integrable (by simp)
  have hDriver (k l : I) : cov[fun z ↦ z k, fun z ↦ z l; P] = if k = l then (h : ℝ) else 0 :=
    centeredDriver_coordinate_covariance h k l
  have hCov : cov[noise i, noise j; P] = (h : ℝ) * ∑ k, σ x i k * σ x j k := by
    rw [show cov[noise i, noise j; P] = ∑ k, ∑ l, cov[g i k, g j l; P] from
        covariance_fun_sum_fun_sum (hTerm i) (hTerm j),
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.sum_eq_single k]
    · dsimp only [g]
      rw [covariance_const_mul_left, covariance_const_mul_right, hDriver, ite_eq_left rfl]
      ring
    · intro l _ hne
      dsimp only [g]
      rw [covariance_const_mul_left, covariance_const_mul_right, hDriver,
        ite_eq_right (Ne.symm hne)]
      simp
    · simp
  unfold nativeGaussianEulerStepLaw
  rw [covariance_map_fun (measurable_pi_apply i).aestronglyMeasurable
      (measurable_pi_apply j).aestronglyMeasurable
      (measurable_nativeSignedLiftEulerStep_driver _ _ _ _ _ _).aemeasurable]
  change
    cov[fun z ↦ (x i + (h : ℝ) * (β x i + sign.value * v x i)) + Real.sqrt 2 * noise i z,
        fun z ↦ (x j + (h : ℝ) * (β x j + sign.value * v x j)) + Real.sqrt 2 * noise j z; P] =
      _
  rw [covariance_const_add_left (hNoise i), covariance_const_add_right (hNoise j),
    covariance_const_mul_left, covariance_const_mul_right, hCov]
  rw [← mul_assoc (Real.sqrt 2) (Real.sqrt 2), ← pow_two,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring

end C201.AppendixB.Path
