/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeGaussianProductEntropy
public import LeanPool.TwoHarmonicPrice.NativeSignedLiftEuler

/-! # Common affine pushforward for the two signed Euler laws -/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal BigOperators

namespace C201.AppendixB.Path

theorem measurable_nativeSignedLiftEulerStep_driver {d I : Type*} [Fintype I]
    (sign : NativeCurrentSign) (β v : (d → ℝ) → d → ℝ) (σ : (d → ℝ) → d → I → ℝ) (x : d → ℝ)
    (h : ℝ) : Measurable (nativeSignedLiftEulerStep sign β v σ x h) := by
  apply Measurable.of_eval
  intro i
  unfold nativeSignedLiftEulerStep
  refine measurable_const.add (measurable_const.mul ?_)
  exact Finset.measurable_fun_sum _ fun j _ ↦ measurable_const.mul (measurable_pi_apply j)

/-- The native one-step transition at x with independent Gaussian Brownian
increments of variance h in the original driver coordinates. -/
noncomputable def nativeGaussianEulerStepLaw {d I : Type*} [Fintype I]
    (sign : NativeCurrentSign) (β v : (d → ℝ) → d → ℝ) (σ : (d → ℝ) → d → I → ℝ) (x : d → ℝ)
    (h : ℝ≥0) : Measure (d → ℝ) :=
  (Measure.pi fun _ : I ↦ gaussianReal 0 h).map (nativeSignedLiftEulerStep sign β v σ x h)

/-- A driver translation by sign·h·c/√2 amounts to the original signed drift
when applying the single reference step map. The vector c supplies the
physical current at this state through the original matrix σ. -/
theorem nativeGaussianEulerStepLaw_eq_shiftedReference {d I : Type*} [Fintype I]
    (sign : NativeCurrentSign) (β v : (d → ℝ) → d → ℝ) (σ : (d → ℝ) → d → I → ℝ) (x : d → ℝ)
    (h : ℝ≥0) (c : I → ℝ) (hCurrent : ∀ i, v x i = ∑ j, σ x i j * c j) :
    nativeGaussianEulerStepLaw sign β v σ x h =
      (Measure.pi fun j ↦ gaussianReal (sign.value * ((h : ℝ) / Real.sqrt 2 * c j)) h).map
        (nativeSignedLiftEulerStep .reference β v σ x h) := by
  let t : I → ℝ := fun j ↦ sign.value * ((h : ℝ) / Real.sqrt 2 * c j)
  let translate : (I → ℝ) → (I → ℝ) := fun z j ↦ z j + t j
  have hTranslate : Measurable translate := by
    exact Measurable.of_eval fun j ↦ (measurable_pi_apply j).add measurable_const
  have hMap :
    (Measure.pi fun _ : I ↦ gaussianReal 0 h).map translate =
      Measure.pi fun j ↦ gaussianReal (t j) h := by
    let (j : I) : IsFiniteMeasure ((gaussianReal 0 h).map (fun z ↦ z + t j)) :=
      (gaussianReal 0 h).isFiniteMeasure_map _
    change (Measure.pi fun _ : I ↦ gaussianReal 0 h).map (fun z j ↦ z j + t j) = _
    rw [Measure.pi_map_pi (f := fun j z ↦ z + t j) (fun _ ↦ by fun_prop)]
    simp_rw [gaussianReal_map_add_const, zero_add]
  have hScale : Real.sqrt 2 * (sign.value * ((h : ℝ) / Real.sqrt 2)) = (h : ℝ) * sign.value :=
    by field_simp [show Real.sqrt 2 ≠ 0 by positivity]
  have hStep :
    nativeSignedLiftEulerStep .reference β v σ x h ∘ translate =
      nativeSignedLiftEulerStep sign β v σ x h := by
    funext z i
    change
      x i + (h : ℝ) * (β x i + NativeCurrentSign.reference.value * v x i) +
          Real.sqrt 2 * ∑ j, σ x i j * (z j + t j) =
        x i + (h : ℝ) * (β x i + sign.value * v x i) + Real.sqrt 2 * ∑ j, σ x i j * z j
    have hsum :
      (∑ j, σ x i j * (z j + t j)) =
        (∑ j, σ x i j * z j) + (sign.value * ((h : ℝ) / Real.sqrt 2)) * v x i := by
      simp_rw [mul_add]
      rw [Finset.sum_add_distrib, hCurrent i, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      dsimp only [t]
      ring
    rw [hsum, mul_add (Real.sqrt 2), ←
      mul_assoc (Real.sqrt 2) (sign.value * ((h : ℝ) / Real.sqrt 2)), hScale]
    simp only [NativeCurrentSign.value, zero_mul, add_zero]
    ring
  unfold nativeGaussianEulerStepLaw
  change _ = (Measure.pi fun j ↦ gaussianReal (t j) h).map _
  rw [← hMap,
    Measure.map_map (measurable_nativeSignedLiftEulerStep_driver _ _ _ _ _ _) hTranslate,
    hStep]

/-- Native data processing through the common reference Euler map gives
the one-step entropy upper bound for the actual forward and minus laws. -/
theorem nativeGaussianEulerStepLaw_klDiv_le {d I : Type*} [Fintype I] (β v : (d → ℝ) → d → ℝ)
    (σ : (d → ℝ) → d → I → ℝ) (x : d → ℝ) (h : ℝ≥0) (hh : 0 < h) (c : I → ℝ)
    (hCurrent : ∀ i, v x i = ∑ j, σ x i j * c j) :
    klDiv (nativeGaussianEulerStepLaw .forward β v σ x h)
        (nativeGaussianEulerStepLaw .reversed β v σ x h) ≤
      ENNReal.ofReal ((h : ℝ) * ∑ j, c j ^ 2) := by
  let μ := Measure.pi fun j ↦ gaussianReal ((h : ℝ) / Real.sqrt 2 * c j) h
  let ν := Measure.pi fun j ↦ gaussianReal (-((h : ℝ) / Real.sqrt 2 * c j)) h
  let F := nativeSignedLiftEulerStep .reference β v σ x h
  rw [nativeGaussianEulerStepLaw_eq_shiftedReference .forward β v σ x h c hCurrent,
    nativeGaussianEulerStepLaw_eq_shiftedReference .reversed β v σ x h c hCurrent]
  simp only [NativeCurrentSign.value, one_mul, neg_one_mul]
  change klDiv (μ.map F) (ν.map F) ≤ _
  calc
    _ ≤ klDiv μ ν :=
      klDiv_map_le _ _ (measurable_nativeSignedLiftEulerStep_driver _ _ _ _ _ _)
    _ = _ := gaussianReal_klDiv_pi_eulerShift h hh c

end C201.AppendixB.Path
