/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeGaussianEulerEntropy
public import Mathlib.InformationTheory.KullbackLeibler.ChainRule
public import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
public import Mathlib.MeasureTheory.Constructions.Pi

/-! # Entropy of independent Gaussian Euler drivers -/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal BigOperators

namespace C201.AppendixB.Path

private theorem klDiv_map_equiv {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (e : A ≃ᵐ B) (μ ν : Measure A) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  let _ := μ.isFiniteMeasure_map e
  let _ := ν.isFiniteMeasure_map e
  exact
    le_antisymm (klDiv_map_le μ ν e.measurable)
      (by
        simpa only [MeasurableEquiv.map_symm_map] using
          (klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable))

private theorem klDiv_prod_eq_add {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ ν : Measure A) (ρ τ : Measure B) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ρ] [IsProbabilityMeasure τ] :
    klDiv (μ.prod ρ) (ν.prod τ) = klDiv μ ν + klDiv ρ τ := by
  have hswap :=
    klDiv_map_equiv (MeasurableEquiv.prodComm : A × B ≃ᵐ B × A) (μ.prod ρ) (μ.prod τ)
  change klDiv ((μ.prod ρ).map Prod.swap) ((μ.prod τ).map Prod.swap) = _ at hswap
  rw [Measure.prod_swap, Measure.prod_swap] at hswap
  have hsame : klDiv (ρ.prod μ) (τ.prod μ) = klDiv ρ τ := by
    simpa only [Measure.compProd_const] using klDiv_compProd_left ρ τ (Kernel.const B μ)
  calc
    _ = klDiv μ ν + klDiv (μ.prod ρ) (μ.prod τ) := by
      simpa only [Measure.compProd_const] using
        klDiv_compProd_eq_add μ ν (Kernel.const A ρ) (Kernel.const A τ)
    _ = _ := by rw [← hswap, hsame]

private theorem klDiv_pi_fin_eq_sum {A : Type*} [MeasurableSpace A] {n : ℕ}
    (μ ν : Fin n → Measure A) [∀ i, IsProbabilityMeasure (μ i)]
    [∀ i, IsProbabilityMeasure (ν i)] :
    klDiv (Measure.pi μ) (Measure.pi ν) = ∑ i, klDiv (μ i) (ν i) := by
  induction n with
  | zero =>
    have heq : ν = μ := funext fun i ↦ Fin.elim0 i
    simp [heq]
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ A) 0
    have hm := (measurePreserving_piFinSuccAbove μ 0).map_eq
    have hn := (measurePreserving_piFinSuccAbove ν 0).map_eq
    calc
      _ = klDiv ((Measure.pi μ).map e) ((Measure.pi ν).map e) := (klDiv_map_equiv e _ _).symm
      _ = _ := by
        change
          klDiv ((Measure.pi μ).map (MeasurableEquiv.piFinSuccAbove _ 0))
              ((Measure.pi ν).map (MeasurableEquiv.piFinSuccAbove _ 0)) =
            _
        rw [hm, hn, klDiv_prod_eq_add, ih, Fin.sum_univ_succAbove _ 0]

private theorem klDiv_pi_eq_sum {A I : Type*} [MeasurableSpace A] [Fintype I]
    (μ ν : I → Measure A) [∀ i, IsProbabilityMeasure (μ i)]
    [∀ i, IsProbabilityMeasure (ν i)] :
    klDiv (Measure.pi μ) (Measure.pi ν) = ∑ i, klDiv (μ i) (ν i) := by
  let e := (Fintype.equivFin I).symm
  rw [← Measure.pi_map_piCongrLeft e μ, ← Measure.pi_map_piCongrLeft e ν, klDiv_map_equiv,
    klDiv_pi_fin_eq_sum]
  exact e.sum_comp (fun i ↦ klDiv (μ i) (ν i))

/-- Exact KL for the native finite product of independent Gaussian laws
with the same positive variance in each corresponding coordinate. -/
theorem gaussianReal_klDiv_pi_sameVariance {I : Type*} [Fintype I] (m n : I → ℝ) (s : I → ℝ≥0)
    (hs : ∀ i, s i ≠ 0) :
    klDiv (Measure.pi fun i ↦ gaussianReal (m i) (s i))
        (Measure.pi fun i ↦ gaussianReal (n i) (s i)) =
      ENNReal.ofReal (∑ i, (m i - n i) ^ 2 / (2 * (s i : ℝ))) := by
  rw [klDiv_pi_eq_sum, ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
  exact Finset.sum_congr rfl fun i _ ↦ gaussianReal_klDiv_sameVariance (m i) (n i) (hs i)

/-- Forward and minus shifts of the independent Gaussian driver have exact
native KL equal to the duration times the squared driver control. -/
theorem gaussianReal_klDiv_pi_eulerShift {I : Type*} [Fintype I] (h : ℝ≥0) (hh : 0 < h)
    (c : I → ℝ) :
    klDiv (Measure.pi fun i ↦ gaussianReal ((h : ℝ) / Real.sqrt 2 * c i) h)
        (Measure.pi fun i ↦ gaussianReal (-((h : ℝ) / Real.sqrt 2 * c i)) h) =
      ENNReal.ofReal ((h : ℝ) * ∑ i, c i ^ 2) := by
  rw [gaussianReal_klDiv_pi_sameVariance _ _ _ (fun _ ↦ hh.ne'), Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hhReal : (h : ℝ) ≠ 0 := by exact_mod_cast hh.ne'
  have hsqrt : Real.sqrt 2 ≠ 0 := by positivity
  calc
    _ = 2 * (h : ℝ) * c i ^ 2 / (Real.sqrt 2) ^ 2 := by
      field_simp [hsqrt, hhReal]
      ring
    _ = _ := by
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      ring

end C201.AppendixB.Path
