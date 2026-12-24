/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeGaussianEulerKernel
public import LeanPool.TwoHarmonicPrice.NativeEulerNodeHistory

/-! # Accumulated physical entropy of the actual signed Euler node laws -/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ProbabilityTheory NNReal ENNReal BigOperators

namespace C201.AppendixB.Path

/-- The finite history law of the native Gaussian Euler kernel, with n
transitions and n+1 stored real-lift states. -/
noncomputable def nativeGaussianEulerHistoryLaw {d I : Type*} [Fintype I]
    (sign : NativeCurrentSign) (β v : (d → ℝ) → d → ℝ) (σ : (d → ℝ) → Matrix d I ℝ) (h : ℝ≥0)
    (μ₀ : Measure (d → ℝ)) (n : ℕ) : Measure (Fin (n + 1) → (d → ℝ)) :=
  nativeEulerNodeHistory (nativeGaussianEulerKernel sign β v σ h) μ₀ n

/-- The two native signed Gaussian Euler histories from the same initial
law satisfy the finite-path entropy upper bound, with each physical
mobility charge evaluated under the actual forward node law. -/
theorem nativeGaussianEulerHistoryLaw_klDiv_le_energy {d I : Type*} [Fintype d]
    [DecidableEq d] [Fintype I] (β v : (d → ℝ) → d → ℝ) (σ : (d → ℝ) → Matrix d I ℝ) (h : ℝ≥0)
    (μ₀ : Measure (d → ℝ)) [IsProbabilityMeasure μ₀] (hβ : Measurable β) (hv : Measurable v)
    (hσ : ∀ i j, Measurable (fun x ↦ σ x i j)) (hh : 0 < h)
    (hM : ∀ x, (σ x * (σ x).transpose).PosDef) (n : ℕ) :
    klDiv (nativeGaussianEulerHistoryLaw .forward β v σ h μ₀ n)
        (nativeGaussianEulerHistoryLaw .reversed β v σ h μ₀ n) ≤
      ∫⁻ p,
        (∑ k : Fin n,
          nativeGaussianEulerEnergyCharge v σ h
            (p k.castSucc)) ∂(nativeGaussianEulerHistoryLaw .forward β v σ h μ₀ n) := by
  let K := nativeGaussianEulerKernel .forward β v σ h
  let L := nativeGaussianEulerKernel .reversed β v σ h
  let _ : IsMarkovKernel K := nativeGaussianEulerKernel_isMarkov .forward β v σ h hβ hv hσ
  let _ : IsMarkovKernel L := nativeGaussianEulerKernel_isMarkov .reversed β v σ h hβ hv hσ
  have hOne (x : d → ℝ) : klDiv (K x) (L x) ≤ nativeGaussianEulerEnergyCharge v σ h x :=
    nativeGaussianEulerKernel_klDiv_le_energyCharge β v σ h hβ hv hσ hh x (hM x)
  have hAc (x : d → ℝ) : K x ≪ L x :=
    (klDiv_ne_top_iff.mp (lt_of_le_of_lt (hOne x) ENNReal.ofReal_lt_top).ne).1
  exact
    nativeEulerNodeHistory_klDiv_le K L μ₀ (nativeGaussianEulerEnergyCharge v σ h)
      (measurable_nativeGaussianEulerEnergyCharge v σ h hv hσ) hAc hOne n

end C201.AppendixB.Path
