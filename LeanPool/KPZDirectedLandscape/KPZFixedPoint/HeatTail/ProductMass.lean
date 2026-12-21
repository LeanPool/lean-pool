/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.HeatTail.HalfFactorLp
import Mathlib.MeasureTheory.Function.L2Space

/-! The two rank-one errors are controlled by Cauchy–Schwarz in the common middle height. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

private theorem heatTail_product_bound {f g : ℝ → ℝ}
    (hf : Measurable f) (hg : Measurable g)
    (hfn : ∀ z, 0 ≤ f z) (hgn : ∀ z, 0 ≤ g z)
    (hfi : Integrable (fun z => f z ^ 2)) (hgi : Integrable (fun z => g z ^ 2)) :
    Integrable (fun z => f z * g z) ∧
      (∫ z, f z * g z) ≤ Real.sqrt (∫ z, f z ^ 2) * Real.sqrt (∫ z, g z ^ 2) := by
  have hf₂ := (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr hfi
  have hg₂ := (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mpr hgi
  refine ⟨?_, ?_⟩
  · have hh := (hfi.add hgi).const_mul (1 / 2)
    apply hh.mono' (hf.mul hg).aestronglyMeasurable
    exact Eventually.of_forall fun z => by
      change ‖f z * g z‖ ≤ 1 / 2 * (f z ^ 2 + g z ^ 2)
      rw [Real.norm_of_nonneg (mul_nonneg (hfn z) (hgn z))]
      nlinarith only [sq_nonneg (f z - g z)]
  · have hf' : MemLp f (ENNReal.ofReal (2 : ℝ)) volume := by simpa using hf₂
    have hg' : MemLp g (ENNReal.ofReal (2 : ℝ)) volume := by simpa using hg₂
    simpa only [Real.rpow_two, ← Real.sqrt_eq_rpow] using
      integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
        (Eventually.of_forall hfn) (Eventually.of_forall hgn) hf' hg'

theorem tendsto_heatFactors_differenceMass {k m : ℕ} (h : TASEP.PackedWedge k)
    (r : TASEP.Positive) (ξ b : Fin m → ℝ) (i j : Fin m) :
    let μ := fredholmMeasure b
    let A := fun ε z => (discreteHeatFactors h ε r ξ b i j z).1
    let B := fun ε z => (discreteHeatFactors h ε r ξ b i j z).2
    let a := fun z => (continuumHeatFactors ξ i j z).1
    let c := fun z => (continuumHeatFactors ξ i j z).2
    let mass := fun ε z =>
      factorL2 μ (A ε z - a z) * factorL2 μ (B ε z) +
        factorL2 μ (a z) * factorL2 μ (B ε z - c z)
    Integrable (fun z => factorL2 μ (a z) * factorL2 μ (c z)) ∧
    (∀ᶠ ε in positiveAtZero,
      Integrable (fun z => factorL2 μ (A ε z) * factorL2 μ (B ε z)) ∧
      Integrable (mass ε)) ∧
    Tendsto (fun ε => ∫ z, mass ε z) positiveAtZero (𝓝 0) := by
  dsimp only
  let μ := fredholmMeasure b
  let _ : SigmaFinite μ := Fredholm.sigmaFinite_fredholmMeasure b
  let A := fun ε z => (discreteHeatFactors h ε r ξ b i j z).1
  let B := fun ε z => (discreteHeatFactors h ε r ξ b i j z).2
  let a := fun z => (continuumHeatFactors ξ i j z).1
  let c := fun z => (continuumHeatFactors ξ i j z).2
  let aN := fun z => factorL2 μ (a z)
  let cN := fun z => factorL2 μ (c z)
  let AN := fun ε z => factorL2 μ (A ε z)
  let BN := fun ε z => factorL2 μ (B ε z)
  let eL := fun ε z => factorL2 μ (A ε z - a z)
  let eR := fun ε z => factorL2 μ (B ε z - c z)
  let mass := fun ε z => eL ε z * BN ε z + aN z * eR ε z
  change Integrable (fun z => aN z * cN z) ∧
    (∀ᶠ ε in positiveAtZero, Integrable (fun z => AN ε z * BN ε z) ∧ Integrable (mass ε)) ∧
    Tendsto (fun ε => ∫ z, mass ε z) positiveAtZero (𝓝 0)
  have hcM := heatTail_continuum_measurable ξ i j
  have hdM (ε : TASEP.Positive) := heatTail_discrete_measurable h ε r ξ b i j
  have ha : Measurable aN := heatTail_factorL2_measurable μ hcM.1
  have hc : Measurable cN := heatTail_factorL2_measurable μ hcM.2
  have hA (ε : TASEP.Positive) : Measurable (AN ε) := heatTail_factorL2_measurable μ (hdM ε).1
  have hB (ε : TASEP.Positive) : Measurable (BN ε) := heatTail_factorL2_measurable μ (hdM ε).2
  have hEL (ε : TASEP.Positive) : Measurable (eL ε) :=
    heatTail_factorL2_measurable μ ((hdM ε).1.sub hcM.1)
  have hER (ε : TASEP.Positive) : Measurable (eR ε) :=
    heatTail_factorL2_measurable μ ((hdM ε).2.sub hcM.2)
  have hnon (f : Fin m × ℝ → ℝ) : 0 ≤ factorL2 μ f := Real.sqrt_nonneg _
  obtain ⟨L, R⟩ := heatTail_L2_halves h r ξ b i j
  obtain ⟨_, _, hL⟩ := L.discrete
  obtain ⟨K, _, hR⟩ := R.discrete
  have hE : ∀ᶠ ε in positiveAtZero,
      Integrable (fun z => AN ε z * BN ε z) ∧
      Integrable (fun z => eL ε z * BN ε z) ∧
      Integrable (fun z => aN z * eR ε z) ∧
      (∫ z, eL ε z * BN ε z) ≤ Real.sqrt (∫ z, eL ε z ^ 2) * Real.sqrt K ∧
      (∫ z, aN z * eR ε z) ≤ Real.sqrt (∫ z, aN z ^ 2) * Real.sqrt (∫ z, eR ε z ^ 2) := by
    filter_upwards [hL, hR] with ε hεL hεR
    have hAB := heatTail_product_bound (hA ε) (hB ε) (fun _ => hnon _) (fun _ => hnon _)
      hεL.1 hεR.1
    have hEB := heatTail_product_bound (hEL ε) (hB ε) (fun _ => hnon _) (fun _ => hnon _)
      hεL.2.2 hεR.1
    have haE := heatTail_product_bound ha (hER ε) (fun _ => hnon _) (fun _ => hnon _)
      L.continuum hεR.2.2
    exact ⟨hAB.1, hEB.1, haE.1, hEB.2.trans (by gcongr; exact hεR.2.1), haE.2⟩
  refine ⟨(heatTail_product_bound ha hc (fun _ => hnon _) (fun _ => hnon _) L.continuum
    R.continuum).1,
    hE.mono (fun _ he => ⟨he.1, he.2.1.add he.2.2.1⟩), ?_⟩
  have hlim := (L.limit.sqrt.mul_const (Real.sqrt K)).add
    (R.limit.sqrt.const_mul (Real.sqrt (∫ z, aN z ^ 2)))
  rw [Real.sqrt_zero, zero_mul, mul_zero, add_zero] at hlim
  apply squeeze_zero' (Eventually.of_forall fun ε => integral_nonneg fun z =>
    add_nonneg (mul_nonneg (hnon _) (hnon _)) (mul_nonneg (hnon _) (hnon _))) _ hlim
  filter_upwards [hE] with ε he
  rw [integral_add he.2.1 he.2.2.1]
  exact add_le_add he.2.2.2.1 he.2.2.2.2

end KPZDirectedLandscape.KPZFixedPoint
