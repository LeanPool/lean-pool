/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.SetTheory.Cardinal.Continuum
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.AssumptionA1
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import LeanPool.FPPLimitShape.AhlbergHoffman.Infra.Shape.Bypass
import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Providers.StageA.SecondMomentTail
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# A1 for atomless laws with a finite `p`-th moment

Independence of the four distinct edges at the origin gives the fourth power of the one-edge
Markov bound. The layer-cake formula then gives `E[Z²] ≤ 1 + 2 K⁴/(4p-2)` for `K = E[τᵖ]`.
-/

public section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Providers.StageA

/-- Markov's inequality for the common nonnegative edge law. -/
theorem measure_Ioi_le_moment (F : Measure ℝ≥0) (p : ℝ) (hp : 0 < p)
    (t : ℝ≥0) (ht : 0 < t) :
    F (Ioi t) ≤ (∫⁻ u, (u : ℝ≥0∞) ^ p ∂F) / (t : ℝ≥0∞) ^ p := by
  have hm : Measurable (fun u : ℝ≥0 => (u : ℝ≥0∞) ^ p) := by fun_prop
  have ht₀ : (t : ℝ≥0∞) ≠ 0 := by exact_mod_cast ht.ne'
  have hpow₀ : (t : ℝ≥0∞) ^ p ≠ 0 :=
    (ENNReal.rpow_pos (pos_iff_ne_zero.mpr ht₀) ENNReal.coe_ne_top).ne'
  have hpowTop : (t : ℝ≥0∞) ^ p ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg hp.le ENNReal.coe_ne_top
  refine (measure_mono ?_).trans (meas_ge_le_lintegral_div hm.aemeasurable hpow₀ hpowTop)
  intro u hu
  exact ENNReal.rpow_le_rpow (by exact_mod_cast hu.le) hp.le

/-- The four-minimum tail has exponent `4p`, with the literal fourth power constant. -/
theorem measure_lt_minEdge_le_moment
    (P : Measure Config) [IsProbabilityMeasure P] (F : Measure ℝ≥0)
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 0 < p) (t : ℝ≥0) (ht : 0 < t) :
    P {ω | t < Shape.minEdge ω} ≤
      (∫⁻ u, (u : ℝ≥0∞) ^ p ∂F) ^ 4 * (t : ℝ≥0∞) ^ (-4 * p) := by
  rw [Shape.measure_lt_minEdge hPF]
  calc
    F (Ioi t) ^ 4 ≤ ((∫⁻ u, (u : ℝ≥0∞) ^ p ∂F) / (t : ℝ≥0∞) ^ p) ^ 4 :=
      pow_le_pow_left' (measure_Ioi_le_moment F p hp t ht) 4
    _ = (∫⁻ u, (u : ℝ≥0∞) ^ p ∂F) ^ 4 * (t : ℝ≥0∞) ^ (-4 * p) := by
      rw [div_eq_mul_inv, mul_pow, ← ENNReal.rpow_neg, ← ENNReal.rpow_mul_natCast]
      congr 2
      ring

/-- The second moment of the minimum of the four weights at the origin, with an explicit
constant. -/
theorem lintegral_sq_minEdge_le_moment
    (P : Measure Config) [IsProbabilityMeasure P] (F : Measure ℝ≥0)
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p) :
    ∫⁻ ω, (Shape.minEdge ω : ℝ≥0∞) ^ 2 ∂P ≤
      1 + 2 * (∫⁻ u, (u : ℝ≥0∞) ^ p ∂F) ^ 4 / ENNReal.ofReal (4 * p - 2) := by
  apply lintegral_sq_le_of_polynomial_tail P Shape.minEdge Shape.measurable_minEdge
    ((∫⁻ u, (u : ℝ≥0∞) ^ p ∂F) ^ 4) (4 * p) (by linarith only [hp])
  intro t ht
  have ht₀ : 0 < t := zero_lt_one.trans_le ht
  have htail := measure_lt_minEdge_le_moment P F hPF p (zero_lt_one.trans hp)
    (Real.toNNReal t) (Real.toNNReal_pos.mpr ht₀)
  have hset : {ω : Config | Real.toNNReal t < Shape.minEdge ω} =
      {ω | t < (Shape.minEdge ω : ℝ)} := by
    ext ω
    rw [mem_ofPred_eq, mem_ofPred_eq, ← NNReal.coe_lt_coe, Real.coe_toNNReal t ht₀.le]
  rw [hset] at htail
  change P {ω | t < (Shape.minEdge ω : ℝ)} ≤
    (∫⁻ u, (u : ℝ≥0∞) ^ p ∂F) ^ 4 * ENNReal.ofReal t ^ (-4 * p) at htail
  rw [ENNReal.ofReal_rpow_of_pos ht₀] at htail
  simpa only [neg_mul] using htail

/-- A finite `p`-moment with `p > 1` supplies exactly the existing atomless A1 package. -/
theorem assumptionA1_of_noAtoms_moment
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hNoAtoms : NullSingletonClass F)
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞) : AssumptionA1 P := by
  refine ⟨F, inferInstance, hPF, hNoAtoms.measure_singleton, ?_⟩
  change ∫⁻ ω, (Shape.minEdge ω : ℝ≥0∞) ^ 2 ∂P < ∞
  apply (lintegral_sq_minEdge_le_moment P F hPF p hp).trans_lt
  have hden : ENNReal.ofReal (4 * p - 2) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (by linarith only [hp])).ne'
  have hnum : 2 * (∫⁻ t, (t : ℝ≥0∞) ^ p ∂F) ^ 4 < ∞ :=
    ENNReal.mul_lt_top (by norm_num) (ENNReal.pow_lt_top hMoment)
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, ENNReal.div_lt_top hnum.ne hden⟩

end AhlbergHoffman.Strict.Providers.StageA
