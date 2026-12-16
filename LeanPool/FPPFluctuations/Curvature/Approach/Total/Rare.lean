/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Approach.Defs.Encounter
import LeanPool.FPPFluctuations.Curvature.Approach.Defs.Measurable
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! The second-moment bound restricted to a rare event (o:rare, pl:4039–4043). -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

namespace FPPCurvature

open CurvatureVariance FPPLattice

theorem measurable_encounterSet_card (μ : PtNorm 1) (t : ℝ) (n L : ℕ) (i₀ i₁ : ℤ)
    (f g : Fin 2 → ℤ → EReal) (Pstar Rstar : ℝ) :
    Measurable fun ω => ((encounterSet μ t n L i₀ i₁ f g Pstar Rstar ω).card : ℝ≥0∞) := by
  classical
  unfold encounterSet
  simp only [Finset.card_filter, Nat.cast_sum]
  refine Finset.measurable_sum _ fun z _ => ?_
  have h := measurableSet_isEncounter μ t L i₀ i₁ f g Pstar Rstar z.1
    (z.2 * (⌊scaleW μ L t⌋₊ : ℤ))
  push_cast
  exact Measurable.ite ((MeasurableSet.const _).inter ((MeasurableSet.const _).inter
    ((MeasurableSet.const _).inter h))) measurable_const measurable_const

/-- The Cauchy–Schwarz step for (o:rare), including arbitrary sets via the restricted measure. -/
theorem encounter_setLIntegral_le_of_second_moment {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → ℝ≥0∞) (hX : Measurable X) (B : Set Ω)
    {n b C CB : ℝ} (hn : 0 < n) (hC : 0 < C) (hCB : 0 < CB)
    (hm : (∫⁻ ω, X ω ^ (2 : ℕ) ∂P) ≤ ENNReal.ofReal (C * n ^ (b / 2)))
    (hB : P B ≤ ENNReal.ofReal (CB * n ^ (-b))) :
    (∫⁻ ω in B, X ω ∂P) ≤ ENNReal.ofReal (Real.sqrt (C * CB) * n ^ (-(b / 4))) := by
  have hsq : (∫⁻ ω in B, X ω ^ (2 : ℕ) ∂P) ≤ ENNReal.ofReal (C * n ^ (b / 2)) :=
    (lintegral_mono' Measure.restrict_le_self le_rfl).trans hm
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (P.restrict B)
    (show (2 : ℝ).HolderConjugate 2 from Real.holderConjugate_iff.mpr (by norm_num))
    hX.aemeasurable (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [← ENNReal.rpow_natCast, Nat.cast_ofNat] at hsq
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, one_mul,
    Measure.restrict_apply_univ] at h
  refine h.trans ((mul_le_mul' (ENNReal.rpow_le_rpow hsq (by norm_num))
    (ENNReal.rpow_le_rpow hB (by norm_num))).trans_eq ?_)
  rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
  congr 1
  rw [show C * n ^ (b / 2) * (CB * n ^ (-b)) = (C * CB) * (n ^ (b / 2) * n ^ (-b)) by ring,
    ← Real.rpow_add hn, Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul hn.le, Real.sqrt_eq_rpow]
  congr 2
  ring

end FPPCurvature
