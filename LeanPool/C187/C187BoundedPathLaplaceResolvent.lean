/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187DysonLaplaceL2
public import LeanPool.C187.C187DysonLaplaceL2Join

/-! The real resolvent equation for the actual bounded positive path transform. -/

@[expose] public section

open Filter MeasureTheory
open scoped ENNReal

namespace C187.PassB

private theorem memLp_toReal_of_bounded_lintegral {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X → ℝ≥0∞} (hf : Measurable f)
    {B : ℝ≥0∞} (hB : B ≠ ∞) (hle : ∀ x, f x ≤ B) (hint : (∫⁻ x, f x ∂μ) ≠ ∞) :
    MemLp (fun x => (f x).toReal) 2 μ := by
  have hreal : Measurable (fun x => (f x).toReal) := hf.ennreal_toReal
  have hL1 : Integrable (fun x => (f x).toReal) μ :=
    integrable_toReal_of_lintegral_ne_top hf.aemeasurable hint
  apply (memLp_two_iff_integrable_sq hreal.aestronglyMeasurable).mpr
  refine (hL1.const_mul B.toReal).mono_nonneg (hreal.pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun x => sq_nonneg _) ?_
  exact ae_of_all _ fun x => by
    rw [pow_two]
    have hfin : f x ≠ ∞ := ((hle x).trans_lt hB.lt_top).ne
    exact mul_le_mul_of_nonneg_right ((ENNReal.toReal_le_toReal hfin hB).2 (hle x))
      ENNReal.toReal_nonneg

/-- A bounded nonnegative path increment and a bounded integrable terminal
observable give an actual real L² resolvent solution for every discount
strictly above the bound on the increment. -/
theorem bounded_configTerminalOccupationLaplace_eq_realResolvent {L : ℕ} {q : ℝ}
    (hq : 0 < q) {D F : KatoConfiguration L → ℝ≥0∞} (hD : Measurable D) (hF : Measurable F)
    {M B : ℝ≥0∞} (hM : M ≠ ∞) (hB : B ≠ ∞) (hbound : ∀ x, D x ≤ M)
    (hFbound : ∀ x, F x ≤ B) (hFint : (∫⁻ x, F x) ≠ ∞)
    (hsmall : M * ENNReal.ofReal q⁻¹ < 1) :
    let U := configTerminalOccupationLaplace D F q
    let u (x : KatoConfiguration L) := (U x).toReal
    let G (x : KatoConfiguration L) := (F x + D x * U x).toReal
    ∃ hu : MemLp u 2 volume, ∃ hG : MemLp G 2 volume,
      configFreeRealResolvent L hq (hG.toLp G) = hu.toLp u := by
  intro U u G
  obtain ⟨hUm, hUf, hUl2⟩ :=
    configTerminalOccupationLaplace_memLp hD hF hM hB hbound hFbound hFint hq hsmall
  have hFf (x : KatoConfiguration L) : F x ≠ ∞ := ((hFbound x).trans_lt hB.lt_top).ne
  have hDf (x : KatoConfiguration L) : D x ≠ ∞ := ((hbound x).trans_lt hM.lt_top).ne
  have hFl2 : MemLp (fun x => (F x).toReal) 2 volume :=
    memLp_toReal_of_bounded_lintegral hF hB hFbound hFint
  have hUmeasure : Measurable u := hUm.ennreal_toReal
  have hproduct : MemLp (fun x => (D x).toReal * u x) 2 volume := by
    refine hUl2.of_le_mul (c := M.toReal)
      (hD.ennreal_toReal.mul hUmeasure).aestronglyMeasurable ?_
    exact ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg,
        abs_of_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]
      exact mul_le_mul_of_nonneg_right ((ENNReal.toReal_le_toReal (hDf x) hM).mpr (hbound x))
        ENNReal.toReal_nonneg
  have hFplus : MemLp (fun x => (F x).toReal + (D x).toReal * u x) 2 volume :=
    hFl2.add hproduct
  have hG : MemLp G 2 volume := by
    refine MemLp.ae_eq (ae_of_all _ fun x => ?_) hFplus
    change (F x).toReal + (D x).toReal * (U x).toReal = (F x + D x * U x).toReal
    rw [ENNReal.toReal_add (hFf x) (ENNReal.mul_ne_top (hDf x) (hUf x)), ENNReal.toReal_mul]
  exact ⟨hUl2, hG, configTerminalOccupationLaplace_eq_realResolvent hq hD hF hM hbound hFf
    hUm hUf hUl2 hG⟩

end C187.PassB
