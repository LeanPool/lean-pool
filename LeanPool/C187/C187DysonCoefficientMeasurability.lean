/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187OccupationRecurrence
public import Mathlib.Probability.Kernel.MeasurableLIntegral

/-! Joint measurability of native configuration Dyson coefficients. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace C187.PassB

attribute [local irreducible] configFreeLaw configDysonMoment

private noncomputable def dysonTransition (L : ℕ) :
    Kernel ((ℝ × KatoConfiguration L) × ℝ) (KatoConfiguration L) where
  toFun := fun r => configFreeLaw r.1.2 r.2.toNNReal
  measurable' := (measurable_configFreeLaw L).comp
    (measurable_fst.snd.prodMk measurable_snd.real_toNNReal)

private instance (L : ℕ) : IsMarkovKernel (dysonTransition L) where
  isProbabilityMeasure r := by
    change IsProbabilityMeasure (configFreeLaw r.1.2 r.2.toNNReal)
    infer_instance

/-- Each coefficient is measurable jointly in the time horizon and initial position. -/
theorem measurable_configDysonMoment {L : ℕ} {D F : KatoConfiguration L → ℝ≥0∞}
    (hD : Measurable D) (hF : Measurable F) (n : ℕ) :
    Measurable (fun p : ℝ × KatoConfiguration L => configDysonMoment D F n p.1 p.2) := by
  induction n with
  | zero =>
    simp only [configDysonMoment]
    let average (p : KatoConfiguration L × ℝ) :=
      ∫⁻ y, F y ∂configFreeLaw p.1 p.2.toNNReal
    have hm : Measurable average := measurable_configFreeLaw_average (L := L) hF
    have hs : Measurable (Prod.swap : ℝ × KatoConfiguration L → KatoConfiguration L × ℝ) :=
      measurable_swap
    change Measurable (average ∘ Prod.swap)
    exact hm.comp hs
  | succ n ih =>
    let E := (ℝ × KatoConfiguration L) × ℝ
    let J (q : E × KatoConfiguration L) : ℝ≥0∞ :=
      D q.2 * configDysonMoment D F n (q.1.1.1 - q.1.2) q.2
    have hJ : Measurable J :=
      (hD.comp measurable_snd).mul (ih.comp
        ((measurable_fst.fst.fst.sub measurable_fst.snd).prodMk measurable_snd))
    let A (r : E) := ∫⁻ y, J (r, y) ∂dysonTransition L r
    have hA : Measurable A :=
      hJ.lintegral_kernel_prod_right' (κ := dysonTransition L)
    let S : Set E := {r | 0 ≤ r.2 ∧ r.2 ≤ r.1.1}
    have hS : MeasurableSet S :=
      (measurableSet_le measurable_const measurable_snd).inter
        (measurableSet_le measurable_snd measurable_fst.fst)
    have h := (hA.indicator hS).lintegral_prod_right' (ν := (volume : Measure ℝ))
    convert h using 1
    funext p
    rw [configDysonMoment, ← lintegral_indicator measurableSet_Icc]
    rfl

end C187.PassB
