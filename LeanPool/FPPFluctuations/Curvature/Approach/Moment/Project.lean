/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Found.Defs.Cond
import LeanPool.FPPFluctuations.Curvature.Found.Cond.Outside
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! Conditional projection of approach events using a second moment (pl:3990–3996). -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

namespace FPPCurvature

/-- (e:project) The conditional second moment controls the sum of projected probabilities. -/
theorem sum_condOutside_project_le {ι α : Type*} (ν : ι → Measure ℝ≥0)
    [∀ i, IsProbabilityMeasure (ν i)] (Z : Finset α) (A : α → Set (ι → ℝ≥0))
    (hA : ∀ z, MeasurableSet (A z)) (S₀ S : Set ι) (hS₀ : S₀ ⊆ S) (Sz : α → Set ι)
    (hSz : ∀ z, Sz z ⊆ S) (C : ℝ≥0∞) (B : Set (ι → ℝ≥0)) (hB : MeasurableSet B) (θ : ℝ≥0∞)
    (hθ : 0 < θ) (x : ι → ℝ≥0)
    (hmom : ∀ᵐ ξ ∂Measure.infinitePi ν, condOutsideLIntegral ν S₀
      (fun ω => (∑ z ∈ Z, (A z).indicator (fun _ => (1 : ℝ≥0∞)) ω) ^ 2) (refill S x ξ) ≤ C) :
    ∑ z ∈ Z, condOutside ν S {ω | θ ≤ condOutside ν (Sz z) (A z ∩ B) ω} x ≤
      θ⁻¹ * C ^ (1 / 2 : ℝ) * condOutside ν S B x ^ (1 / 2 : ℝ) := by
  let P := Measure.infinitePi ν
  let R := refill S x
  let I (E : Set (ι → ℝ≥0)) := E.indicator (fun _ => (1 : ℝ≥0∞))
  let V (ω : ι → ℝ≥0) := ∑ z ∈ Z, I (A z) ω
  let D (z : α) := {ω | θ ≤ condOutside ν (Sz z) (A z ∩ B) ω}
  have hR : Measurable R := (measurable_refill S).comp measurable_prodMk_left
  have hI {E : Set (ι → ℝ≥0)} (hE : MeasurableSet E) : Measurable (I E) :=
    measurable_const.indicator hE
  have hV : Measurable V := Finset.measurable_sum Z fun z _ => hI (hA z)
  have hInt {E : Set (ι → ℝ≥0)} (hE : MeasurableSet E) :
      ∫⁻ ξ, I E (R ξ) ∂P = condOutside ν S E x := by
    exact condOutsideLIntegral_indicator ν S hE x
  have hOne (z : α) : condOutside ν S (D z) x ≤ θ⁻¹ * condOutside ν S (A z ∩ B) x := by
    rw [← hInt (measurableSet_le measurable_const (measurable_condOutside ν _ ((hA z).inter hB))),
      ← condOutside_tower ν (hSz z) ((hA z).inter hB) x]
    have hm : Measurable (fun ξ => condOutside ν (Sz z) (A z ∩ B) (R ξ)) :=
      (measurable_condOutside ν _ ((hA z).inter hB)).comp hR
    rw [← lintegral_const_mul _ hm]
    apply lintegral_mono
    intro ξ
    change I (D z) (R ξ) ≤ θ⁻¹ * condOutside ν (Sz z) (A z ∩ B) (R ξ)
    by_cases h : R ξ ∈ D z
    · rw [show I (D z) (R ξ) = 1 from indicator_of_mem h _]
      have htop : θ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top
        (h.trans (condOutside_le_one ν _ _ _))
      calc
        1 = θ⁻¹ * θ := (ENNReal.inv_mul_cancel hθ.ne' htop).symm
        _ ≤ _ := by gcongr; exact h
    · rw [show I (D z) (R ξ) = 0 from indicator_of_notMem h _]
      exact zero_le
  have hSum : ∑ z ∈ Z, condOutside ν S (A z ∩ B) x =
      ∫⁻ ξ, V (R ξ) * I B (R ξ) ∂P := by
    simp_rw [← hInt ((hA _).inter hB)]
    have hm (z : α) : Measurable (fun ξ => I (A z ∩ B) (R ξ)) := (hI ((hA z).inter hB)).comp hR
    rw [← lintegral_finsetSum Z (fun z _ => hm z)]
    apply lintegral_congr
    intro ξ
    change _ = (∑ z ∈ Z, I (A z) (R ξ)) * I B (R ξ)
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro z _
    by_cases h₁ : R ξ ∈ A z <;> by_cases h₂ : R ξ ∈ B <;>
      simp [I, h₁, h₂]
  have hMoment : ∫⁻ ξ, V (R ξ) ^ 2 ∂P ≤ C := by
    have hTower :
        ∫⁻ ξ, condOutsideLIntegral ν S₀ (fun ω => V ω ^ 2) (R ξ) ∂P =
          ∫⁻ ξ, V (R ξ) ^ 2 ∂P := by
      simpa only [condOutsideLIntegral, Function.comp_apply, R, refill_refill_of_subset hS₀] using
        (lintegral_condOutsideLIntegral ν S₀ ((hV.comp hR).pow_const 2))
    rw [← hTower]
    exact (lintegral_mono_ae hmom).trans_eq (by simp)
  have hSquare : ∫⁻ ξ, I B (R ξ) ^ 2 ∂P = condOutside ν S B x := by
    rw [← hInt hB]
    apply lintegral_congr
    intro ξ
    by_cases h : R ξ ∈ B <;> simp [I, h]
  have hCS := ENNReal.lintegral_mul_le_Lp_mul_Lq P Real.HolderConjugate.two_two
    (hV.comp hR).aemeasurable ((hI hB).comp hR).aemeasurable
  have hCS' : (∫⁻ ξ, V (R ξ) * I B (R ξ) ∂P) ≤
      (∫⁻ ξ, V (R ξ) ^ 2 ∂P) ^ (1 / 2 : ℝ) *
        (∫⁻ ξ, I B (R ξ) ^ 2 ∂P) ^ (1 / 2 : ℝ) := by
    simpa only [Pi.mul_apply, Function.comp_apply, ENNReal.rpow_two] using hCS
  rw [hSquare] at hCS'
  have hPow := ENNReal.rpow_le_rpow hMoment (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  calc
    _ ≤ ∑ z ∈ Z, θ⁻¹ * condOutside ν S (A z ∩ B) x :=
      Finset.sum_le_sum fun z _ => hOne z
    _ = θ⁻¹ * (∫⁻ ξ, V (R ξ) * I B (R ξ) ∂P) := by rw [← Finset.mul_sum, hSum]
    _ ≤ _ := by
      rw [mul_assoc]
      refine le_trans (b := θ⁻¹ * ((∫⁻ ξ, V (R ξ) ^ 2 ∂P) ^ (1 / 2 : ℝ) *
          condOutside ν S B x ^ (1 / 2 : ℝ))) ?_ ?_
      · gcongr
      · exact by gcongr

end FPPCurvature
