/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import LeanPool.FPPFluctuations.Lattice.IntMoments
import LeanPool.FPPFluctuations.Lattice.PowFluc.Moments

/-! A comparison of means when the difference vanishes outside a small
exceptional set. The tail of the difference bounds its second moment. -/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace FPPLattice

theorem int_nomeet_expectation_of_rare_difference {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] :
    ∃ B : ℝ, 0 < B ∧ ∀ {X Y : Ω → ℝ}, Measurable X → Measurable Y →
      Integrable X P → Integrable Y P → ∀ {E : Set Ω}, MeasurableSet E →
      (∀ ω ∉ E, X ω = Y ω) → ∀ {b p : ℝ}, 0 < b → 0 ≤ p →
      P E ≤ ENNReal.ofReal p →
      (∀ v : ℝ, 1 ≤ v → P {ω | v ^ 2 * b < |X ω - Y ω|} ≤ ENNReal.ofReal (Real.exp (-v))) →
      |(∫ ω, X ω ∂P) - ∫ ω, Y ω ∂P| ≤ B * b * Real.sqrt p := by
  obtain ⟨C, hC, hvar⟩ := int_memLp_evariance_of_tail_uniform
  obtain ⟨D, hD, hmean⟩ := powFluc_moments_of_tail P
  refine ⟨C + D, by linarith, ?_⟩
  intro X Y hX hY hiX hiY E hE he b p hb hp hprob htail
  let Z (ω : Ω) := |X ω - Y ω|
  have hmZ : Measurable Z := continuous_abs.measurable.comp (hX.sub hY)
  have hnZ (ω) : 0 ≤ Z ω := abs_nonneg _
  obtain ⟨hLp, hv⟩ := hvar P hmZ 0 b hb (by
    intro v hv
    simpa only [sub_zero, abs_of_nonneg (hnZ _)] using htail v hv)
  have heZ := (hmean hmZ (a := 0) hb (by
    intro v hv
    simpa only [sub_zero, abs_of_nonneg (hnZ _), mul_comm b] using htail v hv)).2
  rw [sub_zero] at heZ
  rw [← ofReal_variance hLp, ENNReal.ofReal_le_ofReal_iff (sq_nonneg _), variance_eq_sub hLp] at hv
  have hs : (∫ ω, Z ω ^ 2 ∂P) ≤ ((C + D) * b) ^ 2 := by
    have hmean₀ : 0 ≤ ∫ ω, Z ω ∂P := integral_nonneg hnZ
    have hmean₂ := pow_le_pow_left₀ hmean₀ heZ 2
    have hCD := mul_nonneg (mul_nonneg hC.le (zero_le_one.trans hD)) (sq_nonneg b)
    change (∫ ω, Z ω ^ 2 ∂P) - (∫ ω, Z ω ∂P) ^ 2 ≤ _ at hv
    nlinarith only [hv, hmean₂, hCD]
  let I : Ω → ℝ := E.indicator 1
  have hI : MemLp I 2 P := (memLp_const (1 : ℝ)).indicator hE.nullMeasurableSet
  have hI₀ (ω) : 0 ≤ I ω := indicator_nonneg (fun _ _ => zero_le_one) ω
  have hIsq : (∫ ω, I ω ^ 2 ∂P) ≤ p := by
    have heq : (fun ω => I ω ^ 2) = I := by
      ext ω
      by_cases hw : ω ∈ E
      · simp [I, hw]
      · simp [I, hw]
    rw [heq]
    change (∫ ω, E.indicator (1 : Ω → ℝ) ω ∂P) ≤ p
    rw [integral_indicator_one hE]
    simpa only [measureReal_def, ENNReal.toReal_ofReal hp] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hprob
  have hconj : (2 : ℝ).HolderConjugate 2 := by norm_num [Real.holderConjugate_iff]
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg hconj (ae_of_all _ hnZ) (ae_of_all _ hI₀)
    (by simpa using hLp) (by simpa using hI)
  have hId : ∀ ω, Z ω * I ω = Z ω := by
    intro ω
    by_cases hw : ω ∈ E
    · simp [I, hw]
    · simp [I, hw, Z, he ω hw]
  simp only [hId, Real.rpow_two, ← Real.sqrt_eq_rpow] at hcs
  have hbound := mul_le_mul (Real.sqrt_le_sqrt hs) (Real.sqrt_le_sqrt hIsq)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [Real.sqrt_sq (by positivity : 0 ≤ (C + D) * b)] at hbound
  rw [← integral_sub hiX hiY, ← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans
    ((show (∫ ω, ‖X ω - Y ω‖ ∂P) = ∫ ω, Z ω ∂P by simp only [Real.norm_eq_abs, Z]).trans_le
      (hcs.trans hbound))

end FPPLattice
