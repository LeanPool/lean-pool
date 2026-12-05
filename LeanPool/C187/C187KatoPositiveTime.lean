/-
Copyright (c) 2026 AbPh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187FreeHeatSemigroup
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Kato positive time -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace C187.PassB

private lemma relativeHeat_rescale_le {u s T : ℝ} (hu : 0 < u) (hus : u ≤ s) (hsT : s ≤ T)
    (z : KatoPlane) :
    ENNReal.ofReal (u / T) * relativeHeat u z ≤ relativeHeat s z := by
  have hs := hu.trans_le hus
  have hT := hs.trans_le hsT
  unfold relativeHeat
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ u / T), ← mul_assoc]
  apply ENNReal.ofReal_le_ofReal
  have hfactor : u / T * (4 * Real.pi * u)⁻¹ = (4 * Real.pi * T)⁻¹ := by
    field_simp
  rw [hfactor]
  refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
  · exact inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hsT (by positivity))
  · apply Real.exp_le_exp.mpr
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left hus (by positivity))

private lemma uniform_pairHeatAverage_at_seed {w : KatoPlane → ℝ} (hw : Measurable w)
    {u T : ℝ} (hu : 0 < u) (huT : u ≤ T / 2) (hfinite : planarKato w T < ∞) :
    ∃ B : ℝ≥0∞, B < ∞ ∧ ∀ a, pairHeatAverage w u a ≤ B := by
  have hT : 0 < T := by linarith
  let c : ℝ≥0∞ := ENNReal.ofReal (u / T)
  let d : ℝ≥0∞ := c * volume (Ioc (T / 2) T)
  have hc : c ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hv : volume (Ioc (T / 2) T) ≠ 0 := by
    apply ne_of_gt
    rw [Real.volume_Ioc, ENNReal.ofReal_pos]
    linarith
  have hd : d ≠ 0 := fun he => (mul_eq_zero.mp he).elim hc hv
  have hdt : d ≠ ∞ := by
    dsimp [d, c]
    rw [Real.volume_Ioc]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  refine ⟨planarKato w T / d, ENNReal.div_lt_top hfinite.ne hd, fun a => ?_⟩
  apply (ENNReal.le_div_iff_mul_le (Or.inl hd) (Or.inl hdt)).2
  calc
    _ = ∫⁻ _ in Ioc (T / 2) T, c * pairHeatAverage w u a := by
      rw [setLIntegral_const]
      dsimp [d]
      ac_rfl
    _ ≤ ∫⁻ s in Ioc (T / 2) T, pairHeatAverage w s a := by
      refine setLIntegral_mono' measurableSet_Ioc fun s hs => ?_
      unfold pairHeatAverage
      rw [← lintegral_const_mul c (by unfold relativeHeat; fun_prop)]
      refine lintegral_mono fun z => ?_
      rw [← mul_assoc]
      exact mul_le_mul_left (relativeHeat_rescale_le hu (huT.trans hs.1.le) hs.2 (a - z)) _
    _ ≤ ∫⁻ s in Ioc 0 T, pairHeatAverage w s a := by
      apply lintegral_mono' (Measure.restrict_mono ?_ le_rfl) le_rfl
      exact Ioc_subset_Ioc_left (by linarith)
    _ ≤ planarKato w T := le_iSup (fun b => ∫⁻ s in Ioc 0 T, pairHeatAverage w s b) a

/-- With the exact relative kernel, the absolute interaction averaged on
any heat time separated from zero is uniformly bounded in time and center.
The bound starts with one seed time controlled by the Kato integral and
propagates using the two-labeled-particle free heat semigroup. -/
theorem uniform_pairHeatAverage_at_positive_times {w : KatoPlane → ℝ} (hw : Measurable w)
    (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℝ≥0∞, B < ∞ ∧ ∀ s, ε ≤ s → ∀ a, pairHeatAverage w s a ≤ B := by
  have hsmall := (tendsto_order.mp hKato).2 1 (by simp)
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t ∈ Ioi 0 := self_mem_nhdsWithin
  obtain ⟨T, hTsmall, hT⟩ := (hsmall.and hpos).exists
  let u := min ε (T / 2)
  have hu : 0 < u := by
    change 0 < min ε (T / 2)
    exact lt_min hε (by linarith [show 0 < T from hT])
  obtain ⟨B, hB, hbound⟩ := uniform_pairHeatAverage_at_seed hw hu (min_le_right _ _)
    (hTsmall.trans ENNReal.one_lt_top)
  refine ⟨B, hB, fun s hs a => ?_⟩
  let q : KatoConfiguration 2 := fun i => if i = 0 then a else 0
  let d : KatoConfiguration 2 → ℝ≥0∞ := fun x => ENNReal.ofReal |w (x 0 - x 1)|
  have hd : Measurable d := by
    dsimp [d]
    fun_prop
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hq : q 0 - q 1 = a := by simp [q, h01.symm]
  have hus : u ≤ s := (min_le_left _ _).trans hs
  have hsum : (s - u).toNNReal + u.toNNReal = s.toNNReal := by
    rw [← Real.toNNReal_add (sub_nonneg.mpr hus) hu.le, sub_add_cancel]
  calc
    pairHeatAverage w s a = ∫⁻ x, d x ∂configFreeLaw q s.toNNReal := by
      rw [configFreeLaw_pairHeatAverage hw q (hε.trans_le hs) h01, hq]
    _ = ∫⁻ z, ∫⁻ x, d x ∂configFreeLaw z u.toNNReal
        ∂configFreeLaw q (s - u).toNNReal := by
      rw [lintegral_configFreeLaw_comp q _ _ hd, hsum]
    _ ≤ ∫⁻ _z, B ∂configFreeLaw q (s - u).toNNReal := by
      refine lintegral_mono fun z => ?_
      rw [configFreeLaw_pairHeatAverage hw z hu h01]
      exact hbound (z 0 - z 1)
    _ = B := by rw [lintegral_const, measure_univ, mul_one]

end C187.PassB
