/-
Copyright (c) 2026 AbPh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187KatoLift
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Local mass bounds from the planar Kato condition -/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace C187.PassB

private lemma relativeHeat_lower_on_unitBall {T s : ℝ} (hT : 0 < T)
    (hs : s ∈ Ioc (T / 2) T) {a z : KatoPlane} (hz : z ∈ closedBall a 1) :
    ENNReal.ofReal ((4 * Real.pi * T)⁻¹ * Real.exp (-(2 : ℝ) / (2 * T))) ≤
      relativeHeat s (a - z) := by
  have hspos : 0 < s := by linarith [hs.1]
  rw [mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq] at hz
  have hx : |a.1 - z.1| ≤ 1 := by simpa only [abs_sub_comm] using hz.1
  have hy : |a.2 - z.2| ≤ 1 := by simpa only [abs_sub_comm] using hz.2
  have hx' : (a.1 - z.1) ^ 2 ≤ 1 := by
    nlinarith [abs_nonneg (a.1 - z.1), sq_abs (a.1 - z.1)]
  have hy' : (a.2 - z.2) ^ 2 ≤ 1 := by
    nlinarith [abs_nonneg (a.2 - z.2), sq_abs (a.2 - z.2)]
  have hsum : (a.1 - z.1) ^ 2 + (a.2 - z.2) ^ 2 ≤ 2 := by linarith
  have hscale : (2 : ℝ) * T ≤ 4 * s := by linarith [hs.1]
  have hratio :
      ((a.1 - z.1) ^ 2 + (a.2 - z.2) ^ 2) / (4 * s) ≤ 2 / (2 * T) :=
    (div_le_div_of_nonneg_right hsum (by positivity)).trans
      (div_le_div_of_nonneg_left (by norm_num) (by positivity) hscale)
  unfold relativeHeat
  apply ENNReal.ofReal_le_ofReal
  refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
  · apply inv_anti₀ (by positivity)
    exact mul_le_mul_of_nonneg_left hs.2 (by positivity)
  · apply Real.exp_le_exp.mpr
    simpa only [Prod.fst_sub, Prod.snd_sub, neg_div] using neg_le_neg hratio

/-- Finite absolute Kato quantity at any positive time bounds the absolute
mass on every unit product-metric ball. These balls are squares in the
physical coordinates and contain the corresponding Euclidean unit balls. -/
theorem uniformUnitMass_of_planarKato_finite {w : KatoPlane → ℝ} (hw : Measurable w)
    {T : ℝ} (hT : 0 < T) (hfinite : planarKato w T < ∞) :
    ∃ B : ℝ≥0∞, B < ∞ ∧
      ∀ a : KatoPlane, (∫⁻ z in closedBall a 1, ENNReal.ofReal |w z|) ≤ B := by
  let c : ℝ≥0∞ :=
    ENNReal.ofReal ((4 * Real.pi * T)⁻¹ * Real.exp (-(2 : ℝ) / (2 * T)))
  let d : ℝ≥0∞ := volume (Ioc (T / 2) T) * c
  have hc : 0 < c := ENNReal.ofReal_pos.mpr (by positivity)
  have hv : 0 < volume (Ioc (T / 2) T) := by
    rw [Real.volume_Ioc, ENNReal.ofReal_pos]
    linarith
  have hd : d ≠ 0 := fun h => (mul_eq_zero.mp h).elim hv.ne' hc.ne'
  have hdt : d ≠ ∞ := by
    dsimp [d, c]
    rw [Real.volume_Ioc]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  refine ⟨planarKato w T / d, ENNReal.div_lt_top hfinite.ne hd, fun a => ?_⟩
  apply (ENNReal.le_div_iff_mul_le (Or.inl hd) (Or.inl hdt)).2
  let m : ℝ≥0∞ := ∫⁻ z in closedBall a 1, ENNReal.ofReal |w z|
  have hmass (s : ℝ) (hs : s ∈ Ioc (T / 2) T) :
      c * m ≤ pairHeatAverage w s a := by
    dsimp [m]
    rw [← lintegral_const_mul c (by fun_prop)]
    calc
      _ ≤ ∫⁻ z in closedBall a 1, relativeHeat s (a - z) * ENNReal.ofReal |w z| := by
        refine setLIntegral_mono' measurableSet_closedBall fun z hz => ?_
        exact mul_le_mul_left (relativeHeat_lower_on_unitBall hT hs hz) _
      _ ≤ pairHeatAverage w s a := setLIntegral_le_lintegral _ _
  calc
    _ = ∫⁻ _ in Ioc (T / 2) T, c * m := by
      rw [setLIntegral_const]
      dsimp [d]
      ac_rfl
    _ ≤ ∫⁻ s in Ioc (T / 2) T, pairHeatAverage w s a :=
      setLIntegral_mono' measurableSet_Ioc hmass
    _ ≤ ∫⁻ s in Ioc 0 T, pairHeatAverage w s a := by
      apply lintegral_mono' (Measure.restrict_mono ?_ le_rfl) le_rfl
      exact Ioc_subset_Ioc_left (by linarith)
    _ ≤ planarKato w T := le_iSup (fun b => ∫⁻ s in Ioc 0 T, pairHeatAverage w s b) a

/-- The selected global Kato limit supplies local integrability and the
absolute unit-ball mass bound used to pass from mollified to rough interactions. -/
theorem locallyIntegrable_and_uniformUnitMass_of_planarKato {w : KatoPlane → ℝ}
    (hw : Measurable w) (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    LocallyIntegrable w volume ∧
      ∃ B : ℝ, ∀ a : KatoPlane, (∫ z in closedBall a 1, |w z|) ≤ B := by
  have hsmall := (tendsto_order.mp hKato).2 1 (by simp)
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t ∈ Ioi 0 := self_mem_nhdsWithin
  obtain ⟨T, hTsmall, hT⟩ := (hsmall.and hpos).exists
  obtain ⟨B, hB, hmass⟩ :=
    uniformUnitMass_of_planarKato_finite hw hT (hTsmall.trans ENNReal.one_lt_top)
  have habs : Measurable (fun z => |w z|) := by fun_prop
  constructor
  · intro a
    refine ⟨closedBall a 1, closedBall_mem_nhds a zero_lt_one, hw.aestronglyMeasurable, ?_⟩
    refine (hasFiniteIntegral_iff_norm w).2 ?_
    simpa only [Real.norm_eq_abs] using (hmass a).trans_lt hB
  · refine ⟨B.toReal, fun a => ?_⟩
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun z => abs_nonneg (w z))
      habs.aestronglyMeasurable]
    exact ENNReal.toReal_mono hB.ne (hmass a)

end C187.PassB
