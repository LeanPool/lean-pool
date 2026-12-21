/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.HitTail.WindowMoments
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod

/-! Lebesgue integration of the anchor cutoff and absorption of overshoots. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

/-- An exponential bound in the starting height used for the packed hitting estimates. -/
noncomputable def packedHitTailAnchor (a z : ℝ) : ℝ :=
  Real.exp (a * min z 0 + 2 * a * max z 0 + |z|)

theorem packedHitTail_anchor_measurable (a : ℝ) :
    Measurable (packedHitTailAnchor a) :=
  Real.continuous_exp.measurable.comp
    ((((measurable_id.min measurable_const).const_mul a).add
      ((measurable_id.max measurable_const).const_mul (2 * a))).add continuous_abs.measurable)

private theorem packedHitTail_lintegral_exp_Iic {a : ℝ} (ha : 0 < a) (H : ℝ) :
    (∫⁻ z in Iic H, ENNReal.ofReal (Real.exp (a * z))) =
      ENNReal.ofReal (Real.exp (a * H) / a) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Iic ha H)
    (ae_of_all _ fun _ => Real.exp_nonneg _), integral_exp_mul_Iic ha]

theorem packedHitTail_anchor_integral {a H M : ℝ} (ha : 1 < a) (hM : 0 ≤ M) :
    (∫⁻ z in Iic (H + M), ENNReal.ofReal (packedHitTailAnchor a z)) ≤
      ENNReal.ofReal ((a - 1)⁻¹ + Real.exp ((2 * a + 1) * H) / (2 * a + 1)) *
        ENNReal.ofReal (Real.exp ((2 * a + 1) * M)) := by
  let θ := 2 * a + 1
  have hθ : 0 < θ := by dsimp [θ]; linarith
  let f := (Iic (0 : ℝ)).indicator (fun z => ENNReal.ofReal (Real.exp ((a - 1) * z)))
  let g := (Iic (H + M)).indicator (fun z => ENNReal.ofReal (Real.exp (θ * z)))
  rw [← lintegral_indicator measurableSet_Iic]
  calc
    _ ≤ ∫⁻ z, f z + g z := by
      apply lintegral_mono
      intro z
      change (Iic (H + M)).indicator _ z ≤ f z + g z
      by_cases hz : z ∈ Iic (H + M)
      · rw [indicator_of_mem hz, show g z = _ from indicator_of_mem hz _]
        by_cases h : z ≤ 0
        · rw [show f z = _ from indicator_of_mem (show z ∈ Iic (0 : ℝ) from h) _,
          packedHitTailAnchor,
            min_eq_left h, max_eq_right h, abs_of_nonpos h]
          rw [show a * z + 2 * a * 0 + -z = (a - 1) * z by ring]
          exact le_self_add
        · have hz0 := le_of_lt (lt_of_not_ge h)
          rw [packedHitTailAnchor, min_eq_right hz0, max_eq_left hz0, abs_of_nonneg hz0]
          simpa only [θ, mul_zero, zero_add, add_mul, one_mul] using
            (show ENNReal.ofReal (Real.exp (θ * z)) ≤ f z + ENNReal.ofReal (Real.exp (θ * z)) from
              le_add_self)
      · rw [indicator_of_notMem hz]
        exact zero_le
    _ = ENNReal.ofReal ((a - 1)⁻¹) + ENNReal.ofReal (Real.exp (θ * (H + M)) / θ) := by
      have hf : Measurable f :=
        ((Real.continuous_exp.measurable.comp (measurable_id.const_mul _)).ennreal_ofReal).indicator
          measurableSet_Iic
      rw [lintegral_add_left hf, show (∫⁻ z, f z) = _ from lintegral_indicator measurableSet_Iic _,
        show (∫⁻ z, g z) = _ from lintegral_indicator measurableSet_Iic _,
        packedHitTail_lintegral_exp_Iic (sub_pos.mpr ha), packedHitTail_lintegral_exp_Iic hθ]
      simp
    _ ≤ _ := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by
        positivity)]
      apply ENNReal.ofReal_le_ofReal
      change (a - 1)⁻¹ + Real.exp (θ * (H + M)) / θ ≤
        ((a - 1)⁻¹ + Real.exp (θ * H) / θ) * Real.exp (θ * M)
      rw [mul_add θ, Real.exp_add]
      nth_rw 1 [add_mul ((a - 1)⁻¹), div_mul_eq_mul_div]
      have h := Real.one_le_exp (mul_nonneg hθ.le hM)
      exact add_le_add_left (le_mul_of_one_le_right (inv_nonneg.mpr (sub_nonneg.mpr ha.le)) h) _

theorem packedHitTail_height_weight {a B β : ℝ} (ha : 1 ≤ a) (hB : 0 ≤ B) (hβ : β ≤ B) :
    a * β + |β| ≤ (a + 1) * B := by
  rcases le_total β 0 with hn | hp
  · rw [abs_of_nonpos hn, ← sub_eq_add_neg, ← sub_one_mul]
    exact (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ha) hn).trans (by positivity)
  · rw [abs_of_nonneg hp, ← add_one_mul]
    exact mul_le_mul_of_nonneg_left hβ (by linarith)

theorem packedHitTail_anchor_prod {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [SFinite μ] {M : Ω → ℝ} (hM : Measurable M) (hM0 : ∀ w, 0 ≤ M w)
    {a : ℝ} (ha : 1 < a) (H : ℝ) {q : ℝ≥0∞} :
    (∫⁻ p : ℝ × Ω, {p : ℝ × Ω | p.1 ≤ H + M p.2}.indicator
        (fun p => q * ENNReal.ofReal (packedHitTailAnchor a p.1)) p ∂volume.prod μ) ≤
      (q * ENNReal.ofReal ((a - 1)⁻¹ + Real.exp ((2 * a + 1) * H) / (2 * a + 1))) *
        (∫⁻ w, ENNReal.ofReal (Real.exp ((2 * a + 1) * M w)) ∂μ) := by
  have hs : MeasurableSet {p : ℝ × Ω | p.1 ≤ H + M p.2} :=
    measurableSet_le measurable_fst ((hM.comp measurable_snd).const_add _)
  have hf : Measurable ({p : ℝ × Ω | p.1 ≤ H + M p.2}.indicator
      (fun p => q * ENNReal.ofReal (packedHitTailAnchor a p.1))) :=
    ((measurable_const (a := q)).mul
    (((packedHitTail_anchor_measurable a).comp (measurable_fst (β := Ω))).ennreal_ofReal)).indicator
      hs
  rw [lintegral_prod_symm' _ hf]
  have hExp : Measurable (fun w => ENNReal.ofReal (Real.exp ((2 * a + 1) * M w))) :=
    (Real.continuous_exp.measurable.comp (hM.const_mul _)).ennreal_ofReal
  rw [← lintegral_const_mul _ hExp]
  apply lintegral_mono
  intro w
  change (∫⁻ z : ℝ, (Iic (H + M w)).indicator
    (fun z => q * ENNReal.ofReal (packedHitTailAnchor a z)) z) ≤ _
  dsimp only
  rw [lintegral_indicator measurableSet_Iic,
    lintegral_const_mul _ (packedHitTail_anchor_measurable a).ennreal_ofReal, mul_assoc]
  exact mul_le_mul_right (packedHitTail_anchor_integral ha (hM0 w)) _

end KPZDirectedLandscape.KPZFixedPoint
