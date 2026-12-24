/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.HeatLocal.CenterCell
public import LeanPool.KPZDirectedLandscape.TASEP.QPower.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import LeanPool.KPZDirectedLandscape.TASEP.Newton.Pascal
import LeanPool.KPZDirectedLandscape.TASEP.QPower.Convolution
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! The exact product integral for the two geometric-walk factors. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

private theorem heatSplit_qPower_nonneg (n : ℕ) (x y : ℤ) : 0 ≤ TASEP.qPower n x y := by
  unfold TASEP.qPower
  split_ifs with hn hxy hle
  · exact zero_le_one
  · rfl
  · have hd : 0 ≤ x - y - 1 := by omega
    rw [← Int.toNat_of_nonneg hd, TASEP.polyChoose_natCast]
    positivity
  · rfl

theorem scaled_qPower_eq_halfCell_integral {k : ℕ} (h : TASEP.PackedWedge k)
    (ε r : TASEP.Positive) (l a b : ℕ) (p q : ℤ) :
    Integrable (fun z =>
      TASEP.qPower a p (heatMiddleCell h ε r l z) *
      TASEP.qPower b (heatMiddleCell h ε r l z) q) ∧
    (Real.sqrt ε.val)⁻¹ * TASEP.qPower (a + b) p q =
      ∫ z, (Real.sqrt ε.val)⁻¹ * TASEP.qPower a p (heatMiddleCell h ε r l z) *
        ((Real.sqrt ε.val)⁻¹ * TASEP.qPower b (heatMiddleCell h ε r l z) q) := by
  let d := Real.sqrt ε.val
  let f := heatMiddleCell h ε r l
  let g : ℤ → ℝ := fun w => TASEP.qPower a p w * TASEP.qPower b w q
  have hd : 0 < d := Real.sqrt_pos_of_pos ε.property
  have hs : HasSum g (TASEP.qPower (a + b) p q) := TASEP.qPower_convolution a b p q
  have hg : Integrable g Measure.count := by
    apply integrable_count_iff.mpr
    have hnorm (w : ℤ) : ‖g w‖ = g w := Real.norm_of_nonneg
      (mul_nonneg (heatSplit_qPower_nonneg a p w) (heatSplit_qPower_nonneg b w q))
    simpa only [hnorm] using hs.summable
  have hmap : Integrable g (volume.map f) := by
    rw [map_heatMiddleCell]
    exact hg.smul_measure ENNReal.ofReal_ne_top
  have hf : Measurable f := measurable_heatMiddleCell h ε r l
  have hi : (∫ z, g (f z)) = d * TASEP.qPower (a + b) p q := by
    rw [← integral_map hf.aemeasurable hmap.aestronglyMeasurable, map_heatMiddleCell,
      integral_smul_measure, ENNReal.toReal_ofReal hd.le, smul_eq_mul, integral_countable hg]
    simp only [measureReal_def, Measure.count_singleton, ENNReal.toReal_one, one_smul, hs.tsum_eq]
  refine ⟨hmap.comp_measurable hf, ?_⟩
  change d⁻¹ * TASEP.qPower (a + b) p q =
    ∫ z, d⁻¹ * TASEP.qPower a p (f z) * (d⁻¹ * TASEP.qPower b (f z) q)
  rw [show (fun z => d⁻¹ * TASEP.qPower a p (f z) * (d⁻¹ * TASEP.qPower b (f z) q)) =
    (fun z => (d⁻¹ * d⁻¹) * g (f z)) by funext z; dsimp [g]; ring]
  rw [integral_const_mul, hi]
  field_simp [hd.ne']

end KPZDirectedLandscape.KPZFixedPoint
