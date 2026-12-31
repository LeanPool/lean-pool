/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianMelonLaw
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.Assumptions.BrownianBridgeLaw
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.BI.P10aBridgeDisintegration.ScaledPathLaw
import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.BridgeMeasurability

/-!
# Dau24 toolkit: pathwise identities for Brownian bridges

The package's bridge `brownianBridgePath h x y w` is affine in `(x, y, w)`. This file records
the pathwise identities used throughout the toolkit:

* a bridge from `x` to `y` is the centered bridge plus the chord from `x` to `y`;
* the variance-`v` bridge law is the image of the standard Wiener law under one map.

No probabilistic content beyond the definitions is used.
-/

public section

open MeasureTheory
open scoped NNReal

namespace KPZIdentification.Dau24.Toolkit

open PathLaws PathLaws.DL

/-- The chord of a bridge on `[s, t]` from `x` to `y`: the bridge path of the zero noise. -/
theorem dau24_brownianBridgePath_zero_apply {s t : ℝ} (h : s < t) (x y : ℝ)
    (u : Set.Icc s t) :
    brownianBridgePath h x y 0 u = x + (u.val - s) / (t - s) * (y - x) := by
  change (0 : ℝ) - (u.val - s) / (t - s) * 0 + x + (u.val - s) / (t - s) * (y - x) = _
  ring

/-- The bridge path in coordinates, with elapsed times written through `Real.toNNReal`. -/
theorem dau24_brownianBridgePath_apply {s t : ℝ} (h : s < t) (x y : ℝ) (w : C(ℝ≥0, ℝ))
    (u : Set.Icc s t) :
    brownianBridgePath h x y w u =
      w (u.val - s).toNNReal - (u.val - s) / (t - s) * w (t - s).toNNReal +
      x + (u.val - s) / (t - s) * (y - x) := by
  have e1 : (⟨u.val - s, sub_nonneg.mpr u.property.1⟩ : ℝ≥0) = (u.val - s).toNNReal :=
    NNReal.eq (Real.coe_toNNReal _ (sub_nonneg.mpr u.property.1)).symm
  have e2 : (⟨t - s, sub_nonneg.mpr h.le⟩ : ℝ≥0) = (t - s).toNNReal :=
    NNReal.eq (Real.coe_toNNReal _ (sub_nonneg.mpr h.le)).symm
  change w ⟨u.val - s, _⟩ - (u.val - s) / (t - s) * w ⟨t - s, _⟩ + x +
    (u.val - s) / (t - s) * (y - x) = _
  rw [e1, e2]

/-- A bridge from `x` to `y` is the centered bridge plus the chord from `x` to `y`. -/
theorem dau24_brownianBridgePath_eq_add_chord {s t : ℝ} (h : s < t) (x y : ℝ)
    (w : C(ℝ≥0, ℝ)) :
    brownianBridgePath h x y w = brownianBridgePath h 0 0 w + brownianBridgePath h x y 0 := by
  ext u
  change w _ - (u.val - s) / (t - s) * w _ + x + (u.val - s) / (t - s) * (y - x) =
    (w _ - (u.val - s) / (t - s) * w _ + 0 + (u.val - s) / (t - s) * (0 - 0)) +
      ((0 : ℝ) - (u.val - s) / (t - s) * 0 + x + (u.val - s) / (t - s) * (y - x))
  ring

/-- The centered bridge path is linear in the noise. -/
theorem dau24_brownianBridgePath_zero_smul {s t : ℝ} (h : s < t) (c : ℝ) (w : C(ℝ≥0, ℝ)) :
    brownianBridgePath h 0 0 (c • w) = c • brownianBridgePath h 0 0 w := by
  ext u
  change c * w _ - (u.val - s) / (t - s) * (c * w _) + 0 + (u.val - s) / (t - s) * (0 - 0) =
    c * (w _ - (u.val - s) / (t - s) * w _ + 0 + (u.val - s) / (t - s) * (0 - 0))
  ring

/-- The centered bridge path is additive in the noise. -/
theorem dau24_brownianBridgePath_zero_add {s t : ℝ} (h : s < t) (w w' : C(ℝ≥0, ℝ)) :
    brownianBridgePath h 0 0 (w + w') =
      brownianBridgePath h 0 0 w + brownianBridgePath h 0 0 w' := by
  ext u
  change (w _ + w' _) - (u.val - s) / (t - s) * (w _ + w' _) + 0 + (u.val - s) / (t - s) * (0 - 0) =
    (w _ - (u.val - s) / (t - s) * w _ + 0 + (u.val - s) / (t - s) * (0 - 0)) +
      (w' _ - (u.val - s) / (t - s) * w' _ + 0 + (u.val - s) / (t - s) * (0 - 0))
  ring

/-- The bridge of scaled noise is measurable in the noise. -/
theorem dau24_measurable_brownianBridgePath_smul {s t : ℝ} (h : s < t) (x y c : ℝ) :
    Measurable (fun w : C(ℝ≥0, ℝ) => brownianBridgePath h x y (c • w)) :=
  (measurable_brownianBridgePath h x y).comp (continuous_const_smul c).measurable

/-- The variance-`v` bridge law is the image of the standard Wiener law under the bridge
of the scaled noise. -/
theorem dau24_brownianBridgeLaw_scaled_eq_map {s t : ℝ} (h : s < t) (x y : ℝ) (v : ℝ≥0) :
    (brownianBridgeLaw h x y (scaledPathLaw v standardWienerPathLaw) :
        Measure C(Set.Icc s t, ℝ)) =
      (standardWienerPathLaw : Measure C(ℝ≥0, ℝ)).map
        (fun w => brownianBridgePath h x y (Real.sqrt (v : ℝ) • w)) := by
  change (((standardWienerPathLaw : Measure C(ℝ≥0, ℝ)).map
    (fun w => Real.sqrt (v : ℝ) • w)).map (brownianBridgePath h x y)) = _
  exact Measure.map_map (measurable_brownianBridgePath h x y) (continuous_const_smul _).measurable

end KPZIdentification.Dau24.Toolkit
