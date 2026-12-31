/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianMelonLaw
public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.BridgeCovariance
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.Assumptions.BrownianBridgeLaw
public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.BridgeMeasurability
public import LeanPool.KPZDirectedLandscape.PathLaws.BrownianBridgeGibbs.Estimates

/-! The one-point free bridge estimate in Corwin–Hammond Lemma 5.1, (26). -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace PathLaws.DL

private theorem bridge_mean_half {s t : ℝ} (hst : s < t) (x y : ℝ)
    (u : Set.Icc s t) :
    (1 / 2 : ℝ≥0∞) ≤
      (brownianBridgeLaw hst x y standardWienerPathLaw : Measure C(Set.Icc s t, ℝ))
        {p | x + (u.val - s) / (t - s) * (y - x) ≤ p u} := by
  let W := (standardWienerPathLaw : ProbabilityMeasure C(ℝ≥0, ℝ))
  let m := x + (u.val - s) / (t - s) * (y - x)
  let B := brownianBridgePath hst 0 0
  let A := brownianBridgePath hst x y
  -- The endpoint bridge is the centered bridge plus its affine mean.
  have hpath (w : C(ℝ≥0, ℝ)) : A w = B w + brownianBridgePath hst x y (ContinuousMap.const ℝ≥0 0)
    := by
    ext v
    change (w ⟨v.val - s, sub_nonneg.mpr v.property.1⟩ -
        (v.val - s) / (t - s) * w ⟨t - s, sub_nonneg.mpr hst.le⟩ + x +
        (v.val - s) / (t - s) * (y - x)) =
      (w ⟨v.val - s, sub_nonneg.mpr v.property.1⟩ -
        (v.val - s) / (t - s) * w ⟨t - s, sub_nonneg.mpr hst.le⟩ + 0 +
        (v.val - s) / (t - s) * (0 - 0)) +
      (0 - (v.val - s) / (t - s) * 0 + x + (v.val - s) / (t - s) * (y - x))
    simp
    ac_rfl
  have hB : Measurable B := measurable_brownianBridgePath hst 0 0
  have hA : Measurable A := measurable_brownianBridgePath hst x y
  have hcenter := PathLaws.BrownianBridgeGibbs.brownianBridge_nonneg_ge_half
    W standardWienerPathLaw_isBrownian hst u
  -- Pull the two half-line events back through the affine identity.
  change (1 / 2 : ℝ≥0∞) ≤ (W : Measure C(ℝ≥0, ℝ)).map A {p | m ≤ p u}
  have hAevent : MeasurableSet ({p | m ≤ p u} : Set C(Set.Icc s t, ℝ)) :=
    measurableSet_le measurable_const (ContinuousMap.measurable_eval u)
  have hBevent : MeasurableSet ({p | 0 ≤ p u} : Set C(Set.Icc s t, ℝ)) :=
    measurableSet_le measurable_const (ContinuousMap.measurable_eval u)
  rw [Measure.map_apply hA hAevent]
  have heq : A ⁻¹' {p | m ≤ p u} = B ⁻¹' {p | 0 ≤ p u} := by
    ext p
    change m ≤ A p u ↔ 0 ≤ B p u
    rw [hpath p]
    rw [add_apply]
    have hm : brownianBridgePath hst x y (ContinuousMap.const ℝ≥0 0) u = m := by
      change (0 - (u.val - s) / (t - s) * 0 + x +
        (u.val - s) / (t - s) * (y - x)) = m
      simp [m]
    rw [hm]
    constructor
    · intro h
      linarith
    · intro h
      linarith
  rw [heq]
  rw [← Measure.map_apply hB hBevent]
  exact hcenter

/-- The free bridge midpoint-height estimate in Corwin–Hammond Lemma 5.1, (26). -/
theorem brownianBridge_midpoint_height_half {s t : ℝ} (hst : s < t) {x y : ℝ}
    (hxy : y ≤ x) (u : Set.Icc s t) (hu : 2 * u.val ≤ s + t) :
    (1 / 2 : ℝ≥0∞) ≤
      (brownianBridgeLaw hst x y standardWienerPathLaw : Measure C(Set.Icc s t, ℝ))
        {p | (x + y) / 2 ≤ p u} := by
  -- Before the time midpoint, the interpolated mean exceeds the endpoint midpoint.
  have hd : 0 < t - s := sub_pos.mpr hst
  have hr : (u.val - s) / (t - s) ≤ 1 / 2 := by
    apply (div_le_iff₀ hd).2
    linarith only [hu]
  have hm : (x + y) / 2 ≤ x + (u.val - s) / (t - s) * (y - x) := by
    have hh := mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hxy)
    nlinarith only [hh]
  exact (bridge_mean_half hst x y u).trans (measure_mono fun _ hp => hm.trans hp)

/-- The strict-threshold form of the free bridge estimate in Corwin–Hammond Lemma 5.1, (26). -/
theorem brownianBridge_strict_threshold_half {s t : ℝ} (hst : s < t) (x y : ℝ)
    (u : Set.Icc s t) {a : ℝ}
    (ha : a < x + (u.val - s) / (t - s) * (y - x)) :
    (1 / 2 : ℝ≥0∞) ≤
      (brownianBridgeLaw hst x y standardWienerPathLaw : Measure C(Set.Icc s t, ℝ))
        {p | a < p u} := by
  -- The closed mean half-line lies inside the strict threshold event.
  exact (bridge_mean_half hst x y u).trans (measure_mono fun _ hp => ha.trans_le hp)

end PathLaws.DL
