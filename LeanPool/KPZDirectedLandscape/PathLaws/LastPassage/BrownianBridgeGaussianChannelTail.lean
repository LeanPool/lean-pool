/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.MaximalTail
public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.BridgeSpatialScale

/-! A Gaussian maximum estimate for a Brownian bridge. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace PathLaws

/-- The affine-centered variance-two bridge has the Gaussian maximum tail used in
Dauvergne–Virág Lemma 7.3, equation (61). The center is the bridge path generated
by the zero Wiener path, with the same physical endpoints. The Wiener bound is
`brownian_abs_max_tail_le_provider`. -/
theorem brownianBridge_gaussian_channel_tail
    {s t : ℝ} (h : s < t) (y x : ℝ)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) (W : Measure C(ℝ≥0, ℝ)))
    (a : ℝ) (ha : 0 < a) :
    (brownianBridgeLaw h y x (scaledPathLaw 2 W) : Measure C(Icc s t, ℝ))
      {p | a ≤ ‖p - brownianBridgePath h y x 0‖} ≤
      ENNReal.ofReal (4 * Real.exp (-(a ^ 2) / (16 * (t - s)))) := by
  let T : ℝ≥0 := ⟨t - s, sub_nonneg.mpr h.le⟩
  let c : ℝ := Real.sqrt 2
  have hT : 0 < T := sub_pos.mpr h
  have hc : 0 < c := Real.sqrt_pos.2 (by norm_num)
  have hc2 : c ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  -- The compact-interval norm makes the bridge maximum event measurable.
  have hevent : MeasurableSet {p : C(Icc s t, ℝ) |
      a ≤ ‖p - brownianBridgePath h y x 0‖} := by
    exact measurableSet_le measurable_const (by fun_prop)
  -- The centered bridge is bounded by twice the Wiener maximum times sqrt 2.
  have hpoint (w : C(ℝ≥0, ℝ)) :
      ‖brownianBridgePath h y x (c • w) - brownianBridgePath h y x 0‖ ≤
        2 * c * pathAbsMax T w := by
    apply (ContinuousMap.norm_le _ (mul_nonneg (mul_nonneg (by norm_num) hc.le) (norm_nonneg _))).2
    intro u
    let v : ℝ≥0 := ⟨u.val - s, sub_nonneg.mpr u.property.1⟩
    have hv : v ≤ T := by
      change u.val - s ≤ t - s
      linarith [u.property.2]
    have hvbound := (pathAbsMax_le_iff_provider T w _).1 le_rfl v hv
    have hTbound := (pathAbsMax_le_iff_provider T w _).1 le_rfl T le_rfl
    have hr0 : 0 ≤ (u.val - s) / (t - s) :=
        div_nonneg (sub_nonneg.mpr u.property.1) (sub_nonneg.mpr h.le)
    have hr1 : (u.val - s) / (t - s) ≤ 1 := by
      apply (div_le_one₀ (sub_pos.mpr h)).2
      linarith [u.property.2]
    have habs : |(u.val - s) / (t - s)| ≤ 1 := by rwa [abs_of_nonneg hr0]
    change |brownianBridgePath h y x (c • w) u - brownianBridgePath h y x 0 u| ≤ _
    have heq : brownianBridgePath h y x (c • w) u - brownianBridgePath h y x 0 u =
        c * (w v - ((u.val - s) / (t - s)) * w T) := by
      change (c * w v - ((u.val - s) / (t - s)) * (c * w T) + y + ((u.val - s) / (t - s)) *
          (x - y)) -
        (0 - ((u.val - s) / (t - s)) * 0 + y + ((u.val - s) / (t - s)) * (x - y)) = _
      ring
    rw [heq, abs_mul, abs_of_pos hc]
    have htri := abs_sub (w v) (((u.val - s) / (t - s)) * w T)
    rw [abs_mul] at htri
    have hm := mul_le_mul habs hTbound (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
    have hbnd : |w v - ((u.val - s) / (t - s)) * w T| ≤ 2 * pathAbsMax T w := by linarith
    change |w v - ((u.val - s) / (t - s)) * w T| ≤ 2 * ‖w.restrict (Icc 0 T)‖ at hbnd
    nlinarith [mul_le_mul_of_nonneg_left hbnd hc.le]
  -- Push the bridge event back to Wiener space and apply the reflected maximum tail.
  change ((W : Measure C(ℝ≥0, ℝ)).map (fun w => c • w)).map
      (brownianBridgePath h y x) _ ≤ _
  rw [Measure.map_map (measurable_brownianBridgePath h y x) (by fun_prop),
    Measure.map_apply ((measurable_brownianBridgePath h y x).comp (by fun_prop)) hevent]
  have hsub : {w : C(ℝ≥0, ℝ) | a ≤ ‖brownianBridgePath h y x (c • w) -
      brownianBridgePath h y x 0‖} ⊆ {w | a / (2 * c) ≤ pathAbsMax T w} := by
    intro w hw
    change a ≤ _ at hw
    apply (div_le_iff₀ (by positivity : 0 < 2 * c)).2
    nlinarith [hpoint w]
  refine (measure_mono hsub).trans ?_
  have hb := brownian_abs_max_tail_le_provider (W : Measure C(ℝ≥0, ℝ)) id hW T hT
    (a / (2 * c)) (div_pos ha (by positivity))
  refine hb.trans_eq ?_
  congr 1
  congr 1
  change Real.exp (-(a / (2 * c)) ^ 2 / (2 * (t - s))) = _
  congr 1
  field_simp [hc.ne', (sub_pos.mpr h).ne']
  rw [hc2]
  ring

/-- The pointwise affine-center form of the maximum estimate in
Dauvergne–Virág Lemma 7.3, equation (61), obtained from
`brownianBridge_gaussian_channel_tail`. -/
theorem brownianBridge_affine_channel_tail
    {s t : ℝ} (h : s < t) (y x : ℝ)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) (W : Measure C(ℝ≥0, ℝ)))
    (a : ℝ) (ha : 0 < a) :
    (brownianBridgeLaw h y x (scaledPathLaw 2 W) : Measure C(Icc s t, ℝ))
      {p | ∃ u : Icc s t, a ≤ |p u - (y + (u.val - s) / (t - s) * (x - y))|} ≤
      ENNReal.ofReal (4 * Real.exp (-(a ^ 2) / (16 * (t - s)))) := by
  -- A pointwise deviation is bounded by the compact-interval supremum.
  refine (measure_mono ?_).trans (brownianBridge_gaussian_channel_tail h y x W hW a ha)
  rintro p ⟨u, hu⟩
  have hc : brownianBridgePath h y x 0 u =
      y + (u.val - s) / (t - s) * (x - y) := by
    change (0 : ℝ) - ((u.val - s) / (t - s)) * 0 + y + ((u.val - s) / (t - s)) * (x - y) = _
    ring
  have hn := ContinuousMap.norm_coe_le_norm (p - brownianBridgePath h y x 0) u
  apply hu.trans
  simpa only [sub_apply, Real.norm_eq_abs, hc] using hn

end PathLaws
