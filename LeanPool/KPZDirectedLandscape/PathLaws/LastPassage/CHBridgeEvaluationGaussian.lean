/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.BridgeCovariance
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianMelonLaw
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.Assumptions.BrownianBridgeLaw
import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.BridgeMeasurability

/-! # CH bridge evaluation gaussian -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal
namespace PathLaws.DL

/-- The scalar law of a physical Brownian bridge at a fixed time. Corwin–Hammond
§2.2.3 describes the covariance check underlying Lemma 2.8; here
`hasGaussianLaw_brownianBridgePath_eval` supplies that covariance at one time and
the affine mean. For a bridge on `[0, T]` evaluated at time 1, these give the
variance `(T - 1) / T` and mean `x + (y - x) / T` in equations (42) and (43).
This scalar law is an ingredient of the covariance argument; the joint
independence in the bridge decomposition is a separate result. -/
theorem ch_brownian_bridge_eval_gaussian {a b : ℝ} (hab : a < b)
    (x y : ℝ) (t : Icc a b) :
    (brownianBridgeLaw hab x y standardWienerPathLaw : Measure C(Icc a b, ℝ)).map
      (fun p => p t) =
    gaussianReal (x + (t.val - a) / (b - a) * (y - x))
      (Real.toNNReal ((t.val-a) * (b-t.val) / (b-a))) := by
  let X := fun w : C(ℝ≥0, ℝ) => brownianBridgePath hab x y w t
  -- The one-coordinate Gaussian process gives the mean and covariance.
  have hv := hasGaussianLaw_brownianBridgePath_eval hab x y
    (standardWienerPathLaw : Measure C(ℝ≥0, ℝ))
    standardWienerPathLaw_isBrownian.toIsPreBrownianReal (fun _ : Unit => t)
  have hX : HasGaussianLaw X (standardWienerPathLaw : Measure C(ℝ≥0, ℝ)) := hv.1.eval ()
  have hmean : (∫ w, X w ∂(standardWienerPathLaw : Measure C(ℝ≥0, ℝ))) =
      x + (t.val - a) / (b - a) * (y - x) := (hv.2.1 ()).2
  have hvar : Var[X; (standardWienerPathLaw : Measure C(ℝ≥0, ℝ))] =
      (t.val-a) * (b-t.val) / (b-a) := by
    have hc := hv.2.2 () ()
    change cov[X, X; (standardWienerPathLaw : Measure C(ℝ≥0, ℝ))] = _ at hc
    rw [covariance_self hX.aemeasurable, min_self] at hc
    rw [hc]
    have hn : b - a ≠ 0 := (sub_pos.mpr hab).ne'
    field_simp
    ring
  -- Identify the sampler's scalar law and push it through the bridge map.
  have hmap := hX.map_eq_gaussianReal
  rw [hmean, hvar] at hmap
  change ((standardWienerPathLaw : Measure C(ℝ≥0, ℝ)).map
    (brownianBridgePath hab x y)).map (fun p => p t) = _
  rw [Measure.map_map (ContinuousMap.measurable_eval t) (measurable_brownianBridgePath hab x y)]
  exact hmap

end PathLaws.DL
