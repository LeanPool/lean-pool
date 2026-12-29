/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.Assumptions.BrownianBridgeLaw
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.BI.P10aBridgeDisintegration.ScaledPathLaw
public import Mathlib.Topology.ContinuousMap.Algebra

/-! # Bridge spatial scale -/

@[expose] public section

open MeasureTheory
open scoped NNReal

namespace PathLaws

local notation "𝓦" => C(ℝ≥0, ℝ)

/-- Spatial scaling of an actual Brownian bridge law. This is the scalar
transport used in the bridge representation of DOV Definition D:bridge-rep. -/
theorem map_smul_brownianBridgeLaw_spatial_scale
    {T c x y : ℝ} (hT : 0 < T) (hc : 0 < c)
    (W : ProbabilityMeasure 𝓦) :
    (brownianBridgeLaw (s := (0 : ℝ)) (t := T) hT (x / c) (y / c) W :
      Measure C(Set.Icc (0 : ℝ) T, ℝ)).map (fun p => c • p) =
    (brownianBridgeLaw (s := (0 : ℝ)) (t := T) hT x y
      (scaledPathLaw (Real.toNNReal (c ^ 2)) W) :
        Measure C(Set.Icc (0 : ℝ) T, ℝ)) := by
  -- The positive square root of the variance parameter is the spatial scale.
  have hsqrt : Real.sqrt ((Real.toNNReal (c ^ 2) : ℝ)) = c := by
    rw [Real.coe_toNNReal (c ^ 2) (sq_nonneg c), Real.sqrt_sq_eq_abs, abs_of_pos hc]
  -- The affine bridge formula commutes with scaling all endpoints and noise.
  have hpath (w : 𝓦) :
      c • brownianBridgePath (s := (0 : ℝ)) (t := T) hT (x / c) (y / c) w =
        brownianBridgePath (s := (0 : ℝ)) (t := T) hT x y (c • w) := by
    ext u
    change c * (w ⟨u.val - 0, sub_nonneg.mpr u.property.1⟩ -
        (u.val - 0) / (T - 0) * w ⟨T - 0, sub_nonneg.mpr hT.le⟩ +
        x / c + (u.val - 0) / (T - 0) * (y / c - x / c)) =
      (c * w ⟨u.val - 0, sub_nonneg.mpr u.property.1⟩) -
        (u.val - 0) / (T - 0) * (c * w ⟨T - 0, sub_nonneg.mpr hT.le⟩) +
        x + (u.val - 0) / (T - 0) * (y - x)
    field_simp [hc.ne']
  -- Expand the two bridge laws and the scaled path law as pushforwards.
  change ((W : Measure 𝓦).map (brownianBridgePath hT (x / c) (y / c))).map
      (fun p => c • p) =
    ((W : Measure 𝓦).map (fun w => Real.sqrt
      ((Real.toNNReal (c ^ 2) : ℝ)) • w)).map (brownianBridgePath hT x y)
  rw [Measure.map_map (by fun_prop) (measurable_brownianBridgePath hT (x / c) (y / c))]
  rw [Measure.map_map (measurable_brownianBridgePath hT x y) (by fun_prop)]
  congr 1
  funext w
  rw [hsqrt]
  exact hpath w

/-- The variance-two case of spatial bridge scaling, with scale `sqrt 2`, as
used in the bridge representation of DOV Definition D:bridge-rep. -/
theorem map_smul_brownianBridgeLaw_variance_two
    {T x y : ℝ} (hT : 0 < T) (W : ProbabilityMeasure 𝓦) :
    (brownianBridgeLaw (s := (0 : ℝ)) (t := T) hT (x / Real.sqrt 2)
      (y / Real.sqrt 2) W : Measure C(Set.Icc (0 : ℝ) T, ℝ)).map
        (fun p => Real.sqrt 2 • p) =
    (brownianBridgeLaw (s := (0 : ℝ)) (t := T) hT x y
      (scaledPathLaw 2 W) : Measure C(Set.Icc (0 : ℝ) T, ℝ)) := by
  -- Squaring the positive scale gives the variance parameter two.
  have htwo : Real.toNNReal ((Real.sqrt 2) ^ 2) = (2 : ℝ≥0) := by
    apply NNReal.eq
    change ((Real.toNNReal ((Real.sqrt 2) ^ 2) : ℝ≥0) : ℝ) = (2 : ℝ)
    rw [Real.coe_toNNReal ((Real.sqrt 2) ^ 2) (sq_nonneg _)]
    exact Real.sq_sqrt (by norm_num)
  rw [← htwo]
  simpa only using
    (map_smul_brownianBridgeLaw_spatial_scale hT (Real.sqrt_pos.2 (by norm_num)) W)

end PathLaws

end
