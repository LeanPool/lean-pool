/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.Localization.CoreChartDef
public import LeanPool.ExoticFourSphere.Yamabe.Localization.GeometricBounds
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Orientation.Standard

/-! The rescaled Euclidean core model determines the local geometry used to estimate holonomy. -/

namespace ExoticFourSphere

@[expose] public noncomputable section

namespace Yamabe.Localization.Holonomy

open Filter Set Topology
open Manifolds TorusCap
open scoped Yamabe.NormedInstances

/-- Data fixed before the large parameter R. -/
structure CoreModel where
  /-- Physical radius covered. -/
  radiusFactor : ℝ
  /-- Tangential conditioning constant. -/
  regularityConstant : ℝ
  /-- Geometry in physical coordinates, parameterized by activation stage. -/
  model : ℝ → HybridGeometry E4

/-- The regular with `radius`, `constValue`, `smooth`. -/
structure CoreModel.Regular (coreModel : CoreModel) : Prop where
  radius : coreModel.radiusFactor ∈ Ioo 0 1
  constValue : 1 ≤ coreModel.regularityConstant
  smooth : HybridGeometry.RegularFamily (Orientation.rn 4) coreModel.model
  euclidean (i : ℝ) (w : E4) : (coreModel.model i).g w = Gram.std E4
  cutoff_zero (w : E4) : (coreModel.model 0).σ w = 0

variable {X : Type} [TopologicalSpace X] [Space X] [Model X E4]

/-- Physical pocket: the tangential conditioning is uniform up to a scale
factor h. `hot` signals that path coefficients use fixed cutoff tolerance.
The metric is Euclidean, and on this region we are in the ordinary regime
unless hot with very short scale. -/
def RescaledCore (coreModel : CoreModel) (R : ℝ) (hot : Prop)
    (o : Orientation X) (b : HybridGeometry X) (inc : DiskBundle → X) (h : ℝ) : Prop :=
  h ∈ Ioc 0 1 ∧
  ∃ i ∈ Icc (0 : ℝ) 1, (i ≠ 0 → hot ∧ h ≤ Real.exp (-R / 2)) ∧
  ∃ M : TangentialFrame,
    ‖M.toContinuousLinearMap‖ ≤ coreModel.regularityConstant * h ∧
    h * ‖M.symm.toContinuousLinearMap‖ ≤ coreModel.regularityConstant ∧
    ∀ w ∈ tube coreModel.radiusFactor,
      SmoothAt ⊤ (inc ∘ coreMap M) w ∧
      (Fredholm.LinearOrientation.coordinateOrientation 4).Pos (o (inc (coreMap M w))) (diff
        (inc ∘ coreMap M) w) ∧
      (coreModel.model i).MatchesAt b (inc ∘ coreMap M) w

end Yamabe.Localization.Holonomy

end

end ExoticFourSphere
