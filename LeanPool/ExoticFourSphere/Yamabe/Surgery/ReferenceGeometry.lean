/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.NormedInstances.Basic
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.MeasuredManifold
public import LeanPool.ExoticFourSphere.Yamabe.Localization.GeometricBounds
public import LeanPool.ExoticFourSphere.Yamabe.Localization.GeometricInequalities
public import LeanPool.ExoticFourSphere.Yamabe.Surgery.Drilling.AnnulusGeometry
public import LeanPool.ExoticFourSphere.Yamabe.Surgery.Drilling.CapChart

/-! # Reference geometry geometry

A closed family before drilling; ramp/Hardy hypotheses packaged by Energy's
`HybridGeometry.GeometricEstimates`, etc. Includes exceptional corner profile and presentation.
-/

namespace ExoticFourSphere

public noncomputable section
namespace Yamabe.Surgery

open Manifolds _root_.ExoticFourSphere.Yamabe.Localization Set Drilling
open scoped Yamabe.NormedInstances

/-- Reference geometry constants, allowed to depend on tolerance but uniform in scale. -/
structure ReferenceConstants where
  /-- Max depth of `ReferenceConstants`, of type `ℝ`. -/
  maxDepth : ℝ
  depth : 2 ≤ maxDepth
  /-- Bound of `ReferenceConstants`, of type `ℝ`. -/
  bound : ℝ
  one_le : 1 ≤ bound
  /-- Slack of `ReferenceConstants`, of type `ℝ`. -/
  slack : ℝ
  pos : 0 < slack
  slack_le : slack ≤ 0.001
  /-- Radius of `ReferenceConstants`, of type `ℝ`. -/
  radius : ℝ
  radius_pos : 0 < radius
  /-- Profile of `ReferenceConstants`, of type `Drilling.CornerProfile`. -/
  profile : Drilling.CornerProfile

venue X (Rn 4)

/-- Data promised for large `R`, with bound `B` fixed before tolerance `η`.
The family is parametrized by threshold `D`, used from maxDepth down to 1.01.
Guard scale = exp(-D * R), slack = exp(-ε * R).

This promise describes the geometry globally, and the exceptional chart
on a ball of radius uniform in `R`, large compared to the exp(-R) pin core. -/
structure ReferenceGeometry (o : Orientation X) (b : ℝ → HybridGeometry X)
    (B η : ℝ) (U : ReferenceConstants) (R : ℝ) (raw : AmbientCapPoint → X) : Prop where
  le : B ≤ U.bound
  orientation : o.Regular
  cornerChart : DoubleCornerChart U.radius raw
  pure (D : ℝ) (x : X) : (b D).σ x = 1
  good : HybridGeometry.RegularFamily o b
  bound (D : ℝ) : (b D).Bound B U.bound
  volume (D : ℝ) : (b D).g.volumeMeasure.real univ = Energy.volumeTarget
  strong (D : ℝ) : D ∈ Icc 1.01 U.maxDepth →
    (b D).GeometricEstimates η U.bound (Real.exp (-D * R)) (Real.exp (-U.slack * R))
  initial : (b U.maxDepth).FullyCalibrated η U.bound (Real.exp (-U.maxDepth
    * R)) (Real.exp (-U.slack * R))
  terminal : (b 1.01).VanishingTransitionMarker η U.bound (Real.exp (-1.01
    * R)) (Real.exp (-U.slack * R))
  corner (D : ℝ) : U.profile.LocalModel U.radius R raw o (b D)

end Yamabe.Surgery

end

end ExoticFourSphere
